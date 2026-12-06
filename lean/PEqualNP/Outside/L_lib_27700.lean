import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27700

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

end PEqualNP.Outside.L_lib_27700

open PEqualNP.Outside.L_lib_27700 in
theorem PEqualNP.Outside.L_lib_27700 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 16), (0, 49), (1, 26), (1, 34), (1, 54), (1, 55), (2, 11), (2, 17), (2, 26), (2, 42), (3, 28), (3, 50), (3, 51), (4, 15), (4, 18), (4, 21), (4, 37), (5, 23), (5, 24), (5, 42), (5, 56), (6, 38), (6, 48), (6, 52), (6, 56), (7, 14), (7, 43), (7, 49), (8, 20), (8, 30), (8, 31), (8, 46), (9, 28), (9, 47), (9, 51), (10, 28), (10, 47), (10, 57), (11, 27), (11, 33), (11, 41), (12, 23), (12, 26), (12, 34), (12, 42), (13, 18), (13, 37), (13, 44), (13, 56), (14, 15), (14, 19), (14, 21), (14, 39), (15, 49), (16, 32), (16, 44), (16, 46), (17, 22), (17, 27), (17, 48), (18, 22), (18, 29), (18, 31), (19, 30), (19, 35), (19, 54), (19, 55), (20, 45), (20, 49), (21, 31), (21, 46), (22, 24), (22, 36), (22, 42), (23, 50), (23, 51), (24, 30), (24, 35), (25, 28), (25, 32), (25, 50), (25, 55), (26, 41), (27, 28), (27, 58), (28, 33), (28, 40), (28, 48), (28, 52), (29, 43), (29, 44), (29, 45), (30, 36), (30, 57), (31, 45), (31, 47), (32, 39), (32, 52), (32, 53), (33, 58), (34, 47), (34, 51), (35, 53), (35, 56), (36, 40), (36, 48), (37, 49), (38, 43), (38, 45), (38, 49), (39, 43), (39, 44), (39, 46), (40, 57), (41, 55), (41, 58), (47, 48), (47, 54), (49, 56), (50, 56), (52, 58), (53, 55), (53, 58), (54, 57)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 28) (col0 48) (col0 n)
  have h : ∀ e ∈ [(0, 8), (0, 16), (0, 49), (1, 26), (1, 34), (1, 54), (1, 55), (2, 11), (2, 17), (2, 26), (2, 42), (3, 28), (3, 50), (3, 51), (4, 15), (4, 18), (4, 21), (4, 37), (5, 23), (5, 24), (5, 42), (5, 56), (6, 38), (6, 48), (6, 52), (6, 56), (7, 14), (7, 43), (7, 49), (8, 20), (8, 30), (8, 31), (8, 46), (9, 28), (9, 47), (9, 51), (10, 28), (10, 47), (10, 57), (11, 27), (11, 33), (11, 41), (12, 23), (12, 26), (12, 34), (12, 42), (13, 18), (13, 37), (13, 44), (13, 56), (14, 15), (14, 19), (14, 21), (14, 39), (15, 49), (16, 32), (16, 44), (16, 46), (17, 22), (17, 27), (17, 48), (18, 22), (18, 29), (18, 31), (19, 30), (19, 35), (19, 54), (19, 55), (20, 45), (20, 49), (21, 31), (21, 46), (22, 24), (22, 36), (22, 42), (23, 50), (23, 51), (24, 30), (24, 35), (25, 28), (25, 32), (25, 50), (25, 55), (26, 41), (27, 28), (27, 58), (28, 33), (28, 40), (28, 48), (28, 52), (29, 43), (29, 44), (29, 45), (30, 36), (30, 57), (31, 45), (31, 47), (32, 39), (32, 52), (32, 53), (33, 58), (34, 47), (34, 51), (35, 53), (35, 56), (36, 40), (36, 48), (37, 49), (38, 43), (38, 45), (38, 49), (39, 43), (39, 44), (39, 46), (40, 57), (41, 55), (41, 58), (47, 48), (47, 54), (49, 56), (50, 56), (52, 58), (53, 55), (53, 58), (54, 57)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 28) (col0 48) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 28 = 0 := perm_left (col0 28) (col0 48)
  have cv0 : c 48 = 1 := perm_right (col0 28) (col0 48) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e118, h⟩ := peel h
  have ⟨e119, h⟩ := peel h
  have ⟨e120, h⟩ := peel h
  have ⟨e121, h⟩ := peel h
  have ⟨e122, h⟩ := peel h
  have ⟨e123, h⟩ := peel h
  have e124 := (peel h).1
  have k0 : c 28 ≠ 0 → False := fun h => h cu0
  have k1 : c 48 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k7 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k11 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k12 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k13 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k14 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k15 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k16 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k17 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k18 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k19 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k20 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k21 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k22 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k23 : c 13 = 0 → c 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k24 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k25 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k27 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k28 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k29 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k30 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k31 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k32 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k33 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k35 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k36 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k37 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k38 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k39 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k40 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k41 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k42 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k43 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k45 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k48 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k49 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k51 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k52 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k53 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k54 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k56 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k57 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k58 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k59 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k60 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k61 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k62 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k63 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k64 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k65 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k66 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k67 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k68 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k69 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k70 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k71 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k72 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k73 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k74 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k75 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k76 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k77 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k78 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k79 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k80 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k81 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k82 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k83 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k84 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k85 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k86 : c 54 = 0 → c 54 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k87 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k88 : c 55 = 1 → c 55 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k90 : c 56 = 0 → c 56 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k91 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k92 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k93 : c 0 = 0 → c 8 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k94 : c 0 = 1 → c 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k95 : c 0 = 2 → c 8 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k96 : c 0 = 0 → c 16 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k97 : c 0 = 1 → c 16 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k98 : c 0 = 2 → c 16 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k99 : c 0 = 0 → c 49 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k100 : c 0 = 1 → c 49 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k101 : c 0 = 2 → c 49 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k102 : c 1 = 0 → c 26 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k103 : c 1 = 1 → c 26 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k104 : c 1 = 2 → c 26 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k105 : c 1 = 0 → c 34 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k106 : c 1 = 1 → c 34 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k107 : c 1 = 2 → c 34 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k108 : c 1 = 0 → c 54 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k109 : c 1 = 1 → c 54 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k110 : c 1 = 2 → c 54 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k111 : c 1 = 0 → c 55 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k112 : c 1 = 1 → c 55 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k113 : c 1 = 2 → c 55 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k114 : c 2 = 0 → c 11 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k115 : c 2 = 1 → c 11 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k116 : c 2 = 2 → c 11 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k117 : c 2 = 0 → c 17 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k118 : c 2 = 2 → c 17 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k119 : c 2 = 0 → c 26 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k120 : c 2 = 1 → c 26 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k121 : c 2 = 2 → c 26 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k122 : c 2 = 0 → c 42 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k123 : c 2 = 1 → c 42 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k124 : c 2 = 2 → c 42 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k125 : c 3 = 0 → c 28 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k126 : c 3 = 1 → c 50 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k127 : c 3 = 2 → c 50 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k128 : c 3 = 1 → c 51 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k129 : c 3 = 2 → c 51 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k130 : c 4 = 0 → c 15 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k131 : c 4 = 1 → c 15 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k132 : c 4 = 2 → c 15 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k133 : c 4 = 0 → c 18 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k134 : c 4 = 1 → c 18 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k135 : c 4 = 2 → c 18 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k136 : c 4 = 0 → c 21 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k137 : c 4 = 1 → c 21 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k138 : c 4 = 2 → c 21 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k139 : c 4 = 0 → c 37 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k140 : c 4 = 1 → c 37 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k141 : c 4 = 2 → c 37 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k142 : c 5 = 0 → c 23 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k143 : c 5 = 1 → c 23 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k144 : c 5 = 2 → c 23 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k145 : c 5 = 0 → c 24 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k146 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k147 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k148 : c 5 = 0 → c 42 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k149 : c 5 = 1 → c 42 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k150 : c 5 = 2 → c 42 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k151 : c 5 = 0 → c 56 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k152 : c 5 = 1 → c 56 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k153 : c 5 = 2 → c 56 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k154 : c 6 = 0 → c 38 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k155 : c 6 = 2 → c 38 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k156 : c 6 = 1 → c 48 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k157 : c 6 = 2 → c 52 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k158 : c 6 = 0 → c 56 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k159 : c 6 = 2 → c 56 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k160 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k161 : c 7 = 1 → c 14 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k162 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k163 : c 7 = 0 → c 43 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k164 : c 7 = 1 → c 43 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k165 : c 7 = 2 → c 43 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k166 : c 7 = 0 → c 49 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k167 : c 7 = 1 → c 49 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k168 : c 7 = 2 → c 49 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k169 : c 8 = 0 → c 20 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k170 : c 8 = 1 → c 20 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k171 : c 8 = 2 → c 20 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k172 : c 8 = 0 → c 30 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k173 : c 8 = 1 → c 30 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k174 : c 8 = 2 → c 30 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k175 : c 8 = 0 → c 31 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k176 : c 8 = 1 → c 31 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k177 : c 8 = 2 → c 31 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k178 : c 8 = 0 → c 46 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k179 : c 8 = 1 → c 46 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k180 : c 8 = 2 → c 46 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k181 : c 9 = 0 → c 28 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k182 : c 9 = 2 → c 47 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k183 : c 9 = 1 → c 51 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k184 : c 10 = 0 → c 28 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k185 : c 10 = 2 → c 47 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k186 : c 10 = 1 → c 57 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k187 : c 11 = 1 → c 27 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k188 : c 11 = 2 → c 27 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k189 : c 11 = 0 → c 41 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k190 : c 11 = 2 → c 41 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k191 : c 12 = 0 → c 23 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k192 : c 12 = 1 → c 23 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k193 : c 12 = 2 → c 23 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k194 : c 12 = 0 → c 26 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k195 : c 12 = 1 → c 26 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k196 : c 12 = 2 → c 26 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k197 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k198 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k199 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k200 : c 12 = 0 → c 42 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k201 : c 12 = 1 → c 42 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k202 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k203 : c 13 = 0 → c 18 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k204 : c 13 = 1 → c 18 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k205 : c 13 = 2 → c 18 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k206 : c 13 = 0 → c 37 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k207 : c 13 = 1 → c 37 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k208 : c 13 = 2 → c 37 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k209 : c 13 = 0 → c 44 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k210 : c 13 = 1 → c 44 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k211 : c 13 = 2 → c 44 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k212 : c 13 = 0 → c 56 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k213 : c 13 = 1 → c 56 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k214 : c 13 = 2 → c 56 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k215 : c 14 = 0 → c 15 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k216 : c 14 = 1 → c 15 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k217 : c 14 = 2 → c 15 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k218 : c 14 = 0 → c 19 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k219 : c 14 = 1 → c 19 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k220 : c 14 = 2 → c 19 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k221 : c 14 = 0 → c 21 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k222 : c 14 = 1 → c 21 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k223 : c 14 = 2 → c 21 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k224 : c 14 = 0 → c 39 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k225 : c 14 = 1 → c 39 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k226 : c 14 = 2 → c 39 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k227 : c 15 = 0 → c 49 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k228 : c 15 = 1 → c 49 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k229 : c 15 = 2 → c 49 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k230 : c 16 = 0 → c 32 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k231 : c 16 = 1 → c 32 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k232 : c 16 = 2 → c 32 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k233 : c 16 = 2 → c 44 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k234 : c 16 = 0 → c 46 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k235 : c 16 = 1 → c 46 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k236 : c 16 = 2 → c 46 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k237 : c 17 = 0 → c 22 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k238 : c 17 = 2 → c 22 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k239 : c 17 = 2 → c 27 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k240 : c 17 = 1 → c 48 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k241 : c 18 = 0 → c 22 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k242 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k243 : c 18 = 2 → c 22 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k244 : c 18 = 0 → c 29 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k245 : c 18 = 1 → c 29 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k246 : c 18 = 2 → c 29 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k247 : c 18 = 0 → c 31 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k248 : c 18 = 1 → c 31 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k249 : c 18 = 2 → c 31 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k250 : c 19 = 0 → c 30 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k251 : c 19 = 1 → c 30 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k252 : c 19 = 2 → c 30 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k253 : c 19 = 0 → c 35 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k254 : c 19 = 1 → c 35 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k255 : c 19 = 2 → c 35 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k256 : c 19 = 0 → c 54 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k257 : c 19 = 1 → c 54 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k258 : c 19 = 2 → c 54 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k259 : c 19 = 0 → c 55 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k260 : c 19 = 1 → c 55 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k261 : c 19 = 2 → c 55 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k262 : c 20 = 0 → c 45 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k263 : c 20 = 1 → c 45 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k264 : c 20 = 2 → c 45 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k265 : c 20 = 0 → c 49 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k266 : c 20 = 1 → c 49 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k267 : c 20 = 2 → c 49 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k268 : c 21 = 0 → c 31 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k269 : c 21 = 1 → c 31 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k270 : c 21 = 2 → c 31 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k271 : c 21 = 0 → c 46 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k272 : c 21 = 1 → c 46 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k273 : c 21 = 2 → c 46 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k274 : c 22 = 0 → c 24 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k275 : c 22 = 1 → c 24 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k276 : c 22 = 2 → c 24 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k277 : c 22 = 0 → c 36 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k278 : c 22 = 2 → c 36 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k279 : c 22 = 0 → c 42 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k280 : c 22 = 1 → c 42 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k281 : c 22 = 2 → c 42 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k282 : c 23 = 0 → c 50 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k283 : c 23 = 1 → c 50 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k284 : c 23 = 2 → c 50 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k285 : c 23 = 0 → c 51 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k286 : c 23 = 2 → c 51 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k287 : c 24 = 0 → c 30 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k288 : c 24 = 1 → c 30 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k289 : c 24 = 2 → c 30 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k290 : c 24 = 0 → c 35 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k291 : c 24 = 1 → c 35 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k292 : c 24 = 2 → c 35 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k293 : c 25 = 0 → c 28 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k294 : c 25 = 1 → c 32 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k295 : c 25 = 2 → c 32 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k296 : c 25 = 1 → c 50 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k297 : c 25 = 2 → c 50 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k298 : c 25 = 1 → c 55 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k299 : c 25 = 2 → c 55 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k300 : c 26 = 0 → c 41 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k301 : c 26 = 1 → c 41 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k302 : c 26 = 2 → c 41 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k303 : c 27 = 0 → c 28 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k304 : c 27 = 1 → c 58 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k305 : c 27 = 2 → c 58 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k306 : c 28 = 0 → c 40 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k307 : c 28 = 0 → c 52 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k308 : c 29 = 0 → c 43 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k309 : c 29 = 1 → c 43 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k310 : c 29 = 2 → c 43 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k311 : c 29 = 0 → c 44 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k312 : c 29 = 1 → c 44 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k313 : c 29 = 2 → c 44 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k314 : c 29 = 0 → c 45 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k315 : c 29 = 1 → c 45 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k316 : c 29 = 2 → c 45 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k317 : c 30 = 0 → c 36 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k318 : c 30 = 2 → c 36 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k319 : c 30 = 0 → c 57 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k320 : c 30 = 2 → c 57 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k321 : c 31 = 0 → c 45 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k322 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k323 : c 31 = 2 → c 45 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k324 : c 31 = 0 → c 47 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k325 : c 31 = 2 → c 47 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k326 : c 32 = 0 → c 39 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k327 : c 32 = 1 → c 39 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k328 : c 32 = 2 → c 39 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k329 : c 32 = 1 → c 52 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k330 : c 32 = 2 → c 52 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k331 : c 32 = 0 → c 53 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k332 : c 32 = 1 → c 53 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k333 : c 32 = 2 → c 53 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k334 : c 34 = 0 → c 47 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k335 : c 34 = 2 → c 47 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k336 : c 34 = 0 → c 51 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k337 : c 34 = 1 → c 51 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k338 : c 34 = 2 → c 51 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k339 : c 35 = 0 → c 53 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k340 : c 35 = 1 → c 53 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k341 : c 35 = 2 → c 53 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k342 : c 35 = 0 → c 56 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k343 : c 35 = 1 → c 56 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k344 : c 35 = 2 → c 56 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k345 : c 36 = 2 → c 40 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k346 : c 36 = 1 → c 48 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k347 : c 37 = 0 → c 49 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k348 : c 37 = 1 → c 49 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k349 : c 37 = 2 → c 49 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k350 : c 38 = 0 → c 43 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k351 : c 38 = 1 → c 43 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k352 : c 38 = 2 → c 43 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k353 : c 38 = 0 → c 45 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k354 : c 38 = 1 → c 45 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k355 : c 38 = 2 → c 45 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k356 : c 38 = 0 → c 49 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k357 : c 38 = 1 → c 49 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k358 : c 38 = 2 → c 49 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k359 : c 39 = 0 → c 43 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k360 : c 39 = 1 → c 43 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k361 : c 39 = 2 → c 43 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k362 : c 39 = 0 → c 44 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k363 : c 39 = 1 → c 44 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k364 : c 39 = 2 → c 44 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k365 : c 39 = 0 → c 46 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k366 : c 39 = 1 → c 46 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k367 : c 39 = 2 → c 46 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k368 : c 40 = 1 → c 57 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k369 : c 41 = 0 → c 55 = 0 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k370 : c 41 = 1 → c 55 = 1 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k371 : c 41 = 2 → c 55 = 2 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k372 : c 41 = 0 → c 58 = 0 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k373 : c 41 = 1 → c 58 = 1 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k374 : c 41 = 2 → c 58 = 2 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k375 : c 47 = 1 → c 48 = 1 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k376 : c 47 = 0 → c 54 = 0 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k377 : c 47 = 2 → c 54 = 2 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k378 : c 49 = 0 → c 56 = 0 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k379 : c 49 = 1 → c 56 = 1 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k380 : c 49 = 2 → c 56 = 2 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k381 : c 50 = 0 → c 56 = 0 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k382 : c 50 = 1 → c 56 = 1 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k383 : c 50 = 2 → c 56 = 2 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k384 : c 52 = 1 → c 58 = 1 → False := fun hu hv => e121 (hu.trans hv.symm)
  have k385 : c 52 = 2 → c 58 = 2 → False := fun hu hv => e121 (hu.trans hv.symm)
  have k386 : c 53 = 0 → c 55 = 0 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k387 : c 53 = 1 → c 55 = 1 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k388 : c 53 = 2 → c 55 = 2 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k389 : c 53 = 0 → c 58 = 0 → False := fun hu hv => e123 (hu.trans hv.symm)
  have k390 : c 53 = 1 → c 58 = 1 → False := fun hu hv => e123 (hu.trans hv.symm)
  have k391 : c 53 = 2 → c 58 = 2 → False := fun hu hv => e123 (hu.trans hv.symm)
  have k392 : c 54 = 0 → c 57 = 0 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k393 : c 54 = 2 → c 57 = 2 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k394:c 3 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k125 a0 p0
  have k395:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k156 a0 p0
  have k396:c 9 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k181 a0 p0
  have k397:c 10 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k184 a0 p0
  have k398:c 17 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k240 a0 p0
  have k399:c 25 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k293 a0 p0
  have k400:c 27 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k303 a0 p0
  have k401:c 40 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k306 p0 a0
  have k402:c 52 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k307 p0 a0
  have k403:c 36 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k346 a0 p0
  have k404:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k375 a0 p0
  have k405:c 43 = 0 → c 7 ≠ 1 → c 39 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu a0
   let p1:=nn (fun hu=>k68 p0 hu a2)
   let p2:=fun hu=>k225 hu p1
   let p3:=fun hu=>k163 hu a0
   let p4:=nn (fun hu=>k14 p3 a1 hu)
   let p5:=fun hu=>k162 p4 hu
   k24 a3 p2 p5
  have k406:c 31 = 1 → c 44 ≠ 0 → c 29 ≠ 1 → c 45 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k248 hu a0
   let p1:=fun hu=>k322 a0 hu
   let p2:=nn (fun hu=>k76 hu p1 a3)
   let p3:=fun hu=>k314 hu p2
   let p4:=nn (fun hu=>k51 p3 a2 hu)
   let p5:=fun hu=>k246 hu p4
   let p6:=nn (fun hu=>k29 hu p0 p5)
   let p7:=fun hu=>k203 hu p6
   let p8:=fun hu=>k313 p4 hu
   let p9:=nn (fun hu=>k75 a1 hu p8)
   let p10:=fun hu=>k210 hu p9
   k22 p7 p10 a4
  have k407:c 8 = 2 → c 46 ≠ 0 → c 0 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k95 hu a0
   let p1:=nn (fun hu=>k2 hu a2 p0)
   let p2:=fun hu=>k96 p1 hu
   let p3:=fun hu=>k180 a0 hu
   let p4:=nn (fun hu=>k77 a1 hu p3)
   let p5:=fun hu=>k235 hu p4
   k27 p2 p5 a3
  have k408:c 13 = 0 → c 4 ≠ 0 → c 18 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k29 p0 hu a2)
   let p2:=fun hu=>k134 hu p1
   let p3:=fun hu=>k206 a0 hu
   let p4:=nn (fun hu=>k64 p3 a3 hu)
   let p5:=fun hu=>k141 hu p4
   k9 a1 p2 p5
  have k409:c 13 = 1 → c 18 ≠ 2 → c 44 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=nn (fun hu=>k29 hu p0 a1)
   let p2:=fun hu=>k244 p1 hu
   let p3:=fun hu=>k210 a0 hu
   let p4:=nn (fun hu=>k75 a2 p3 hu)
   let p5:=fun hu=>k313 hu p4
   k51 p2 a3 p5
  have k410:c 49 = 1 → c 39 ≠ 2 → c 16 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k167 hu a0
   let p1:=fun hu=>k405 hu p0 a1 a4
   let p2:=fun hu=>k395 hu
   let p3:=fun hu=>k159 hu a5
   let p4:=nn (fun hu=>k13 hu p2 p3)
   let p5:=fun hu=>k154 p4 hu
   let p6:=fun hu=>k357 hu a0
   let p7:=nn (fun hu=>k67 p5 p6 hu)
   let p8:=fun hu=>k352 p7 hu
   let p9:=nn (fun hu=>k74 p1 hu p8)
   let p10:=fun hu=>k360 hu p9
   let p11:=nn (fun hu=>k68 hu p10 a1)
   let p12:=fun hu=>k365 p11 hu
   let p13:=fun hu=>k100 hu a0
   let p14:=fun hu=>k407 hu p12 p13 a2
   let p15:=nn (fun hu=>k15 hu a3 p14)
   let p16:=fun hu=>k175 p15 hu
   let p17:=fun hu=>k362 p11 hu
   let p18:=fun hu=>k309 hu p9
   let p19:=fun hu=>k355 p7 hu
   let p20:=fun hu=>k214 hu a5
   let p21:=fun hu=>k406 hu p17 p18 p19 p20
   let p22:=nn (fun hu=>k56 p16 p21 hu)
   let p23:=fun hu=>k249 hu p22
   let p24:=fun hu=>k409 hu p23 p17 p18
   let p25:=nn (fun hu=>k22 hu p24 p20)
   let p26:=fun hu=>k348 hu a0
   let p27:=nn (fun hu=>k408 p25 hu p23 p26)
   let p28:=fun hu=>k136 p27 hu
   let p29:=fun hu=>k270 hu p22
   let p30:=nn (fun hu=>k36 p28 hu p29)
   let p31:=fun hu=>k222 hu p30
   let p32:=fun hu=>k130 p27 hu
   let p33:=fun hu=>k228 hu a0
   let p34:=nn (fun hu=>k26 p32 p33 hu)
   let p35:=fun hu=>k217 hu p34
   k24 a4 p31 p35
  have k411:c 14 = 1 → c 4 ≠ 1 → c 21 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=nn (fun hu=>k36 hu p0 a2)
   let p2:=fun hu=>k136 hu p1
   let p3:=fun hu=>k216 a0 hu
   let p4:=nn (fun hu=>k26 a3 p3 hu)
   let p5:=fun hu=>k132 hu p4
   k9 p2 a1 p5
  have k412:c 43 = 2 → c 29 ≠ 1 → c 45 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k310 hu a0
   let p1:=nn (fun hu=>k51 hu a1 p0)
   let p2:=fun hu=>k314 p1 hu
   let p3:=fun hu=>k352 hu a0
   let p4:=nn (fun hu=>k67 a3 hu p3)
   let p5:=fun hu=>k354 p4 hu
   k76 p2 p5 a2
  have k413:c 13 = 0 → c 31 = 2 → c 15 ≠ 0 → c 7 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 0 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=fun hu=>k203 a0 hu
   let p2:=fun hu=>k249 hu a1
   let p3:=nn (fun hu=>k29 p1 hu p2)
   let p4:=fun hu=>k134 hu p3
   let p5:=fun hu=>k270 hu a1
   let p6:=fun hu=>k411 hu p4 p5 a2
   let p7:=nn (fun hu=>k24 a5 p6 hu)
   let p8:=fun hu=>k162 hu p7
   let p9:=nn (fun hu=>k14 a3 hu p8)
   let p10:=fun hu=>k164 p9 hu
   let p11:=fun hu=>k245 p3 hu
   let p12:=fun hu=>k323 a1 hu
   let p13:=fun hu=>k412 hu p11 p12 a6
   let p14:=nn (fun hu=>k74 hu p10 p13)
   let p15:=fun hu=>k359 hu p14
   let p16:=nn (fun hu=>k68 p15 hu a4)
   let p17:=fun hu=>k363 p16 hu
   let p18:=fun hu=>k308 hu p14
   let p19:=nn (fun hu=>k51 p18 p11 hu)
   let p20:=fun hu=>k313 p19 hu
   k75 p0 p17 p20
  have k414:c 31 = 2 → c 37 ≠ 0 → c 15 ≠ 0 → c 7 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k159 hu a6
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k154 p2 hu
   let p4:=fun hu=>k413 hu a0 a2 a3 a4 a5 p3
   let p5:=fun hu=>k214 hu a6
   let p6:=nn (fun hu=>k22 p4 hu p5)
   let p7:=fun hu=>k249 hu a0
   let p8:=fun hu=>k204 p6 hu
   let p9:=nn (fun hu=>k29 hu p8 p7)
   let p10:=fun hu=>k133 hu p9
   let p11:=fun hu=>k207 p6 hu
   let p12:=nn (fun hu=>k64 a1 p11 hu)
   let p13:=fun hu=>k141 hu p12
   let p14:=nn (fun hu=>k9 p10 hu p13)
   let p15:=fun hu=>k131 p14 hu
   let p16:=nn (fun hu=>k26 a2 p15 hu)
   let p17:=fun hu=>k217 hu p16
   let p18:=nn (fun hu=>k24 a5 hu p17)
   let p19:=fun hu=>k225 p18 hu
   let p20:=nn (fun hu=>k68 hu p19 a4)
   let p21:=fun hu=>k362 p20 hu
   let p22:=nn (fun hu=>k409 p6 p7 p21 hu)
   let p23:=fun hu=>k161 hu p18
   let p24:=fun hu=>k405 hu p23 a4 a5
   let p25:=nn (fun hu=>k14 a3 p23 hu)
   let p26:=fun hu=>k165 p25 hu
   let p27:=nn (fun hu=>k74 p24 hu p26)
   k309 p22 p27
  have k415:c 43 = 1 → c 31 ≠ 2 → c 20 ≠ 0 → c 39 ≠ 2 → c 8 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k360 hu a0
   let p1:=nn (fun hu=>k68 hu p0 a3)
   let p2:=fun hu=>k362 p1 hu
   let p3:=fun hu=>k309 hu a0
   let p4:=fun hu=>k395 hu
   let p5:=fun hu=>k159 hu a5
   let p6:=nn (fun hu=>k13 hu p4 p5)
   let p7:=fun hu=>k154 p6 hu
   let p8:=fun hu=>k351 hu a0
   let p9:=nn (fun hu=>k67 p7 p8 hu)
   let p10:=fun hu=>k355 p9 hu
   let p11:=fun hu=>k214 hu a5
   let p12:=fun hu=>k406 hu p2 p3 p10 p11
   let p13:=nn (fun hu=>k56 hu p12 a1)
   let p14:=fun hu=>k321 p13 hu
   let p15:=nn (fun hu=>k76 p14 hu p10)
   let p16:=fun hu=>k263 hu p15
   let p17:=fun hu=>k175 hu p13
   let p18:=nn (fun hu=>k15 p17 a4 hu)
   let p19:=fun hu=>k171 p18 hu
   k35 a2 p16 p19
  have k416:c 21 = 0 → c 4 ≠ 1 → c 18 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k56 p0 hu a3)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k136 hu a0
   let p4:=nn (fun hu=>k9 p3 a1 hu)
   let p5:=fun hu=>k135 p4 hu
   k29 a2 p2 p5
  have k417:c 39 = 0 → c 29 ≠ 1 → c 43 ≠ 1 → c 31 ≠ 2 → c 15 ≠ 0 → c 7 ≠ 0 → c 8 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k359 a0 hu
   let p1:=nn (fun hu=>k74 p0 a2 hu)
   let p2:=fun hu=>k165 hu p1
   let p3:=nn (fun hu=>k14 a5 hu p2)
   let p4:=fun hu=>k161 p3 hu
   let p5:=nn (fun hu=>k24 a7 p4 hu)
   let p6:=fun hu=>k217 p5 hu
   let p7:=nn (fun hu=>k26 a4 hu p6)
   let p8:=fun hu=>k131 hu p7
   let p9:=fun hu=>k310 hu p1
   let p10:=nn (fun hu=>k51 hu a1 p9)
   let p11:=fun hu=>k244 hu p10
   let p12:=fun hu=>k416 hu p8 p11 a3
   let p13:=fun hu=>k223 p5 hu
   let p14:=nn (fun hu=>k36 p12 hu p13)
   let p15:=fun hu=>k269 p14 hu
   let p16:=nn (fun hu=>k56 hu p15 a3)
   let p17:=fun hu=>k175 hu p16
   let p18:=fun hu=>k365 a0 hu
   let p19:=fun hu=>k272 p14 hu
   let p20:=nn (fun hu=>k77 p18 p19 hu)
   let p21:=fun hu=>k180 hu p20
   k15 p17 a6 p21
  have k418:c 8 = 2 → c 46 ≠ 1 → c 0 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=nn (fun hu=>k77 hu a1 p0)
   let p2:=fun hu=>k234 hu p1
   let p3:=fun hu=>k95 hu a0
   let p4:=nn (fun hu=>k2 a2 hu p3)
   let p5:=fun hu=>k97 p4 hu
   k27 p2 p5 a3
  have k419:c 39 = 1 → c 31 ≠ 2 → c 37 ≠ 0 → c 15 ≠ 0 → c 0 ≠ 0 → c 16 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k366 a0 hu
   let p1:=fun hu=>k418 hu p0 a4 a5
   let p2:=nn (fun hu=>k15 hu a6 p1)
   let p3:=fun hu=>k175 p2 hu
   let p4:=nn (fun hu=>k56 p3 hu a1)
   let p5:=fun hu=>k269 hu p4
   let p6:=fun hu=>k225 hu a0
   let p7:=nn (fun hu=>k24 a7 p6 hu)
   let p8:=fun hu=>k223 p7 hu
   let p9:=nn (fun hu=>k36 hu p5 p8)
   let p10:=fun hu=>k217 p7 hu
   let p11:=nn (fun hu=>k26 a3 hu p10)
   let p12:=fun hu=>k131 hu p11
   let p13:=nn (fun hu=>k416 p9 p12 hu a1)
   let p14:=fun hu=>k203 hu p13
   let p15:=nn (fun hu=>k22 p14 hu a8)
   let p16:=fun hu=>k136 hu p9
   let p17:=nn (fun hu=>k9 p16 p12 hu)
   let p18:=fun hu=>k141 p17 hu
   let p19:=nn (fun hu=>k64 a2 hu p18)
   k207 p15 p19
  have k420:c 21 = 0 → c 4 ≠ 1 → c 31 ≠ 2 → c 37 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k416 a0 a1 hu a2)
   let p1:=fun hu=>k203 hu p0
   let p2:=nn (fun hu=>k22 p1 hu a4)
   let p3:=fun hu=>k136 hu a0
   let p4:=nn (fun hu=>k9 p3 a1 hu)
   let p5:=fun hu=>k141 p4 hu
   let p6:=nn (fun hu=>k64 a3 hu p5)
   k207 p2 p6
  have k421:c 19 = 0 → c 56 = 2 → c 30 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k250 a0 hu
   let p1:=nn (fun hu=>k52 p0 hu a2)
   let p2:=fun hu=>k173 hu p1
   let p3:=fun hu=>k253 a0 hu
   let p4:=fun hu=>k344 hu a1
   let p5:=nn (fun hu=>k61 p3 hu p4)
   let p6:=fun hu=>k340 p5 hu
   let p7:=fun hu=>k391 hu a3
   let p8:=nn (fun hu=>k84 hu p6 p7)
   let p9:=fun hu=>k331 hu p8
   let p10:=fun hu=>k402 hu
   let p11:=fun hu=>k385 hu a3
   let p12:=nn (fun hu=>k83 p10 hu p11)
   let p13:=fun hu=>k329 hu p12
   let p14:=nn (fun hu=>k59 p9 p13 hu)
   let p15:=fun hu=>k328 p14 hu
   let p16:=fun hu=>k232 hu p14
   let p17:=fun hu=>k218 hu a0
   let p18:=fun hu=>k410 hu p15 p16 p2 p17 a1
   let p19:=fun hu=>k380 hu a1
   let p20:=nn (fun hu=>k79 hu p18 p19)
   let p21:=fun hu=>k227 hu p20
   let p22:=fun hu=>k166 hu p20
   let p23:=fun hu=>k347 hu p20
   let p24:=fun hu=>k414 hu p23 p21 p22 p15 p17 a1
   let p25:=fun hu=>k99 hu p20
   let p26:=fun hu=>k214 hu a1
   let p27:=fun hu=>k419 hu p24 p23 p21 p25 p16 p2 p17 p26
   let p28:=nn (fun hu=>k68 hu p27 p15)
   let p29:=fun hu=>k359 p28 hu
   let p30:=fun hu=>k265 hu p20
   let p31:=fun hu=>k415 hu p24 p30 p15 p2 a1
   let p32:=nn (fun hu=>k74 p29 p31 hu)
   let p33:=fun hu=>k165 hu p32
   let p34:=nn (fun hu=>k14 p22 hu p33)
   let p35:=fun hu=>k161 p34 hu
   let p36:=nn (fun hu=>k24 p17 p35 hu)
   let p37:=fun hu=>k217 p36 hu
   let p38:=nn (fun hu=>k26 p21 hu p37)
   let p39:=fun hu=>k131 hu p38
   let p40:=fun hu=>k420 hu p39 p24 p23 p26
   let p41:=fun hu=>k223 p36 hu
   let p42:=nn (fun hu=>k36 p40 hu p41)
   let p43:=fun hu=>k272 p42 hu
   let p44:=fun hu=>k418 hu p43 p25 p16
   let p45:=nn (fun hu=>k15 hu p2 p44)
   let p46:=fun hu=>k269 p42 hu
   let p47:=nn (fun hu=>k56 hu p46 p24)
   k175 p45 p47
  have k422:c 55 = 2 → c 19 ≠ 0 → c 50 ≠ 2 → c 5 ≠ 2 → c 57 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k399 hu
   let p1:=fun hu=>k299 hu a0
   let p2:=nn (fun hu=>k47 p0 hu p1)
   let p3:=fun hu=>k296 p2 hu
   let p4:=nn (fun hu=>k81 hu p3 a2)
   let p5:=fun hu=>k282 hu p4
   let p6:=fun hu=>k261 hu a0
   let p7:=nn (fun hu=>k32 a1 hu p6)
   let p8:=fun hu=>k257 p7 hu
   let p9:=fun hu=>k393 hu a4
   let p10:=nn (fun hu=>k85 hu p8 p9)
   let p11:=fun hu=>k108 hu p10
   let p12:=fun hu=>k113 hu a0
   let p13:=nn (fun hu=>k4 p11 hu p12)
   let p14:=fun hu=>k106 p13 hu
   let p15:=fun hu=>k376 hu p10
   let p16:=fun hu=>k404 hu
   let p17:=nn (fun hu=>k78 p15 p16 hu)
   let p18:=fun hu=>k335 hu p17
   let p19:=nn (fun hu=>k60 hu p14 p18)
   let p20:=fun hu=>k336 p19 hu
   let p21:=fun hu=>k396 hu
   let p22:=fun hu=>k182 hu p17
   let p23:=nn (fun hu=>k17 p21 hu p22)
   let p24:=fun hu=>k183 p23 hu
   let p25:=nn (fun hu=>k82 p20 p24 hu)
   let p26:=fun hu=>k286 hu p25
   let p27:=nn (fun hu=>k42 p5 hu p26)
   let p28:=fun hu=>k143 hu p27
   let p29:=nn (fun hu=>k10 hu p28 a3)
   let p30:=fun hu=>k148 p29 hu
   let p31:=fun hu=>k197 hu p19
   let p32:=fun hu=>k192 hu p27
   let p33:=nn (fun hu=>k20 p31 p32 hu)
   let p34:=fun hu=>k202 p33 hu
   let p35:=nn (fun hu=>k72 p30 hu p34)
   let p36:=fun hu=>k280 hu p35
   let p37:=fun hu=>k251 p7 hu
   let p38:=fun hu=>k320 hu a4
   let p39:=nn (fun hu=>k52 hu p37 p38)
   let p40:=fun hu=>k317 p39 hu
   let p41:=fun hu=>k403 hu
   let p42:=nn (fun hu=>k63 p40 p41 hu)
   let p43:=fun hu=>k278 hu p42
   let p44:=nn (fun hu=>k39 hu p36 p43)
   let p45:=fun hu=>k237 hu p44
   let p46:=fun hu=>k398 hu
   let p47:=fun hu=>k103 p13 hu
   let p48:=fun hu=>k196 p33 hu
   let p49:=nn (fun hu=>k48 hu p47 p48)
   let p50:=fun hu=>k119 hu p49
   let p51:=fun hu=>k123 hu p35
   let p52:=nn (fun hu=>k6 p50 p51 hu)
   let p53:=fun hu=>k118 p52 hu
   k28 p45 p46 p53
  have k423:c 26 = 2 → c 12 ≠ 1 → c 54 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k20 hu a1 p0)
   let p2:=fun hu=>k197 p1 hu
   let p3:=fun hu=>k108 hu a2
   let p4:=fun hu=>k104 hu a0
   let p5:=nn (fun hu=>k4 p3 hu p4)
   let p6:=fun hu=>k106 p5 hu
   let p7:=fun hu=>k376 hu a2
   let p8:=fun hu=>k404 hu
   let p9:=nn (fun hu=>k78 p7 p8 hu)
   let p10:=fun hu=>k335 hu p9
   k60 p2 p6 p10
  have k424:c 23 = 1 → c 26 ≠ 1 → c 54 = 0 → c 22 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k143 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a4)
   let p2:=fun hu=>k148 p1 hu
   let p3:=fun hu=>k192 hu a0
   let p4:=fun hu=>k423 hu p3 a2
   let p5:=nn (fun hu=>k48 hu a1 p4)
   let p6:=fun hu=>k194 hu p5
   let p7:=nn (fun hu=>k20 p6 p3 hu)
   let p8:=fun hu=>k202 p7 hu
   let p9:=nn (fun hu=>k72 p2 hu p8)
   let p10:=fun hu=>k280 hu p9
   let p11:=nn (fun hu=>k39 hu p10 a3)
   let p12:=fun hu=>k237 hu p11
   let p13:=fun hu=>k398 hu
   let p14:=fun hu=>k119 hu p5
   let p15:=fun hu=>k123 hu p9
   let p16:=nn (fun hu=>k6 p14 p15 hu)
   let p17:=fun hu=>k118 p16 hu
   k28 p12 p13 p17
  have k425:c 23 = 0 → c 51 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k282 a0 hu
   let p2:=nn (fun hu=>k81 p1 hu a2)
   let p3:=fun hu=>k126 hu p2
   let p4:=fun hu=>k285 a0 hu
   let p5:=nn (fun hu=>k82 p4 a1 hu)
   let p6:=fun hu=>k129 hu p5
   k8 p0 p3 p6
  have k426:c 55 = 1 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k387 hu a0
   let p1:=fun hu=>k391 hu a1
   let p2:=nn (fun hu=>k84 hu p0 p1)
   let p3:=fun hu=>k331 hu p2
   let p4:=fun hu=>k402 hu
   let p5:=fun hu=>k385 hu a1
   let p6:=nn (fun hu=>k83 p4 hu p5)
   let p7:=fun hu=>k329 hu p6
   let p8:=fun hu=>k399 hu
   let p9:=fun hu=>k298 hu a0
   let p10:=nn (fun hu=>k47 p8 p9 hu)
   let p11:=fun hu=>k295 p10 hu
   k59 p3 p7 p11
  have k427:c 54 = 0 → c 34 ≠ 0 → c 12 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k376 hu a0
   let p1:=fun hu=>k404 hu
   let p2:=nn (fun hu=>k78 p0 p1 hu)
   let p3:=fun hu=>k335 hu p2
   let p4:=nn (fun hu=>k60 a1 hu p3)
   let p5:=fun hu=>k198 hu p4
   let p6:=nn (fun hu=>k20 hu p5 a2)
   let p7:=fun hu=>k423 hu p5 a0
   let p8:=nn (fun hu=>k48 hu a3 p7)
   k194 p6 p8
  have k428:c 34 ≠ 0 → c 12 ≠ 2 → c 26 ≠ 1 → c 1 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k427 hu a0 a1 a2
   let p1:=nn (fun hu=>k85 p0 hu a4)
   let p2:=fun hu=>k109 hu p1
   let p3:=nn (fun hu=>k4 a3 p2 hu)
   let p4:=fun hu=>k104 p3 hu
   let p5:=nn (fun hu=>k48 hu a2 p4)
   let p6:=fun hu=>k194 hu p5
   let p7:=fun hu=>k107 p3 hu
   let p8:=nn (fun hu=>k60 a0 hu p7)
   let p9:=fun hu=>k198 hu p8
   k20 p6 p9 a1
  have k429:c 23 = 2 → c 26 ≠ 1 → c 1 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k193 hu a0
   let p2:=nn (fun hu=>k428 hu p1 a1 a2 a3)
   let p3:=fun hu=>k336 p2 hu
   let p4:=fun hu=>k286 a0 hu
   let p5:=nn (fun hu=>k82 p3 hu p4)
   let p6:=fun hu=>k183 hu p5
   let p7:=fun hu=>k334 p2 hu
   let p8:=fun hu=>k404 hu
   let p9:=nn (fun hu=>k78 p7 p8 hu)
   let p10:=fun hu=>k182 hu p9
   k17 p0 p6 p10
  have k430:c 51 = 1 → c 26 ≠ 1 → c 1 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k396 hu
   let p2:=fun hu=>k183 hu a0
   let p3:=nn (fun hu=>k17 p1 p2 hu)
   let p4:=fun hu=>k182 p3 hu
   let p5:=nn (fun hu=>k78 hu p0 p4)
   let p6:=fun hu=>k334 hu p5
   let p7:=nn (fun hu=>k428 p6 hu a1 a2 a3)
   let p8:=fun hu=>k337 hu a0
   let p9:=nn (fun hu=>k60 p6 p8 hu)
   k199 p7 p9
  have k431:c 22 = 2 → c 24 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k403 hu
   let p1:=fun hu=>k278 a0 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k317 hu p2
   let p4:=fun hu=>k276 a0 hu
   let p5:=nn (fun hu=>k44 a1 hu p4)
   let p6:=fun hu=>k288 p5 hu
   k52 p3 p6 a2
  have k432:c 56 = 2 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k426 hu a2
   let p1:=fun hu=>k320 hu a1
   let p2:=fun hu=>k421 hu a0 p1 a2
   let p3:=fun hu=>k383 hu a0
   let p4:=fun hu=>k153 hu a0
   let p5:=fun hu=>k422 hu p2 p3 p4 a1
   let p6:=nn (fun hu=>k87 hu p0 p5)
   let p7:=fun hu=>k369 hu p6
   let p8:=fun hu=>k374 hu a2
   let p9:=nn (fun hu=>k71 p7 hu p8)
   let p10:=fun hu=>k301 hu p9
   let p11:=fun hu=>k111 hu p6
   let p12:=fun hu=>k393 hu a1
   let p13:=fun hu=>k430 hu p10 p11 p12
   let p14:=fun hu=>k425 hu p13 p3
   let p15:=fun hu=>k429 hu p10 p11 p12
   let p16:=nn (fun hu=>k42 p14 hu p15)
   let p17:=fun hu=>k143 hu p16
   let p18:=nn (fun hu=>k10 hu p17 p4)
   let p19:=fun hu=>k148 p18 hu
   let p20:=fun hu=>k386 hu p6
   let p21:=fun hu=>k391 hu a2
   let p22:=nn (fun hu=>k84 p20 hu p21)
   let p23:=fun hu=>k340 hu p22
   let p24:=fun hu=>k344 hu a0
   let p25:=nn (fun hu=>k61 hu p23 p24)
   let p26:=fun hu=>k290 hu p25
   let p27:=fun hu=>k431 hu p26 p1
   let p28:=fun hu=>k424 p16 p10 hu p27 p4
   let p29:=nn (fun hu=>k85 p28 hu p12)
   let p30:=fun hu=>k109 hu p29
   let p31:=nn (fun hu=>k4 p11 p30 hu)
   let p32:=fun hu=>k104 p31 hu
   let p33:=nn (fun hu=>k48 hu p10 p32)
   let p34:=fun hu=>k194 hu p33
   let p35:=fun hu=>k192 hu p16
   let p36:=nn (fun hu=>k20 p34 p35 hu)
   let p37:=fun hu=>k202 p36 hu
   let p38:=nn (fun hu=>k72 p19 hu p37)
   let p39:=fun hu=>k280 hu p38
   let p40:=nn (fun hu=>k39 hu p39 p27)
   let p41:=fun hu=>k237 hu p40
   let p42:=fun hu=>k398 hu
   let p43:=fun hu=>k119 hu p33
   let p44:=fun hu=>k123 hu p38
   let p45:=nn (fun hu=>k6 p43 p44 hu)
   let p46:=fun hu=>k118 p45 hu
   k28 p41 p42 p46
  have k433:c 12 = 2 → c 26 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=nn (fun hu=>k48 hu a1 p0)
   let p2:=fun hu=>k119 hu p1
   let p3:=fun hu=>k279 a2 hu
   let p4:=fun hu=>k202 a0 hu
   let p5:=nn (fun hu=>k72 p3 hu p4)
   let p6:=fun hu=>k123 hu p5
   let p7:=fun hu=>k237 hu a2
   let p8:=fun hu=>k398 hu
   let p9:=nn (fun hu=>k28 p7 p8 hu)
   let p10:=fun hu=>k118 hu p9
   k6 p2 p6 p10
  have k434:c 26 = 0 → c 26 ≠ 1 → c 5 ≠ 1 → c 22 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k194 hu a0
   let p1:=fun hu=>k433 hu a1 a3
   let p2:=nn (fun hu=>k20 p0 hu p1)
   let p3:=fun hu=>k192 p2 hu
   let p4:=fun hu=>k102 hu a0
   let p5:=fun hu=>k429 hu a1 p4 a4
   let p6:=nn (fun hu=>k42 hu p3 p5)
   let p7:=fun hu=>k142 hu p6
   let p8:=fun hu=>k279 a3 hu
   let p9:=fun hu=>k201 p2 hu
   let p10:=nn (fun hu=>k72 p8 p9 hu)
   let p11:=fun hu=>k150 hu p10
   k10 p7 a2 p11
  have k435:c 1 ≠ 0 → c 23 ≠ 0 → c 12 ≠ 2 → c 26 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k428 hu a2 a3 a0 a4)
   let p1:=fun hu=>k197 hu p0
   let p2:=fun hu=>k429 hu a3 a0 a4
   let p3:=nn (fun hu=>k42 a1 hu p2)
   let p4:=fun hu=>k192 hu p3
   k20 p1 p4 a2
  have k436:c 1 = 0 → c 19 ≠ 0 → c 54 ≠ 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=nn (fun hu=>k85 p0 hu a2)
   let p2:=fun hu=>k257 hu p1
   let p3:=fun hu=>k111 a0 hu
   let p4:=nn (fun hu=>k87 p3 a3 hu)
   let p5:=fun hu=>k261 hu p4
   k32 a1 p2 p5
  have k437:c 26 ≠ 1 → c 1 ≠ 0 → c 5 ≠ 1 → c 22 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k279 a3 hu
   let p1:=fun hu=>k433 hu a0 a3
   let p2:=nn (fun hu=>k435 a1 hu p1 a0 a4)
   let p3:=fun hu=>k191 hu p2
   let p4:=nn (fun hu=>k20 p3 hu p1)
   let p5:=fun hu=>k201 p4 hu
   let p6:=fun hu=>k142 hu p2
   let p7:=nn (fun hu=>k10 p6 a2 hu)
   let p8:=fun hu=>k150 p7 hu
   k72 p0 p5 p8
  have k438:c 35 = 0 → c 22 = 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu a0
   let p1:=fun hu=>k393 hu a2
   let p2:=fun hu=>k426 hu a3
   let p3:=fun hu=>k436 hu p0 p1 p2
   let p4:=fun hu=>k342 a0 hu
   let p5:=fun hu=>k432 hu a2 a3
   let p6:=nn (fun hu=>k89 p4 hu p5)
   let p7:=fun hu=>k152 hu p6
   let p8:=nn (fun hu=>k437 hu p3 p7 a1 p1)
   let p9:=fun hu=>k301 p8 hu
   let p10:=fun hu=>k374 hu a3
   let p11:=nn (fun hu=>k71 hu p9 p10)
   let p12:=fun hu=>k369 p11 hu
   let p13:=fun hu=>k103 hu p8
   let p14:=nn (fun hu=>k4 p3 p13 hu)
   let p15:=fun hu=>k113 p14 hu
   k87 p12 p2 p15
  have k439:c 26 = 1 → c 22 = 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k438 hu a1 a2 a3
   let p1:=fun hu=>k274 a1 hu
   let p2:=fun hu=>k103 hu a0
   let p3:=fun hu=>k301 a0 hu
   let p4:=fun hu=>k374 hu a3
   let p5:=nn (fun hu=>k71 hu p3 p4)
   let p6:=fun hu=>k369 p5 hu
   let p7:=fun hu=>k426 hu a3
   let p8:=nn (fun hu=>k87 p6 p7 hu)
   let p9:=fun hu=>k113 hu p8
   let p10:=nn (fun hu=>k4 hu p2 p9)
   let p11:=fun hu=>k393 hu a2
   let p12:=nn (fun hu=>k436 p10 hu p11 p7)
   let p13:=fun hu=>k250 p12 hu
   let p14:=fun hu=>k320 hu a2
   let p15:=nn (fun hu=>k52 p13 hu p14)
   let p16:=fun hu=>k288 hu p15
   let p17:=nn (fun hu=>k44 p1 p16 hu)
   let p18:=fun hu=>k292 p17 hu
   let p19:=nn (fun hu=>k61 p0 hu p18)
   let p20:=fun hu=>k343 p19 hu
   let p21:=fun hu=>k432 hu a2 a3
   let p22:=nn (fun hu=>k89 hu p20 p21)
   let p23:=fun hu=>k151 hu p22
   let p24:=fun hu=>k147 hu p17
   let p25:=nn (fun hu=>k10 p23 hu p24)
   let p26:=fun hu=>k143 p25 hu
   let p27:=fun hu=>k381 hu p22
   let p28:=fun hu=>k399 hu
   let p29:=fun hu=>k299 hu p8
   let p30:=nn (fun hu=>k47 p28 hu p29)
   let p31:=fun hu=>k296 p30 hu
   let p32:=nn (fun hu=>k81 p27 p31 hu)
   let p33:=fun hu=>k284 hu p32
   let p34:=nn (fun hu=>k42 hu p26 p33)
   let p35:=fun hu=>k191 hu p34
   let p36:=fun hu=>k195 hu a0
   let p37:=fun hu=>k279 a1 hu
   let p38:=fun hu=>k149 p25 hu
   let p39:=nn (fun hu=>k72 p37 p38 hu)
   let p40:=fun hu=>k202 hu p39
   k20 p35 p36 p40
  have k440:c 1 = 0 → c 12 ≠ 2 → c 35 ≠ 0 → c 24 ≠ 0 → c 56 ≠ 2 → c 54 ≠ 2 → c 30 ≠ 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=nn (fun hu=>k436 a0 hu a5 a7)
   let p2:=fun hu=>k250 p1 hu
   let p3:=nn (fun hu=>k52 p2 hu a6)
   let p4:=fun hu=>k288 hu p3
   let p5:=nn (fun hu=>k44 a3 p4 hu)
   let p6:=fun hu=>k292 p5 hu
   let p7:=nn (fun hu=>k61 a2 hu p6)
   let p8:=fun hu=>k343 p7 hu
   let p9:=nn (fun hu=>k89 hu p8 a4)
   let p10:=fun hu=>k151 hu p9
   let p11:=fun hu=>k147 hu p5
   let p12:=nn (fun hu=>k10 p10 hu p11)
   let p13:=fun hu=>k143 p12 hu
   let p14:=fun hu=>k381 hu p9
   let p15:=fun hu=>k399 hu
   let p16:=fun hu=>k111 a0 hu
   let p17:=nn (fun hu=>k87 p16 a7 hu)
   let p18:=fun hu=>k299 hu p17
   let p19:=nn (fun hu=>k47 p15 hu p18)
   let p20:=fun hu=>k296 p19 hu
   let p21:=nn (fun hu=>k81 p14 p20 hu)
   let p22:=fun hu=>k284 hu p21
   let p23:=nn (fun hu=>k42 hu p13 p22)
   let p24:=fun hu=>k191 hu p23
   let p25:=nn (fun hu=>k20 p24 hu a1)
   let p26:=fun hu=>k198 p25 hu
   let p27:=fun hu=>k285 p23 hu
   let p28:=fun hu=>k394 hu
   let p29:=fun hu=>k127 hu p21
   let p30:=nn (fun hu=>k8 p28 hu p29)
   let p31:=fun hu=>k128 p30 hu
   let p32:=nn (fun hu=>k82 p27 p31 hu)
   let p33:=fun hu=>k338 hu p32
   k60 p0 p26 p33
  have k441:c 22 = 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k438 hu a0 a1 a2
   let p1:=fun hu=>k274 a0 hu
   let p2:=fun hu=>k439 hu a0 a1 a2
   let p3:=fun hu=>k433 hu p2 a0
   let p4:=fun hu=>k432 hu a1 a2
   let p5:=fun hu=>k393 hu a1
   let p6:=fun hu=>k320 hu a1
   let p7:=fun hu=>k426 hu a2
   let p8:=fun hu=>k440 hu p3 p0 p1 p4 p5 p6 p7
   let p9:=nn (fun hu=>k437 p2 p8 hu a0 p5)
   let p10:=fun hu=>k146 p9 hu
   let p11:=nn (fun hu=>k44 p1 p10 hu)
   let p12:=fun hu=>k292 p11 hu
   let p13:=nn (fun hu=>k61 p0 hu p12)
   let p14:=fun hu=>k254 hu p13
   let p15:=fun hu=>k340 p13 hu
   let p16:=fun hu=>k391 hu a2
   let p17:=nn (fun hu=>k84 hu p15 p16)
   let p18:=fun hu=>k386 p17 hu
   let p19:=nn (fun hu=>k87 p18 p7 hu)
   let p20:=fun hu=>k261 hu p19
   let p21:=nn (fun hu=>k32 hu p14 p20)
   let p22:=fun hu=>k256 p21 hu
   let p23:=fun hu=>k113 hu p19
   let p24:=nn (fun hu=>k4 p8 hu p23)
   let p25:=fun hu=>k109 p24 hu
   k85 p22 p25 p5
  have k442:c 19 = 0 → c 1 ≠ 0 → c 54 ≠ 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k256 a0 hu
   let p1:=nn (fun hu=>k85 p0 hu a2)
   let p2:=fun hu=>k109 hu p1
   let p3:=fun hu=>k259 a0 hu
   let p4:=nn (fun hu=>k87 p3 a3 hu)
   let p5:=fun hu=>k113 hu p4
   k4 a1 p2 p5
  have k443:c 55 = 2 → c 19 ≠ 0 → c 1 ≠ 0 → c 26 ≠ 1 → c 24 ≠ 1 → c 22 ≠ 2 → c 56 ≠ 2 → c 54 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k4 a2 hu p0)
   let p2:=fun hu=>k109 p1 hu
   let p3:=nn (fun hu=>k85 hu p2 a7)
   let p4:=fun hu=>k261 hu a0
   let p5:=nn (fun hu=>k32 a1 hu p4)
   let p6:=fun hu=>k251 p5 hu
   let p7:=nn (fun hu=>k52 hu p6 a8)
   let p8:=fun hu=>k287 hu p7
   let p9:=nn (fun hu=>k44 p8 a4 hu)
   let p10:=fun hu=>k147 hu p9
   let p11:=fun hu=>k424 hu a3 p3 a5 p10
   let p12:=fun hu=>k429 hu a3 a2 a7
   let p13:=nn (fun hu=>k42 hu p11 p12)
   let p14:=fun hu=>k142 hu p13
   let p15:=nn (fun hu=>k10 p14 hu p10)
   let p16:=fun hu=>k254 p5 hu
   let p17:=fun hu=>k292 p9 hu
   let p18:=nn (fun hu=>k61 hu p16 p17)
   let p19:=fun hu=>k342 p18 hu
   let p20:=nn (fun hu=>k89 p19 hu a6)
   k152 p15 p20
  have k444:c 35 = 2 → c 19 ≠ 0 → c 24 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k44 hu a2 p0)
   let p2:=fun hu=>k287 p1 hu
   let p3:=fun hu=>k255 hu a0
   let p4:=nn (fun hu=>k32 a1 hu p3)
   let p5:=fun hu=>k251 p4 hu
   k52 p2 p5 a3
  have k445:c 1 ≠ 0 → c 26 ≠ 1 → c 22 ≠ 2 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k426 hu a4
   let p1:=fun hu=>k393 hu a3
   let p2:=fun hu=>k442 hu a0 p1 p0
   let p3:=fun hu=>k441 hu a3 a4
   let p4:=nn (fun hu=>k39 p3 hu a2)
   let p5:=fun hu=>k275 p4 hu
   let p6:=fun hu=>k432 hu a3 a4
   let p7:=fun hu=>k320 hu a3
   let p8:=fun hu=>k443 hu p2 a0 a1 p5 a2 p6 p1 p7
   let p9:=nn (fun hu=>k87 hu p0 p8)
   let p10:=fun hu=>k386 hu p9
   let p11:=fun hu=>k391 hu a4
   let p12:=nn (fun hu=>k84 p10 hu p11)
   let p13:=fun hu=>k340 hu p12
   let p14:=fun hu=>k444 hu p2 p5 p7
   let p15:=nn (fun hu=>k61 hu p13 p14)
   let p16:=fun hu=>k342 p15 hu
   let p17:=nn (fun hu=>k89 p16 hu p6)
   let p18:=fun hu=>k152 hu p17
   let p19:=fun hu=>k290 hu p15
   let p20:=nn (fun hu=>k44 p19 p5 hu)
   let p21:=fun hu=>k147 hu p20
   let p22:=nn (fun hu=>k10 hu p18 p21)
   let p23:=fun hu=>k142 p22 hu
   let p24:=nn (fun hu=>k435 a0 p23 hu a1 p1)
   let p25:=fun hu=>k148 p22 hu
   let p26:=fun hu=>k280 p4 hu
   let p27:=nn (fun hu=>k72 p25 p26 hu)
   k202 p24 p27
  have k446:c 12 = 1 → c 50 = 2 → c 34 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k192 a0 hu
   let p1:=fun hu=>k284 hu a1
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k285 p2 hu
   let p4:=fun hu=>k394 hu
   let p5:=fun hu=>k127 hu a1
   let p6:=nn (fun hu=>k8 p4 hu p5)
   let p7:=fun hu=>k128 p6 hu
   let p8:=fun hu=>k198 a0 hu
   let p9:=nn (fun hu=>k60 a2 p8 hu)
   let p10:=fun hu=>k338 p9 hu
   k82 p3 p7 p10
  have k447:c 50 = 2 → c 5 ≠ 0 → c 12 ≠ 2 → c 34 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k446 hu a0 a3
   let p1:=nn (fun hu=>k20 hu p0 a2)
   let p2:=fun hu=>k191 p1 hu
   let p3:=fun hu=>k284 hu a0
   let p4:=nn (fun hu=>k42 p2 hu p3)
   let p5:=fun hu=>k143 hu p4
   let p6:=fun hu=>k200 p1 hu
   let p7:=nn (fun hu=>k72 p6 a4 hu)
   let p8:=fun hu=>k150 hu p7
   k10 a1 p5 p8
  have k448:c 26 ≠ 1 → c 22 ≠ 2 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k441 hu a2 a3
   let p1:=nn (fun hu=>k39 p0 hu a1)
   let p2:=fun hu=>k280 p1 hu
   let p3:=nn (fun hu=>k445 hu a0 a1 a2 a3)
   let p4:=fun hu=>k102 p3 hu
   let p5:=nn (fun hu=>k48 p4 a0 hu)
   let p6:=fun hu=>k196 hu p5
   let p7:=fun hu=>k393 hu a2
   let p8:=fun hu=>k426 hu a3
   let p9:=nn (fun hu=>k436 p3 hu p7 p8)
   let p10:=fun hu=>k253 p9 hu
   let p11:=fun hu=>k432 hu a2 a3
   let p12:=fun hu=>k320 hu a2
   let p13:=nn (fun hu=>k440 p3 p6 p10 hu p11 p7 p12 p8)
   let p14:=fun hu=>k145 hu p13
   let p15:=fun hu=>k399 hu
   let p16:=fun hu=>k111 p3 hu
   let p17:=nn (fun hu=>k87 p16 p8 hu)
   let p18:=fun hu=>k299 hu p17
   let p19:=nn (fun hu=>k47 p15 hu p18)
   let p20:=fun hu=>k296 p19 hu
   let p21:=fun hu=>k105 p3 hu
   let p22:=fun hu=>k447 hu p14 p6 p21 p2
   let p23:=nn (fun hu=>k81 hu p20 p22)
   let p24:=fun hu=>k381 p23 hu
   let p25:=nn (fun hu=>k89 p24 hu p11)
   let p26:=fun hu=>k152 hu p25
   let p27:=nn (fun hu=>k10 p14 p26 hu)
   let p28:=fun hu=>k150 p27 hu
   let p29:=nn (fun hu=>k72 hu p2 p28)
   let p30:=fun hu=>k200 hu p29
   let p31:=fun hu=>k282 hu p23
   let p32:=fun hu=>k144 p27 hu
   let p33:=nn (fun hu=>k42 p31 hu p32)
   let p34:=fun hu=>k192 hu p33
   k20 p30 p34 p6
  have k449:c 22 ≠ 2 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k399 hu
   let p1:=nn (fun hu=>k448 hu a0 a1 a2)
   let p2:=fun hu=>k301 p1 hu
   let p3:=fun hu=>k374 hu a2
   let p4:=nn (fun hu=>k71 hu p2 p3)
   let p5:=fun hu=>k369 p4 hu
   let p6:=fun hu=>k426 hu a2
   let p7:=nn (fun hu=>k87 p5 p6 hu)
   let p8:=fun hu=>k299 hu p7
   let p9:=nn (fun hu=>k47 p0 hu p8)
   let p10:=fun hu=>k296 p9 hu
   let p11:=fun hu=>k103 hu p1
   let p12:=fun hu=>k113 hu p7
   let p13:=nn (fun hu=>k4 hu p11 p12)
   let p14:=fun hu=>k120 hu p1
   let p15:=fun hu=>k189 hu p4
   let p16:=fun hu=>k400 hu
   let p17:=fun hu=>k305 hu a2
   let p18:=nn (fun hu=>k50 p16 hu p17)
   let p19:=fun hu=>k187 hu p18
   let p20:=nn (fun hu=>k19 p15 p19 hu)
   let p21:=fun hu=>k116 hu p20
   let p22:=nn (fun hu=>k6 hu p14 p21)
   let p23:=fun hu=>k122 p22 hu
   let p24:=fun hu=>k441 hu a1 a2
   let p25:=nn (fun hu=>k39 p24 hu a0)
   let p26:=fun hu=>k280 p25 hu
   let p27:=nn (fun hu=>k72 p23 p26 hu)
   let p28:=fun hu=>k202 hu p27
   let p29:=fun hu=>k393 hu a1
   let p30:=nn (fun hu=>k436 p13 hu p29 p6)
   let p31:=fun hu=>k253 p30 hu
   let p32:=fun hu=>k432 hu a1 a2
   let p33:=fun hu=>k320 hu a1
   let p34:=nn (fun hu=>k440 p13 p28 p31 hu p32 p29 p33 p6)
   let p35:=fun hu=>k145 hu p34
   let p36:=fun hu=>k105 p13 hu
   let p37:=fun hu=>k447 hu p35 p28 p36 p26
   let p38:=nn (fun hu=>k81 hu p10 p37)
   let p39:=fun hu=>k381 p38 hu
   let p40:=fun hu=>k150 hu p27
   let p41:=nn (fun hu=>k10 p35 hu p40)
   let p42:=fun hu=>k152 p41 hu
   k89 p39 p42 p32
  have k450:c 2 = 2 → c 26 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k305 hu a2
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k187 hu p2
   let p4:=fun hu=>k116 a0 hu
   let p5:=nn (fun hu=>k19 hu p3 p4)
   let p6:=fun hu=>k121 a0 hu
   let p7:=nn (fun hu=>k48 a1 hu p6)
   let p8:=fun hu=>k301 p7 hu
   let p9:=fun hu=>k374 hu a2
   let p10:=nn (fun hu=>k71 hu p8 p9)
   k189 p5 p10
  have k451:c 12 ≠ 2 → c 12 ≠ 0 → c 42 ≠ 1 → c 50 ≠ 1 → c 34 ≠ 0 → c 5 ≠ 0 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k20 a1 hu a0)
   let p1:=fun hu=>k446 p0 hu a4
   let p2:=nn (fun hu=>k81 hu a3 p1)
   let p3:=fun hu=>k381 p2 hu
   let p4:=nn (fun hu=>k89 p3 hu a6)
   let p5:=fun hu=>k152 hu p4
   let p6:=fun hu=>k282 hu p2
   let p7:=fun hu=>k192 p0 hu
   let p8:=nn (fun hu=>k42 p6 p7 hu)
   let p9:=fun hu=>k144 hu p8
   k10 a5 p5 p9
  have k452:c 1 = 0 → c 57 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=fun hu=>k398 hu
   let p2:=nn (fun hu=>k449 hu a1 a2)
   let p3:=fun hu=>k238 hu p2
   let p4:=nn (fun hu=>k28 hu p1 p3)
   let p5:=fun hu=>k117 hu p4
   let p6:=fun hu=>k450 hu p0 a2
   let p7:=nn (fun hu=>k6 p5 hu p6)
   let p8:=fun hu=>k120 p7 hu
   let p9:=nn (fun hu=>k48 p0 p8 hu)
   let p10:=fun hu=>k196 hu p9
   let p11:=fun hu=>k123 p7 hu
   let p12:=fun hu=>k281 p2 hu
   let p13:=nn (fun hu=>k72 hu p11 p12)
   let p14:=fun hu=>k200 hu p13
   let p15:=fun hu=>k399 hu
   let p16:=fun hu=>k111 a0 hu
   let p17:=fun hu=>k426 hu a2
   let p18:=nn (fun hu=>k87 p16 p17 hu)
   let p19:=fun hu=>k299 hu p18
   let p20:=nn (fun hu=>k47 p15 hu p19)
   let p21:=fun hu=>k296 p20 hu
   let p22:=fun hu=>k105 a0 hu
   let p23:=fun hu=>k320 hu a1
   let p24:=nn (fun hu=>k431 p2 hu p23)
   let p25:=fun hu=>k145 hu p24
   let p26:=fun hu=>k432 hu a1 a2
   k451 p10 p14 p11 p21 p22 p25 p26
  have k453:c 57 = 2 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k449 hu a0 a1)
   let p1:=fun hu=>k320 hu a0
   let p2:=nn (fun hu=>k431 p0 hu p1)
   let p3:=fun hu=>k290 p2 hu
   let p4:=fun hu=>k452 hu a0 a1
   let p5:=fun hu=>k393 hu a0
   let p6:=fun hu=>k426 hu a1
   let p7:=fun hu=>k442 hu p4 p5 p6
   let p8:=fun hu=>k45 p2 hu
   let p9:=fun hu=>k444 hu p7 p8 p1
   let p10:=nn (fun hu=>k61 p3 hu p9)
   let p11:=fun hu=>k340 p10 hu
   let p12:=fun hu=>k391 hu a1
   let p13:=nn (fun hu=>k84 hu p11 p12)
   let p14:=fun hu=>k386 p13 hu
   let p15:=fun hu=>k287 p2 hu
   let p16:=nn (fun hu=>k52 p15 hu p1)
   let p17:=fun hu=>k251 hu p16
   let p18:=nn (fun hu=>k32 p7 p17 hu)
   let p19:=fun hu=>k261 p18 hu
   k87 p14 p6 p19
  have k454:c 54 = 0 → c 57 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k397 hu
   let p1:=fun hu=>k392 a0 hu
   let p2:=nn (fun hu=>k91 p1 hu a1)
   let p3:=fun hu=>k186 hu p2
   let p4:=fun hu=>k376 hu a0
   let p5:=fun hu=>k404 hu
   let p6:=nn (fun hu=>k78 p4 p5 hu)
   let p7:=fun hu=>k185 hu p6
   k18 p0 p3 p7
  have k455:c 49 = 1 → c 20 ≠ 0 → c 45 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 hu a0
   let p1:=nn (fun hu=>k67 hu p0 a3)
   let p2:=fun hu=>k353 p1 hu
   let p3:=fun hu=>k266 hu a0
   let p4:=nn (fun hu=>k35 a1 p3 hu)
   let p5:=fun hu=>k264 p4 hu
   k76 p2 a2 p5
  have k456:c 31 = 1 → c 38 ≠ 2 → c 39 ≠ 0 → c 16 ≠ 0 → c 49 ≠ 0 → c 18 ≠ 2 → c 14 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k248 hu a0
   let p1:=nn (fun hu=>k29 hu p0 a5)
   let p2:=fun hu=>k133 hu p1
   let p3:=fun hu=>k176 hu a0
   let p4:=nn (fun hu=>k15 hu p3 a7)
   let p5:=fun hu=>k178 p4 hu
   let p6:=fun hu=>k93 hu p4
   let p7:=fun hu=>k169 p4 hu
   let p8:=fun hu=>k322 a0 hu
   let p9:=fun hu=>k455 hu p7 p8 a1
   let p10:=nn (fun hu=>k79 a4 p9 hu)
   let p11:=fun hu=>k101 hu p10
   let p12:=nn (fun hu=>k2 p6 hu p11)
   let p13:=fun hu=>k97 p12 hu
   let p14:=nn (fun hu=>k27 a3 p13 hu)
   let p15:=fun hu=>k236 p14 hu
   let p16:=nn (fun hu=>k77 p5 hu p15)
   let p17:=fun hu=>k366 hu p16
   let p18:=nn (fun hu=>k68 a2 p17 hu)
   let p19:=fun hu=>k226 hu p18
   let p20:=nn (fun hu=>k24 hu a6 p19)
   let p21:=fun hu=>k215 p20 hu
   let p22:=fun hu=>k229 hu p10
   let p23:=nn (fun hu=>k26 p21 hu p22)
   let p24:=fun hu=>k131 hu p23
   let p25:=fun hu=>k221 p20 hu
   let p26:=fun hu=>k269 hu a0
   let p27:=nn (fun hu=>k36 p25 p26 hu)
   let p28:=fun hu=>k138 hu p27
   k9 p2 p24 p28
  have k457:c 46 = 1 → c 21 ≠ 2 → c 39 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k36 hu p0 a1)
   let p2:=fun hu=>k221 hu p1
   let p3:=fun hu=>k366 hu a0
   let p4:=nn (fun hu=>k68 a2 p3 hu)
   let p5:=fun hu=>k226 hu p4
   k24 p2 a3 p5
  have k458:c 8 = 0 → c 0 ≠ 1 → c 44 ≠ 1 → c 43 ≠ 1 → c 39 ≠ 2 → c 14 ≠ 0 → c 56 = 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k212 hu a6
   let p1:=fun hu=>k378 hu a6
   let p2:=fun hu=>k93 hu a0
   let p3:=nn (fun hu=>k2 p2 a1 hu)
   let p4:=fun hu=>k101 p3 hu
   let p5:=nn (fun hu=>k79 p1 hu p4)
   let p6:=fun hu=>k169 a0 hu
   let p7:=fun hu=>k158 hu a6
   let p8:=fun hu=>k395 hu
   let p9:=nn (fun hu=>k13 p7 p8 hu)
   let p10:=fun hu=>k155 p9 hu
   let p11:=nn (fun hu=>k455 p5 p6 hu p10)
   let p12:=fun hu=>k315 hu p11
   let p13:=fun hu=>k167 hu p5
   let p14:=fun hu=>k405 hu p13 a4 a5
   let p15:=nn (fun hu=>k74 p14 a3 hu)
   let p16:=fun hu=>k310 hu p15
   let p17:=nn (fun hu=>k51 hu p12 p16)
   let p18:=fun hu=>k311 p17 hu
   let p19:=fun hu=>k409 hu a7 p18 p12
   let p20:=nn (fun hu=>k22 p0 p19 hu)
   let p21:=nn (fun hu=>k75 p18 a2 hu)
   k211 p20 p21
  have k459:c 20 ≠ 0 → c 20 ≠ 1 → c 44 ≠ 1 → c 43 ≠ 1 → c 39 ≠ 2 → c 14 ≠ 0 → c 56 = 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k212 hu a6
   let p1:=fun hu=>k378 hu a6
   let p2:=nn (fun hu=>k35 a0 a1 hu)
   let p3:=fun hu=>k267 p2 hu
   let p4:=nn (fun hu=>k79 p1 hu p3)
   let p5:=fun hu=>k158 hu a6
   let p6:=fun hu=>k395 hu
   let p7:=nn (fun hu=>k13 p5 p6 hu)
   let p8:=fun hu=>k155 p7 hu
   let p9:=nn (fun hu=>k455 p4 a0 hu p8)
   let p10:=fun hu=>k315 hu p9
   let p11:=fun hu=>k167 hu p4
   let p12:=fun hu=>k405 hu p11 a4 a5
   let p13:=nn (fun hu=>k74 p12 a3 hu)
   let p14:=fun hu=>k310 hu p13
   let p15:=nn (fun hu=>k51 hu p10 p14)
   let p16:=fun hu=>k311 p15 hu
   let p17:=fun hu=>k409 hu a7 p16 p10
   let p18:=nn (fun hu=>k22 p0 p17 hu)
   let p19:=nn (fun hu=>k75 p16 a2 hu)
   k211 p18 p19
  have k460:c 45 = 1 → c 39 = 1 → c 56 = 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 hu a2
   let p1:=fun hu=>k315 hu a0
   let p2:=fun hu=>k354 hu a0
   let p3:=fun hu=>k158 hu a2
   let p4:=fun hu=>k395 hu
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k155 p5 hu
   let p7:=nn (fun hu=>k67 hu p2 p6)
   let p8:=fun hu=>k350 p7 hu
   let p9:=fun hu=>k360 a1 hu
   let p10:=nn (fun hu=>k74 p8 p9 hu)
   let p11:=fun hu=>k310 hu p10
   let p12:=nn (fun hu=>k51 hu p1 p11)
   let p13:=fun hu=>k311 p12 hu
   let p14:=fun hu=>k409 hu a3 p13 p1
   let p15:=nn (fun hu=>k22 p0 p14 hu)
   let p16:=fun hu=>k363 a1 hu
   let p17:=nn (fun hu=>k75 p13 p16 hu)
   k211 p15 p17
  have k461:c 14 ≠ 0 → c 46 ≠ 1 → c 45 ≠ 2 → c 39 ≠ 0 → c 16 ≠ 0 → c 56 = 0 → c 18 ≠ 2 → c 14 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k24 a0 a7 hu)
   let p1:=fun hu=>k226 p0 hu
   let p2:=nn (fun hu=>k68 a3 hu p1)
   let p3:=fun hu=>k460 hu p2 a5 a6
   let p4:=nn (fun hu=>k76 hu p3 a2)
   let p5:=fun hu=>k262 hu p4
   let p6:=fun hu=>k363 p2 hu
   let p7:=fun hu=>k360 p2 hu
   let p8:=nn (fun hu=>k459 p5 hu p6 p7 p1 a0 a5 a6)
   let p9:=fun hu=>k170 hu p8
   let p10:=nn (fun hu=>k15 hu p9 a8)
   let p11:=nn (fun hu=>k458 p10 hu p6 p7 p1 a0 a5 a6)
   let p12:=fun hu=>k97 p11 hu
   let p13:=fun hu=>k178 p10 hu
   let p14:=nn (fun hu=>k77 p13 a1 hu)
   let p15:=fun hu=>k236 hu p14
   k27 a4 p12 p15
  have k462:c 45 ≠ 1 → c 46 ≠ 1 → c 45 ≠ 2 → c 38 ≠ 2 → c 16 ≠ 0 → c 49 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k76 hu a0 a2)
   let p1:=fun hu=>k262 hu p0
   let p2:=fun hu=>k455 hu p1 a0 a3
   let p3:=nn (fun hu=>k79 a5 p2 hu)
   let p4:=fun hu=>k267 hu p3
   let p5:=nn (fun hu=>k35 p1 hu p4)
   let p6:=fun hu=>k170 hu p5
   let p7:=nn (fun hu=>k15 hu p6 a6)
   let p8:=fun hu=>k93 hu p7
   let p9:=fun hu=>k101 hu p3
   let p10:=nn (fun hu=>k2 p8 hu p9)
   let p11:=fun hu=>k97 p10 hu
   let p12:=fun hu=>k178 p7 hu
   let p13:=nn (fun hu=>k77 p12 a1 hu)
   let p14:=fun hu=>k236 hu p13
   k27 a4 p11 p14
  have k463:c 50 = 1 → c 18 ≠ 2 → c 31 ≠ 0 → c 14 ≠ 1 → c 8 ≠ 2 → c 56 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k382 a0 hu
   let p1:=nn (fun hu=>k89 hu p0 a5)
   let p2:=fun hu=>k212 hu p1
   let p3:=fun hu=>k158 hu p1
   let p4:=fun hu=>k395 hu
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k155 p5 hu
   let p7:=fun hu=>k399 hu
   let p8:=fun hu=>k296 hu a0
   let p9:=nn (fun hu=>k47 p7 p8 hu)
   let p10:=fun hu=>k295 p9 hu
   let p11:=nn (fun hu=>k59 hu a6 p10)
   let p12:=fun hu=>k326 p11 hu
   let p13:=fun hu=>k230 hu p11
   let p14:=fun hu=>k378 hu p1
   let p15:=fun hu=>k456 hu p6 p12 p13 p14 a1 a3 a4
   let p16:=nn (fun hu=>k56 a2 p15 hu)
   let p17:=fun hu=>k270 hu p16
   let p18:=fun hu=>k457 hu p17 p12 a3
   let p19:=fun hu=>k323 p16 hu
   let p20:=nn (fun hu=>k461 hu p18 p19 p12 p13 p1 a1 a3 a4)
   let p21:=fun hu=>k221 p20 hu
   let p22:=nn (fun hu=>k36 p21 hu p17)
   let p23:=fun hu=>k137 hu p22
   let p24:=fun hu=>k215 p20 hu
   let p25:=fun hu=>k160 hu p20
   let p26:=nn (fun hu=>k462 hu p18 p19 p6 p13 p14 a4)
   let p27:=fun hu=>k354 hu p26
   let p28:=nn (fun hu=>k67 hu p27 p6)
   let p29:=fun hu=>k350 p28 hu
   let p30:=fun hu=>k460 p26 hu p1 a1
   let p31:=nn (fun hu=>k68 p12 p30 hu)
   let p32:=fun hu=>k361 p31 hu
   let p33:=nn (fun hu=>k74 p29 hu p32)
   let p34:=fun hu=>k164 hu p33
   let p35:=nn (fun hu=>k14 p25 p34 hu)
   let p36:=fun hu=>k168 p35 hu
   let p37:=nn (fun hu=>k79 p14 hu p36)
   let p38:=fun hu=>k228 hu p37
   let p39:=nn (fun hu=>k26 p24 p38 hu)
   let p40:=fun hu=>k132 hu p39
   let p41:=nn (fun hu=>k9 hu p23 p40)
   let p42:=fun hu=>k133 p41 hu
   let p43:=nn (fun hu=>k29 p42 hu a1)
   let p44:=fun hu=>k204 hu p43
   let p45:=fun hu=>k139 p41 hu
   let p46:=fun hu=>k348 hu p37
   let p47:=nn (fun hu=>k64 p45 p46 hu)
   let p48:=fun hu=>k208 hu p47
   k22 p2 p44 p48
  have k464:c 50 = 2 → c 2 ≠ 0 → c 12 ≠ 2 → c 34 ≠ 0 → c 5 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k447 a0 a4 a2 a3 hu)
   let p1:=fun hu=>k123 hu p0
   let p2:=fun hu=>k446 hu a0 a3
   let p3:=nn (fun hu=>k20 hu p2 a2)
   let p4:=fun hu=>k194 p3 hu
   let p5:=fun hu=>k450 hu p4 a5
   k6 a1 p1 p5
  have k465:c 22 = 2 → c 12 ≠ 2 → c 34 ≠ 0 → c 31 ≠ 0 → c 14 ≠ 1 → c 8 ≠ 2 → c 56 ≠ 2 → c 5 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k238 hu a0
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k117 hu p2
   let p4:=fun hu=>k243 hu a0
   let p5:=fun hu=>k402 hu
   let p6:=fun hu=>k385 hu a8
   let p7:=nn (fun hu=>k83 p5 hu p6)
   let p8:=fun hu=>k329 hu p7
   let p9:=fun hu=>k463 hu p4 a3 a4 a5 a6 p8
   let p10:=fun hu=>k464 hu p3 a1 a2 a7 a8
   let p11:=nn (fun hu=>k81 hu p9 p10)
   let p12:=fun hu=>k282 hu p11
   let p13:=fun hu=>k381 p11 hu
   let p14:=nn (fun hu=>k89 p13 hu a6)
   let p15:=fun hu=>k152 hu p14
   let p16:=nn (fun hu=>k10 a7 p15 hu)
   let p17:=fun hu=>k144 p16 hu
   let p18:=nn (fun hu=>k42 p12 hu p17)
   let p19:=fun hu=>k192 hu p18
   let p20:=nn (fun hu=>k20 hu p19 a1)
   let p21:=fun hu=>k194 p20 hu
   let p22:=fun hu=>k450 hu p21 a8
   let p23:=nn (fun hu=>k6 p3 hu p22)
   let p24:=fun hu=>k200 p20 hu
   let p25:=fun hu=>k281 a0 hu
   let p26:=nn (fun hu=>k72 p24 hu p25)
   k123 p23 p26
  have k466:c 50 ≠ 1 → c 42 ≠ 1 → c 12 ≠ 2 → c 34 ≠ 0 → c 56 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k447 hu a5 a2 a3 a1
   let p1:=nn (fun hu=>k81 hu a0 p0)
   let p2:=fun hu=>k381 p1 hu
   let p3:=nn (fun hu=>k89 p2 hu a4)
   let p4:=fun hu=>k152 hu p3
   let p5:=nn (fun hu=>k451 a2 hu a1 a0 a3 a5 a4)
   let p6:=fun hu=>k200 p5 hu
   let p7:=nn (fun hu=>k72 p6 a1 hu)
   let p8:=fun hu=>k150 hu p7
   k10 a5 p4 p8
  have k467:c 24 = 0 → c 55 = 0 → c 1 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k274 hu a0
   let p1:=fun hu=>k404 hu
   let p2:=fun hu=>k453 hu a3
   let p3:=fun hu=>k454 hu p2
   let p4:=fun hu=>k259 hu a1
   let p5:=fun hu=>k290 a0 hu
   let p6:=fun hu=>k386 hu a1
   let p7:=fun hu=>k391 hu a3
   let p8:=nn (fun hu=>k84 p6 hu p7)
   let p9:=fun hu=>k340 hu p8
   let p10:=nn (fun hu=>k61 p5 p9 hu)
   let p11:=fun hu=>k255 hu p10
   let p12:=nn (fun hu=>k32 p4 hu p11)
   let p13:=fun hu=>k257 p12 hu
   let p14:=nn (fun hu=>k85 p3 p13 hu)
   let p15:=fun hu=>k377 hu p14
   let p16:=nn (fun hu=>k78 hu p1 p15)
   let p17:=fun hu=>k334 hu p16
   let p18:=fun hu=>k110 hu p14
   let p19:=nn (fun hu=>k4 a2 hu p18)
   let p20:=fun hu=>k106 p19 hu
   let p21:=nn (fun hu=>k60 p17 p20 hu)
   let p22:=fun hu=>k199 hu p21
   let p23:=fun hu=>k324 hu p16
   let p24:=fun hu=>k219 hu p12
   let p25:=fun hu=>k45 a0 hu
   let p26:=nn (fun hu=>k444 p10 p4 p25 hu)
   let p27:=fun hu=>k174 hu p26
   let p28:=fun hu=>k344 p10 hu
   let p29:=fun hu=>k145 hu a0
   let p30:=fun hu=>k465 hu p22 p17 p23 p24 p27 p28 p29 a3
   let p31:=nn (fun hu=>k39 p0 hu p30)
   let p32:=fun hu=>k280 p31 hu
   let p33:=nn (fun hu=>k466 hu p32 p22 p17 p28 p29)
   let p34:=fun hu=>k382 p33 hu
   let p35:=nn (fun hu=>k89 hu p34 p28)
   let p36:=fun hu=>k212 hu p35
   let p37:=fun hu=>k402 hu
   let p38:=fun hu=>k385 hu a3
   let p39:=nn (fun hu=>k83 p37 hu p38)
   let p40:=fun hu=>k329 hu p39
   let p41:=nn (fun hu=>k463 p33 hu p23 p24 p27 p28 p40)
   let p42:=fun hu=>k205 hu p41
   let p43:=nn (fun hu=>k22 p36 hu p42)
   let p44:=fun hu=>k207 p43 hu
   let p45:=fun hu=>k378 hu p35
   let p46:=fun hu=>k249 p41 hu
   let p47:=nn (fun hu=>k56 p23 hu p46)
   let p48:=fun hu=>k176 hu p47
   let p49:=nn (fun hu=>k15 hu p48 p27)
   let p50:=fun hu=>k169 p49 hu
   let p51:=fun hu=>k322 p47 hu
   let p52:=fun hu=>k158 hu p35
   let p53:=fun hu=>k395 hu
   let p54:=nn (fun hu=>k13 p52 p53 hu)
   let p55:=fun hu=>k155 p54 hu
   let p56:=fun hu=>k455 hu p50 p51 p55
   let p57:=nn (fun hu=>k79 p45 p56 hu)
   let p58:=fun hu=>k349 hu p57
   let p59:=nn (fun hu=>k64 hu p44 p58)
   let p60:=fun hu=>k139 hu p59
   let p61:=fun hu=>k135 hu p41
   let p62:=nn (fun hu=>k9 p60 hu p61)
   let p63:=fun hu=>k131 p62 hu
   let p64:=fun hu=>k229 hu p57
   let p65:=nn (fun hu=>k26 hu p63 p64)
   let p66:=fun hu=>k215 hu p65
   let p67:=nn (fun hu=>k24 p66 p24 hu)
   let p68:=fun hu=>k178 p49 hu
   let p69:=fun hu=>k399 hu
   let p70:=fun hu=>k296 hu p33
   let p71:=nn (fun hu=>k47 p69 p70 hu)
   let p72:=fun hu=>k295 p71 hu
   let p73:=nn (fun hu=>k59 hu p40 p72)
   let p74:=fun hu=>k230 hu p73
   let p75:=fun hu=>k93 hu p49
   let p76:=fun hu=>k101 hu p57
   let p77:=nn (fun hu=>k2 p75 hu p76)
   let p78:=fun hu=>k97 p77 hu
   let p79:=nn (fun hu=>k27 p74 p78 hu)
   let p80:=fun hu=>k236 p79 hu
   let p81:=nn (fun hu=>k77 p68 hu p80)
   let p82:=fun hu=>k326 p73 hu
   let p83:=nn (fun hu=>k457 p81 hu p82 p24)
   k223 p67 p83
  have k468:c 30 = 0 → c 57 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k401 hu
   let p1:=fun hu=>k319 a0 hu
   let p2:=nn (fun hu=>k91 p1 hu a1)
   let p3:=fun hu=>k368 hu p2
   let p4:=fun hu=>k317 a0 hu
   let p5:=fun hu=>k403 hu
   let p6:=nn (fun hu=>k63 p4 p5 hu)
   let p7:=fun hu=>k345 p6 hu
   k70 p0 p3 p7
  have k469:c 5 ≠ 0 → c 22 = 2 → c 5 ≠ 1 → c 8 ≠ 2 → c 14 ≠ 1 → c 12 ≠ 2 → c 47 = 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k334 hu a6
   let p1:=fun hu=>k324 hu a6
   let p2:=nn (fun hu=>k10 a0 a2 hu)
   let p3:=fun hu=>k153 p2 hu
   k465 a1 a5 p0 p1 a4 a3 p3 a0 a7
  have k470:c 12 ≠ 2 → c 47 = 0 → c 55 = 0 → c 1 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k403 hu
   let p2:=fun hu=>k453 hu a4
   let p3:=fun hu=>k468 hu p2
   let p4:=fun hu=>k259 hu a2
   let p5:=fun hu=>k334 hu a1
   let p6:=fun hu=>k369 hu a2
   let p7:=fun hu=>k374 hu a4
   let p8:=nn (fun hu=>k71 p6 hu p7)
   let p9:=fun hu=>k301 hu p8
   let p10:=nn (fun hu=>k428 p5 a0 p9 a3 hu)
   let p11:=fun hu=>k258 hu p10
   let p12:=nn (fun hu=>k32 p4 hu p11)
   let p13:=fun hu=>k251 p12 hu
   let p14:=nn (fun hu=>k52 p3 p13 hu)
   let p15:=fun hu=>k318 p14 hu
   let p16:=nn (fun hu=>k63 hu p1 p15)
   let p17:=fun hu=>k277 hu p16
   let p18:=fun hu=>k467 hu a2 a3 a4
   let p19:=fun hu=>k289 hu p14
   let p20:=nn (fun hu=>k44 p18 hu p19)
   let p21:=fun hu=>k275 hu p20
   let p22:=nn (fun hu=>k39 p17 p21 hu)
   let p23:=fun hu=>k238 hu p22
   let p24:=nn (fun hu=>k28 hu p0 p23)
   let p25:=fun hu=>k117 hu p24
   let p26:=fun hu=>k146 hu p20
   let p27:=fun hu=>k174 hu p14
   let p28:=fun hu=>k219 hu p12
   let p29:=nn (fun hu=>k469 hu p22 p26 p27 p28 a0 a1 a4)
   let p30:=fun hu=>k148 p29 hu
   let p31:=fun hu=>k281 p22 hu
   let p32:=nn (fun hu=>k72 p30 hu p31)
   let p33:=fun hu=>k123 hu p32
   let p34:=nn (fun hu=>k6 p25 p33 hu)
   let p35:=fun hu=>k201 hu p32
   let p36:=nn (fun hu=>k20 hu p35 a0)
   let p37:=fun hu=>k194 p36 hu
   k450 p34 p37 a4
  have k471:c 47 = 0 → c 55 = 0 → c 1 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k470 hu a0 a1 a2 a3)
   let p1:=fun hu=>k369 hu a1
   let p2:=fun hu=>k374 hu a3
   let p3:=nn (fun hu=>k71 p1 hu p2)
   let p4:=fun hu=>k301 hu p3
   let p5:=fun hu=>k433 p0 p4 hu
   let p6:=fun hu=>k467 hu a1 a2 a3
   let p7:=fun hu=>k259 hu a1
   let p8:=fun hu=>k376 a0 hu
   let p9:=fun hu=>k334 hu a0
   let p10:=fun hu=>k199 p0 hu
   let p11:=nn (fun hu=>k60 p9 hu p10)
   let p12:=fun hu=>k106 hu p11
   let p13:=nn (fun hu=>k4 a2 p12 hu)
   let p14:=fun hu=>k110 p13 hu
   let p15:=nn (fun hu=>k85 p8 hu p14)
   let p16:=fun hu=>k257 hu p15
   let p17:=nn (fun hu=>k32 p7 p16 hu)
   let p18:=fun hu=>k252 p17 hu
   let p19:=fun hu=>k431 hu p6 p18
   let p20:=nn (fun hu=>k39 p5 hu p19)
   let p21:=fun hu=>k280 p20 hu
   let p22:=fun hu=>k202 p0 hu
   let p23:=nn (fun hu=>k72 hu p21 p22)
   let p24:=fun hu=>k148 hu p23
   let p25:=fun hu=>k275 p20 hu
   let p26:=nn (fun hu=>k44 p6 p25 hu)
   let p27:=fun hu=>k147 hu p26
   let p28:=nn (fun hu=>k10 p24 hu p27)
   let p29:=fun hu=>k143 p28 hu
   let p30:=fun hu=>k193 p0 hu
   let p31:=nn (fun hu=>k42 hu p29 p30)
   let p32:=fun hu=>k337 p11 hu
   let p33:=fun hu=>k386 hu a1
   let p34:=fun hu=>k391 hu a3
   let p35:=nn (fun hu=>k84 p33 hu p34)
   let p36:=fun hu=>k340 hu p35
   let p37:=fun hu=>k255 p17 hu
   let p38:=nn (fun hu=>k61 hu p36 p37)
   let p39:=fun hu=>k342 p38 hu
   let p40:=fun hu=>k152 p28 hu
   let p41:=nn (fun hu=>k89 p39 p40 hu)
   let p42:=fun hu=>k383 hu p41
   k425 p31 p32 p42
  have k472:c 5 = 1 → c 56 ≠ 0 → c 51 ≠ 1 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=nn (fun hu=>k42 hu p0 a3)
   let p2:=fun hu=>k152 a0 hu
   let p3:=nn (fun hu=>k89 a1 p2 hu)
   let p4:=fun hu=>k383 hu p3
   k425 p1 a2 p4
  have k473:c 55 = 0 → c 1 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k386 hu a0
   let p1:=fun hu=>k391 hu a2
   let p2:=nn (fun hu=>k84 p0 hu p1)
   let p3:=fun hu=>k340 hu p2
   let p4:=fun hu=>k259 hu a0
   let p5:=fun hu=>k453 hu a2
   let p6:=fun hu=>k454 hu p5
   let p7:=fun hu=>k471 hu a0 a1 a2
   let p8:=fun hu=>k404 hu
   let p9:=nn (fun hu=>k78 p7 p8 hu)
   let p10:=fun hu=>k377 p9 hu
   let p11:=nn (fun hu=>k85 p6 hu p10)
   let p12:=fun hu=>k257 hu p11
   let p13:=nn (fun hu=>k32 p4 p12 hu)
   let p14:=fun hu=>k255 p13 hu
   let p15:=nn (fun hu=>k61 hu p3 p14)
   let p16:=fun hu=>k342 p15 hu
   let p17:=fun hu=>k369 hu a0
   let p18:=fun hu=>k374 hu a2
   let p19:=nn (fun hu=>k71 p17 hu p18)
   let p20:=fun hu=>k301 hu p19
   let p21:=fun hu=>k430 hu p20 a1 p10
   let p22:=fun hu=>k429 hu p20 a1 p10
   let p23:=fun hu=>k472 hu p16 p21 p22
   let p24:=fun hu=>k467 hu a0 a1 a2
   let p25:=fun hu=>k468 hu p5
   let p26:=fun hu=>k252 p13 hu
   let p27:=nn (fun hu=>k52 p25 hu p26)
   let p28:=fun hu=>k288 hu p27
   let p29:=nn (fun hu=>k44 p24 p28 hu)
   let p30:=fun hu=>k147 hu p29
   let p31:=nn (fun hu=>k10 hu p23 p30)
   let p32:=fun hu=>k142 p31 hu
   let p33:=nn (fun hu=>k435 a1 p32 hu p20 p10)
   let p34:=fun hu=>k148 p31 hu
   let p35:=fun hu=>k109 hu p11
   let p36:=nn (fun hu=>k4 a1 p35 hu)
   let p37:=fun hu=>k104 p36 hu
   let p38:=nn (fun hu=>k48 hu p20 p37)
   let p39:=fun hu=>k434 p38 p20 p23 hu p10
   let p40:=fun hu=>k431 hu p24 p26
   let p41:=nn (fun hu=>k39 p39 hu p40)
   let p42:=fun hu=>k280 p41 hu
   let p43:=nn (fun hu=>k72 p34 p42 hu)
   k202 p33 p43
  have k474:c 22 = 2 → c 42 ≠ 0 → c 12 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k238 hu a0
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k117 hu p2
   let p4:=fun hu=>k281 a0 hu
   let p5:=nn (fun hu=>k72 a1 hu p4)
   let p6:=fun hu=>k123 hu p5
   let p7:=nn (fun hu=>k6 p3 p6 hu)
   let p8:=fun hu=>k201 hu p5
   let p9:=nn (fun hu=>k20 hu p8 a2)
   let p10:=fun hu=>k194 p9 hu
   k450 p7 p10 a3
  have k475:c 30 ≠ 2 → c 5 = 0 → c 19 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k453 hu a3
   let p1:=fun hu=>k468 hu p0
   let p2:=nn (fun hu=>k52 p1 hu a0)
   let p3:=fun hu=>k251 hu p2
   let p4:=nn (fun hu=>k32 hu p3 a2)
   let p5:=fun hu=>k253 p4 hu
   let p6:=fun hu=>k145 a1 hu
   let p7:=fun hu=>k288 hu p2
   let p8:=nn (fun hu=>k44 p6 p7 hu)
   let p9:=fun hu=>k292 p8 hu
   let p10:=nn (fun hu=>k61 p5 hu p9)
   let p11:=fun hu=>k151 a1 hu
   let p12:=fun hu=>k421 p4 hu a0 a3
   let p13:=nn (fun hu=>k89 p11 hu p12)
   k343 p10 p13
  have k476:c 5 = 0 → c 1 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k403 hu
   let p1:=fun hu=>k473 hu a1 a2
   let p2:=fun hu=>k426 hu a2
   let p3:=nn (fun hu=>k87 p1 p2 hu)
   let p4:=fun hu=>k261 hu p3
   let p5:=nn (fun hu=>k475 hu a0 p4 a2)
   let p6:=fun hu=>k318 p5 hu
   let p7:=nn (fun hu=>k63 hu p0 p6)
   let p8:=fun hu=>k277 hu p7
   let p9:=fun hu=>k145 a0 hu
   let p10:=fun hu=>k289 hu p5
   let p11:=nn (fun hu=>k44 p9 hu p10)
   let p12:=fun hu=>k275 hu p11
   let p13:=nn (fun hu=>k39 p8 p12 hu)
   let p14:=fun hu=>k148 a0 hu
   let p15:=nn (fun hu=>k474 p13 p14 hu a2)
   let p16:=fun hu=>k404 hu
   let p17:=fun hu=>k453 hu a2
   let p18:=fun hu=>k454 hu p17
   let p19:=fun hu=>k113 hu p3
   let p20:=nn (fun hu=>k4 a1 hu p19)
   let p21:=fun hu=>k109 p20 hu
   let p22:=nn (fun hu=>k85 p18 p21 hu)
   let p23:=fun hu=>k377 hu p22
   let p24:=nn (fun hu=>k78 hu p16 p23)
   let p25:=fun hu=>k334 hu p24
   let p26:=fun hu=>k106 p20 hu
   let p27:=nn (fun hu=>k60 p25 p26 hu)
   k199 p15 p27
  have k477:c 24 = 1 → c 22 ≠ 0 → c 1 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k275 hu a0
   let p1:=nn (fun hu=>k39 a1 p0 hu)
   let p2:=fun hu=>k404 hu
   let p3:=fun hu=>k453 hu a3
   let p4:=fun hu=>k454 hu p3
   let p5:=fun hu=>k473 hu a2 a3
   let p6:=fun hu=>k426 hu a3
   let p7:=nn (fun hu=>k87 p5 p6 hu)
   let p8:=fun hu=>k113 hu p7
   let p9:=nn (fun hu=>k4 a2 hu p8)
   let p10:=fun hu=>k109 p9 hu
   let p11:=nn (fun hu=>k85 p4 p10 hu)
   let p12:=fun hu=>k377 hu p11
   let p13:=nn (fun hu=>k78 hu p2 p12)
   let p14:=fun hu=>k334 hu p13
   let p15:=fun hu=>k106 p9 hu
   let p16:=nn (fun hu=>k60 p14 p15 hu)
   let p17:=fun hu=>k199 hu p16
   let p18:=nn (fun hu=>k474 p1 hu p17 a3)
   let p19:=fun hu=>k399 hu
   let p20:=fun hu=>k299 hu p7
   let p21:=nn (fun hu=>k47 p19 hu p20)
   let p22:=fun hu=>k296 p21 hu
   let p23:=fun hu=>k476 hu a2 a3
   let p24:=fun hu=>k146 hu a0
   let p25:=nn (fun hu=>k10 p23 p24 hu)
   let p26:=fun hu=>k153 p25 hu
   let p27:=nn (fun hu=>k466 p22 hu p17 p14 p26 p23)
   k73 p18 p27
  have k478:c 31 ≠ 2 → c 7 ≠ 1 → c 39 ≠ 2 → c 16 ≠ 2 → c 14 ≠ 0 → c 56 = 2 → c 8 ≠ 2 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k56 a7 hu a0)
   let p1:=fun hu=>k176 hu p0
   let p2:=fun hu=>k410 hu a2 a3 p1 a4 a5
   let p3:=fun hu=>k380 hu a5
   let p4:=nn (fun hu=>k79 hu p2 p3)
   let p5:=fun hu=>k166 hu p4
   let p6:=nn (fun hu=>k14 p5 a1 hu)
   let p7:=fun hu=>k405 hu a1 a2 a4
   let p8:=nn (fun hu=>k15 hu p1 a6)
   let p9:=fun hu=>k169 p8 hu
   let p10:=fun hu=>k415 hu a0 p9 a2 p1 a5
   let p11:=nn (fun hu=>k74 p7 p10 hu)
   k165 p6 p11
  have k479:c 49 = 0 → c 31 = 2 → c 39 ≠ 2 → c 14 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k347 hu a0
   let p1:=fun hu=>k227 hu a0
   let p2:=fun hu=>k166 hu a0
   k414 a1 p0 p1 p2 a2 a3 a4
  have k480:c 14 = 1 → c 39 ≠ 2 → c 16 ≠ 2 → c 14 ≠ 0 → c 56 = 2 → c 18 ≠ 2 → c 8 ≠ 2 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=fun hu=>k161 hu a0
   let p2:=nn (fun hu=>k478 hu p1 a1 a2 a3 a4 a6 a7)
   let p3:=fun hu=>k270 hu p2
   let p4:=nn (fun hu=>k36 hu p0 p3)
   let p5:=fun hu=>k136 hu p4
   let p6:=fun hu=>k479 hu p2 a1 a3 a4
   let p7:=fun hu=>k380 hu a4
   let p8:=nn (fun hu=>k79 p6 hu p7)
   let p9:=fun hu=>k348 hu p8
   let p10:=fun hu=>k408 hu p5 a5 p9
   let p11:=fun hu=>k214 hu a4
   let p12:=nn (fun hu=>k22 p10 hu p11)
   let p13:=fun hu=>k225 a0 hu
   let p14:=nn (fun hu=>k68 hu p13 a1)
   let p15:=fun hu=>k362 p14 hu
   let p16:=fun hu=>k405 hu p1 a1 a3
   let p17:=fun hu=>k395 hu
   let p18:=fun hu=>k159 hu a4
   let p19:=nn (fun hu=>k13 hu p17 p18)
   let p20:=fun hu=>k154 p19 hu
   let p21:=fun hu=>k357 hu p8
   let p22:=nn (fun hu=>k67 p20 p21 hu)
   let p23:=fun hu=>k352 p22 hu
   let p24:=nn (fun hu=>k74 p16 hu p23)
   let p25:=fun hu=>k309 hu p24
   k409 p12 a5 p15 p25
  have k481:c 49 = 1 → c 15 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 0 → c 38 ≠ 0 → c 13 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k167 hu a0
   let p1:=fun hu=>k405 hu p0 a2 a3
   let p2:=fun hu=>k357 hu a0
   let p3:=nn (fun hu=>k67 a4 p2 hu)
   let p4:=fun hu=>k352 p3 hu
   let p5:=nn (fun hu=>k74 p1 hu p4)
   let p6:=fun hu=>k360 hu p5
   let p7:=nn (fun hu=>k68 hu p6 a2)
   let p8:=fun hu=>k228 hu a0
   let p9:=nn (fun hu=>k26 hu p8 a1)
   let p10:=fun hu=>k130 hu p9
   let p11:=fun hu=>k348 hu a0
   let p12:=fun hu=>k408 hu p10 a6 p11
   let p13:=nn (fun hu=>k22 p12 hu a5)
   let p14:=fun hu=>k309 hu p5
   let p15:=nn (fun hu=>k409 p13 a6 hu p14)
   k362 p7 p15
  have k482:c 22 = 2 → c 30 = 2 → c 1 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k40 hu a0
   let p1:=fun hu=>k477 hu p0 a2 a3
   let p2:=fun hu=>k276 a0 hu
   let p3:=nn (fun hu=>k44 hu p1 p2)
   let p4:=fun hu=>k290 p3 hu
   let p5:=fun hu=>k399 hu
   let p6:=fun hu=>k473 hu a2 a3
   let p7:=fun hu=>k426 hu a3
   let p8:=nn (fun hu=>k87 p6 p7 hu)
   let p9:=fun hu=>k299 hu p8
   let p10:=nn (fun hu=>k47 p5 hu p9)
   let p11:=fun hu=>k296 p10 hu
   let p12:=fun hu=>k404 hu
   let p13:=fun hu=>k320 a1 hu
   let p14:=fun hu=>k454 hu p13
   let p15:=fun hu=>k113 hu p8
   let p16:=nn (fun hu=>k4 a2 hu p15)
   let p17:=fun hu=>k109 p16 hu
   let p18:=nn (fun hu=>k85 p14 p17 hu)
   let p19:=fun hu=>k377 hu p18
   let p20:=nn (fun hu=>k78 hu p12 p19)
   let p21:=fun hu=>k334 hu p20
   let p22:=fun hu=>k106 p16 hu
   let p23:=nn (fun hu=>k60 p21 p22 hu)
   let p24:=fun hu=>k199 hu p23
   let p25:=nn (fun hu=>k474 a0 hu p24 a3)
   let p26:=fun hu=>k73 p25 hu
   let p27:=fun hu=>k476 hu a2 a3
   let p28:=nn (fun hu=>k466 p11 p26 p24 p21 hu p27)
   let p29:=fun hu=>k344 hu p28
   let p30:=nn (fun hu=>k61 p4 hu p29)
   let p31:=fun hu=>k254 hu p30
   let p32:=fun hu=>k252 hu a1
   let p33:=nn (fun hu=>k32 hu p31 p32)
   let p34:=fun hu=>k218 hu p33
   let p35:=fun hu=>k340 p30 hu
   let p36:=fun hu=>k391 hu a3
   let p37:=nn (fun hu=>k84 hu p35 p36)
   let p38:=fun hu=>k331 hu p37
   let p39:=fun hu=>k402 hu
   let p40:=fun hu=>k385 hu a3
   let p41:=nn (fun hu=>k83 p39 hu p40)
   let p42:=fun hu=>k329 hu p41
   let p43:=nn (fun hu=>k59 p38 p42 hu)
   let p44:=fun hu=>k328 p43 hu
   let p45:=fun hu=>k232 hu p43
   let p46:=fun hu=>k243 hu a0
   let p47:=fun hu=>k174 hu a1
   let p48:=fun hu=>k324 hu p20
   let p49:=fun hu=>k480 hu p44 p45 p34 p28 p46 p47 p48
   let p50:=nn (fun hu=>k24 p34 p49 hu)
   let p51:=fun hu=>k217 p50 hu
   let p52:=fun hu=>k395 hu
   let p53:=fun hu=>k159 hu p28
   let p54:=nn (fun hu=>k13 hu p52 p53)
   let p55:=fun hu=>k154 p54 hu
   let p56:=fun hu=>k214 hu p28
   let p57:=fun hu=>k481 hu p51 p44 p34 p55 p56 p46
   let p58:=fun hu=>k380 hu p28
   let p59:=nn (fun hu=>k79 hu p57 p58)
   let p60:=fun hu=>k227 hu p59
   let p61:=nn (fun hu=>k26 p60 hu p51)
   let p62:=fun hu=>k131 hu p61
   let p63:=fun hu=>k347 hu p59
   let p64:=fun hu=>k166 hu p59
   let p65:=fun hu=>k414 hu p63 p60 p64 p44 p34 p28
   let p66:=fun hu=>k420 hu p62 p65 p63 p56
   let p67:=nn (fun hu=>k56 p48 hu p65)
   let p68:=fun hu=>k269 hu p67
   let p69:=fun hu=>k223 p50 hu
   k36 p66 p68 p69
  have k483:c 49 = 0 → c 39 ≠ 2 → c 16 ≠ 2 → c 14 ≠ 0 → c 56 = 2 → c 8 ≠ 2 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k347 hu a0
   let p1:=fun hu=>k227 hu a0
   let p2:=fun hu=>k166 hu a0
   let p3:=fun hu=>k414 hu p0 p1 p2 a1 a3 a4
   let p4:=nn (fun hu=>k56 a6 hu p3)
   let p5:=fun hu=>k269 hu p4
   let p6:=nn (fun hu=>k478 p3 hu a1 a2 a3 a4 a5 a6)
   let p7:=fun hu=>k161 p6 hu
   let p8:=nn (fun hu=>k24 a3 p7 hu)
   let p9:=fun hu=>k223 p8 hu
   let p10:=nn (fun hu=>k36 hu p5 p9)
   let p11:=fun hu=>k217 p8 hu
   let p12:=nn (fun hu=>k26 p1 hu p11)
   let p13:=fun hu=>k131 hu p12
   let p14:=fun hu=>k214 hu a4
   k420 p10 p13 p3 p0 p14
  have k484:c 30 = 2 → c 1 ≠ 0 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k403 hu
   let p1:=fun hu=>k318 a0 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k277 hu p2
   let p4:=fun hu=>k477 hu p3 a1 a2
   let p5:=fun hu=>k289 hu a0
   let p6:=nn (fun hu=>k44 hu p4 p5)
   let p7:=fun hu=>k290 p6 hu
   let p8:=fun hu=>k399 hu
   let p9:=fun hu=>k473 hu a1 a2
   let p10:=fun hu=>k426 hu a2
   let p11:=nn (fun hu=>k87 p9 p10 hu)
   let p12:=fun hu=>k299 hu p11
   let p13:=nn (fun hu=>k47 p8 hu p12)
   let p14:=fun hu=>k296 p13 hu
   let p15:=fun hu=>k482 hu a0 a1 a2
   let p16:=nn (fun hu=>k39 p3 hu p15)
   let p17:=fun hu=>k280 p16 hu
   let p18:=fun hu=>k404 hu
   let p19:=fun hu=>k320 a0 hu
   let p20:=fun hu=>k454 hu p19
   let p21:=fun hu=>k113 hu p11
   let p22:=nn (fun hu=>k4 a1 hu p21)
   let p23:=fun hu=>k109 p22 hu
   let p24:=nn (fun hu=>k85 p20 p23 hu)
   let p25:=fun hu=>k377 hu p24
   let p26:=nn (fun hu=>k78 hu p18 p25)
   let p27:=fun hu=>k334 hu p26
   let p28:=fun hu=>k106 p22 hu
   let p29:=nn (fun hu=>k60 p27 p28 hu)
   let p30:=fun hu=>k199 hu p29
   let p31:=fun hu=>k476 hu a1 a2
   let p32:=nn (fun hu=>k466 p14 p17 p30 p27 hu p31)
   let p33:=fun hu=>k344 hu p32
   let p34:=nn (fun hu=>k61 p7 hu p33)
   let p35:=fun hu=>k254 hu p34
   let p36:=fun hu=>k252 hu a0
   let p37:=nn (fun hu=>k32 hu p35 p36)
   let p38:=fun hu=>k218 hu p37
   let p39:=fun hu=>k340 p34 hu
   let p40:=fun hu=>k391 hu a2
   let p41:=nn (fun hu=>k84 hu p39 p40)
   let p42:=fun hu=>k331 hu p41
   let p43:=fun hu=>k402 hu
   let p44:=fun hu=>k385 hu a2
   let p45:=nn (fun hu=>k83 p43 hu p44)
   let p46:=fun hu=>k329 hu p45
   let p47:=nn (fun hu=>k59 p42 p46 hu)
   let p48:=fun hu=>k328 p47 hu
   let p49:=fun hu=>k232 hu p47
   let p50:=fun hu=>k174 hu a0
   let p51:=fun hu=>k324 hu p26
   let p52:=fun hu=>k483 hu p48 p49 p38 p32 p50 p51
   let p53:=fun hu=>k380 hu p32
   let p54:=nn (fun hu=>k79 p52 hu p53)
   let p55:=fun hu=>k167 hu p54
   let p56:=nn (fun hu=>k478 hu p55 p48 p49 p38 p32 p50 p51)
   let p57:=fun hu=>k249 hu p56
   let p58:=fun hu=>k480 hu p48 p49 p38 p32 p57 p50 p51
   let p59:=nn (fun hu=>k24 p38 p58 hu)
   let p60:=fun hu=>k395 hu
   let p61:=fun hu=>k159 hu p32
   let p62:=nn (fun hu=>k13 hu p60 p61)
   let p63:=fun hu=>k154 p62 hu
   let p64:=fun hu=>k214 hu p32
   let p65:=nn (fun hu=>k481 p54 hu p48 p38 p63 p64 p57)
   k217 p59 p65
  have k485:c 1 ≠ 0 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k399 hu
   let p1:=fun hu=>k473 hu a0 a1
   let p2:=fun hu=>k426 hu a1
   let p3:=nn (fun hu=>k87 p1 p2 hu)
   let p4:=fun hu=>k299 hu p3
   let p5:=nn (fun hu=>k47 p0 hu p4)
   let p6:=fun hu=>k296 p5 hu
   let p7:=fun hu=>k404 hu
   let p8:=fun hu=>k453 hu a1
   let p9:=fun hu=>k468 hu p8
   let p10:=fun hu=>k484 hu a0 a1
   let p11:=nn (fun hu=>k52 p9 hu p10)
   let p12:=fun hu=>k251 hu p11
   let p13:=fun hu=>k261 hu p3
   let p14:=nn (fun hu=>k32 hu p12 p13)
   let p15:=nn (fun hu=>k442 p14 a0 hu p2)
   let p16:=fun hu=>k377 hu p15
   let p17:=nn (fun hu=>k78 hu p7 p16)
   let p18:=fun hu=>k334 hu p17
   let p19:=fun hu=>k113 hu p3
   let p20:=nn (fun hu=>k4 a0 hu p19)
   let p21:=fun hu=>k106 p20 hu
   let p22:=nn (fun hu=>k60 p18 p21 hu)
   let p23:=fun hu=>k199 hu p22
   let p24:=fun hu=>k421 p14 hu p10 a1
   let p25:=fun hu=>k476 hu a0 a1
   let p26:=nn (fun hu=>k466 p6 hu p23 p18 p24 p25)
   let p27:=fun hu=>k280 hu p26
   let p28:=fun hu=>k73 hu p26
   let p29:=fun hu=>k474 hu p28 p23 a1
   let p30:=nn (fun hu=>k39 hu p27 p29)
   let p31:=fun hu=>k274 p30 hu
   let p32:=fun hu=>k288 hu p11
   let p33:=fun hu=>k149 hu p26
   let p34:=nn (fun hu=>k10 p25 p33 hu)
   let p35:=fun hu=>k147 p34 hu
   k44 p31 p32 p35
  have k486:c 12 ≠ 2 → c 5 ≠ 0 → c 56 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k453 hu a3
   let p1:=fun hu=>k468 hu p0
   let p2:=fun hu=>k399 hu
   let p3:=nn (fun hu=>k485 hu a3)
   let p4:=fun hu=>k111 p3 hu
   let p5:=fun hu=>k426 hu a3
   let p6:=nn (fun hu=>k87 p4 p5 hu)
   let p7:=fun hu=>k299 hu p6
   let p8:=nn (fun hu=>k47 p2 hu p7)
   let p9:=fun hu=>k296 p8 hu
   let p10:=fun hu=>k105 p3 hu
   let p11:=nn (fun hu=>k466 p9 hu a0 p10 a2 a1)
   let p12:=fun hu=>k280 hu p11
   let p13:=fun hu=>k73 hu p11
   let p14:=fun hu=>k474 hu p13 a0 a3
   let p15:=nn (fun hu=>k39 hu p12 p14)
   let p16:=fun hu=>k274 p15 hu
   let p17:=fun hu=>k149 hu p11
   let p18:=nn (fun hu=>k10 a1 p17 hu)
   let p19:=fun hu=>k147 p18 hu
   let p20:=nn (fun hu=>k44 p16 hu p19)
   let p21:=fun hu=>k288 p20 hu
   let p22:=fun hu=>k277 p15 hu
   let p23:=fun hu=>k403 hu
   let p24:=nn (fun hu=>k63 p22 p23 hu)
   let p25:=fun hu=>k318 hu p24
   k52 p1 p21 p25
  have k487:c 5 ≠ 0 → c 56 ≠ 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k453 hu a2
   let p1:=fun hu=>k468 hu p0
   let p2:=nn (fun hu=>k485 hu a2)
   let p3:=fun hu=>k102 p2 hu
   let p4:=nn (fun hu=>k486 hu a0 a1 a2)
   let p5:=fun hu=>k196 p4 hu
   let p6:=nn (fun hu=>k48 p3 hu p5)
   let p7:=fun hu=>k120 hu p6
   let p8:=fun hu=>k450 hu p3 a2
   let p9:=nn (fun hu=>k6 hu p7 p8)
   let p10:=fun hu=>k122 p9 hu
   let p11:=fun hu=>k202 p4 hu
   let p12:=nn (fun hu=>k72 p10 hu p11)
   let p13:=fun hu=>k280 hu p12
   let p14:=fun hu=>k117 p9 hu
   let p15:=fun hu=>k398 hu
   let p16:=nn (fun hu=>k28 p14 p15 hu)
   let p17:=fun hu=>k238 p16 hu
   let p18:=nn (fun hu=>k39 hu p13 p17)
   let p19:=fun hu=>k274 p18 hu
   let p20:=fun hu=>k149 hu p12
   let p21:=nn (fun hu=>k10 a0 p20 hu)
   let p22:=fun hu=>k147 p21 hu
   let p23:=nn (fun hu=>k44 p19 hu p22)
   let p24:=fun hu=>k288 p23 hu
   let p25:=fun hu=>k277 p18 hu
   let p26:=fun hu=>k403 hu
   let p27:=nn (fun hu=>k63 p25 p26 hu)
   let p28:=fun hu=>k318 hu p27
   k52 p1 p24 p28
  have k488:c 5 = 0 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k403 hu
   let p2:=nn (fun hu=>k485 hu a1)
   let p3:=fun hu=>k111 p2 hu
   let p4:=fun hu=>k426 hu a1
   let p5:=nn (fun hu=>k87 p3 p4 hu)
   let p6:=fun hu=>k261 hu p5
   let p7:=nn (fun hu=>k475 hu a0 p6 a1)
   let p8:=fun hu=>k318 p7 hu
   let p9:=nn (fun hu=>k63 hu p1 p8)
   let p10:=fun hu=>k277 hu p9
   let p11:=fun hu=>k145 a0 hu
   let p12:=fun hu=>k289 hu p7
   let p13:=nn (fun hu=>k44 p11 hu p12)
   let p14:=fun hu=>k275 hu p13
   let p15:=nn (fun hu=>k39 p10 p14 hu)
   let p16:=fun hu=>k238 hu p15
   let p17:=nn (fun hu=>k28 hu p0 p16)
   let p18:=fun hu=>k117 hu p17
   let p19:=fun hu=>k148 a0 hu
   let p20:=fun hu=>k281 p15 hu
   let p21:=nn (fun hu=>k72 p19 hu p20)
   let p22:=fun hu=>k123 hu p21
   let p23:=fun hu=>k102 p2 hu
   let p24:=fun hu=>k450 hu p23 a1
   k6 p18 p22 p24
  have k489:c 22 = 2 → c 30 = 2 → c 58 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k488 hu a2
   let p1:=nn (fun hu=>k487 p0 hu a2)
   let p2:=fun hu=>k153 hu p1
   let p3:=nn (fun hu=>k10 p0 hu p2)
   let p4:=fun hu=>k146 p3 hu
   let p5:=fun hu=>k276 a0 hu
   let p6:=nn (fun hu=>k44 hu p4 p5)
   let p7:=fun hu=>k290 p6 hu
   let p8:=fun hu=>k344 hu p1
   let p9:=nn (fun hu=>k61 p7 hu p8)
   let p10:=fun hu=>k340 p9 hu
   let p11:=fun hu=>k391 hu a2
   let p12:=nn (fun hu=>k84 hu p10 p11)
   let p13:=fun hu=>k331 hu p12
   let p14:=fun hu=>k402 hu
   let p15:=fun hu=>k385 hu a2
   let p16:=nn (fun hu=>k83 p14 hu p15)
   let p17:=fun hu=>k329 hu p16
   let p18:=nn (fun hu=>k59 p13 p17 hu)
   let p19:=fun hu=>k328 p18 hu
   let p20:=fun hu=>k232 hu p18
   let p21:=fun hu=>k254 hu p9
   let p22:=fun hu=>k252 hu a1
   let p23:=nn (fun hu=>k32 hu p21 p22)
   let p24:=fun hu=>k218 hu p23
   let p25:=fun hu=>k174 hu a1
   let p26:=fun hu=>k404 hu
   let p27:=nn (fun hu=>k485 hu a2)
   let p28:=fun hu=>k105 p27 hu
   let p29:=fun hu=>k398 hu
   let p30:=fun hu=>k238 hu a0
   let p31:=nn (fun hu=>k28 hu p29 p30)
   let p32:=fun hu=>k117 hu p31
   let p33:=fun hu=>k102 p27 hu
   let p34:=fun hu=>k450 hu p33 a2
   let p35:=nn (fun hu=>k6 p32 hu p34)
   let p36:=fun hu=>k123 p35 hu
   let p37:=fun hu=>k281 a0 hu
   let p38:=nn (fun hu=>k72 hu p36 p37)
   let p39:=fun hu=>k200 hu p38
   let p40:=fun hu=>k120 p35 hu
   let p41:=nn (fun hu=>k48 p33 p40 hu)
   let p42:=fun hu=>k196 hu p41
   let p43:=nn (fun hu=>k20 p39 hu p42)
   let p44:=fun hu=>k198 p43 hu
   let p45:=nn (fun hu=>k60 p28 p44 hu)
   let p46:=fun hu=>k335 p45 hu
   let p47:=nn (fun hu=>k78 hu p26 p46)
   let p48:=fun hu=>k324 hu p47
   let p49:=fun hu=>k483 hu p19 p20 p24 p1 p25 p48
   let p50:=fun hu=>k380 hu p1
   let p51:=nn (fun hu=>k79 p49 hu p50)
   let p52:=fun hu=>k243 hu a0
   let p53:=fun hu=>k480 hu p19 p20 p24 p1 p52 p25 p48
   let p54:=nn (fun hu=>k24 p24 p53 hu)
   let p55:=fun hu=>k217 p54 hu
   let p56:=fun hu=>k395 hu
   let p57:=fun hu=>k159 hu p1
   let p58:=nn (fun hu=>k13 hu p56 p57)
   let p59:=fun hu=>k154 p58 hu
   let p60:=fun hu=>k214 hu p1
   k481 p51 p55 p19 p24 p59 p60 p52
  have k490:c 31 ≠ 0 → c 39 ≠ 2 → c 16 ≠ 2 → c 14 ≠ 0 → c 8 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k483 hu a1 a2 a3 a5 a4 a0
   let p1:=fun hu=>k380 hu a5
   let p2:=nn (fun hu=>k79 p0 hu p1)
   let p3:=fun hu=>k167 hu p2
   let p4:=nn (fun hu=>k478 hu p3 a1 a2 a3 a5 a4 a0)
   let p5:=fun hu=>k249 hu p4
   let p6:=fun hu=>k480 hu a1 a2 a3 a5 p5 a4 a0
   let p7:=nn (fun hu=>k24 a3 p6 hu)
   let p8:=fun hu=>k395 hu
   let p9:=fun hu=>k159 hu a5
   let p10:=nn (fun hu=>k13 hu p8 p9)
   let p11:=fun hu=>k154 p10 hu
   let p12:=fun hu=>k214 hu a5
   let p13:=nn (fun hu=>k481 p2 hu a1 a3 p11 p12 p5)
   k217 p7 p13
  have k491:c 49 = 1 → c 4 ≠ 2 → c 46 ≠ 1 → c 21 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 0 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k167 hu a0
   let p1:=fun hu=>k405 hu p0 a4 a5
   let p2:=fun hu=>k357 hu a0
   let p3:=nn (fun hu=>k67 a6 p2 hu)
   let p4:=fun hu=>k352 p3 hu
   let p5:=nn (fun hu=>k74 p1 hu p4)
   let p6:=fun hu=>k360 hu p5
   let p7:=nn (fun hu=>k68 hu p6 a4)
   let p8:=fun hu=>k365 p7 hu
   let p9:=nn (fun hu=>k77 p8 a2 hu)
   let p10:=fun hu=>k273 hu p9
   let p11:=nn (fun hu=>k36 a3 hu p10)
   let p12:=fun hu=>k137 hu p11
   let p13:=nn (fun hu=>k9 hu p12 a1)
   let p14:=fun hu=>k130 p13 hu
   let p15:=fun hu=>k228 hu a0
   let p16:=fun hu=>k222 hu p11
   let p17:=nn (fun hu=>k24 a5 p16 hu)
   let p18:=fun hu=>k217 p17 hu
   k26 p14 p15 p18
  have k492:c 30 = 2 → c 58 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k403 hu
   let p1:=fun hu=>k318 a0 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k277 hu p2
   let p4:=fun hu=>k489 hu a0 a1
   let p5:=nn (fun hu=>k39 p3 hu p4)
   let p6:=fun hu=>k275 p5 hu
   let p7:=fun hu=>k289 hu a0
   let p8:=nn (fun hu=>k44 hu p6 p7)
   let p9:=fun hu=>k290 p8 hu
   let p10:=fun hu=>k488 hu a1
   let p11:=nn (fun hu=>k487 p10 hu a1)
   let p12:=fun hu=>k344 hu p11
   let p13:=nn (fun hu=>k61 p9 hu p12)
   let p14:=fun hu=>k340 p13 hu
   let p15:=fun hu=>k391 hu a1
   let p16:=nn (fun hu=>k84 hu p14 p15)
   let p17:=fun hu=>k331 hu p16
   let p18:=fun hu=>k402 hu
   let p19:=fun hu=>k385 hu a1
   let p20:=nn (fun hu=>k83 p18 hu p19)
   let p21:=fun hu=>k329 hu p20
   let p22:=nn (fun hu=>k59 p17 p21 hu)
   let p23:=fun hu=>k328 p22 hu
   let p24:=fun hu=>k232 hu p22
   let p25:=fun hu=>k254 hu p13
   let p26:=fun hu=>k252 hu a0
   let p27:=nn (fun hu=>k32 hu p25 p26)
   let p28:=fun hu=>k218 hu p27
   let p29:=fun hu=>k174 hu a0
   let p30:=nn (fun hu=>k490 hu p23 p24 p28 p29 p11)
   let p31:=fun hu=>k268 hu p30
   let p32:=fun hu=>k247 hu p30
   let p33:=fun hu=>k242 hu p5
   let p34:=nn (fun hu=>k29 p32 p33 hu)
   let p35:=fun hu=>k135 hu p34
   let p36:=fun hu=>k175 hu p30
   let p37:=nn (fun hu=>k15 p36 hu p29)
   let p38:=fun hu=>k179 p37 hu
   let p39:=fun hu=>k395 hu
   let p40:=fun hu=>k159 hu p11
   let p41:=nn (fun hu=>k13 hu p39 p40)
   let p42:=fun hu=>k154 p41 hu
   let p43:=fun hu=>k491 hu p35 p38 p31 p23 p28 p42
   let p44:=fun hu=>k380 hu p11
   let p45:=nn (fun hu=>k79 hu p43 p44)
   let p46:=fun hu=>k166 hu p45
   let p47:=fun hu=>k321 p30 hu
   let p48:=fun hu=>k265 hu p45
   let p49:=fun hu=>k170 p37 hu
   let p50:=nn (fun hu=>k35 p48 p49 hu)
   let p51:=fun hu=>k264 p50 hu
   let p52:=nn (fun hu=>k76 p47 hu p51)
   let p53:=fun hu=>k315 hu p52
   let p54:=fun hu=>k246 p34 hu
   let p55:=nn (fun hu=>k51 hu p53 p54)
   let p56:=fun hu=>k308 p55 hu
   let p57:=fun hu=>k412 hu p53 p51 p42
   let p58:=nn (fun hu=>k74 p56 hu p57)
   let p59:=fun hu=>k164 hu p58
   let p60:=nn (fun hu=>k14 p46 p59 hu)
   let p61:=fun hu=>k162 p60 hu
   let p62:=nn (fun hu=>k24 p28 hu p61)
   let p63:=fun hu=>k222 p62 hu
   let p64:=fun hu=>k360 hu p58
   let p65:=nn (fun hu=>k68 hu p64 p23)
   let p66:=fun hu=>k365 p65 hu
   let p67:=nn (fun hu=>k77 p66 p38 hu)
   let p68:=fun hu=>k273 hu p67
   k36 p31 p63 p68
  have k493:c 58 = 2 → False :=fun a0=>
   let p0:=fun hu=>k488 hu a0
   let p1:=nn (fun hu=>k487 p0 hu a0)
   let p2:=fun hu=>k492 hu a0
   let p3:=fun hu=>k421 hu p1 p2 a0
   let p4:=fun hu=>k453 hu a0
   let p5:=fun hu=>k468 hu p4
   let p6:=nn (fun hu=>k52 p5 hu p2)
   let p7:=fun hu=>k251 hu p6
   let p8:=nn (fun hu=>k485 hu a0)
   let p9:=fun hu=>k111 p8 hu
   let p10:=fun hu=>k426 hu a0
   let p11:=nn (fun hu=>k87 p9 p10 hu)
   let p12:=fun hu=>k261 hu p11
   k32 p3 p7 p12
  have k494:c 31 = 0 → c 45 ≠ 2 → c 46 ≠ 0 → c 21 ≠ 1 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k175 hu a0
   let p1:=fun hu=>k268 hu a0
   let p2:=nn (fun hu=>k36 p1 a3 hu)
   let p3:=fun hu=>k273 p2 hu
   let p4:=nn (fun hu=>k77 a2 hu p3)
   let p5:=fun hu=>k179 hu p4
   let p6:=fun hu=>k321 a0 hu
   let p7:=nn (fun hu=>k76 p6 hu a1)
   let p8:=fun hu=>k263 hu p7
   let p9:=nn (fun hu=>k35 a4 p8 hu)
   let p10:=fun hu=>k171 hu p9
   k15 p0 p5 p10
  have k495:c 31 = 1 → c 45 ≠ 2 → c 29 ≠ 1 → c 44 ≠ 0 → c 4 ≠ 2 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k248 hu a0
   let p1:=nn (fun hu=>k406 a0 a3 a2 a1 hu)
   let p2:=fun hu=>k205 p1 hu
   let p3:=nn (fun hu=>k29 hu p0 p2)
   let p4:=fun hu=>k133 hu p3
   let p5:=fun hu=>k208 p1 hu
   let p6:=nn (fun hu=>k64 a5 hu p5)
   let p7:=fun hu=>k140 hu p6
   k9 p4 p7 a4
  have k496:c 14 = 1 → c 39 ≠ 2 → c 14 ≠ 0 → c 49 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu a3
   let p1:=fun hu=>k356 hu a3
   let p2:=fun hu=>k161 hu a0
   let p3:=fun hu=>k405 hu p2 a1 a2
   let p4:=fun hu=>k166 hu a3
   let p5:=nn (fun hu=>k14 p4 p2 hu)
   let p6:=fun hu=>k165 p5 hu
   let p7:=nn (fun hu=>k74 p3 hu p6)
   let p8:=fun hu=>k351 hu p7
   let p9:=nn (fun hu=>k67 p1 p8 hu)
   let p10:=fun hu=>k355 p9 hu
   let p11:=fun hu=>k225 a0 hu
   let p12:=nn (fun hu=>k68 hu p11 a1)
   let p13:=fun hu=>k365 p12 hu
   let p14:=fun hu=>k222 a0 hu
   let p15:=fun hu=>k265 hu a3
   let p16:=fun hu=>k494 hu p10 p13 p14 p15
   let p17:=fun hu=>k309 hu p7
   let p18:=fun hu=>k362 p12 hu
   let p19:=fun hu=>k227 hu a3
   let p20:=fun hu=>k216 a0 hu
   let p21:=nn (fun hu=>k26 p19 p20 hu)
   let p22:=fun hu=>k132 hu p21
   let p23:=fun hu=>k495 hu p10 p17 p18 p22 p0
   let p24:=nn (fun hu=>k56 p16 p23 hu)
   let p25:=fun hu=>k270 hu p24
   let p26:=nn (fun hu=>k411 a0 hu p25 p19)
   let p27:=fun hu=>k140 p26 hu
   let p28:=fun hu=>k413 hu p24 p19 p4 a1 a2 p1
   let p29:=fun hu=>k249 hu p24
   let p30:=fun hu=>k409 hu p29 p18 p17
   let p31:=nn (fun hu=>k22 p28 p30 hu)
   let p32:=fun hu=>k208 p31 hu
   k64 p0 p27 p32
  have k497:c 18 = 0 → c 13 ≠ 2 → c 4 ≠ 1 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k22 p0 hu a1)
   let p2:=fun hu=>k207 p1 hu
   let p3:=fun hu=>k133 hu a0
   let p4:=nn (fun hu=>k9 p3 a2 hu)
   let p5:=fun hu=>k141 p4 hu
   k64 a3 p2 p5
  have k498:c 29 = 1 → c 44 ≠ 0 → c 31 ≠ 0 → c 4 ≠ 1 → c 21 ≠ 2 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k312 a0 hu
   let p1:=nn (fun hu=>k75 a1 p0 hu)
   let p2:=fun hu=>k211 hu p1
   let p3:=fun hu=>k497 hu p2 a3 a5
   let p4:=fun hu=>k245 hu a0
   let p5:=nn (fun hu=>k29 p3 p4 hu)
   let p6:=fun hu=>k249 p5 hu
   let p7:=fun hu=>k416 hu a3 p3 p6
   let p8:=nn (fun hu=>k36 p7 hu a4)
   let p9:=nn (fun hu=>k56 a2 hu p6)
   k269 p8 p9
  have k499:c 39 = 0 → c 31 ≠ 0 → c 14 = 2 → c 14 ≠ 0 → c 49 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=fun hu=>k227 hu a4
   let p2:=fun hu=>k217 a2 hu
   let p3:=nn (fun hu=>k26 p1 hu p2)
   let p4:=fun hu=>k131 hu p3
   let p5:=fun hu=>k223 a2 hu
   let p6:=fun hu=>k347 hu a4
   let p7:=fun hu=>k498 hu p0 a1 p4 p5 p6
   let p8:=fun hu=>k166 hu a4
   let p9:=fun hu=>k162 hu a2
   let p10:=nn (fun hu=>k14 p8 hu p9)
   let p11:=fun hu=>k164 p10 hu
   let p12:=fun hu=>k359 a0 hu
   let p13:=nn (fun hu=>k74 p12 p11 hu)
   let p14:=fun hu=>k356 hu a4
   let p15:=nn (fun hu=>k412 p13 p7 hu p14)
   let p16:=fun hu=>k323 hu p15
   let p17:=nn (fun hu=>k417 a0 p7 p11 p16 p1 p8 hu a3)
   let p18:=fun hu=>k265 hu a4
   let p19:=fun hu=>k264 hu p15
   let p20:=nn (fun hu=>k35 p18 hu p19)
   k170 p17 p20
  have k500:c 12 = 2 → c 41 ≠ 0 → c 34 ≠ 0 → c 1 ≠ 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=nn (fun hu=>k60 a2 hu p0)
   let p2:=fun hu=>k106 hu p1
   let p3:=nn (fun hu=>k4 hu p2 a3)
   let p4:=fun hu=>k102 p3 hu
   let p5:=fun hu=>k196 a0 hu
   let p6:=nn (fun hu=>k48 p4 hu p5)
   let p7:=fun hu=>k301 p6 hu
   let p8:=fun hu=>k111 p3 hu
   let p9:=nn (fun hu=>k87 p8 a4 hu)
   let p10:=fun hu=>k371 hu p9
   k71 a1 p7 p10
  have k501:c 26 = 1 → c 41 ≠ 0 → c 1 ≠ 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a2)
   let p2:=fun hu=>k111 p1 hu
   let p3:=fun hu=>k301 a0 hu
   let p4:=nn (fun hu=>k71 a1 p3 hu)
   let p5:=fun hu=>k371 p4 hu
   k87 p2 a3 p5
  have k502:c 42 = 1 → c 2 ≠ 2 → c 22 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k123 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a1)
   let p2:=fun hu=>k117 p1 hu
   let p3:=fun hu=>k398 hu
   let p4:=fun hu=>k280 hu a0
   let p5:=nn (fun hu=>k39 a2 p4 hu)
   let p6:=fun hu=>k238 hu p5
   k28 p2 p3 p6
  have k503:c 42 ≠ 1 → c 12 ≠ 2 → c 34 ≠ 0 → c 24 ≠ 2 → c 50 ≠ 1 → c 22 ≠ 0 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k466 a4 a0 a1 a2 a6 hu)
   let p1:=fun hu=>k145 p0 hu
   let p2:=nn (fun hu=>k44 p1 hu a3)
   let p3:=fun hu=>k275 hu p2
   let p4:=fun hu=>k148 p0 hu
   let p5:=nn (fun hu=>k72 p4 a0 hu)
   let p6:=fun hu=>k281 hu p5
   k39 a5 p3 p6
  have k504:c 41 ≠ 0 → c 34 ≠ 0 → c 1 ≠ 2 → c 24 ≠ 2 → c 55 ≠ 1 → c 50 ≠ 1 → c 22 ≠ 0 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k500 hu a0 a1 a2 a4
   let p1:=nn (fun hu=>k503 hu p0 a1 a3 a5 a6 a7)
   let p2:=fun hu=>k201 hu p1
   let p3:=nn (fun hu=>k20 hu p2 p0)
   let p4:=fun hu=>k194 p3 hu
   let p5:=fun hu=>k501 hu a0 a2 a4
   let p6:=nn (fun hu=>k502 p1 hu a6)
   let p7:=fun hu=>k121 p6 hu
   k48 p4 p5 p7
  have k505:c 19 = 1 → c 30 ≠ 0 → c 50 ≠ 1 → c 22 ≠ 0 → c 56 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k251 a0 hu
   let p2:=nn (fun hu=>k52 a1 p1 hu)
   let p3:=fun hu=>k320 p2 hu
   let p4:=fun hu=>k454 hu p3
   let p5:=fun hu=>k257 a0 hu
   let p6:=nn (fun hu=>k85 p4 p5 hu)
   let p7:=fun hu=>k377 hu p6
   let p8:=nn (fun hu=>k78 hu p0 p7)
   let p9:=fun hu=>k334 hu p8
   let p10:=fun hu=>k110 hu p6
   let p11:=fun hu=>k289 hu p2
   let p12:=fun hu=>k260 a0 hu
   let p13:=nn (fun hu=>k504 hu p9 p10 p11 p12 a2 a3 a4)
   let p14:=fun hu=>k372 p13 hu
   let p15:=fun hu=>k493 hu
   let p16:=nn (fun hu=>k92 p14 hu p15)
   let p17:=fun hu=>k390 hu p16
   let p18:=fun hu=>k369 p13 hu
   let p19:=nn (fun hu=>k87 p18 p12 hu)
   let p20:=fun hu=>k388 hu p19
   let p21:=nn (fun hu=>k84 hu p17 p20)
   let p22:=fun hu=>k331 hu p21
   let p23:=fun hu=>k402 hu
   let p24:=fun hu=>k384 hu p16
   let p25:=nn (fun hu=>k83 p23 p24 hu)
   let p26:=fun hu=>k330 hu p25
   k59 p22 a5 p26
  have k506:c 58 = 1 → c 53 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k390 hu a0
   let p1:=nn (fun hu=>k84 hu p0 a1)
   let p2:=fun hu=>k331 hu p1
   let p3:=fun hu=>k402 hu
   let p4:=fun hu=>k384 hu a0
   let p5:=nn (fun hu=>k83 p3 p4 hu)
   let p6:=fun hu=>k330 hu p5
   k59 p2 a2 p6
  have k507:c 34 = 0 → c 50 ≠ 1 → c 56 ≠ 2 → c 55 ≠ 1 → c 32 ≠ 1 → c 46 ≠ 1 → c 31 ≠ 0 → c 4 ≠ 1 → c 21 ≠ 2 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k334 a0 hu
   let p1:=fun hu=>k404 hu
   let p2:=nn (fun hu=>k78 p0 p1 hu)
   let p3:=fun hu=>k325 hu p2
   let p4:=nn (fun hu=>k56 a6 hu p3)
   let p5:=fun hu=>k176 hu p4
   let p6:=fun hu=>k269 hu p4
   let p7:=nn (fun hu=>k36 hu p6 a8)
   let p8:=fun hu=>k271 p7 hu
   let p9:=nn (fun hu=>k77 p8 a5 hu)
   let p10:=fun hu=>k180 hu p9
   let p11:=nn (fun hu=>k15 hu p5 p10)
   let p12:=fun hu=>k105 hu a0
   let p13:=fun hu=>k377 p2 hu
   let p14:=fun hu=>k442 hu p12 p13 a3
   let p15:=nn (fun hu=>k32 p14 hu a9)
   let p16:=nn (fun hu=>k416 p7 a7 hu p3)
   let p17:=fun hu=>k241 p16 hu
   let p18:=nn (fun hu=>k505 p15 hu a1 p17 a2 a4)
   k172 p11 p18
  have k508:c 22 ≠ 0 → c 34 ≠ 0 → c 50 ≠ 1 → c 35 = 2 → c 55 ≠ 1 → c 41 ≠ 0 → c 32 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k292 hu a3
   let p1:=fun hu=>k344 a3 hu
   let p2:=nn (fun hu=>k504 a5 a1 hu p0 a4 a2 a0 p1)
   let p3:=fun hu=>k5 hu p2
   let p4:=fun hu=>k110 p2 hu
   let p5:=fun hu=>k442 hu p3 p4 a4
   let p6:=nn (fun hu=>k32 p5 hu a7)
   let p7:=nn (fun hu=>k505 p6 hu a2 a0 p1 a6)
   let p8:=fun hu=>k287 hu p7
   let p9:=fun hu=>k54 p7 hu
   let p10:=fun hu=>k431 hu p8 p9
   let p11:=nn (fun hu=>k39 a0 hu p10)
   let p12:=nn (fun hu=>k444 a3 p5 hu p9)
   k275 p11 p12
  have k509:c 35 = 2 → c 55 ≠ 1 → c 41 ≠ 0 → c 32 ≠ 1 → c 46 ≠ 1 → c 31 ≠ 0 → c 4 ≠ 1 → c 21 ≠ 2 → c 19 ≠ 2 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k344 a0 hu
   let p1:=nn (fun hu=>k89 a9 hu p0)
   let p2:=fun hu=>k382 hu p1
   let p3:=fun hu=>k507 hu p2 p0 a1 a3 a4 a5 a6 a7 a8
   let p4:=nn (fun hu=>k508 hu p3 p2 a0 a1 a2 a3 a8)
   let p5:=fun hu=>k274 p4 hu
   let p6:=fun hu=>k292 hu a0
   let p7:=nn (fun hu=>k44 p5 hu p6)
   let p8:=fun hu=>k288 p7 hu
   let p9:=fun hu=>k277 p4 hu
   let p10:=fun hu=>k403 hu
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k318 hu p11
   let p13:=nn (fun hu=>k52 hu p8 p12)
   let p14:=fun hu=>k250 hu p13
   let p15:=nn (fun hu=>k468 p13 hu)
   let p16:=fun hu=>k393 hu p15
   let p17:=fun hu=>k436 hu p14 p16 a1
   let p18:=fun hu=>k152 hu p1
   let p19:=nn (fun hu=>k437 hu p17 p18 p4 p16)
   let p20:=fun hu=>k120 hu p19
   let p21:=fun hu=>k237 hu p4
   let p22:=fun hu=>k398 hu
   let p23:=nn (fun hu=>k28 p21 p22 hu)
   let p24:=fun hu=>k118 hu p23
   let p25:=nn (fun hu=>k6 hu p20 p24)
   let p26:=fun hu=>k114 p25 hu
   let p27:=fun hu=>k400 hu
   let p28:=fun hu=>k239 p23 hu
   let p29:=nn (fun hu=>k50 p27 hu p28)
   let p30:=fun hu=>k187 hu p29
   let p31:=fun hu=>k301 p19 hu
   let p32:=nn (fun hu=>k71 a2 p31 hu)
   let p33:=fun hu=>k190 hu p32
   k19 p26 p30 p33
  have k510:c 22 = 0 → c 5 ≠ 1 → c 30 ≠ 1 → c 19 ≠ 0 → c 55 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k277 a0 hu
   let p1:=fun hu=>k403 hu
   let p2:=nn (fun hu=>k63 p0 p1 hu)
   let p3:=fun hu=>k318 hu p2
   let p4:=nn (fun hu=>k52 hu a2 p3)
   let p5:=nn (fun hu=>k468 p4 hu)
   let p6:=fun hu=>k393 hu p5
   let p7:=fun hu=>k436 hu a3 p6 a4
   let p8:=nn (fun hu=>k437 hu p7 a1 a0 p6)
   let p9:=fun hu=>k120 hu p8
   let p10:=fun hu=>k237 hu a0
   let p11:=fun hu=>k398 hu
   let p12:=nn (fun hu=>k28 p10 p11 hu)
   let p13:=fun hu=>k118 hu p12
   let p14:=nn (fun hu=>k6 hu p9 p13)
   let p15:=fun hu=>k114 p14 hu
   let p16:=fun hu=>k400 hu
   let p17:=fun hu=>k239 p12 hu
   let p18:=nn (fun hu=>k50 p16 hu p17)
   let p19:=fun hu=>k187 hu p18
   let p20:=fun hu=>k301 p8 hu
   let p21:=nn (fun hu=>k71 a5 p20 hu)
   let p22:=fun hu=>k190 hu p21
   k19 p15 p19 p22
  have k511:c 30 = 0 → c 54 ≠ 1 → c 46 ≠ 1 → c 31 ≠ 0 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k468 a0 hu)
   let p1:=fun hu=>k393 hu p0
   let p2:=nn (fun hu=>k85 hu a1 p1)
   let p3:=fun hu=>k376 hu p2
   let p4:=fun hu=>k404 hu
   let p5:=nn (fun hu=>k78 p3 p4 hu)
   let p6:=fun hu=>k325 hu p5
   let p7:=nn (fun hu=>k56 a3 hu p6)
   let p8:=fun hu=>k269 hu p7
   let p9:=nn (fun hu=>k36 hu p8 a4)
   let p10:=fun hu=>k271 p9 hu
   let p11:=fun hu=>k172 hu a0
   let p12:=fun hu=>k176 hu p7
   let p13:=nn (fun hu=>k15 p11 p12 hu)
   let p14:=fun hu=>k180 p13 hu
   k77 p10 a2 p14
  have k512:c 56 ≠ 2 → c 18 ≠ 2 → c 30 ≠ 0 → c 19 = 1 → c 32 ≠ 1 → c 31 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k251 a3 hu
   let p1:=nn (fun hu=>k52 a2 p0 hu)
   let p2:=fun hu=>k174 hu p1
   let p3:=fun hu=>k463 hu a1 a5 a6 p2 a0 a4
   let p4:=nn (fun hu=>k505 a3 a2 p3 hu a0 a4)
   let p5:=fun hu=>k403 hu
   let p6:=fun hu=>k318 p1 hu
   let p7:=nn (fun hu=>k63 hu p5 p6)
   k277 p4 p7
  have k513:c 56 = 2 → c 31 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 0 → c 49 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k347 hu a4
   let p1:=fun hu=>k227 hu a4
   let p2:=fun hu=>k166 hu a4
   let p3:=fun hu=>k414 hu p0 p1 p2 a2 a3 a0
   let p4:=nn (fun hu=>k56 a1 hu p3)
   let p5:=fun hu=>k269 hu p4
   let p6:=fun hu=>k496 hu a2 a3 a4
   let p7:=nn (fun hu=>k24 a3 p6 hu)
   let p8:=fun hu=>k223 p7 hu
   let p9:=nn (fun hu=>k36 hu p5 p8)
   let p10:=fun hu=>k217 p7 hu
   let p11:=nn (fun hu=>k26 p1 hu p10)
   let p12:=fun hu=>k131 hu p11
   let p13:=fun hu=>k214 hu a0
   k420 p9 p12 p3 p0 p13
  have k514:c 19 = 1 → c 30 ≠ 0 → c 41 ≠ 0 → c 50 ≠ 1 → c 5 ≠ 1 → c 56 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k505 a0 a1 a3 hu a5 a6)
   let p1:=fun hu=>k251 a0 hu
   let p2:=fun hu=>k33 hu a0
   let p3:=fun hu=>k260 a0 hu
   k510 p0 a4 p1 p2 p3 a2
  have k515:c 35 = 2 → c 58 = 0 → c 32 ≠ 1 → c 46 ≠ 1 → c 31 ≠ 0 → c 4 ≠ 1 → c 21 ≠ 2 → c 19 ≠ 2 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k389 hu a1
   let p1:=fun hu=>k341 a0 hu
   let p2:=nn (fun hu=>k84 p0 hu p1)
   let p3:=fun hu=>k372 hu a1
   let p4:=nn (fun hu=>k509 a0 hu p3 a2 a3 a4 a5 a6 a7 a8)
   k387 p2 p4
  have k516:c 58 = 0 → c 56 ≠ 2 → c 32 ≠ 1 → c 46 ≠ 1 → c 31 ≠ 0 → c 4 ≠ 1 → c 21 ≠ 2 → c 19 ≠ 2 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k89 a8 hu a1)
   let p1:=fun hu=>k343 hu p0
   let p2:=fun hu=>k515 hu a0 a2 a3 a4 a5 a6 a7 a8
   let p3:=nn (fun hu=>k61 hu p1 p2)
   let p4:=fun hu=>k253 hu p3
   let p5:=nn (fun hu=>k32 p4 hu a7)
   let p6:=fun hu=>k257 p5 hu
   let p7:=fun hu=>k511 hu p6 a3 a4 a6
   let p8:=fun hu=>k372 hu a0
   let p9:=fun hu=>k382 hu p0
   let p10:=fun hu=>k152 hu p0
   k514 p5 p7 p8 p9 p10 a1 a2
  have k517:c 31 ≠ 0 → c 39 ≠ 2 → c 14 ≠ 0 → c 49 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k378 a3 hu
   let p1:=fun hu=>k513 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k89 p0 hu p1)
   let p3:=fun hu=>k343 hu p2
   let p4:=fun hu=>k496 hu a1 a2 a3
   let p5:=nn (fun hu=>k24 a2 p4 hu)
   let p6:=fun hu=>k499 hu a0 p5 a2 a3
   let p7:=nn (fun hu=>k68 p6 hu a1)
   let p8:=fun hu=>k327 hu p7
   let p9:=fun hu=>k366 p7 hu
   let p10:=fun hu=>k227 hu a3
   let p11:=fun hu=>k217 p5 hu
   let p12:=nn (fun hu=>k26 p10 hu p11)
   let p13:=fun hu=>k131 hu p12
   let p14:=fun hu=>k223 p5 hu
   let p15:=fun hu=>k220 p5 hu
   let p16:=fun hu=>k516 hu p1 p8 p9 a0 p13 p14 p15 p0
   let p17:=fun hu=>k493 hu
   let p18:=nn (fun hu=>k92 p16 hu p17)
   let p19:=nn (fun hu=>k506 p18 hu p8)
   let p20:=fun hu=>k341 hu p19
   let p21:=nn (fun hu=>k61 hu p3 p20)
   let p22:=fun hu=>k253 hu p21
   let p23:=nn (fun hu=>k32 p22 hu p15)
   let p24:=fun hu=>k382 hu p2
   let p25:=fun hu=>k398 hu
   let p26:=fun hu=>k400 hu
   let p27:=fun hu=>k304 hu p18
   let p28:=nn (fun hu=>k50 p26 p27 hu)
   let p29:=fun hu=>k239 hu p28
   let p30:=nn (fun hu=>k28 hu p25 p29)
   let p31:=fun hu=>k237 p30 hu
   let p32:=nn (fun hu=>k505 p23 hu p24 p31 p1 p8)
   let p33:=fun hu=>k257 p23 hu
   k511 p32 p33 p9 a0 p14
  have k518:c 5 = 0 → c 42 ≠ 1 → c 1 ≠ 0 → c 2 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k72 p0 a1 hu)
   let p2:=fun hu=>k124 hu p1
   let p3:=nn (fun hu=>k6 a3 hu p2)
   let p4:=fun hu=>k142 a0 hu
   let p5:=fun hu=>k202 hu p1
   let p6:=nn (fun hu=>k435 a2 p4 p5 hu a4)
   k120 p3 p6
  have k519:c 35 = 0 → c 17 = 0 → c 51 ≠ 1 → c 54 ≠ 2 → c 19 ≠ 2 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k237 a1 hu
   let p1:=fun hu=>k290 hu a0
   let p2:=fun hu=>k253 hu a0
   let p3:=nn (fun hu=>k32 p2 hu a4)
   let p4:=fun hu=>k257 p3 hu
   let p5:=nn (fun hu=>k85 hu p4 a3)
   let p6:=nn (fun hu=>k454 p5 hu)
   let p7:=fun hu=>k320 hu p6
   let p8:=fun hu=>k431 hu p1 p7
   let p9:=nn (fun hu=>k39 p0 hu p8)
   let p10:=fun hu=>k280 p9 hu
   let p11:=fun hu=>k260 p3 hu
   let p12:=fun hu=>k436 hu p2 a3 p11
   let p13:=fun hu=>k117 hu a1
   let p14:=fun hu=>k518 hu p10 p12 p13 a3
   let p15:=fun hu=>k275 p9 hu
   let p16:=nn (fun hu=>k44 p1 p15 hu)
   let p17:=fun hu=>k147 hu p16
   let p18:=nn (fun hu=>k10 p14 hu p17)
   let p19:=nn (fun hu=>k472 p18 a5 a2 hu)
   let p20:=nn (fun hu=>k429 p19 hu p12 a3)
   let p21:=fun hu=>k195 hu p20
   let p22:=fun hu=>k193 hu p19
   let p23:=nn (fun hu=>k20 hu p21 p22)
   let p24:=fun hu=>k200 p23 hu
   let p25:=fun hu=>k120 hu p20
   let p26:=nn (fun hu=>k6 p13 p25 hu)
   let p27:=fun hu=>k124 p26 hu
   k72 p24 p10 p27
  have k520:c 5 = 1 → c 58 = 1 → c 47 = 2 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k400 hu
   let p2:=fun hu=>k304 hu a1
   let p3:=nn (fun hu=>k50 p1 p2 hu)
   let p4:=fun hu=>k239 hu p3
   let p5:=nn (fun hu=>k28 hu p0 p4)
   let p6:=fun hu=>k117 hu p5
   let p7:=fun hu=>k396 hu
   let p8:=fun hu=>k182 hu a2
   let p9:=nn (fun hu=>k17 p7 hu p8)
   let p10:=fun hu=>k183 p9 hu
   let p11:=nn (fun hu=>k472 a0 a3 p10 hu)
   let p12:=fun hu=>k286 p11 hu
   let p13:=nn (fun hu=>k82 hu p10 p12)
   let p14:=fun hu=>k336 hu p13
   let p15:=fun hu=>k335 hu a2
   let p16:=nn (fun hu=>k60 p14 hu p15)
   let p17:=fun hu=>k198 hu p16
   let p18:=fun hu=>k193 hu p11
   let p19:=nn (fun hu=>k20 hu p17 p18)
   let p20:=fun hu=>k200 p19 hu
   let p21:=fun hu=>k149 a0 hu
   let p22:=nn (fun hu=>k72 p20 p21 hu)
   let p23:=fun hu=>k124 hu p22
   let p24:=nn (fun hu=>k6 p6 hu p23)
   let p25:=fun hu=>k115 p24 hu
   let p26:=fun hu=>k188 hu p3
   let p27:=nn (fun hu=>k19 hu p25 p26)
   let p28:=fun hu=>k189 p27 hu
   let p29:=fun hu=>k373 hu a1
   let p30:=fun hu=>k194 p19 hu
   let p31:=fun hu=>k120 p24 hu
   let p32:=nn (fun hu=>k48 p30 p31 hu)
   let p33:=fun hu=>k302 p32 hu
   k71 p28 p29 p33
  have k521:c 58 = 1 → c 32 ≠ 1 → c 47 = 2 → c 19 ≠ 2 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k400 hu
   let p2:=fun hu=>k304 hu a0
   let p3:=nn (fun hu=>k50 p1 p2 hu)
   let p4:=fun hu=>k239 hu p3
   let p5:=nn (fun hu=>k28 hu p0 p4)
   let p6:=fun hu=>k117 hu p5
   let p7:=fun hu=>k520 hu a0 a2 a4
   let p8:=fun hu=>k396 hu
   let p9:=fun hu=>k182 hu a2
   let p10:=nn (fun hu=>k17 p8 hu p9)
   let p11:=fun hu=>k183 p10 hu
   let p12:=fun hu=>k377 a2 hu
   let p13:=fun hu=>k519 hu p5 p11 p12 a3 a4
   let p14:=nn (fun hu=>k506 a0 hu a1)
   let p15:=fun hu=>k341 hu p14
   let p16:=nn (fun hu=>k61 p13 hu p15)
   let p17:=fun hu=>k343 p16 hu
   let p18:=nn (fun hu=>k89 a4 p17 hu)
   let p19:=fun hu=>k153 hu p18
   let p20:=nn (fun hu=>k10 hu p7 p19)
   let p21:=fun hu=>k148 p20 hu
   let p22:=fun hu=>k237 p5 hu
   let p23:=fun hu=>k145 p20 hu
   let p24:=fun hu=>k291 hu p16
   let p25:=nn (fun hu=>k44 p23 p24 hu)
   let p26:=fun hu=>k276 hu p25
   let p27:=nn (fun hu=>k39 p22 hu p26)
   let p28:=fun hu=>k280 p27 hu
   let p29:=nn (fun hu=>k72 p21 p28 hu)
   let p30:=fun hu=>k124 hu p29
   let p31:=nn (fun hu=>k6 p6 hu p30)
   let p32:=fun hu=>k115 p31 hu
   let p33:=fun hu=>k188 hu p3
   let p34:=nn (fun hu=>k19 hu p32 p33)
   let p35:=fun hu=>k189 p34 hu
   let p36:=fun hu=>k373 hu a0
   let p37:=nn (fun hu=>k518 p20 p28 hu p6 p12)
   let p38:=fun hu=>k102 p37 hu
   let p39:=fun hu=>k120 p31 hu
   let p40:=nn (fun hu=>k48 p38 p39 hu)
   let p41:=fun hu=>k302 p40 hu
   k71 p35 p36 p41
  have k522:c 24 ≠ 0 → c 30 ≠ 2 → c 24 ≠ 2 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k44 a0 hu a2)
   let p1:=fun hu=>k275 hu p0
   let p2:=fun hu=>k431 hu a0 a1
   k39 a3 p1 p2
  have k523:c 39 = 1 → c 31 = 0 → c 18 ≠ 2 → c 56 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 hu a1
   let p1:=nn (fun hu=>k29 p0 hu a2)
   let p2:=fun hu=>k245 p1 hu
   let p3:=fun hu=>k321 a1 hu
   let p4:=fun hu=>k460 hu a0 a3 a2
   let p5:=nn (fun hu=>k76 p3 p4 hu)
   let p6:=fun hu=>k316 hu p5
   let p7:=nn (fun hu=>k51 hu p2 p6)
   let p8:=fun hu=>k311 p7 hu
   let p9:=fun hu=>k363 a0 hu
   let p10:=fun hu=>k212 hu a3
   let p11:=fun hu=>k204 hu p1
   let p12:=nn (fun hu=>k22 p10 p11 hu)
   let p13:=fun hu=>k211 p12 hu
   k75 p8 p9 p13
  have k524:c 14 = 0 → c 7 ≠ 1 → c 37 ≠ 2 → c 4 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k14 p0 a1 hu)
   let p2:=fun hu=>k168 p1 hu
   let p3:=nn (fun hu=>k79 a4 hu p2)
   let p4:=fun hu=>k348 hu p3
   let p5:=nn (fun hu=>k64 hu p4 a2)
   let p6:=fun hu=>k139 hu p5
   let p7:=fun hu=>k215 a0 hu
   let p8:=fun hu=>k228 hu p3
   let p9:=nn (fun hu=>k26 p7 p8 hu)
   let p10:=fun hu=>k132 hu p9
   k9 p6 a3 p10
  have k525:c 14 = 1 → c 37 ≠ 2 → c 4 ≠ 1 → c 21 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=nn (fun hu=>k36 a3 p0 hu)
   let p2:=fun hu=>k138 hu p1
   let p3:=nn (fun hu=>k9 hu a2 p2)
   let p4:=fun hu=>k139 p3 hu
   let p5:=nn (fun hu=>k64 p4 hu a1)
   let p6:=fun hu=>k348 p5 hu
   let p7:=fun hu=>k130 p3 hu
   let p8:=fun hu=>k216 a0 hu
   let p9:=nn (fun hu=>k26 p7 p8 hu)
   let p10:=fun hu=>k229 p9 hu
   k79 a4 p6 p10
  have k526:c 31 = 0 → c 18 ≠ 2 → c 39 ≠ 0 → c 56 = 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k321 a0 hu
   let p1:=fun hu=>k212 hu a3
   let p2:=fun hu=>k247 hu a0
   let p3:=nn (fun hu=>k29 p2 hu a1)
   let p4:=fun hu=>k204 hu p3
   let p5:=nn (fun hu=>k22 p1 p4 hu)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k134 hu p3
   let p8:=fun hu=>k268 hu a0
   let p9:=fun hu=>k378 hu a3
   let p10:=fun hu=>k525 hu p6 p7 p8 p9
   let p11:=nn (fun hu=>k24 hu p10 a4)
   let p12:=nn (fun hu=>k524 p11 hu p6 p7 p9)
   let p13:=fun hu=>k164 p12 hu
   let p14:=fun hu=>k523 hu a0 a1 a3
   let p15:=nn (fun hu=>k68 a2 p14 hu)
   let p16:=fun hu=>k361 p15 hu
   let p17:=nn (fun hu=>k74 hu p13 p16)
   let p18:=fun hu=>k350 hu p17
   let p19:=fun hu=>k158 hu a3
   let p20:=fun hu=>k395 hu
   let p21:=nn (fun hu=>k13 p19 p20 hu)
   let p22:=fun hu=>k155 p21 hu
   let p23:=nn (fun hu=>k67 p18 hu p22)
   let p24:=fun hu=>k354 p23 hu
   let p25:=fun hu=>k308 hu p17
   let p26:=fun hu=>k245 p3 hu
   let p27:=nn (fun hu=>k51 p25 p26 hu)
   let p28:=fun hu=>k316 p27 hu
   k76 p0 p24 p28
  have k527:c 14 = 0 → c 29 ≠ 0 → c 4 ≠ 0 → c 45 ≠ 1 → c 21 ≠ 1 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k378 hu a5
   let p1:=fun hu=>k215 a0 hu
   let p2:=fun hu=>k221 a0 hu
   let p3:=nn (fun hu=>k36 p2 a4 hu)
   let p4:=fun hu=>k138 hu p3
   let p5:=nn (fun hu=>k9 a2 hu p4)
   let p6:=fun hu=>k131 p5 hu
   let p7:=nn (fun hu=>k26 p1 p6 hu)
   let p8:=fun hu=>k229 p7 hu
   let p9:=nn (fun hu=>k79 p0 hu p8)
   let p10:=fun hu=>k357 hu p9
   let p11:=fun hu=>k158 hu a5
   let p12:=fun hu=>k395 hu
   let p13:=nn (fun hu=>k13 p11 p12 hu)
   let p14:=fun hu=>k155 p13 hu
   let p15:=nn (fun hu=>k67 hu p10 p14)
   let p16:=fun hu=>k350 p15 hu
   let p17:=fun hu=>k160 hu a0
   let p18:=fun hu=>k167 hu p9
   let p19:=nn (fun hu=>k14 p17 p18 hu)
   let p20:=fun hu=>k165 p19 hu
   let p21:=nn (fun hu=>k74 p16 hu p20)
   let p22:=fun hu=>k309 hu p21
   let p23:=nn (fun hu=>k455 p9 hu a3 p14)
   let p24:=fun hu=>k262 p23 hu
   let p25:=nn (fun hu=>k76 p24 a3 hu)
   let p26:=fun hu=>k316 hu p25
   k51 a1 p22 p26
  have k528:c 43 = 1 → c 29 ≠ 0 → c 45 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k351 hu a0
   let p1:=nn (fun hu=>k67 hu p0 a3)
   let p2:=fun hu=>k353 p1 hu
   let p3:=fun hu=>k309 hu a0
   let p4:=nn (fun hu=>k51 a1 p3 hu)
   let p5:=fun hu=>k316 p4 hu
   k76 p2 a2 p5
  have k529:c 18 ≠ 2 → c 39 ≠ 0 → c 56 = 0 → c 14 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k378 hu a2
   let p1:=fun hu=>k526 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k56 p1 hu a4)
   let p3:=fun hu=>k248 hu p2
   let p4:=nn (fun hu=>k29 hu p3 a0)
   let p5:=fun hu=>k244 p4 hu
   let p6:=fun hu=>k322 p2 hu
   let p7:=fun hu=>k158 hu a2
   let p8:=fun hu=>k395 hu
   let p9:=nn (fun hu=>k13 p7 p8 hu)
   let p10:=fun hu=>k155 p9 hu
   let p11:=fun hu=>k528 hu p5 p6 p10
   let p12:=fun hu=>k133 hu p4
   let p13:=fun hu=>k269 hu p2
   let p14:=fun hu=>k527 hu p5 p12 p6 p13 a2
   let p15:=nn (fun hu=>k24 p14 hu a3)
   let p16:=fun hu=>k225 p15 hu
   let p17:=nn (fun hu=>k68 a1 p16 hu)
   let p18:=fun hu=>k361 p17 hu
   let p19:=nn (fun hu=>k74 hu p11 p18)
   let p20:=fun hu=>k350 hu p19
   let p21:=nn (fun hu=>k67 p20 hu p10)
   let p22:=fun hu=>k357 p21 hu
   let p23:=fun hu=>k163 hu p19
   let p24:=fun hu=>k161 hu p15
   let p25:=nn (fun hu=>k14 p23 p24 hu)
   let p26:=fun hu=>k168 p25 hu
   k79 p0 p22 p26
  have k530:c 49 = 1 → c 43 ≠ 1 → c 38 ≠ 2 → c 39 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k167 hu a0
   let p1:=fun hu=>k357 hu a0
   let p2:=nn (fun hu=>k67 hu p1 a2)
   let p3:=fun hu=>k350 p2 hu
   let p4:=nn (fun hu=>k74 p3 a1 hu)
   let p5:=fun hu=>k165 hu p4
   let p6:=nn (fun hu=>k14 hu p0 p5)
   let p7:=fun hu=>k160 p6 hu
   let p8:=fun hu=>k361 hu p4
   let p9:=nn (fun hu=>k68 a3 hu p8)
   let p10:=fun hu=>k225 hu p9
   k24 p7 p10 a4
  have k531:c 43 ≠ 1 → c 37 ≠ 1 → c 4 ≠ 2 → c 38 ≠ 2 → c 39 ≠ 0 → c 49 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k530 hu a0 a3 a4 a6
   let p1:=nn (fun hu=>k79 a5 p0 hu)
   let p2:=fun hu=>k349 hu p1
   let p3:=nn (fun hu=>k64 hu a1 p2)
   let p4:=fun hu=>k139 hu p3
   let p5:=nn (fun hu=>k9 p4 hu a2)
   let p6:=fun hu=>k131 p5 hu
   let p7:=fun hu=>k229 hu p1
   let p8:=nn (fun hu=>k26 hu p6 p7)
   let p9:=fun hu=>k215 hu p8
   let p10:=nn (fun hu=>k24 p9 hu a6)
   let p11:=fun hu=>k161 hu p10
   let p12:=fun hu=>k168 hu p1
   let p13:=nn (fun hu=>k14 hu p11 p12)
   let p14:=fun hu=>k163 p13 hu
   let p15:=fun hu=>k225 p10 hu
   let p16:=nn (fun hu=>k68 a4 p15 hu)
   let p17:=fun hu=>k361 p16 hu
   k74 p14 a0 p17
  have k532:c 35 = 1 → c 14 ≠ 2 → c 43 = 1 → c 53 ≠ 0 → c 56 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k309 hu a2
   let p1:=fun hu=>k402 hu
   let p2:=fun hu=>k343 a0 hu
   let p3:=nn (fun hu=>k89 hu p2 a4)
   let p4:=fun hu=>k158 hu p3
   let p5:=fun hu=>k395 hu
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k157 p6 hu
   let p8:=nn (fun hu=>k83 p1 hu p7)
   let p9:=fun hu=>k329 hu p8
   let p10:=fun hu=>k340 a0 hu
   let p11:=nn (fun hu=>k84 a3 p10 hu)
   let p12:=fun hu=>k333 hu p11
   let p13:=nn (fun hu=>k59 hu p9 p12)
   let p14:=fun hu=>k326 p13 hu
   let p15:=nn (fun hu=>k529 hu p14 p3 a1 a5)
   let p16:=fun hu=>k246 p15 hu
   let p17:=nn (fun hu=>k51 hu p0 p16)
   let p18:=fun hu=>k311 p17 hu
   let p19:=fun hu=>k212 hu p3
   let p20:=fun hu=>k205 hu p15
   let p21:=nn (fun hu=>k22 p19 hu p20)
   let p22:=fun hu=>k210 p21 hu
   let p23:=fun hu=>k360 hu a2
   let p24:=nn (fun hu=>k68 p14 p23 hu)
   let p25:=fun hu=>k364 p24 hu
   k75 p18 p22 p25
  have k533:c 19 = 2 → c 35 ≠ 1 → c 24 ≠ 2 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k252 a0 hu
   let p1:=nn (fun hu=>k522 hu p0 a2 a3)
   let p2:=fun hu=>k255 a0 hu
   let p3:=nn (fun hu=>k61 hu a1 p2)
   k290 p1 p3
  have k534:c 19 = 1 → c 24 ≠ 2 → c 22 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=nn (fun hu=>k85 hu p0 a3)
   let p2:=nn (fun hu=>k454 p1 hu)
   let p3:=fun hu=>k320 hu p2
   let p4:=nn (fun hu=>k522 hu p3 a1 a2)
   let p5:=fun hu=>k251 a0 hu
   let p6:=nn (fun hu=>k52 hu p5 p3)
   k287 p4 p6
  have k535:c 14 ≠ 2 → c 35 = 1 → c 31 ≠ 2 → c 53 ≠ 0 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k343 a1 hu
   let p1:=nn (fun hu=>k89 hu p0 a4)
   let p2:=fun hu=>k212 hu p1
   let p3:=fun hu=>k402 hu
   let p4:=fun hu=>k158 hu p1
   let p5:=fun hu=>k395 hu
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k157 p6 hu
   let p8:=nn (fun hu=>k83 p3 hu p7)
   let p9:=fun hu=>k329 hu p8
   let p10:=fun hu=>k340 a1 hu
   let p11:=nn (fun hu=>k84 a3 p10 hu)
   let p12:=fun hu=>k333 hu p11
   let p13:=nn (fun hu=>k59 hu p9 p12)
   let p14:=fun hu=>k326 p13 hu
   let p15:=nn (fun hu=>k529 hu p14 p1 a0 a2)
   let p16:=fun hu=>k205 hu p15
   let p17:=nn (fun hu=>k22 p2 hu p16)
   let p18:=fun hu=>k532 a1 a0 hu a3 a4 a2
   let p19:=fun hu=>k135 hu p15
   let p20:=fun hu=>k155 p6 hu
   let p21:=fun hu=>k378 hu p1
   let p22:=nn (fun hu=>k531 p18 hu p19 p20 p14 p21 a0)
   k207 p17 p22
  have k536:c 49 = 2 → c 37 ≠ 0 → c 18 ≠ 0 → c 46 ≠ 0 → c 21 ≠ 2 → c 16 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k349 hu a0
   let p1:=nn (fun hu=>k64 a1 hu p0)
   let p2:=fun hu=>k140 hu p1
   let p3:=fun hu=>k416 hu p2 a2 a6
   let p4:=nn (fun hu=>k36 p3 hu a4)
   let p5:=fun hu=>k272 p4 hu
   let p6:=nn (fun hu=>k77 a3 p5 hu)
   let p7:=fun hu=>k236 hu p6
   let p8:=nn (fun hu=>k27 hu a5 p7)
   let p9:=fun hu=>k96 hu p8
   let p10:=fun hu=>k269 p4 hu
   let p11:=nn (fun hu=>k56 hu p10 a6)
   let p12:=fun hu=>k175 hu p11
   let p13:=fun hu=>k180 hu p6
   let p14:=nn (fun hu=>k15 p12 hu p13)
   let p15:=fun hu=>k94 hu p14
   let p16:=fun hu=>k101 hu a0
   k2 p9 p15 p16
  have k537:c 49 = 0 → c 45 ≠ 1 → c 46 ≠ 0 → c 39 ≠ 2 → c 21 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k517 hu a3 a5 a0)
   let p1:=fun hu=>k175 hu p0
   let p2:=fun hu=>k265 hu a0
   let p3:=fun hu=>k321 p0 hu
   let p4:=nn (fun hu=>k76 p3 a1 hu)
   let p5:=fun hu=>k264 hu p4
   let p6:=nn (fun hu=>k35 p2 hu p5)
   let p7:=fun hu=>k170 hu p6
   let p8:=fun hu=>k268 hu p0
   let p9:=nn (fun hu=>k36 p8 hu a4)
   let p10:=fun hu=>k272 p9 hu
   let p11:=nn (fun hu=>k77 a2 p10 hu)
   let p12:=fun hu=>k180 hu p11
   k15 p1 p7 p12
  have k538:c 21 = 1 → c 0 ≠ 2 → c 46 ≠ 0 → c 16 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=nn (fun hu=>k77 a2 p0 hu)
   let p2:=fun hu=>k236 hu p1
   let p3:=nn (fun hu=>k27 hu a3 p2)
   let p4:=fun hu=>k96 hu p3
   let p5:=fun hu=>k269 a0 hu
   let p6:=nn (fun hu=>k56 hu p5 a4)
   let p7:=fun hu=>k175 hu p6
   let p8:=fun hu=>k180 hu p1
   let p9:=nn (fun hu=>k15 p7 hu p8)
   let p10:=fun hu=>k94 hu p9
   k2 p4 p10 a1
  have k539:c 31 = 2 → c 45 ≠ 1 → c 49 = 2 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 a3 hu
   let p1:=fun hu=>k323 a0 hu
   let p2:=nn (fun hu=>k76 hu a1 p1)
   let p3:=fun hu=>k314 hu p2
   let p4:=fun hu=>k358 hu a2
   let p5:=fun hu=>k528 hu p3 a1 p4
   let p6:=nn (fun hu=>k74 p0 p5 hu)
   let p7:=fun hu=>k353 hu p2
   let p8:=nn (fun hu=>k412 p6 hu p1 p7)
   let p9:=fun hu=>k245 hu p8
   let p10:=fun hu=>k249 hu a0
   let p11:=nn (fun hu=>k29 hu p9 p10)
   let p12:=fun hu=>k241 p11 hu
   let p13:=fun hu=>k404 hu
   let p14:=fun hu=>k325 a0 hu
   let p15:=nn (fun hu=>k78 hu p13 p14)
   let p16:=fun hu=>k334 hu p15
   let p17:=fun hu=>k399 hu
   let p18:=fun hu=>k326 hu a3
   let p19:=fun hu=>k402 hu
   let p20:=fun hu=>k203 hu p11
   let p21:=fun hu=>k362 a3 hu
   let p22:=fun hu=>k312 p8 hu
   let p23:=nn (fun hu=>k75 p21 p22 hu)
   let p24:=fun hu=>k211 hu p23
   let p25:=nn (fun hu=>k22 p20 hu p24)
   let p26:=fun hu=>k213 p25 hu
   let p27:=fun hu=>k380 a2 hu
   let p28:=nn (fun hu=>k89 hu p26 p27)
   let p29:=fun hu=>k158 hu p28
   let p30:=fun hu=>k395 hu
   let p31:=nn (fun hu=>k13 p29 p30 hu)
   let p32:=fun hu=>k157 p31 hu
   let p33:=nn (fun hu=>k83 p19 hu p32)
   let p34:=fun hu=>k329 hu p33
   let p35:=nn (fun hu=>k59 p18 p34 hu)
   let p36:=fun hu=>k295 hu p35
   let p37:=nn (fun hu=>k47 p17 hu p36)
   let p38:=fun hu=>k296 p37 hu
   let p39:=fun hu=>k342 hu p28
   let p40:=fun hu=>k384 p33 hu
   let p41:=fun hu=>k493 hu
   let p42:=nn (fun hu=>k92 hu p40 p41)
   let p43:=fun hu=>k389 hu p42
   let p44:=fun hu=>k333 p35 hu
   let p45:=nn (fun hu=>k84 p43 hu p44)
   let p46:=fun hu=>k340 hu p45
   let p47:=nn (fun hu=>k61 p39 p46 hu)
   let p48:=fun hu=>k298 p37 hu
   let p49:=fun hu=>k372 hu p42
   let p50:=fun hu=>k255 hu p47
   k508 p12 p16 p38 p47 p48 p49 p34 p50
  have k540:c 50 ≠ 1 → c 30 ≠ 0 → c 22 ≠ 0 → c 35 = 2 → c 55 ≠ 1 → c 41 ≠ 0 → c 32 ≠ 1 → c 56 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k255 hu a3
   let p1:=nn (fun hu=>k508 a2 hu a0 a3 a4 a5 a6 p0)
   let p2:=fun hu=>k334 p1 hu
   let p3:=fun hu=>k404 hu
   let p4:=nn (fun hu=>k78 p2 p3 hu)
   let p5:=fun hu=>k505 hu a1 a0 a2 a7 a6
   let p6:=nn (fun hu=>k32 hu p5 p0)
   let p7:=fun hu=>k105 hu p1
   let p8:=nn (fun hu=>k442 p6 p7 hu a4)
   k377 p4 p8
  have k541:c 22 ≠ 0 → c 35 = 2 → c 55 ≠ 1 → c 13 = 1 → c 18 = 2 → c 32 ≠ 1 → c 49 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k207 a3 hu
   let p1:=fun hu=>k349 hu a6
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k139 hu p2
   let p4:=fun hu=>k135 hu a4
   let p5:=nn (fun hu=>k9 p3 hu p4)
   let p6:=fun hu=>k137 p5 hu
   let p7:=fun hu=>k131 p5 hu
   let p8:=fun hu=>k229 hu a6
   let p9:=nn (fun hu=>k26 hu p7 p8)
   let p10:=fun hu=>k215 hu p9
   let p11:=fun hu=>k399 hu
   let p12:=fun hu=>k243 a4 hu
   let p13:=nn (fun hu=>k39 a0 hu p12)
   let p14:=fun hu=>k275 p13 hu
   let p15:=fun hu=>k292 hu a1
   let p16:=nn (fun hu=>k44 hu p14 p15)
   let p17:=fun hu=>k287 p16 hu
   let p18:=fun hu=>k341 a1 hu
   let p19:=fun hu=>k506 hu p18 a5
   let p20:=fun hu=>k493 hu
   let p21:=nn (fun hu=>k92 hu p19 p20)
   let p22:=fun hu=>k372 hu p21
   let p23:=fun hu=>k344 a1 hu
   let p24:=nn (fun hu=>k540 hu p17 a0 a1 a2 p22 a5 p23)
   let p25:=fun hu=>k296 hu p24
   let p26:=nn (fun hu=>k47 p11 p25 hu)
   let p27:=fun hu=>k299 p26 hu
   let p28:=nn (fun hu=>k87 hu a2 p27)
   let p29:=fun hu=>k259 hu p28
   let p30:=fun hu=>k255 hu a1
   let p31:=nn (fun hu=>k32 p29 hu p30)
   let p32:=fun hu=>k219 hu p31
   let p33:=nn (fun hu=>k24 p10 p32 hu)
   let p34:=fun hu=>k223 p33 hu
   let p35:=nn (fun hu=>k36 hu p6 p34)
   let p36:=fun hu=>k268 p35 hu
   let p37:=fun hu=>k249 a4 hu
   let p38:=nn (fun hu=>k56 p36 hu p37)
   let p39:=fun hu=>k176 hu p38
   let p40:=nn (fun hu=>k444 a1 p29 p14 hu)
   let p41:=fun hu=>k174 hu p40
   let p42:=nn (fun hu=>k15 hu p39 p41)
   let p43:=fun hu=>k93 hu p42
   let p44:=fun hu=>k295 p26 hu
   let p45:=nn (fun hu=>k59 hu a5 p44)
   let p46:=fun hu=>k230 hu p45
   let p47:=fun hu=>k271 p35 hu
   let p48:=fun hu=>k326 p45 hu
   let p49:=fun hu=>k457 hu p34 p48 p32
   let p50:=nn (fun hu=>k77 p47 p49 hu)
   let p51:=fun hu=>k236 hu p50
   let p52:=nn (fun hu=>k27 p46 hu p51)
   let p53:=fun hu=>k97 hu p52
   let p54:=fun hu=>k101 hu a6
   k2 p43 p53 p54
  have k542:c 35 = 2 → c 55 ≠ 1 → c 13 = 1 → c 18 = 2 → c 32 ≠ 1 → c 49 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k541 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k274 p0 hu
   let p2:=fun hu=>k292 hu a0
   let p3:=nn (fun hu=>k44 p1 hu p2)
   let p4:=fun hu=>k146 hu p3
   let p5:=fun hu=>k288 p3 hu
   let p6:=fun hu=>k341 a0 hu
   let p7:=fun hu=>k506 hu p6 a4
   let p8:=fun hu=>k493 hu
   let p9:=nn (fun hu=>k92 hu p7 p8)
   let p10:=fun hu=>k372 hu p9
   let p11:=nn (fun hu=>k510 p0 p4 p5 hu a1 p10)
   let p12:=fun hu=>k277 p0 hu
   let p13:=fun hu=>k403 hu
   let p14:=nn (fun hu=>k63 p12 p13 hu)
   let p15:=fun hu=>k318 hu p14
   let p16:=nn (fun hu=>k52 hu p5 p15)
   k250 p11 p16
  have k543:c 55 ≠ 1 → c 13 = 1 → c 18 = 2 → c 32 ≠ 1 → c 49 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k213 a1 hu
   let p1:=fun hu=>k380 a4 hu
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k342 hu p2
   let p4:=fun hu=>k542 hu a0 a1 a2 a3 a4
   let p5:=nn (fun hu=>k61 p3 hu p4)
   let p6:=fun hu=>k254 hu p5
   let p7:=fun hu=>k249 a2 hu
   let p8:=fun hu=>k402 hu
   let p9:=fun hu=>k158 hu p2
   let p10:=fun hu=>k395 hu
   let p11:=nn (fun hu=>k13 p9 p10 hu)
   let p12:=fun hu=>k157 p11 hu
   let p13:=nn (fun hu=>k83 p8 hu p12)
   let p14:=fun hu=>k384 p13 hu
   let p15:=fun hu=>k493 hu
   let p16:=nn (fun hu=>k92 hu p14 p15)
   let p17:=fun hu=>k389 hu p16
   let p18:=nn (fun hu=>k535 hu p5 p7 p17 p1)
   let p19:=fun hu=>k220 p18 hu
   let p20:=nn (fun hu=>k32 hu p6 p19)
   let p21:=fun hu=>k340 p5 hu
   let p22:=nn (fun hu=>k84 p17 p21 hu)
   let p23:=fun hu=>k388 p22 hu
   let p24:=nn (fun hu=>k87 hu a0 p23)
   k259 p20 p24
  have k544:c 13 = 1 → c 18 = 2 → c 32 ≠ 1 → c 49 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=fun hu=>k349 hu a3
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k139 hu p2
   let p4:=fun hu=>k135 hu a1
   let p5:=nn (fun hu=>k9 p3 hu p4)
   let p6:=fun hu=>k137 p5 hu
   let p7:=fun hu=>k213 a0 hu
   let p8:=fun hu=>k380 a3 hu
   let p9:=nn (fun hu=>k89 hu p7 p8)
   let p10:=fun hu=>k342 hu p9
   let p11:=fun hu=>k399 hu
   let p12:=nn (fun hu=>k543 hu a0 a1 a2 a3)
   let p13:=fun hu=>k298 hu p12
   let p14:=nn (fun hu=>k47 p11 p13 hu)
   let p15:=fun hu=>k295 p14 hu
   let p16:=nn (fun hu=>k59 hu a2 p15)
   let p17:=fun hu=>k331 p16 hu
   let p18:=fun hu=>k387 hu p12
   let p19:=nn (fun hu=>k84 p17 p18 hu)
   let p20:=fun hu=>k341 hu p19
   let p21:=nn (fun hu=>k61 p10 hu p20)
   let p22:=fun hu=>k249 a1 hu
   let p23:=nn (fun hu=>k535 hu p21 p22 p17 p8)
   let p24:=fun hu=>k223 p23 hu
   let p25:=nn (fun hu=>k36 hu p6 p24)
   let p26:=fun hu=>k268 p25 hu
   let p27:=nn (fun hu=>k56 p26 hu p22)
   let p28:=fun hu=>k176 hu p27
   let p29:=fun hu=>k271 p25 hu
   let p30:=fun hu=>k326 p16 hu
   let p31:=fun hu=>k25 hu p23
   let p32:=fun hu=>k457 hu p24 p30 p31
   let p33:=nn (fun hu=>k77 p29 p32 hu)
   let p34:=fun hu=>k180 hu p33
   let p35:=nn (fun hu=>k15 hu p28 p34)
   let p36:=fun hu=>k93 hu p35
   let p37:=fun hu=>k230 hu p16
   let p38:=fun hu=>k236 hu p33
   let p39:=nn (fun hu=>k27 p37 hu p38)
   let p40:=fun hu=>k97 hu p39
   let p41:=fun hu=>k101 hu a3
   k2 p36 p40 p41
  have k545:c 44 = 1 → c 43 ≠ 1 → c 29 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k312 hu a0
   let p1:=nn (fun hu=>k51 hu p0 a2)
   let p2:=fun hu=>k308 p1 hu
   let p3:=fun hu=>k363 hu a0
   let p4:=nn (fun hu=>k68 a3 p3 hu)
   let p5:=fun hu=>k361 p4 hu
   k74 p2 a1 p5
  have k546:c 22 = 0 → c 41 = 2 → c 5 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k237 hu a0
   let p2:=fun hu=>k398 hu
   let p3:=nn (fun hu=>k28 p1 p2 hu)
   let p4:=fun hu=>k239 p3 hu
   let p5:=nn (fun hu=>k50 p0 hu p4)
   let p6:=fun hu=>k187 hu p5
   let p7:=fun hu=>k190 hu a1
   let p8:=nn (fun hu=>k19 hu p6 p7)
   let p9:=fun hu=>k114 hu p8
   let p10:=fun hu=>k118 hu p3
   let p11:=nn (fun hu=>k6 p9 hu p10)
   let p12:=fun hu=>k120 p11 hu
   let p13:=fun hu=>k434 hu p12 a2 a0 a3
   let p14:=fun hu=>k302 hu a1
   k48 p13 p12 p14
  have k547:c 26 ≠ 1 → c 12 ≠ 2 → c 26 ≠ 2 → c 23 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k48 hu a0 a2)
   let p1:=fun hu=>k102 hu p0
   k435 p1 a3 a1 a0 a4
  have k548:c 41 = 2 → c 23 ≠ 0 → c 5 ≠ 1 → c 54 ≠ 2 → c 30 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k546 hu a0 a2 a3
   let p2:=nn (fun hu=>k522 a5 a4 hu p1)
   let p3:=fun hu=>k147 hu p2
   let p4:=nn (fun hu=>k10 hu a2 p3)
   let p5:=fun hu=>k148 p4 hu
   let p6:=fun hu=>k431 hu a5 a4
   let p7:=nn (fun hu=>k39 p1 hu p6)
   let p8:=fun hu=>k280 p7 hu
   let p9:=nn (fun hu=>k72 p5 p8 hu)
   let p10:=fun hu=>k202 hu p9
   let p11:=fun hu=>k302 hu a0
   let p12:=nn (fun hu=>k547 hu p10 p11 a1 a3)
   let p13:=fun hu=>k120 hu p12
   let p14:=fun hu=>k124 hu p9
   let p15:=nn (fun hu=>k6 hu p13 p14)
   let p16:=fun hu=>k114 p15 hu
   let p17:=fun hu=>k190 hu a0
   let p18:=nn (fun hu=>k19 p16 hu p17)
   let p19:=fun hu=>k187 p18 hu
   let p20:=fun hu=>k117 p15 hu
   let p21:=fun hu=>k398 hu
   let p22:=nn (fun hu=>k28 p20 p21 hu)
   let p23:=fun hu=>k239 p22 hu
   k50 p0 p19 p23
  have k549:c 35 = 0 → c 55 = 1 → c 56 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k342 a0 hu
   let p1:=nn (fun hu=>k89 p0 hu a2)
   let p2:=fun hu=>k152 hu p1
   let p3:=fun hu=>k290 hu a0
   let p4:=fun hu=>k253 hu a0
   let p5:=fun hu=>k260 hu a1
   let p6:=nn (fun hu=>k32 p4 p5 hu)
   let p7:=fun hu=>k252 p6 hu
   let p8:=fun hu=>k398 hu
   let p9:=fun hu=>k400 hu
   let p10:=fun hu=>k370 hu a1
   let p11:=fun hu=>k382 hu p1
   let p12:=fun hu=>k399 hu
   let p13:=fun hu=>k298 hu a1
   let p14:=nn (fun hu=>k47 p12 p13 hu)
   let p15:=fun hu=>k297 p14 hu
   let p16:=nn (fun hu=>k81 hu p11 p15)
   let p17:=fun hu=>k282 hu p16
   let p18:=fun hu=>k258 p6 hu
   let p19:=fun hu=>k548 hu p17 p2 p18 p7 p3
   let p20:=nn (fun hu=>k71 hu p10 p19)
   let p21:=fun hu=>k372 p20 hu
   let p22:=fun hu=>k426 a1 hu
   let p23:=nn (fun hu=>k92 p21 hu p22)
   let p24:=fun hu=>k304 hu p23
   let p25:=nn (fun hu=>k50 p9 p24 hu)
   let p26:=fun hu=>k239 hu p25
   let p27:=nn (fun hu=>k28 hu p8 p26)
   let p28:=fun hu=>k237 p27 hu
   let p29:=nn (fun hu=>k522 p3 p7 hu p28)
   let p30:=fun hu=>k147 hu p29
   let p31:=nn (fun hu=>k10 hu p2 p30)
   let p32:=fun hu=>k431 hu p3 p7
   let p33:=nn (fun hu=>k39 p28 hu p32)
   let p34:=fun hu=>k280 p33 hu
   let p35:=fun hu=>k117 hu p27
   let p36:=fun hu=>k189 hu p20
   let p37:=fun hu=>k188 hu p25
   let p38:=nn (fun hu=>k19 p36 hu p37)
   let p39:=fun hu=>k115 hu p38
   let p40:=nn (fun hu=>k6 p35 p39 hu)
   let p41:=fun hu=>k124 p40 hu
   let p42:=nn (fun hu=>k72 hu p34 p41)
   k148 p31 p42
  have k550:c 49 = 2 → c 29 ≠ 0 → c 20 ≠ 0 → c 39 ≠ 0 → c 16 ≠ 0 → c 45 ≠ 2 → c 21 ≠ 2 → c 8 ≠ 2 → c 38 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k267 hu a0
   let p1:=nn (fun hu=>k35 a2 hu p0)
   let p2:=fun hu=>k263 p1 hu
   let p3:=nn (fun hu=>k462 p2 hu a5 a8 a4 a9 a7)
   let p4:=nn (fun hu=>k457 p3 a6 a3 hu)
   let p5:=fun hu=>k161 hu p4
   let p6:=fun hu=>k168 hu a0
   let p7:=nn (fun hu=>k14 hu p5 p6)
   let p8:=fun hu=>k528 hu a1 p2 a8
   let p9:=fun hu=>k366 hu p3
   let p10:=nn (fun hu=>k68 a3 p9 hu)
   let p11:=fun hu=>k361 p10 hu
   let p12:=nn (fun hu=>k74 hu p8 p11)
   k163 p7 p12
  have k551:c 49 = 1 → c 46 ≠ 0 → c 20 ≠ 0 → c 0 ≠ 0 → c 39 ≠ 0 → c 16 ≠ 0 → c 18 ≠ 2 → c 56 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k100 hu a0
   let p1:=nn (fun hu=>k2 a3 p0 hu)
   let p2:=fun hu=>k98 p1 hu
   let p3:=nn (fun hu=>k27 a5 hu p2)
   let p4:=fun hu=>k235 p3 hu
   let p5:=fun hu=>k158 hu a7
   let p6:=fun hu=>k395 hu
   let p7:=nn (fun hu=>k13 p5 p6 hu)
   let p8:=fun hu=>k155 p7 hu
   let p9:=nn (fun hu=>k455 a0 a2 hu p8)
   let p10:=fun hu=>k460 p9 hu a7 a6
   let p11:=nn (fun hu=>k68 a4 p10 hu)
   let p12:=fun hu=>k367 p11 hu
   k77 a1 p4 p12
  have k552:c 5 ≠ 1 → c 22 ≠ 0 → c 56 ≠ 1 → c 50 ≠ 0 → c 23 ≠ 0 → c 41 = 2 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k258 a6 hu
   let p1:=fun hu=>k252 a6 hu
   let p2:=nn (fun hu=>k548 a5 a4 a0 p0 p1 hu)
   let p3:=fun hu=>k145 hu p2
   let p4:=nn (fun hu=>k10 p3 a0 hu)
   let p5:=fun hu=>k153 p4 hu
   let p6:=nn (fun hu=>k89 hu a2 p5)
   let p7:=fun hu=>k378 hu p6
   let p8:=fun hu=>k287 p2 hu
   let p9:=nn (fun hu=>k52 p8 hu p1)
   let p10:=fun hu=>k173 hu p9
   let p11:=fun hu=>k220 hu a6
   let p12:=fun hu=>k46 p2 hu
   let p13:=nn (fun hu=>k533 a6 hu p12 a1)
   let p14:=fun hu=>k399 hu
   let p15:=fun hu=>k144 p4 hu
   let p16:=nn (fun hu=>k42 a4 hu p15)
   let p17:=fun hu=>k283 p16 hu
   let p18:=nn (fun hu=>k81 a3 p17 hu)
   let p19:=fun hu=>k297 hu p18
   let p20:=nn (fun hu=>k47 p14 hu p19)
   let p21:=fun hu=>k298 p20 hu
   let p22:=fun hu=>k261 a6 hu
   let p23:=nn (fun hu=>k87 hu p21 p22)
   let p24:=fun hu=>k386 hu p23
   let p25:=nn (fun hu=>k535 p11 p13 hu p24 p5)
   let p26:=fun hu=>k177 hu p25
   let p27:=nn (fun hu=>k15 hu p10 p26)
   let p28:=fun hu=>k178 p27 hu
   let p29:=fun hu=>k169 p27 hu
   let p30:=fun hu=>k93 hu p27
   let p31:=fun hu=>k294 p20 hu
   let p32:=fun hu=>k340 p13 hu
   let p33:=nn (fun hu=>k84 p24 p32 hu)
   let p34:=fun hu=>k333 hu p33
   let p35:=nn (fun hu=>k59 hu p31 p34)
   let p36:=fun hu=>k326 p35 hu
   let p37:=fun hu=>k230 hu p35
   let p38:=fun hu=>k249 hu p25
   let p39:=fun hu=>k551 hu p28 p29 p30 p36 p37 p38 p6
   let p40:=nn (fun hu=>k79 p7 p39 hu)
   let p41:=fun hu=>k323 p25 hu
   let p42:=fun hu=>k270 hu p25
   let p43:=fun hu=>k158 hu p6
   let p44:=fun hu=>k395 hu
   let p45:=nn (fun hu=>k13 p43 p44 hu)
   let p46:=fun hu=>k155 p45 hu
   let p47:=nn (fun hu=>k550 p40 hu p29 p36 p37 p41 p42 p26 p46 p7)
   let p48:=fun hu=>k314 p47 hu
   let p49:=fun hu=>k267 hu p40
   let p50:=nn (fun hu=>k35 p29 hu p49)
   let p51:=fun hu=>k263 p50 hu
   k76 p48 p51 p41
  have k553:c 5 = 1 → c 42 ≠ 2 → c 23 ≠ 0 → c 26 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k149 a0 hu
   let p1:=nn (fun hu=>k72 hu p0 a1)
   let p2:=fun hu=>k200 hu p1
   let p3:=fun hu=>k143 a0 hu
   let p4:=nn (fun hu=>k42 a2 p3 hu)
   let p5:=fun hu=>k193 hu p4
   let p6:=nn (fun hu=>k20 p2 hu p5)
   let p7:=nn (fun hu=>k547 hu p5 a3 a2 a4)
   k195 p6 p7
  have k554:c 5 ≠ 1 → c 50 ≠ 0 → c 23 ≠ 0 → c 41 = 2 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k258 a4 hu
   let p1:=fun hu=>k546 hu a3 a0 p0
   let p2:=nn (fun hu=>k552 a0 p1 hu a1 a2 a3 a4)
   let p3:=fun hu=>k343 hu p2
   let p4:=fun hu=>k252 a4 hu
   let p5:=nn (fun hu=>k548 a3 a2 a0 p0 p4 hu)
   let p6:=fun hu=>k46 p5 hu
   k533 a4 p3 p6 p1
  have k555:c 2 = 0 → c 11 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k114 a0 hu
   let p2:=nn (fun hu=>k19 p1 hu a1)
   let p3:=fun hu=>k187 p2 hu
   let p4:=fun hu=>k117 a0 hu
   let p5:=fun hu=>k398 hu
   let p6:=nn (fun hu=>k28 p4 p5 hu)
   let p7:=fun hu=>k239 p6 hu
   k50 p0 p3 p7
  have k556:c 23 ≠ 0 → c 19 = 2 → c 56 ≠ 1 → c 42 ≠ 2 → c 41 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k302 hu a4
   let p1:=fun hu=>k258 a1 hu
   let p2:=fun hu=>k553 hu a3 a0 p0 p1
   let p3:=fun hu=>k252 a1 hu
   let p4:=nn (fun hu=>k548 a4 a0 p2 p1 p3 hu)
   let p5:=fun hu=>k145 hu p4
   let p6:=nn (fun hu=>k554 p2 hu a0 a4 a1)
   let p7:=fun hu=>k381 p6 hu
   let p8:=nn (fun hu=>k89 p7 a2 hu)
   let p9:=fun hu=>k153 hu p8
   k10 p5 p2 p9
  have k557:c 5 = 2 → c 19 = 2 → c 56 ≠ 1 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k89 hu a2 p0)
   let p2:=fun hu=>k378 hu p1
   let p3:=fun hu=>k252 a1 hu
   let p4:=fun hu=>k147 a0 hu
   let p5:=nn (fun hu=>k522 hu p3 p4 a3)
   let p6:=fun hu=>k287 p5 hu
   let p7:=nn (fun hu=>k52 p6 hu p3)
   let p8:=fun hu=>k173 hu p7
   let p9:=fun hu=>k220 hu a1
   let p10:=nn (fun hu=>k533 a1 hu p4 a3)
   let p11:=fun hu=>k402 hu
   let p12:=fun hu=>k158 hu p1
   let p13:=fun hu=>k395 hu
   let p14:=nn (fun hu=>k13 p12 p13 hu)
   let p15:=fun hu=>k157 p14 hu
   let p16:=nn (fun hu=>k83 p11 hu p15)
   let p17:=fun hu=>k384 p16 hu
   let p18:=fun hu=>k12 hu a0
   let p19:=fun hu=>k487 p18 p0 hu
   let p20:=nn (fun hu=>k92 hu p17 p19)
   let p21:=fun hu=>k389 hu p20
   let p22:=nn (fun hu=>k535 p9 p10 hu p21 p0)
   let p23:=fun hu=>k177 hu p22
   let p24:=nn (fun hu=>k15 hu p8 p23)
   let p25:=fun hu=>k178 p24 hu
   let p26:=fun hu=>k169 p24 hu
   let p27:=fun hu=>k93 hu p24
   let p28:=fun hu=>k329 hu p16
   let p29:=fun hu=>k340 p10 hu
   let p30:=nn (fun hu=>k84 p21 p29 hu)
   let p31:=fun hu=>k333 hu p30
   let p32:=nn (fun hu=>k59 hu p28 p31)
   let p33:=fun hu=>k326 p32 hu
   let p34:=fun hu=>k230 hu p32
   let p35:=fun hu=>k249 hu p22
   let p36:=fun hu=>k551 hu p25 p26 p27 p33 p34 p35 p1
   let p37:=nn (fun hu=>k79 p2 p36 hu)
   let p38:=fun hu=>k323 p22 hu
   let p39:=fun hu=>k270 hu p22
   let p40:=fun hu=>k155 p14 hu
   let p41:=nn (fun hu=>k550 p37 hu p26 p33 p34 p38 p39 p23 p40 p2)
   let p42:=fun hu=>k314 p41 hu
   let p43:=fun hu=>k267 hu p37
   let p44:=nn (fun hu=>k35 p26 hu p43)
   let p45:=fun hu=>k263 p44 hu
   k76 p42 p45 p38
  have k558:c 56 = 0 → c 8 ≠ 1 → c 35 = 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k378 hu a0
   let p1:=fun hu=>k402 hu
   let p2:=fun hu=>k158 hu a0
   let p3:=fun hu=>k395 hu
   let p4:=nn (fun hu=>k13 p2 p3 hu)
   let p5:=fun hu=>k157 p4 hu
   let p6:=nn (fun hu=>k83 p1 hu p5)
   let p7:=fun hu=>k384 p6 hu
   let p8:=fun hu=>k151 hu a0
   let p9:=fun hu=>k90 a0 hu
   let p10:=fun hu=>k487 p8 p9 hu
   let p11:=nn (fun hu=>k92 hu p7 p10)
   let p12:=fun hu=>k389 hu p11
   let p13:=nn (fun hu=>k535 a3 a2 hu p12 p9)
   let p14:=fun hu=>k177 hu p13
   let p15:=nn (fun hu=>k15 hu a1 p14)
   let p16:=fun hu=>k178 p15 hu
   let p17:=fun hu=>k169 p15 hu
   let p18:=fun hu=>k93 hu p15
   let p19:=fun hu=>k329 hu p6
   let p20:=fun hu=>k340 a2 hu
   let p21:=nn (fun hu=>k84 p12 p20 hu)
   let p22:=fun hu=>k333 hu p21
   let p23:=nn (fun hu=>k59 hu p19 p22)
   let p24:=fun hu=>k326 p23 hu
   let p25:=fun hu=>k230 hu p23
   let p26:=fun hu=>k249 hu p13
   let p27:=fun hu=>k551 hu p16 p17 p18 p24 p25 p26 a0
   let p28:=nn (fun hu=>k79 p0 p27 hu)
   let p29:=fun hu=>k323 p13 hu
   let p30:=fun hu=>k270 hu p13
   let p31:=fun hu=>k155 p4 hu
   let p32:=nn (fun hu=>k550 p28 hu p17 p24 p25 p29 p30 p14 p31 p0)
   let p33:=fun hu=>k314 p32 hu
   let p34:=fun hu=>k267 hu p28
   let p35:=nn (fun hu=>k35 p17 hu p34)
   let p36:=fun hu=>k263 p35 hu
   k76 p33 p36 p29
  have k559:c 51 = 1 → c 12 ≠ 0 → c 54 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k396 hu
   let p2:=fun hu=>k183 hu a0
   let p3:=nn (fun hu=>k17 p1 p2 hu)
   let p4:=fun hu=>k182 p3 hu
   let p5:=nn (fun hu=>k78 hu p0 p4)
   let p6:=fun hu=>k376 p5 hu
   let p7:=nn (fun hu=>k85 p6 hu a2)
   let p8:=fun hu=>k109 hu p7
   let p9:=fun hu=>k334 hu p5
   let p10:=fun hu=>k337 hu a0
   let p11:=nn (fun hu=>k60 p9 p10 hu)
   let p12:=fun hu=>k107 hu p11
   let p13:=nn (fun hu=>k4 hu p8 p12)
   let p14:=fun hu=>k102 p13 hu
   let p15:=fun hu=>k199 hu p11
   let p16:=nn (fun hu=>k20 a1 hu p15)
   let p17:=fun hu=>k195 p16 hu
   k48 p14 p17 a3
  have k560:c 19 = 2 → c 56 ≠ 1 → c 2 = 2 → c 41 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k118 a2 hu
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k237 p2 hu
   let p4:=fun hu=>k124 a2 hu
   let p5:=nn (fun hu=>k556 hu a0 a1 p4 a3)
   let p6:=fun hu=>k142 hu p5
   let p7:=fun hu=>k557 hu a0 a1 p3
   let p8:=nn (fun hu=>k10 p6 hu p7)
   let p9:=fun hu=>k191 hu p5
   let p10:=fun hu=>k258 a0 hu
   let p11:=fun hu=>k121 a2 hu
   let p12:=fun hu=>k559 hu p9 p10 p11
   let p13:=fun hu=>k43 p5 hu
   let p14:=nn (fun hu=>k472 p8 hu p12 p13)
   let p15:=fun hu=>k342 hu p14
   let p16:=fun hu=>k255 a0 hu
   let p17:=nn (fun hu=>k61 p15 hu p16)
   let p18:=fun hu=>k220 hu a0
   let p19:=nn (fun hu=>k558 p14 hu p17 p18)
   let p20:=fun hu=>k173 p19 hu
   let p21:=fun hu=>k252 a0 hu
   let p22:=nn (fun hu=>k52 hu p20 p21)
   let p23:=fun hu=>k287 hu p22
   let p24:=fun hu=>k431 hu p23 p21
   let p25:=nn (fun hu=>k39 p3 hu p24)
   let p26:=fun hu=>k242 hu p25
   let p27:=fun hu=>k399 hu
   let p28:=nn (fun hu=>k425 p5 p12 hu)
   let p29:=fun hu=>k297 hu p28
   let p30:=nn (fun hu=>k47 p27 hu p29)
   let p31:=fun hu=>k298 p30 hu
   let p32:=fun hu=>k261 a0 hu
   let p33:=nn (fun hu=>k87 hu p31 p32)
   let p34:=fun hu=>k386 hu p33
   let p35:=fun hu=>k90 p14 hu
   let p36:=nn (fun hu=>k535 p18 p17 hu p34 p35)
   let p37:=fun hu=>k249 hu p36
   let p38:=nn (fun hu=>k29 hu p26 p37)
   let p39:=fun hu=>k133 hu p38
   let p40:=fun hu=>k179 p19 hu
   let p41:=fun hu=>k294 p30 hu
   let p42:=fun hu=>k340 p17 hu
   let p43:=nn (fun hu=>k84 p34 p42 hu)
   let p44:=fun hu=>k333 hu p43
   let p45:=nn (fun hu=>k59 hu p41 p44)
   let p46:=fun hu=>k326 p45 hu
   let p47:=fun hu=>k323 p36 hu
   let p48:=fun hu=>k158 hu p14
   let p49:=fun hu=>k395 hu
   let p50:=nn (fun hu=>k13 p48 p49 hu)
   let p51:=fun hu=>k155 p50 hu
   let p52:=fun hu=>k230 hu p45
   let p53:=fun hu=>k378 hu p14
   let p54:=fun hu=>k16 p19 hu
   let p55:=nn (fun hu=>k462 hu p40 p47 p51 p52 p53 p54)
   let p56:=fun hu=>k460 p55 hu p14 p37
   let p57:=nn (fun hu=>k68 p46 p56 hu)
   let p58:=fun hu=>k367 p57 hu
   let p59:=nn (fun hu=>k77 hu p40 p58)
   let p60:=fun hu=>k271 hu p59
   let p61:=fun hu=>k270 hu p36
   let p62:=nn (fun hu=>k36 p60 hu p61)
   let p63:=fun hu=>k137 hu p62
   let p64:=nn (fun hu=>k9 p39 p63 hu)
   let p65:=fun hu=>k222 hu p62
   let p66:=nn (fun hu=>k461 hu p40 p47 p46 p52 p14 p37 p65 p54)
   let p67:=fun hu=>k354 hu p55
   let p68:=nn (fun hu=>k67 hu p67 p51)
   let p69:=fun hu=>k350 p68 hu
   let p70:=fun hu=>k244 p38 hu
   let p71:=fun hu=>k315 hu p55
   let p72:=nn (fun hu=>k51 p70 p71 hu)
   let p73:=fun hu=>k310 p72 hu
   let p74:=nn (fun hu=>k74 p69 hu p73)
   let p75:=fun hu=>k164 hu p74
   let p76:=nn (fun hu=>k524 p66 p75 hu p63 p53)
   k141 p64 p76
  have k561:c 19 ≠ 0 → c 54 ≠ 2 → c 24 ≠ 1 → c 35 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k32 a0 hu a4)
   let p1:=fun hu=>k254 p0 hu
   let p2:=nn (fun hu=>k61 a3 p1 hu)
   let p3:=fun hu=>k292 hu p2
   let p4:=nn (fun hu=>k534 p0 p3 hu a1)
   let p5:=nn (fun hu=>k44 hu a2 p3)
   k274 p4 p5
  have k562:c 23 = 0 → c 50 ≠ 2 → c 54 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k425 a0 hu a1)
   let p1:=fun hu=>k191 hu a0
   k559 p0 p1 a2 a3
  have k563:c 54 ≠ 2 → c 41 = 2 → c 5 = 1 → c 35 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k190 hu a1
   let p1:=fun hu=>k555 hu p0
   let p2:=fun hu=>k399 hu
   let p3:=fun hu=>k146 a2 hu
   let p4:=nn (fun hu=>k561 hu a0 p3 a3 a4)
   let p5:=fun hu=>k259 p4 hu
   let p6:=fun hu=>k371 a1 hu
   let p7:=nn (fun hu=>k87 p5 hu p6)
   let p8:=fun hu=>k298 hu p7
   let p9:=nn (fun hu=>k47 p2 p8 hu)
   let p10:=fun hu=>k297 p9 hu
   let p11:=fun hu=>k302 hu a1
   let p12:=fun hu=>k562 hu p10 a0 p11
   let p13:=fun hu=>k143 a2 hu
   let p14:=nn (fun hu=>k42 p12 p13 hu)
   let p15:=fun hu=>k193 hu p14
   let p16:=nn (fun hu=>k547 hu p15 p11 p12 a0)
   let p17:=fun hu=>k120 hu p16
   let p18:=nn (fun hu=>k553 a2 hu p12 p11 a0)
   let p19:=fun hu=>k124 hu p18
   k6 p1 p17 p19
  have k564:c 26 = 1 → c 42 ≠ 1 → c 12 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k195 hu a0
   let p1:=nn (fun hu=>k20 hu p0 a2)
   let p2:=fun hu=>k200 p1 hu
   let p3:=fun hu=>k120 hu a0
   let p4:=nn (fun hu=>k6 a3 p3 hu)
   let p5:=fun hu=>k124 p4 hu
   k72 p2 a1 p5
  have k565:c 56 = 0 → c 50 ≠ 2 → c 23 ≠ 0 → c 41 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k378 hu a0
   let p1:=fun hu=>k212 hu a0
   let p2:=fun hu=>k90 a0 hu
   let p3:=fun hu=>k393 a4 hu
   let p4:=fun hu=>k468 hu p3
   let p5:=fun hu=>k151 hu a0
   let p6:=fun hu=>k381 hu a0
   let p7:=nn (fun hu=>k81 p6 hu a1)
   let p8:=fun hu=>k283 hu p7
   let p9:=nn (fun hu=>k42 a2 p8 hu)
   let p10:=fun hu=>k144 hu p9
   let p11:=nn (fun hu=>k10 p5 hu p10)
   let p12:=fun hu=>k149 p11 hu
   let p13:=fun hu=>k193 hu p9
   let p14:=fun hu=>k190 hu a3
   let p15:=fun hu=>k555 hu p14
   let p16:=fun hu=>k564 hu p12 p13 p15
   let p17:=fun hu=>k302 hu a3
   let p18:=nn (fun hu=>k48 hu p16 p17)
   let p19:=fun hu=>k102 hu p18
   let p20:=fun hu=>k110 hu a4
   let p21:=nn (fun hu=>k4 p19 hu p20)
   let p22:=fun hu=>k112 p21 hu
   let p23:=fun hu=>k371 a3 hu
   let p24:=nn (fun hu=>k87 hu p22 p23)
   let p25:=fun hu=>k259 hu p24
   let p26:=fun hu=>k258 hu a4
   let p27:=nn (fun hu=>k32 p25 hu p26)
   let p28:=fun hu=>k402 hu
   let p29:=fun hu=>k158 hu a0
   let p30:=fun hu=>k395 hu
   let p31:=nn (fun hu=>k13 p29 p30 hu)
   let p32:=fun hu=>k157 p31 hu
   let p33:=nn (fun hu=>k83 p28 hu p32)
   let p34:=fun hu=>k329 hu p33
   let p35:=fun hu=>k404 hu
   let p36:=fun hu=>k377 hu a4
   let p37:=nn (fun hu=>k78 hu p35 p36)
   let p38:=fun hu=>k324 hu p37
   let p39:=fun hu=>k219 hu p27
   let p40:=nn (fun hu=>k512 p2 hu p4 p27 p34 p38 p39)
   let p41:=fun hu=>k205 hu p40
   let p42:=nn (fun hu=>k22 p1 hu p41)
   let p43:=fun hu=>k544 p42 p40 p34 hu
   let p44:=nn (fun hu=>k79 p0 hu p43)
   let p45:=fun hu=>k249 p40 hu
   let p46:=nn (fun hu=>k56 p38 hu p45)
   let p47:=fun hu=>k176 hu p46
   let p48:=fun hu=>k251 p27 hu
   let p49:=nn (fun hu=>k52 p4 p48 hu)
   let p50:=fun hu=>k174 hu p49
   let p51:=nn (fun hu=>k15 hu p47 p50)
   let p52:=fun hu=>k169 p51 hu
   let p53:=fun hu=>k322 p46 hu
   let p54:=fun hu=>k155 p31 hu
   k455 p44 p52 p53 p54
  have k566:c 5 = 1 → c 56 ≠ 0 → c 23 ≠ 0 → c 41 = 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k149 a0 hu
   let p1:=fun hu=>k143 a0 hu
   let p2:=nn (fun hu=>k42 a2 p1 hu)
   let p3:=fun hu=>k193 hu p2
   let p4:=fun hu=>k190 hu a3
   let p5:=fun hu=>k555 hu p4
   let p6:=fun hu=>k564 hu p0 p3 p5
   let p7:=fun hu=>k302 hu a3
   let p8:=nn (fun hu=>k48 hu p6 p7)
   let p9:=fun hu=>k102 hu p8
   let p10:=fun hu=>k110 hu a4
   let p11:=nn (fun hu=>k4 p9 hu p10)
   let p12:=fun hu=>k112 p11 hu
   let p13:=fun hu=>k371 a3 hu
   let p14:=nn (fun hu=>k87 hu p12 p13)
   let p15:=fun hu=>k259 hu p14
   let p16:=fun hu=>k258 hu a4
   let p17:=nn (fun hu=>k32 p15 hu p16)
   let p18:=fun hu=>k254 p17 hu
   let p19:=fun hu=>k152 a0 hu
   let p20:=nn (fun hu=>k89 a1 p19 hu)
   let p21:=fun hu=>k344 hu p20
   let p22:=nn (fun hu=>k61 hu p18 p21)
   let p23:=fun hu=>k290 hu p22
   let p24:=fun hu=>k146 a0 hu
   let p25:=fun hu=>k393 a4 hu
   let p26:=fun hu=>k468 hu p25
   let p27:=fun hu=>k251 p17 hu
   let p28:=nn (fun hu=>k52 p26 p27 hu)
   let p29:=fun hu=>k289 hu p28
   k44 p23 p24 p29
  have k567:c 19 ≠ 0 → c 22 ≠ 2 → c 55 ≠ 1 → c 30 ≠ 0 → c 24 ≠ 0 → c 19 ≠ 2 → c 41 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k32 a0 hu a5)
   let p1:=fun hu=>k251 p0 hu
   let p2:=fun hu=>k510 hu a7 p1 a0 a2 a6
   let p3:=nn (fun hu=>k39 p2 hu a1)
   let p4:=fun hu=>k275 p3 hu
   let p5:=nn (fun hu=>k52 a3 p1 hu)
   let p6:=fun hu=>k289 hu p5
   k44 a4 p4 p6
  have k568:c 22 ≠ 2 → c 55 ≠ 1 → c 5 ≠ 1 → c 30 ≠ 0 → c 24 ≠ 0 → c 19 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k567 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k253 p0 hu
   let p2:=fun hu=>k259 p0 hu
   let p3:=nn (fun hu=>k87 p2 a1 hu)
   let p4:=fun hu=>k371 hu p3
   let p5:=nn (fun hu=>k71 a6 hu p4)
   let p6:=fun hu=>k373 p5 hu
   let p7:=fun hu=>k493 hu
   let p8:=nn (fun hu=>k92 hu p6 p7)
   let p9:=fun hu=>k389 hu p8
   let p10:=fun hu=>k388 hu p3
   let p11:=nn (fun hu=>k84 p9 hu p10)
   let p12:=fun hu=>k340 hu p11
   let p13:=nn (fun hu=>k61 p1 p12 hu)
   let p14:=fun hu=>k292 hu p13
   let p15:=nn (fun hu=>k44 a4 hu p14)
   let p16:=fun hu=>k288 p15 hu
   let p17:=nn (fun hu=>k52 a3 p16 hu)
   let p18:=fun hu=>k399 hu
   let p19:=fun hu=>k299 hu p3
   let p20:=nn (fun hu=>k47 p18 hu p19)
   let p21:=fun hu=>k296 p20 hu
   let p22:=fun hu=>k294 p20 hu
   let p23:=fun hu=>k344 p13 hu
   let p24:=nn (fun hu=>k540 p21 a3 hu p13 a1 a6 p22 p23)
   let p25:=fun hu=>k277 p24 hu
   let p26:=fun hu=>k403 hu
   let p27:=nn (fun hu=>k63 p25 p26 hu)
   k318 p17 p27
  have k569:c 23 = 2 → c 42 ≠ 1 → c 41 ≠ 0 → c 1 ≠ 0 → c 26 ≠ 1 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k144 hu a0
   let p1:=nn (fun hu=>k10 hu a5 p0)
   let p2:=fun hu=>k148 p1 hu
   let p3:=nn (fun hu=>k72 p2 a1 hu)
   let p4:=fun hu=>k281 hu p3
   let p5:=nn (fun hu=>k429 a0 a4 a3 hu)
   let p6:=fun hu=>k110 hu p5
   let p7:=nn (fun hu=>k4 a3 hu p6)
   let p8:=fun hu=>k112 p7 hu
   let p9:=fun hu=>k393 p5 hu
   let p10:=fun hu=>k468 hu p9
   let p11:=fun hu=>k145 p1 hu
   let p12:=fun hu=>k258 hu p5
   k568 p4 p8 a5 p10 p11 p12 a2
  have k570:c 54 ≠ 2 → c 55 ≠ 1 → c 19 ≠ 2 → c 22 ≠ 0 → c 24 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k442 hu a5 a0 a1
   let p1:=fun hu=>k534 hu a4 a3 a0
   k32 p0 p1 a2
  have k571:c 30 ≠ 0 → c 47 = 0 → c 55 ≠ 1 → c 19 ≠ 2 → c 56 ≠ 2 → c 5 ≠ 0 → c 42 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k334 hu a1
   let p1:=nn (fun hu=>k466 hu a6 a7 p0 a4 a5)
   let p2:=fun hu=>k382 p1 hu
   let p3:=nn (fun hu=>k89 hu p2 a4)
   let p4:=fun hu=>k378 hu p3
   let p5:=fun hu=>k212 hu p3
   let p6:=fun hu=>k399 hu
   let p7:=fun hu=>k296 hu p1
   let p8:=nn (fun hu=>k47 p6 p7 hu)
   let p9:=fun hu=>k299 p8 hu
   let p10:=nn (fun hu=>k87 hu a2 p9)
   let p11:=fun hu=>k259 hu p10
   let p12:=nn (fun hu=>k32 p11 hu a3)
   let p13:=fun hu=>k402 hu
   let p14:=fun hu=>k158 hu p3
   let p15:=fun hu=>k395 hu
   let p16:=nn (fun hu=>k13 p14 p15 hu)
   let p17:=fun hu=>k157 p16 hu
   let p18:=nn (fun hu=>k83 p13 hu p17)
   let p19:=fun hu=>k329 hu p18
   let p20:=fun hu=>k324 hu a1
   let p21:=fun hu=>k219 hu p12
   let p22:=nn (fun hu=>k512 a4 hu a0 p12 p19 p20 p21)
   let p23:=fun hu=>k205 hu p22
   let p24:=nn (fun hu=>k22 p5 hu p23)
   let p25:=fun hu=>k544 p24 p22 p19 hu
   let p26:=nn (fun hu=>k79 p4 hu p25)
   let p27:=fun hu=>k249 p22 hu
   let p28:=nn (fun hu=>k56 p20 hu p27)
   let p29:=fun hu=>k176 hu p28
   let p30:=fun hu=>k251 p12 hu
   let p31:=nn (fun hu=>k52 a0 p30 hu)
   let p32:=fun hu=>k174 hu p31
   let p33:=nn (fun hu=>k15 hu p29 p32)
   let p34:=fun hu=>k169 p33 hu
   let p35:=fun hu=>k322 p28 hu
   let p36:=fun hu=>k155 p16 hu
   k455 p26 p34 p35 p36
  have k572:c 55 ≠ 1 → c 19 ≠ 2 → c 22 ≠ 0 → c 56 ≠ 2 → c 24 ≠ 2 → c 5 ≠ 0 → c 42 ≠ 1 → c 12 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k570 hu a0 a1 a2 a4 a8)
   let p1:=fun hu=>k393 p0 hu
   let p2:=fun hu=>k468 hu p1
   let p3:=fun hu=>k571 p2 hu a0 a1 a3 a5 a6 a7
   let p4:=fun hu=>k404 hu
   let p5:=fun hu=>k377 hu p0
   k78 p3 p4 p5
  have k573:c 55 = 1 → c 23 = 0 → c 1 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k399 hu
   let p1:=fun hu=>k298 hu a0
   let p2:=nn (fun hu=>k47 p0 p1 hu)
   let p3:=fun hu=>k297 p2 hu
   let p4:=nn (fun hu=>k425 a1 hu p3)
   let p5:=fun hu=>k191 hu a1
   let p6:=fun hu=>k112 hu a0
   let p7:=nn (fun hu=>k4 a2 p6 hu)
   let p8:=fun hu=>k110 p7 hu
   k559 p4 p5 p8 a3
  have k574:c 12 ≠ 2 → c 26 ≠ 1 → c 5 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k48 hu a1 a3)
   let p1:=fun hu=>k194 hu p0
   let p2:=nn (fun hu=>k20 p1 hu a0)
   let p3:=fun hu=>k192 p2 hu
   let p4:=fun hu=>k201 p2 hu
   let p5:=fun hu=>k300 p0 hu
   let p6:=fun hu=>k102 hu p0
   let p7:=fun hu=>k569 hu p4 p5 p6 a1 a2
   let p8:=nn (fun hu=>k42 hu p3 p7)
   let p9:=fun hu=>k573 hu p8 p6 a3
   let p10:=fun hu=>k142 hu p8
   let p11:=nn (fun hu=>k10 p10 a2 hu)
   let p12:=fun hu=>k150 p11 hu
   let p13:=nn (fun hu=>k72 hu p4 p12)
   let p14:=fun hu=>k279 hu p13
   let p15:=fun hu=>k153 p11 hu
   let p16:=fun hu=>k147 p11 hu
   let p17:=nn (fun hu=>k572 p9 hu p14 p15 p16 p10 p4 a0 p6)
   let p18:=nn (fun hu=>k533 p17 hu p16 p14)
   let p19:=nn (fun hu=>k557 p11 p17 hu p14)
   k343 p18 p19
  have k575:c 24 ≠ 2 → c 22 ≠ 0 → c 56 ≠ 2 → c 19 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k533 a3 hu a0 a1)
   let p1:=fun hu=>k343 p0 hu
   let p2:=nn (fun hu=>k89 hu p1 a2)
   let p3:=fun hu=>k252 a3 hu
   let p4:=nn (fun hu=>k522 hu p3 a0 a1)
   let p5:=fun hu=>k287 p4 hu
   let p6:=nn (fun hu=>k52 p5 hu p3)
   let p7:=fun hu=>k173 hu p6
   let p8:=fun hu=>k220 hu a3
   k558 p2 p7 p0 p8
  have k576:c 32 = 0 → c 29 ≠ 0 → c 4 ≠ 0 → c 46 ≠ 1 → c 45 ≠ 2 → c 21 ≠ 2 → c 18 ≠ 2 → c 8 ≠ 2 → c 56 = 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k326 a0 hu
   let p1:=fun hu=>k158 hu a8
   let p2:=fun hu=>k395 hu
   let p3:=nn (fun hu=>k13 p1 p2 hu)
   let p4:=fun hu=>k155 p3 hu
   let p5:=fun hu=>k230 hu a0
   let p6:=fun hu=>k378 hu a8
   let p7:=nn (fun hu=>k462 hu a3 a4 p4 p5 p6 a7)
   let p8:=fun hu=>k460 p7 hu a8 a6
   let p9:=nn (fun hu=>k68 p0 p8 hu)
   let p10:=fun hu=>k367 p9 hu
   let p11:=nn (fun hu=>k77 hu a3 p10)
   let p12:=fun hu=>k271 hu p11
   let p13:=nn (fun hu=>k36 p12 hu a5)
   let p14:=fun hu=>k137 hu p13
   let p15:=nn (fun hu=>k9 a2 p14 hu)
   let p16:=fun hu=>k222 hu p13
   let p17:=nn (fun hu=>k461 hu a3 a4 p0 p5 a8 a6 p16 a7)
   let p18:=fun hu=>k354 hu p7
   let p19:=nn (fun hu=>k67 hu p18 p4)
   let p20:=fun hu=>k350 p19 hu
   let p21:=fun hu=>k315 hu p7
   let p22:=nn (fun hu=>k51 a1 p21 hu)
   let p23:=fun hu=>k310 p22 hu
   let p24:=nn (fun hu=>k74 p20 hu p23)
   let p25:=fun hu=>k164 hu p24
   let p26:=nn (fun hu=>k524 p17 p25 hu p14 p6)
   k141 p15 p26
  have k577:c 12 = 2 → c 56 ≠ 2 → c 42 ≠ 1 → c 5 ≠ 0 → c 53 ≠ 0 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k399 hu
   let p1:=fun hu=>k202 a0 hu
   let p2:=nn (fun hu=>k72 hu a2 p1)
   let p3:=fun hu=>k279 hu p2
   let p4:=nn (fun hu=>k575 hu p3 a1 a5)
   let p5:=fun hu=>k147 hu p4
   let p6:=nn (fun hu=>k10 a3 hu p5)
   let p7:=fun hu=>k196 a0 hu
   let p8:=fun hu=>k258 a5 hu
   let p9:=nn (fun hu=>k553 p6 p1 hu p7 p8)
   let p10:=nn (fun hu=>k562 p9 hu p8 p7)
   let p11:=fun hu=>k297 hu p10
   let p12:=nn (fun hu=>k47 p0 hu p11)
   let p13:=fun hu=>k294 p12 hu
   let p14:=fun hu=>k21 hu a0
   let p15:=fun hu=>k559 hu p14 p8 p7
   let p16:=fun hu=>k193 a0 hu
   let p17:=nn (fun hu=>k472 p6 hu p15 p16)
   let p18:=fun hu=>k342 hu p17
   let p19:=fun hu=>k255 a5 hu
   let p20:=nn (fun hu=>k61 p18 hu p19)
   let p21:=fun hu=>k340 p20 hu
   let p22:=nn (fun hu=>k84 a4 p21 hu)
   let p23:=fun hu=>k333 hu p22
   let p24:=nn (fun hu=>k59 hu p13 p23)
   let p25:=fun hu=>k276 hu p4
   let p26:=nn (fun hu=>k39 p3 hu p25)
   let p27:=fun hu=>k242 hu p26
   let p28:=fun hu=>k220 hu a5
   let p29:=nn (fun hu=>k535 p28 p20 hu a4 a1)
   let p30:=fun hu=>k249 hu p29
   let p31:=nn (fun hu=>k29 hu p27 p30)
   let p32:=fun hu=>k244 p31 hu
   let p33:=fun hu=>k133 hu p31
   let p34:=nn (fun hu=>k558 p17 hu p20 p28)
   let p35:=fun hu=>k179 p34 hu
   let p36:=fun hu=>k323 p29 hu
   let p37:=fun hu=>k270 hu p29
   let p38:=fun hu=>k16 p34 hu
   k576 p24 p32 p33 p35 p36 p37 p30 p38 p17 p28
  have k578:c 56 = 0 → c 8 = 1 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k151 hu a0
   let p1:=fun hu=>k173 a1 hu
   let p2:=fun hu=>k252 a2 hu
   let p3:=nn (fun hu=>k52 hu p1 p2)
   let p4:=fun hu=>k287 hu p3
   let p5:=fun hu=>k342 hu a0
   let p6:=fun hu=>k255 a2 hu
   let p7:=nn (fun hu=>k61 p5 hu p6)
   let p8:=fun hu=>k291 hu p7
   let p9:=nn (fun hu=>k44 p4 p8 hu)
   let p10:=fun hu=>k147 hu p9
   let p11:=nn (fun hu=>k10 p0 hu p10)
   let p12:=fun hu=>k149 p11 hu
   let p13:=fun hu=>k90 a0 hu
   let p14:=fun hu=>k402 hu
   let p15:=fun hu=>k158 hu a0
   let p16:=fun hu=>k395 hu
   let p17:=nn (fun hu=>k13 p15 p16 hu)
   let p18:=fun hu=>k157 p17 hu
   let p19:=nn (fun hu=>k83 p14 hu p18)
   let p20:=fun hu=>k384 p19 hu
   let p21:=fun hu=>k487 p0 p13 hu
   let p22:=nn (fun hu=>k92 hu p20 p21)
   let p23:=fun hu=>k389 hu p22
   let p24:=fun hu=>k577 hu p13 p12 p0 p23 a2
   let p25:=fun hu=>k404 hu
   let p26:=fun hu=>k220 hu a2
   let p27:=nn (fun hu=>k535 p26 p7 hu p23 p13)
   let p28:=fun hu=>k325 p27 hu
   let p29:=nn (fun hu=>k78 hu p25 p28)
   let p30:=fun hu=>k334 hu p29
   let p31:=nn (fun hu=>k466 hu p12 p24 p30 p13 p0)
   let p32:=fun hu=>k249 hu p27
   let p33:=fun hu=>k58 hu p27
   let p34:=fun hu=>k16 a1 hu
   let p35:=fun hu=>k329 hu p19
   let p36:=nn (fun hu=>k463 p31 p32 p33 hu p34 p13 p35)
   let p37:=fun hu=>k222 p36 hu
   let p38:=fun hu=>k270 hu p27
   let p39:=nn (fun hu=>k36 hu p37 p38)
   let p40:=fun hu=>k179 a1 hu
   let p41:=fun hu=>k340 p7 hu
   let p42:=nn (fun hu=>k84 p23 p41 hu)
   let p43:=fun hu=>k333 hu p42
   let p44:=nn (fun hu=>k59 hu p35 p43)
   let p45:=fun hu=>k326 p44 hu
   let p46:=fun hu=>k323 p27 hu
   let p47:=fun hu=>k155 p17 hu
   let p48:=fun hu=>k230 hu p44
   let p49:=fun hu=>k378 hu a0
   let p50:=nn (fun hu=>k462 hu p40 p46 p47 p48 p49 p34)
   let p51:=fun hu=>k460 p50 hu a0 p32
   let p52:=nn (fun hu=>k68 p45 p51 hu)
   let p53:=fun hu=>k367 p52 hu
   let p54:=nn (fun hu=>k77 hu p40 p53)
   k271 p39 p54
  have k579:c 37 = 0 → c 14 = 0 → c 4 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k65 a0 hu
   let p1:=fun hu=>k347 a0 hu
   let p2:=nn (fun hu=>k524 a1 hu p0 a2 p1)
   let p3:=nn (fun hu=>k79 p1 hu a3)
   k167 p2 p3
  have k580:c 13 ≠ 2 → c 37 ≠ 0 → c 4 ≠ 1 → c 13 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k497 hu a0 a2 a1
   let p1:=nn (fun hu=>k22 a3 hu a0)
   let p2:=fun hu=>k204 p1 hu
   k29 p0 p2 a4
  have k581:c 19 = 2 → c 54 ≠ 0 → c 4 ≠ 1 → c 30 ≠ 1 → c 49 ≠ 2 → c 13 ≠ 0 → c 56 ≠ 0 → c 18 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k24 hu a8 p0)
   let p2:=fun hu=>k579 hu p1 a2 a4
   let p3:=nn (fun hu=>k580 hu p2 a2 a5 a7)
   let p4:=fun hu=>k214 p3 hu
   let p5:=nn (fun hu=>k89 a6 hu p4)
   let p6:=fun hu=>k343 hu p5
   let p7:=fun hu=>k255 a0 hu
   let p8:=nn (fun hu=>k61 hu p6 p7)
   let p9:=fun hu=>k549 p8 hu p4
   let p10:=fun hu=>k261 a0 hu
   let p11:=nn (fun hu=>k87 hu p9 p10)
   let p12:=fun hu=>k111 hu p11
   let p13:=fun hu=>k152 hu p5
   let p14:=fun hu=>k252 a0 hu
   let p15:=nn (fun hu=>k52 hu a3 p14)
   let p16:=fun hu=>k287 hu p15
   let p17:=fun hu=>k34 hu a0
   let p18:=fun hu=>k369 hu p11
   let p19:=fun hu=>k510 hu p13 a3 p17 p9 p18
   let p20:=nn (fun hu=>k522 p16 p14 hu p19)
   let p21:=fun hu=>k147 hu p20
   let p22:=nn (fun hu=>k10 hu p13 p21)
   let p23:=fun hu=>k142 p22 hu
   let p24:=fun hu=>k148 p22 hu
   let p25:=fun hu=>k431 hu p16 p14
   let p26:=nn (fun hu=>k39 p19 hu p25)
   let p27:=fun hu=>k280 p26 hu
   let p28:=nn (fun hu=>k72 p24 p27 hu)
   let p29:=fun hu=>k202 hu p28
   let p30:=fun hu=>k258 a0 hu
   let p31:=fun hu=>k548 hu p23 p13 p30 p14 p16
   let p32:=nn (fun hu=>k71 p18 hu p31)
   let p33:=fun hu=>k301 hu p32
   k435 p12 p23 p29 p33 p30
  have k582:c 24 = 2 → c 19 ≠ 2 → c 30 ≠ 1 → c 32 ≠ 1 → c 5 ≠ 1 → c 56 ≠ 0 → c 18 ≠ 2 → c 19 ≠ 0 → c 21 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=nn (fun hu=>k52 hu a2 p0)
   let p2:=nn (fun hu=>k32 a7 hu a1)
   let p3:=fun hu=>k257 p2 hu
   let p4:=fun hu=>k272 a8 hu
   let p5:=fun hu=>k38 a8 hu
   let p6:=nn (fun hu=>k511 p1 p3 p4 hu p5)
   let p7:=fun hu=>k247 hu p6
   let p8:=nn (fun hu=>k29 p7 hu a6)
   let p9:=fun hu=>k242 p8 hu
   let p10:=fun hu=>k276 hu a0
   let p11:=nn (fun hu=>k39 hu p9 p10)
   let p12:=fun hu=>k260 p2 hu
   let p13:=fun hu=>k324 p6 hu
   let p14:=fun hu=>k404 hu
   let p15:=nn (fun hu=>k78 p13 p14 hu)
   let p16:=fun hu=>k521 hu a3 p15 a1 a5
   let p17:=fun hu=>k493 hu
   let p18:=nn (fun hu=>k92 hu p16 p17)
   let p19:=fun hu=>k372 hu p18
   k510 p11 a4 a2 a7 p12 p19
  have k583:c 47 = 2 → c 24 ≠ 2 → c 19 ≠ 2 → c 30 ≠ 1 → c 32 ≠ 1 → c 5 ≠ 1 → c 56 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k32 a7 hu a2)
   let p1:=fun hu=>k377 a0 hu
   let p2:=nn (fun hu=>k534 p0 a1 hu p1)
   let p3:=fun hu=>k260 p0 hu
   let p4:=fun hu=>k521 hu a4 a0 a2 a6
   let p5:=fun hu=>k436 hu a7 p1 p3
   let p6:=fun hu=>k485 p5 hu
   let p7:=nn (fun hu=>k92 hu p4 p6)
   let p8:=fun hu=>k372 hu p7
   k510 p2 a5 a3 a7 p3 p8
  have k584:c 19 ≠ 2 → c 30 ≠ 1 → c 32 ≠ 1 → c 56 ≠ 0 → c 56 ≠ 2 → c 18 ≠ 2 → c 19 ≠ 0 → c 21 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k32 a6 hu a0)
   let p1:=fun hu=>k257 p0 hu
   let p2:=fun hu=>k272 a7 hu
   let p3:=fun hu=>k404 hu
   let p4:=nn (fun hu=>k89 a3 hu a4)
   let p5:=fun hu=>k152 hu p4
   let p6:=fun hu=>k582 hu a0 a1 a2 p5 a3 a5 a6 a7
   let p7:=fun hu=>k583 hu p6 a0 a1 a2 p5 a3 a6
   let p8:=nn (fun hu=>k78 hu p3 p7)
   let p9:=fun hu=>k324 hu p8
   let p10:=fun hu=>k38 a7 hu
   let p11:=fun hu=>k511 hu p1 p2 p9 p10
   let p12:=fun hu=>k219 hu p0
   k512 a4 a5 p11 p0 a2 p9 p12
  have k585:c 30 ≠ 1 → c 32 ≠ 1 → c 56 ≠ 0 → c 56 ≠ 2 → c 18 ≠ 2 → c 13 ≠ 0 → c 49 ≠ 2 → c 19 ≠ 0 → c 21 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k584 hu a0 a1 a2 a3 a4 a7 a8)
   let p1:=fun hu=>k252 p0 hu
   let p2:=nn (fun hu=>k52 hu a0 p1)
   let p3:=fun hu=>k137 hu a8
   let p4:=fun hu=>k222 hu a8
   let p5:=nn (fun hu=>k581 p0 hu p3 a0 a6 a5 a2 a4 p4)
   let p6:=fun hu=>k86 p5 hu
   let p7:=fun hu=>k272 a8 hu
   let p8:=fun hu=>k38 a8 hu
   let p9:=nn (fun hu=>k511 p2 p6 p7 hu p8)
   let p10:=fun hu=>k247 hu p9
   let p11:=nn (fun hu=>k29 p10 hu a4)
   let p12:=nn (fun hu=>k89 a2 hu a3)
   let p13:=fun hu=>k152 hu p12
   let p14:=fun hu=>k343 hu p12
   let p15:=fun hu=>k255 p0 hu
   let p16:=nn (fun hu=>k61 hu p14 p15)
   let p17:=fun hu=>k549 p16 hu a3
   let p18:=fun hu=>k261 p0 hu
   let p19:=nn (fun hu=>k87 hu p17 p18)
   let p20:=fun hu=>k369 hu p19
   let p21:=fun hu=>k510 hu p13 a0 a7 p17 p20
   let p22:=fun hu=>k287 hu p2
   let p23:=fun hu=>k431 hu p22 p1
   let p24:=nn (fun hu=>k39 p21 hu p23)
   k242 p11 p24
  have k586:c 30 = 1 → c 35 ≠ 1 → c 5 ≠ 1 → c 56 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 hu a0
   let p1:=fun hu=>k55 a0 hu
   let p2:=fun hu=>k444 hu a4 p0 p1
   let p3:=nn (fun hu=>k61 hu a1 p2)
   let p4:=fun hu=>k290 hu p3
   let p5:=nn (fun hu=>k44 p4 p0 hu)
   let p6:=fun hu=>k147 hu p5
   let p7:=nn (fun hu=>k10 hu a2 p6)
   let p8:=fun hu=>k148 p7 hu
   let p9:=fun hu=>k549 p3 hu a3
   let p10:=fun hu=>k251 hu a0
   let p11:=nn (fun hu=>k32 a4 p10 hu)
   let p12:=fun hu=>k261 p11 hu
   let p13:=nn (fun hu=>k87 hu p9 p12)
   let p14:=fun hu=>k369 hu p13
   let p15:=fun hu=>k142 p7 hu
   let p16:=fun hu=>k258 p11 hu
   let p17:=fun hu=>k548 hu p15 a2 p16 p1 p4
   let p18:=nn (fun hu=>k71 p14 hu p17)
   let p19:=fun hu=>k301 hu p18
   let p20:=fun hu=>k111 hu p13
   let p21:=fun hu=>k437 p19 p20 a2 hu p16
   let p22:=fun hu=>k431 hu p4 p1
   let p23:=nn (fun hu=>k39 p21 hu p22)
   let p24:=fun hu=>k280 p23 hu
   let p25:=nn (fun hu=>k435 p20 p15 hu p19 p16)
   let p26:=fun hu=>k202 p25 hu
   k72 p8 p24 p26
  have k587:c 8 = 2 → c 45 ≠ 2 → c 20 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k56 hu a3 p0)
   let p2:=fun hu=>k321 p1 hu
   let p3:=fun hu=>k171 a0 hu
   let p4:=nn (fun hu=>k35 a2 hu p3)
   let p5:=fun hu=>k263 p4 hu
   k76 p2 p5 a1
  have k588:c 13 = 2 → c 49 ≠ 2 → c 14 = 0 → c 21 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 a3 hu
   let p1:=fun hu=>k272 a3 hu
   let p2:=fun hu=>k224 a2 hu
   let p3:=fun hu=>k137 hu a3
   let p4:=fun hu=>k579 hu a2 p3 a1
   let p5:=fun hu=>k208 a0 hu
   let p6:=nn (fun hu=>k64 p4 hu p5)
   let p7:=fun hu=>k348 p6 hu
   let p8:=nn (fun hu=>k79 hu p7 a1)
   let p9:=fun hu=>k378 p8 hu
   let p10:=fun hu=>k214 a0 hu
   let p11:=nn (fun hu=>k89 p9 hu p10)
   let p12:=fun hu=>k343 hu p11
   let p13:=fun hu=>k152 hu p11
   let p14:=fun hu=>k218 a2 hu
   let p15:=fun hu=>k586 hu p12 p13 p10 p14
   let p16:=fun hu=>k205 a0 hu
   let p17:=fun hu=>k23 hu a0
   let p18:=nn (fun hu=>k585 p15 hu p9 p10 p16 p17 a1 p14 a3)
   let p19:=fun hu=>k327 p18 hu
   let p20:=nn (fun hu=>k68 p2 p19 hu)
   let p21:=fun hu=>k367 p20 hu
   let p22:=nn (fun hu=>k77 hu p1 p21)
   let p23:=fun hu=>k178 hu p22
   let p24:=fun hu=>k99 hu p8
   let p25:=fun hu=>k234 hu p22
   let p26:=fun hu=>k231 hu p18
   let p27:=nn (fun hu=>k27 p25 p26 hu)
   let p28:=fun hu=>k98 hu p27
   let p29:=nn (fun hu=>k2 p24 hu p28)
   let p30:=fun hu=>k94 p29 hu
   let p31:=nn (fun hu=>k15 p23 p30 hu)
   let p32:=fun hu=>k177 p31 hu
   let p33:=nn (fun hu=>k56 hu p0 p32)
   let p34:=fun hu=>k247 hu p33
   let p35:=nn (fun hu=>k29 p34 hu p16)
   let p36:=fun hu=>k245 p35 hu
   let p37:=fun hu=>k265 hu p8
   let p38:=nn (fun hu=>k587 p31 hu p37 p0)
   let p39:=fun hu=>k316 hu p38
   let p40:=nn (fun hu=>k51 hu p36 p39)
   let p41:=fun hu=>k356 hu p8
   let p42:=fun hu=>k355 hu p38
   let p43:=nn (fun hu=>k67 p41 hu p42)
   let p44:=fun hu=>k351 p43 hu
   let p45:=fun hu=>k361 p20 hu
   let p46:=nn (fun hu=>k74 hu p44 p45)
   k308 p40 p46
  have k589:c 41 = 0 → c 2 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k372 a0 hu
   let p2:=fun hu=>k493 hu
   let p3:=nn (fun hu=>k92 p1 hu p2)
   let p4:=fun hu=>k304 hu p3
   let p5:=nn (fun hu=>k50 p0 p4 hu)
   let p6:=fun hu=>k188 hu p5
   let p7:=fun hu=>k555 hu p6
   let p8:=nn (fun hu=>k6 p7 hu a1)
   let p9:=fun hu=>k189 hu a0
   let p10:=nn (fun hu=>k19 p9 hu p6)
   k115 p8 p10
  have k590:c 42 = 2 → c 41 ≠ 2 → c 19 ≠ 0 → c 23 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k202 hu a0
   let p1:=fun hu=>k124 hu a0
   let p2:=fun hu=>k589 hu p1
   let p3:=nn (fun hu=>k71 p2 hu a1)
   let p4:=fun hu=>k301 hu p3
   let p5:=nn (fun hu=>k435 hu a3 p0 p4 a4)
   let p6:=fun hu=>k370 p3 hu
   k436 p5 a2 a4 p6
  have k591:c 5 ≠ 1 → c 19 ≠ 0 → c 23 ≠ 0 → c 5 ≠ 2 → c 22 ≠ 2 → c 54 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k10 hu a0 a3)
   let p1:=fun hu=>k148 p0 hu
   let p2:=fun hu=>k145 p0 hu
   let p3:=fun hu=>k548 hu a2 a0 a5 a6 p2
   let p4:=fun hu=>k590 hu p3 a1 a2 a5
   let p5:=nn (fun hu=>k72 p1 hu p4)
   let p6:=fun hu=>k280 hu p5
   let p7:=nn (fun hu=>k39 hu p6 a4)
   let p8:=fun hu=>k237 hu p7
   let p9:=fun hu=>k398 hu
   let p10:=nn (fun hu=>k28 p8 p9 hu)
   let p11:=fun hu=>k118 hu p10
   let p12:=fun hu=>k589 hu p11
   let p13:=nn (fun hu=>k71 p12 hu p3)
   let p14:=fun hu=>k301 hu p13
   let p15:=fun hu=>k433 hu p14 p7
   let p16:=nn (fun hu=>k435 hu a2 p15 p14 a5)
   let p17:=fun hu=>k370 p13 hu
   k436 p16 a1 a5 p17
  have k592:c 19 ≠ 0 → c 23 ≠ 0 → c 5 ≠ 2 → c 22 ≠ 2 → c 51 ≠ 1 → c 54 ≠ 2 → c 34 ≠ 2 → c 30 ≠ 2 → c 56 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k591 hu a0 a1 a2 a3 a5 a7)
   let p1:=nn (fun hu=>k472 p0 a8 a4 hu)
   let p2:=fun hu=>k193 hu p1
   let p3:=fun hu=>k286 p1 hu
   let p4:=nn (fun hu=>k82 hu a4 p3)
   let p5:=fun hu=>k336 hu p4
   let p6:=nn (fun hu=>k60 p5 hu a6)
   let p7:=fun hu=>k198 hu p6
   let p8:=nn (fun hu=>k20 hu p7 p2)
   let p9:=fun hu=>k200 p8 hu
   let p10:=fun hu=>k149 p0 hu
   let p11:=nn (fun hu=>k72 p9 p10 hu)
   let p12:=nn (fun hu=>k590 p11 hu a0 a1 a5)
   let p13:=fun hu=>k302 hu p12
   let p14:=nn (fun hu=>k547 hu p2 p13 a1 a5)
   let p15:=fun hu=>k190 hu p12
   let p16:=fun hu=>k555 hu p15
   k564 p14 p10 p2 p16
  have k593:c 31 = 0 → c 49 = 0 → c 8 ≠ 1 → c 21 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 a3 hu
   let p1:=fun hu=>k175 hu a0
   let p2:=nn (fun hu=>k15 p1 a2 hu)
   let p3:=fun hu=>k180 p2 hu
   let p4:=nn (fun hu=>k77 hu p0 p3)
   let p5:=fun hu=>k365 hu p4
   let p6:=fun hu=>k396 hu
   let p7:=fun hu=>k324 a0 hu
   let p8:=fun hu=>k404 hu
   let p9:=nn (fun hu=>k78 p7 p8 hu)
   let p10:=fun hu=>k182 hu p9
   let p11:=nn (fun hu=>k17 p6 hu p10)
   let p12:=fun hu=>k183 p11 hu
   let p13:=fun hu=>k378 a1 hu
   let p14:=fun hu=>k356 hu a1
   let p15:=fun hu=>k265 hu a1
   let p16:=fun hu=>k57 a0 hu
   let p17:=nn (fun hu=>k587 p2 hu p15 p16)
   let p18:=fun hu=>k355 hu p17
   let p19:=nn (fun hu=>k67 p14 hu p18)
   let p20:=fun hu=>k351 p19 hu
   let p21:=fun hu=>k316 hu p17
   let p22:=fun hu=>k545 hu p20 p21 p5
   let p23:=fun hu=>k99 hu a1
   let p24:=nn (fun hu=>k418 p2 p0 p23 hu)
   let p25:=fun hu=>k233 p24 hu
   let p26:=nn (fun hu=>k75 hu p22 p25)
   let p27:=fun hu=>k209 hu p26
   let p28:=fun hu=>k247 hu a0
   let p29:=fun hu=>k311 hu p26
   let p30:=nn (fun hu=>k51 p29 hu p21)
   let p31:=fun hu=>k245 hu p30
   let p32:=nn (fun hu=>k29 p28 p31 hu)
   let p33:=fun hu=>k205 hu p32
   let p34:=nn (fun hu=>k22 p27 hu p33)
   let p35:=fun hu=>k213 p34 hu
   let p36:=nn (fun hu=>k89 p13 p35 hu)
   let p37:=fun hu=>k383 hu p36
   let p38:=fun hu=>k425 hu p12 p37
   let p39:=fun hu=>k153 hu p36
   let p40:=fun hu=>k243 p32 hu
   let p41:=fun hu=>k377 p9 hu
   let p42:=fun hu=>k335 hu p9
   let p43:=fun hu=>k174 p2 hu
   let p44:=nn (fun hu=>k592 hu p38 p39 p40 p12 p41 p42 p43 p13)
   let p45:=fun hu=>k218 hu p44
   let p46:=fun hu=>k222 hu a3
   let p47:=nn (fun hu=>k24 p45 p46 hu)
   let p48:=fun hu=>k226 p47 hu
   let p49:=nn (fun hu=>k68 p5 hu p48)
   let p50:=fun hu=>k327 hu p49
   let p51:=fun hu=>k34 p44 hu
   let p52:=fun hu=>k521 hu p50 p9 p51 p13
   let p53:=fun hu=>k493 hu
   let p54:=nn (fun hu=>k92 hu p52 p53)
   let p55:=fun hu=>k372 hu p54
   let p56:=fun hu=>k259 p44 hu
   let p57:=fun hu=>k232 p24 hu
   let p58:=nn (fun hu=>k59 hu p50 p57)
   let p59:=fun hu=>k331 p58 hu
   let p60:=fun hu=>k253 p44 hu
   let p61:=fun hu=>k344 hu p36
   let p62:=nn (fun hu=>k61 p60 hu p61)
   let p63:=fun hu=>k340 p62 hu
   let p64:=nn (fun hu=>k84 p59 p63 hu)
   let p65:=fun hu=>k388 p64 hu
   let p66:=nn (fun hu=>k87 p56 hu p65)
   let p67:=fun hu=>k370 hu p66
   let p68:=nn (fun hu=>k71 p55 p67 hu)
   let p69:=fun hu=>k563 p41 p68 hu p60 p51
   let p70:=nn (fun hu=>k10 hu p69 p39)
   let p71:=fun hu=>k145 p70 hu
   k548 p68 p38 p69 p41 p43 p71
  have k594:c 49 = 0 → c 8 ≠ 1 → c 21 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k593 hu a0 a1 a2
   let p1:=fun hu=>k269 a2 hu
   let p2:=nn (fun hu=>k56 p0 p1 hu)
   let p3:=fun hu=>k177 hu p2
   let p4:=nn (fun hu=>k15 hu a1 p3)
   let p5:=fun hu=>k178 p4 hu
   let p6:=fun hu=>k272 a2 hu
   let p7:=nn (fun hu=>k77 p5 p6 hu)
   let p8:=fun hu=>k367 hu p7
   let p9:=nn (fun hu=>k517 p0 p8 hu a0)
   let p10:=fun hu=>k224 p9 hu
   let p11:=nn (fun hu=>k68 p10 hu p8)
   let p12:=fun hu=>k360 p11 hu
   let p13:=fun hu=>k80 a0 hu
   let p14:=fun hu=>k588 hu p13 p9 a2
   let p15:=fun hu=>k137 hu a2
   let p16:=fun hu=>k347 hu a0
   let p17:=fun hu=>k497 hu p14 p15 p16
   let p18:=fun hu=>k249 hu p2
   let p19:=nn (fun hu=>k29 p17 hu p18)
   let p20:=fun hu=>k245 p19 hu
   let p21:=fun hu=>k323 p2 hu
   let p22:=fun hu=>k356 hu a0
   let p23:=fun hu=>k412 hu p20 p21 p22
   let p24:=nn (fun hu=>k74 hu p12 p23)
   let p25:=fun hu=>k308 hu p24
   let p26:=nn (fun hu=>k580 p14 p16 p15 hu p18)
   let p27:=fun hu=>k209 p26 hu
   let p28:=fun hu=>k363 p11 hu
   let p29:=nn (fun hu=>k75 p27 p28 hu)
   let p30:=fun hu=>k313 hu p29
   k51 p25 p20 p30
  have k595:c 5 ≠ 2 → c 54 ≠ 2 → c 5 ≠ 1 → c 22 ≠ 2 → c 30 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k10 hu a2 a0)
   let p1:=fun hu=>k142 p0 hu
   k591 a2 a5 p1 a0 a3 a1 a4
  have k596:c 30 ≠ 2 → c 5 ≠ 1 → c 30 ≠ 1 → c 5 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k10 hu a1 a3)
   let p1:=fun hu=>k145 p0 hu
   let p2:=fun hu=>k431 hu p1 a0
   let p3:=nn (fun hu=>k595 a3 hu a1 p2 a0 a4)
   let p4:=nn (fun hu=>k52 hu a2 a0)
   let p5:=nn (fun hu=>k468 p4 hu)
   k393 p3 p5
  have k597:c 41 ≠ 0 → c 26 ≠ 2 → c 1 ≠ 2 → c 55 ≠ 1 → c 5 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k500 hu a0 a5 a2 a3
   let p1:=fun hu=>k501 hu a0 a2 a3
   k574 p0 p1 a4 a1
  have k598:c 5 ≠ 1 → c 54 ≠ 0 → c 34 ≠ 0 → c 30 ≠ 1 → c 22 ≠ 1 → c 56 = 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k153 hu a5
   let p1:=nn (fun hu=>k596 hu a0 a3 p0 a6)
   let p2:=fun hu=>k252 hu p1
   let p3:=nn (fun hu=>k32 a6 hu p2)
   let p4:=fun hu=>k254 p3 hu
   let p5:=fun hu=>k344 hu a5
   let p6:=nn (fun hu=>k61 hu p4 p5)
   let p7:=fun hu=>k339 p6 hu
   let p8:=nn (fun hu=>k10 hu a0 p0)
   let p9:=fun hu=>k148 p8 hu
   let p10:=fun hu=>k403 hu
   let p11:=fun hu=>k318 p1 hu
   let p12:=nn (fun hu=>k63 hu p10 p11)
   let p13:=fun hu=>k277 hu p12
   let p14:=nn (fun hu=>k39 p13 a4 hu)
   let p15:=fun hu=>k281 p14 hu
   let p16:=nn (fun hu=>k72 p9 hu p15)
   let p17:=nn (fun hu=>k502 p16 hu p13)
   let p18:=fun hu=>k121 p17 hu
   let p19:=fun hu=>k289 hu p1
   let p20:=nn (fun hu=>k534 p3 p19 p13 hu)
   let p21:=fun hu=>k110 hu p20
   let p22:=fun hu=>k260 p3 hu
   let p23:=nn (fun hu=>k597 hu p18 p21 p22 a0 a2)
   let p24:=fun hu=>k372 p23 hu
   let p25:=fun hu=>k493 hu
   let p26:=nn (fun hu=>k92 p24 hu p25)
   let p27:=fun hu=>k390 hu p26
   let p28:=fun hu=>k369 p23 hu
   let p29:=nn (fun hu=>k87 p28 p22 hu)
   let p30:=fun hu=>k388 hu p29
   k84 p7 p27 p30
  have k599:c 41 = 0 → c 34 ≠ 0 → c 5 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k300 hu a0
   let p1:=nn (fun hu=>k589 a0 hu)
   let p2:=fun hu=>k121 p1 hu
   let p3:=nn (fun hu=>k48 p0 hu p2)
   let p4:=fun hu=>k149 a2 hu
   let p5:=fun hu=>k7 hu p1
   let p6:=nn (fun hu=>k564 p3 p4 hu p5)
   let p7:=fun hu=>k199 p6 hu
   let p8:=nn (fun hu=>k60 a1 hu p7)
   let p9:=fun hu=>k395 hu
   let p10:=fun hu=>k402 hu
   let p11:=fun hu=>k372 a0 hu
   let p12:=fun hu=>k493 hu
   let p13:=nn (fun hu=>k92 p11 hu p12)
   let p14:=fun hu=>k384 hu p13
   let p15:=nn (fun hu=>k83 p10 p14 hu)
   let p16:=fun hu=>k157 hu p15
   let p17:=nn (fun hu=>k13 hu p9 p16)
   let p18:=fun hu=>k158 p17 hu
   let p19:=fun hu=>k193 p6 hu
   let p20:=nn (fun hu=>k472 a2 p18 hu p19)
   k337 p8 p20
  have k600:c 19 = 1 → c 35 ≠ 2 → c 30 ≠ 0 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k61 hu p0 a1)
   let p2:=fun hu=>k290 hu p1
   let p3:=fun hu=>k251 a0 hu
   let p4:=nn (fun hu=>k52 a2 p3 hu)
   let p5:=fun hu=>k289 hu p4
   k44 p2 a3 p5
  have k601:c 41 = 2 → c 56 ≠ 0 → c 2 ≠ 0 → c 26 ≠ 2 → c 54 = 2 → c 5 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k152 a5 hu
   let p1:=nn (fun hu=>k89 a1 p0 hu)
   let p2:=fun hu=>k344 hu p1
   let p3:=fun hu=>k393 a4 hu
   let p4:=fun hu=>k468 hu p3
   let p5:=fun hu=>k146 a5 hu
   let p6:=fun hu=>k600 hu p2 p4 p5
   let p7:=fun hu=>k258 hu a4
   let p8:=nn (fun hu=>k32 hu p6 p7)
   let p9:=fun hu=>k259 p8 hu
   let p10:=fun hu=>k371 a0 hu
   let p11:=nn (fun hu=>k87 p9 hu p10)
   let p12:=nn (fun hu=>k566 a5 a1 hu a0 a4)
   let p13:=nn (fun hu=>k573 p11 p12 hu a3)
   let p14:=fun hu=>k149 a5 hu
   let p15:=fun hu=>k404 hu
   let p16:=fun hu=>k377 hu a4
   let p17:=nn (fun hu=>k78 hu p15 p16)
   let p18:=fun hu=>k334 hu p17
   let p19:=fun hu=>k383 hu p1
   let p20:=nn (fun hu=>k425 p12 hu p19)
   let p21:=fun hu=>k337 hu p20
   let p22:=nn (fun hu=>k60 p18 p21 hu)
   let p23:=fun hu=>k199 hu p22
   let p24:=fun hu=>k564 hu p14 p23 a2
   let p25:=nn (fun hu=>k48 hu p24 a3)
   k102 p13 p25
  have k602:c 56 ≠ 0 → c 2 ≠ 0 → c 26 ≠ 2 → c 54 = 2 → c 5 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k377 hu a3
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k334 hu p2
   let p4:=fun hu=>k599 hu p3 a4
   let p5:=fun hu=>k601 hu a0 a1 a2 a3 a4
   let p6:=nn (fun hu=>k71 p4 hu p5)
   let p7:=fun hu=>k373 p6 hu
   let p8:=fun hu=>k493 hu
   let p9:=nn (fun hu=>k92 hu p7 p8)
   let p10:=fun hu=>k389 hu p9
   let p11:=fun hu=>k152 a4 hu
   let p12:=nn (fun hu=>k89 a0 p11 hu)
   let p13:=fun hu=>k344 hu p12
   let p14:=fun hu=>k393 a3 hu
   let p15:=fun hu=>k468 hu p14
   let p16:=fun hu=>k146 a4 hu
   let p17:=fun hu=>k600 hu p13 p15 p16
   let p18:=fun hu=>k258 hu a3
   let p19:=nn (fun hu=>k32 hu p17 p18)
   let p20:=fun hu=>k253 p19 hu
   let p21:=nn (fun hu=>k61 p20 hu p13)
   let p22:=fun hu=>k340 p21 hu
   let p23:=fun hu=>k259 p19 hu
   let p24:=fun hu=>k370 p6 hu
   let p25:=nn (fun hu=>k87 p23 p24 hu)
   let p26:=fun hu=>k388 hu p25
   k84 p10 p22 p26
  have k603:c 55 ≠ 1 → c 56 ≠ 2 → c 54 = 2 → c 5 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k393 a2 hu
   let p1:=fun hu=>k468 hu p0
   let p2:=fun hu=>k404 hu
   let p3:=fun hu=>k377 hu a2
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k258 hu a2
   let p6:=fun hu=>k11 hu a3
   let p7:=fun hu=>k149 a3 hu
   let p8:=nn (fun hu=>k571 p1 p4 a0 p5 a1 p6 p7 hu)
   let p9:=fun hu=>k334 hu p4
   let p10:=fun hu=>k599 hu p9 a3
   let p11:=fun hu=>k110 hu a2
   k500 p8 p10 p9 p11 a0
  have k604:c 2 ≠ 0 → c 26 ≠ 2 → c 54 = 2 → c 5 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k377 hu a2
   let p2:=nn (fun hu=>k78 hu p0 p1)
   let p3:=fun hu=>k334 hu p2
   let p4:=nn (fun hu=>k602 hu a0 a1 a2 a3)
   let p5:=fun hu=>k399 hu
   let p6:=fun hu=>k90 p4 hu
   let p7:=nn (fun hu=>k603 hu p6 a2 a3)
   let p8:=fun hu=>k298 hu p7
   let p9:=nn (fun hu=>k47 p5 p8 hu)
   let p10:=fun hu=>k297 p9 hu
   let p11:=fun hu=>k599 hu p3 a3
   let p12:=fun hu=>k370 hu p7
   let p13:=nn (fun hu=>k71 p11 p12 hu)
   let p14:=nn (fun hu=>k565 p4 p10 hu p13 a2)
   let p15:=nn (fun hu=>k425 p14 hu p10)
   let p16:=fun hu=>k337 hu p15
   let p17:=fun hu=>k112 hu p7
   let p18:=fun hu=>k110 hu a2
   let p19:=nn (fun hu=>k4 hu p17 p18)
   let p20:=fun hu=>k102 p19 hu
   let p21:=nn (fun hu=>k48 p20 hu a1)
   let p22:=fun hu=>k149 a3 hu
   let p23:=nn (fun hu=>k564 p21 p22 hu a0)
   let p24:=fun hu=>k199 p23 hu
   k60 p3 p16 p24
  have k605:c 26 ≠ 2 → c 54 = 2 → c 5 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k604 hu a0 a1 a2)
   let p1:=fun hu=>k7 p0 hu
   let p2:=fun hu=>k589 hu p1
   let p3:=fun hu=>k119 p0 hu
   let p4:=nn (fun hu=>k48 p3 hu a0)
   let p5:=fun hu=>k301 p4 hu
   let p6:=nn (fun hu=>k555 p0 hu)
   let p7:=fun hu=>k190 p6 hu
   k71 p2 p5 p7
  have k606:c 54 = 2 → c 5 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k605 hu a0 a1)
   let p1:=fun hu=>k121 hu p0
   let p2:=fun hu=>k589 hu p1
   let p3:=fun hu=>k302 p0 hu
   let p4:=nn (fun hu=>k71 p2 hu p3)
   let p5:=fun hu=>k373 p4 hu
   let p6:=fun hu=>k493 hu
   let p7:=nn (fun hu=>k92 hu p5 p6)
   let p8:=fun hu=>k389 hu p7
   let p9:=fun hu=>k393 a0 hu
   let p10:=fun hu=>k468 hu p9
   let p11:=fun hu=>k404 hu
   let p12:=fun hu=>k377 hu a0
   let p13:=nn (fun hu=>k78 hu p11 p12)
   let p14:=fun hu=>k370 p4 hu
   let p15:=fun hu=>k258 hu a0
   let p16:=fun hu=>k11 hu a1
   let p17:=fun hu=>k149 a1 hu
   let p18:=fun hu=>k196 hu p0
   let p19:=nn (fun hu=>k571 p10 p13 p14 p15 hu p16 p17 p18)
   let p20:=fun hu=>k344 hu p19
   let p21:=fun hu=>k146 a1 hu
   let p22:=fun hu=>k600 hu p20 p10 p21
   let p23:=nn (fun hu=>k32 hu p22 p15)
   let p24:=fun hu=>k253 p23 hu
   let p25:=nn (fun hu=>k61 p24 hu p20)
   let p26:=fun hu=>k340 p25 hu
   let p27:=fun hu=>k259 p23 hu
   let p28:=nn (fun hu=>k87 p27 p14 hu)
   let p29:=fun hu=>k388 hu p28
   k84 p8 p26 p29
  have k607:c 1 = 0 → c 35 ≠ 2 → c 41 = 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k370 a2 hu
   let p1:=nn (fun hu=>k436 a0 hu a3 p0)
   let p2:=fun hu=>k253 p1 hu
   let p3:=nn (fun hu=>k61 p2 hu a1)
   let p4:=fun hu=>k373 a2 hu
   let p5:=fun hu=>k493 hu
   let p6:=nn (fun hu=>k92 hu p4 p5)
   let p7:=fun hu=>k389 hu p6
   let p8:=fun hu=>k111 a0 hu
   let p9:=nn (fun hu=>k87 p8 p0 hu)
   let p10:=fun hu=>k388 hu p9
   let p11:=nn (fun hu=>k84 p7 hu p10)
   k340 p3 p11
  have k608:c 56 = 2 → c 41 = 1 → c 12 ≠ 2 → c 26 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k90 hu a0
   let p1:=fun hu=>k344 hu a0
   let p2:=fun hu=>k607 hu p1 a1 a4
   let p3:=fun hu=>k430 hu a3 p2 a4
   let p4:=fun hu=>k429 hu a3 p2 a4
   let p5:=fun hu=>k472 hu p0 p3 p4
   let p6:=fun hu=>k153 hu a0
   let p7:=nn (fun hu=>k10 hu p5 p6)
   let p8:=nn (fun hu=>k435 p2 hu a2 a3 a4)
   k142 p7 p8
  have k609:c 35 ≠ 2 → c 56 = 0 → c 41 = 1 → c 5 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k606 hu a3
   let p1:=fun hu=>k607 hu a0 a2 p0
   let p2:=fun hu=>k370 a2 hu
   let p3:=fun hu=>k442 hu p1 p0 p2
   let p4:=fun hu=>k146 a3 hu
   let p5:=fun hu=>k342 hu a1
   let p6:=nn (fun hu=>k561 p3 p0 p4 p5 hu)
   let p7:=fun hu=>k578 a1 hu p6
   let p8:=nn (fun hu=>k61 p5 hu a0)
   let p9:=fun hu=>k220 hu p6
   k558 a1 p7 p8 p9
  have k610:c 26 = 2 → c 41 ≠ 0 → c 5 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k399 hu
   let p1:=fun hu=>k606 hu a2
   let p2:=fun hu=>k146 a2 hu
   let p3:=fun hu=>k152 a2 hu
   let p4:=fun hu=>k302 a0 hu
   let p5:=nn (fun hu=>k71 a1 hu p4)
   let p6:=fun hu=>k196 hu a0
   let p7:=fun hu=>k49 hu a0
   let p8:=fun hu=>k608 hu p5 p6 p7 p1
   let p9:=nn (fun hu=>k89 hu p3 p8)
   let p10:=fun hu=>k342 hu p9
   let p11:=nn (fun hu=>k609 hu p9 p5 a2)
   let p12:=fun hu=>k255 hu p11
   let p13:=nn (fun hu=>k561 hu p1 p2 p10 p12)
   let p14:=fun hu=>k250 p13 hu
   let p15:=fun hu=>k292 hu p11
   let p16:=nn (fun hu=>k44 hu p2 p15)
   let p17:=fun hu=>k274 hu p16
   let p18:=fun hu=>k370 p5 hu
   let p19:=fun hu=>k402 hu
   let p20:=fun hu=>k158 hu p9
   let p21:=fun hu=>k395 hu
   let p22:=nn (fun hu=>k13 p20 p21 hu)
   let p23:=fun hu=>k157 p22 hu
   let p24:=nn (fun hu=>k83 p19 hu p23)
   let p25:=fun hu=>k329 hu p24
   let p26:=nn (fun hu=>k540 hu p14 p17 p11 p18 a1 p25 p8)
   let p27:=fun hu=>k296 hu p26
   let p28:=fun hu=>k259 p13 hu
   let p29:=nn (fun hu=>k87 p28 p18 hu)
   let p30:=fun hu=>k299 hu p29
   k47 p0 p27 p30
  have k611:c 41 = 1 → c 26 ≠ 2 → c 5 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k102 hu p1
   let p3:=fun hu=>k606 hu a2
   let p4:=fun hu=>k370 a0 hu
   let p5:=fun hu=>k442 hu p2 p3 p4
   let p6:=fun hu=>k146 a2 hu
   let p7:=fun hu=>k430 hu p0 p2 p3
   let p8:=fun hu=>k429 hu p0 p2 p3
   let p9:=nn (fun hu=>k472 a2 hu p7 p8)
   let p10:=nn (fun hu=>k609 hu p9 a0 a2)
   let p11:=fun hu=>k62 hu p10
   let p12:=fun hu=>k255 hu p10
   k561 p5 p3 p6 p11 p12
  have k612:c 35 = 2 → c 41 = 2 → c 5 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k62 hu a0
   let p1:=fun hu=>k255 hu a0
   let p2:=nn (fun hu=>k563 hu a1 a2 p0 p1)
   k606 p2 a2
  have k613:c 35 ≠ 0 → c 41 ≠ 0 → c 5 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k610 hu a1 a2
   let p1:=fun hu=>k611 hu p0 a2
   let p2:=nn (fun hu=>k71 a1 p1 hu)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k555 hu p3
   let p5:=fun hu=>k606 hu a2
   let p6:=nn (fun hu=>k563 p5 p2 a2 a0 hu)
   let p7:=fun hu=>k152 a2 hu
   let p8:=fun hu=>k560 p6 p7 hu p2
   let p9:=nn (fun hu=>k6 p4 hu p8)
   let p10:=fun hu=>k120 p9 hu
   let p11:=nn (fun hu=>k48 hu p10 p0)
   let p12:=fun hu=>k102 hu p11
   let p13:=fun hu=>k430 hu p10 p12 p5
   let p14:=fun hu=>k429 hu p10 p12 p5
   let p15:=nn (fun hu=>k472 a2 hu p13 p14)
   let p16:=fun hu=>k612 hu p2 a2
   let p17:=nn (fun hu=>k61 a0 hu p16)
   let p18:=fun hu=>k220 hu p6
   let p19:=nn (fun hu=>k558 p15 hu p17 p18)
   k578 p15 p19 p6
  have k614:c 41 ≠ 0 → c 5 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k613 hu a0 a1)
   let p1:=fun hu=>k342 p0 hu
   let p2:=fun hu=>k152 a1 hu
   let p3:=nn (fun hu=>k89 p1 p2 hu)
   let p4:=fun hu=>k383 hu p3
   let p5:=fun hu=>k606 hu a1
   let p6:=fun hu=>k610 hu a0 a1
   let p7:=fun hu=>k562 hu p4 p5 p6
   let p8:=fun hu=>k143 a1 hu
   let p9:=nn (fun hu=>k42 p7 p8 hu)
   let p10:=fun hu=>k193 hu p9
   let p11:=nn (fun hu=>k547 hu p10 p6 p7 p5)
   let p12:=fun hu=>k149 a1 hu
   let p13:=fun hu=>k611 hu p6 a1
   let p14:=nn (fun hu=>k71 a0 p13 hu)
   let p15:=fun hu=>k190 hu p14
   let p16:=fun hu=>k555 hu p15
   k564 p11 p12 p10 p16
  have k615:c 5 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k614 hu a0)
   let p1:=nn (fun hu=>k599 p0 hu a0)
   let p2:=fun hu=>k105 hu p1
   let p3:=fun hu=>k300 hu p0
   let p4:=nn (fun hu=>k589 p0 hu)
   let p5:=fun hu=>k121 p4 hu
   let p6:=nn (fun hu=>k48 p3 hu p5)
   let p7:=fun hu=>k103 hu p6
   let p8:=fun hu=>k369 p0 hu
   let p9:=fun hu=>k124 p4 hu
   let p10:=fun hu=>k606 hu a0
   let p11:=nn (fun hu=>k553 a0 p9 hu p5 p10)
   let p12:=fun hu=>k573 hu p11 p2 p5
   let p13:=nn (fun hu=>k87 p8 p12 hu)
   let p14:=fun hu=>k113 hu p13
   k4 p2 p7 p14
  have k616:c 56 = 2 → c 35 ≠ 0 → c 2 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k118 a2 hu
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k237 p2 hu
   let p4:=fun hu=>k615 hu
   let p5:=fun hu=>k153 hu a0
   let p6:=nn (fun hu=>k10 hu p4 p5)
   let p7:=fun hu=>k148 p6 hu
   let p8:=fun hu=>k124 a2 hu
   let p9:=nn (fun hu=>k72 p7 hu p8)
   let p10:=fun hu=>k280 hu p9
   let p11:=fun hu=>k145 p6 hu
   let p12:=fun hu=>k344 hu a0
   let p13:=nn (fun hu=>k61 a1 hu p12)
   let p14:=fun hu=>k291 hu p13
   let p15:=nn (fun hu=>k44 p11 p14 hu)
   let p16:=fun hu=>k276 hu p15
   k39 p3 p10 p16
  have k617:c 18 = 1 → c 31 ≠ 2 → c 14 = 1 → c 8 ≠ 1 → c 14 ≠ 0 → c 49 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=fun hu=>k248 a0 hu
   let p2:=nn (fun hu=>k56 hu p1 a1)
   let p3:=fun hu=>k175 hu p2
   let p4:=nn (fun hu=>k15 p3 a3 hu)
   let p5:=fun hu=>k134 hu a0
   let p6:=fun hu=>k30 hu a0
   let p7:=fun hu=>k416 hu p5 p6 a1
   let p8:=fun hu=>k222 a2 hu
   let p9:=nn (fun hu=>k36 p7 p8 hu)
   let p10:=fun hu=>k138 hu p9
   let p11:=nn (fun hu=>k9 hu p5 p10)
   let p12:=fun hu=>k130 p11 hu
   let p13:=fun hu=>k216 a2 hu
   let p14:=nn (fun hu=>k26 p12 p13 hu)
   let p15:=fun hu=>k229 p14 hu
   let p16:=nn (fun hu=>k79 hu a5 p15)
   let p17:=fun hu=>k265 hu p16
   let p18:=nn (fun hu=>k587 p4 hu p17 p1)
   let p19:=fun hu=>k316 hu p18
   let p20:=nn (fun hu=>k51 hu p0 p19)
   let p21:=fun hu=>k308 p20 hu
   let p22:=fun hu=>k355 hu p18
   let p23:=nn (fun hu=>k67 a6 hu p22)
   let p24:=fun hu=>k351 p23 hu
   let p25:=fun hu=>k166 hu p16
   let p26:=fun hu=>k161 hu a2
   let p27:=nn (fun hu=>k14 p25 p26 hu)
   let p28:=fun hu=>k165 p27 hu
   k74 p21 p24 p28
  have k618:c 49 = 0 → c 37 ≠ 2 → c 4 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu a0
   let p1:=nn (fun hu=>k64 p0 hu a1)
   let p2:=fun hu=>k140 hu p1
   let p3:=fun hu=>k227 hu a0
   let p4:=nn (fun hu=>k26 p3 a3 hu)
   let p5:=fun hu=>k132 hu p4
   k9 a2 p2 p5
  have k619:c 31 ≠ 2 → c 14 = 1 → c 8 ≠ 1 → c 18 ≠ 2 → c 14 ≠ 0 → c 39 ≠ 1 → c 49 ≠ 1 → c 13 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k161 hu a1
   let p1:=fun hu=>k617 hu a0 a1 a2 a4 a6 a8
   let p2:=nn (fun hu=>k29 hu p1 a3)
   let p3:=fun hu=>k203 hu p2
   let p4:=nn (fun hu=>k22 p3 a7 hu)
   let p5:=fun hu=>k208 p4 hu
   let p6:=fun hu=>k133 hu p2
   let p7:=fun hu=>k216 a1 hu
   let p8:=fun hu=>k618 hu p5 p6 p7
   let p9:=nn (fun hu=>k79 p8 a6 hu)
   let p10:=fun hu=>k168 hu p9
   let p11:=nn (fun hu=>k14 hu p0 p10)
   let p12:=fun hu=>k163 p11 hu
   let p13:=fun hu=>k244 p2 hu
   let p14:=fun hu=>k247 p2 hu
   let p15:=nn (fun hu=>k56 p14 hu a0)
   let p16:=fun hu=>k322 p15 hu
   let p17:=fun hu=>k358 hu p9
   let p18:=fun hu=>k528 hu p13 p16 p17
   let p19:=nn (fun hu=>k74 p12 p18 hu)
   let p20:=fun hu=>k361 hu p19
   let p21:=nn (fun hu=>k68 hu a5 p20)
   let p22:=fun hu=>k362 p21 hu
   let p23:=fun hu=>k310 hu p19
   let p24:=nn (fun hu=>k51 p13 hu p23)
   let p25:=fun hu=>k312 p24 hu
   let p26:=fun hu=>k211 p4 hu
   k75 p22 p25 p26
  have k620:c 49 = 2 → c 20 ≠ 0 → c 31 = 2 → c 7 ≠ 1 → c 39 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k267 hu a0
   let p1:=nn (fun hu=>k35 a1 hu p0)
   let p2:=fun hu=>k263 p1 hu
   let p3:=fun hu=>k539 a2 p2 a0 hu
   let p4:=nn (fun hu=>k68 p3 a4 hu)
   let p5:=fun hu=>k168 hu a0
   let p6:=nn (fun hu=>k14 hu a3 p5)
   let p7:=fun hu=>k163 p6 hu
   let p8:=fun hu=>k358 hu a0
   let p9:=nn (fun hu=>k67 a5 hu p8)
   let p10:=fun hu=>k351 p9 hu
   let p11:=nn (fun hu=>k74 p7 p10 hu)
   k361 p4 p11
  have k621:c 14 = 1 → c 8 ≠ 1 → c 18 ≠ 2 → c 14 ≠ 0 → c 39 ≠ 1 → c 49 ≠ 1 → c 13 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=nn (fun hu=>k619 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p2:=fun hu=>k270 hu p1
   let p3:=nn (fun hu=>k36 hu p0 p2)
   let p4:=fun hu=>k136 hu p3
   let p5:=fun hu=>k177 hu p1
   let p6:=nn (fun hu=>k15 hu a1 p5)
   let p7:=fun hu=>k169 p6 hu
   let p8:=fun hu=>k161 hu a0
   let p9:=fun hu=>k620 hu p7 p1 p8 a4 a7
   let p10:=nn (fun hu=>k79 hu a5 p9)
   let p11:=fun hu=>k216 a0 hu
   let p12:=nn (fun hu=>k618 p10 hu p4 p11)
   let p13:=fun hu=>k66 hu p12
   let p14:=fun hu=>k408 hu p4 a2 p13
   let p15:=fun hu=>k208 hu p12
   k22 p14 a6 p15
  have k622:c 49 = 0 → c 39 ≠ 2 → c 21 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k594 a0 a3 hu
   let p1:=nn (fun hu=>k36 hu p0 a2)
   let p2:=nn (fun hu=>k517 hu a1 a4 a0)
   k268 p1 p2
  have k623:c 8 ≠ 1 → c 18 ≠ 2 → c 14 ≠ 0 → c 39 ≠ 1 → c 16 ≠ 1 → c 49 ≠ 1 → c 13 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k621 hu a0 a1 a2 a3 a5 a6 a7
   let p1:=nn (fun hu=>k24 a2 p0 hu)
   let p2:=fun hu=>k226 p1 hu
   let p3:=nn (fun hu=>k68 hu a3 p2)
   let p4:=fun hu=>k362 p3 hu
   let p5:=fun hu=>k223 p1 hu
   let p6:=fun hu=>k622 hu p2 p5 a0 a2
   let p7:=nn (fun hu=>k79 p6 a5 hu)
   let p8:=fun hu=>k101 hu p7
   let p9:=fun hu=>k365 p3 hu
   let p10:=fun hu=>k358 hu p7
   let p11:=nn (fun hu=>k67 a7 hu p10)
   let p12:=fun hu=>k354 p11 hu
   let p13:=fun hu=>k539 hu p12 p7 p3
   let p14:=fun hu=>k538 hu p8 p9 a4 p13
   let p15:=nn (fun hu=>k36 hu p14 p5)
   let p16:=fun hu=>k268 p15 hu
   let p17:=nn (fun hu=>k56 p16 hu p13)
   let p18:=fun hu=>k248 hu p17
   let p19:=nn (fun hu=>k29 hu p18 a1)
   let p20:=fun hu=>k244 p19 hu
   let p21:=fun hu=>k359 p3 hu
   let p22:=fun hu=>k351 p11 hu
   let p23:=nn (fun hu=>k74 p21 p22 hu)
   let p24:=fun hu=>k310 hu p23
   let p25:=nn (fun hu=>k51 p20 hu p24)
   let p26:=fun hu=>k312 p25 hu
   let p27:=fun hu=>k203 hu p19
   let p28:=nn (fun hu=>k22 p27 a6 hu)
   let p29:=fun hu=>k211 p28 hu
   k75 p4 p26 p29
  have k624:c 49 ≠ 0 → c 46 ≠ 1 → c 31 ≠ 1 → c 20 ≠ 1 → c 0 ≠ 1 → c 18 ≠ 2 → c 14 ≠ 0 → c 39 ≠ 1 → c 16 ≠ 1 → c 49 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k79 a0 a9 hu)
   let p1:=fun hu=>k349 hu p0
   let p2:=fun hu=>k267 hu p0
   let p3:=nn (fun hu=>k35 hu a3 p2)
   let p4:=fun hu=>k262 p3 hu
   let p5:=fun hu=>k358 hu p0
   let p6:=nn (fun hu=>k67 a10 hu p5)
   let p7:=fun hu=>k354 p6 hu
   let p8:=nn (fun hu=>k76 p4 p7 hu)
   let p9:=fun hu=>k323 hu p8
   let p10:=nn (fun hu=>k56 hu a2 p9)
   let p11:=fun hu=>k247 hu p10
   let p12:=nn (fun hu=>k29 p11 hu a5)
   let p13:=fun hu=>k134 hu p12
   let p14:=fun hu=>k268 hu p10
   let p15:=fun hu=>k525 hu p1 p13 p14 a0
   let p16:=fun hu=>k101 hu p0
   let p17:=nn (fun hu=>k2 hu a4 p16)
   let p18:=fun hu=>k96 p17 hu
   let p19:=nn (fun hu=>k27 p18 a8 hu)
   let p20:=fun hu=>k236 p19 hu
   let p21:=nn (fun hu=>k77 hu a1 p20)
   let p22:=fun hu=>k365 hu p21
   let p23:=nn (fun hu=>k68 p22 a7 hu)
   let p24:=fun hu=>k226 hu p23
   k24 a6 p15 p24
  have k625:c 46 ≠ 1 → c 31 ≠ 1 → c 38 ≠ 0 → c 20 ≠ 1 → c 0 ≠ 1 → c 18 ≠ 2 → c 14 ≠ 0 → c 39 ≠ 1 → c 16 ≠ 1 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k624 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a2)
   let p1:=fun hu=>k166 hu p0
   let p2:=fun hu=>k99 hu p0
   let p3:=nn (fun hu=>k2 p2 a4 hu)
   let p4:=fun hu=>k98 p3 hu
   let p5:=nn (fun hu=>k27 hu a8 p4)
   let p6:=fun hu=>k234 p5 hu
   let p7:=nn (fun hu=>k77 p6 a0 hu)
   let p8:=fun hu=>k367 hu p7
   let p9:=fun hu=>k496 hu p8 a6 p0
   let p10:=nn (fun hu=>k24 a6 p9 hu)
   let p11:=fun hu=>k162 hu p10
   let p12:=nn (fun hu=>k14 p1 hu p11)
   let p13:=nn (fun hu=>k68 hu a7 p8)
   let p14:=fun hu=>k359 p13 hu
   let p15:=fun hu=>k273 hu p7
   let p16:=nn (fun hu=>k537 p0 hu p6 p8 p15 a6)
   let p17:=fun hu=>k315 hu p16
   let p18:=fun hu=>k265 hu p0
   let p19:=nn (fun hu=>k35 p18 a3 hu)
   let p20:=fun hu=>k264 p19 hu
   let p21:=fun hu=>k412 hu p17 p20 a2
   let p22:=nn (fun hu=>k74 p14 hu p21)
   k164 p12 p22
  have k626:c 18 ≠ 2 → c 14 ≠ 0 → c 38 ≠ 0 → c 39 ≠ 1 → c 16 ≠ 1 → c 49 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k623 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k179 p0 hu
   let p2:=fun hu=>k176 p0 hu
   let p3:=fun hu=>k170 p0 hu
   let p4:=fun hu=>k94 hu p0
   k625 p1 p2 a2 p3 p4 a0 a1 a3 a4 a5
  have k627:c 49 = 0 → c 0 ≠ 1 → c 20 ≠ 1 → c 31 = 0 → c 29 ≠ 2 → c 14 ≠ 0 → c 16 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k166 hu a0
   let p1:=fun hu=>k321 a3 hu
   let p2:=fun hu=>k265 hu a0
   let p3:=nn (fun hu=>k35 p2 a2 hu)
   let p4:=fun hu=>k264 p3 hu
   let p5:=nn (fun hu=>k76 p1 hu p4)
   let p6:=fun hu=>k315 hu p5
   let p7:=nn (fun hu=>k51 hu p6 a4)
   let p8:=fun hu=>k308 p7 hu
   let p9:=fun hu=>k412 hu p6 p4 a7
   let p10:=nn (fun hu=>k74 p8 hu p9)
   let p11:=fun hu=>k164 hu p10
   let p12:=fun hu=>k99 hu a0
   let p13:=nn (fun hu=>k2 p12 a1 hu)
   let p14:=fun hu=>k98 p13 hu
   let p15:=nn (fun hu=>k27 hu a6 p14)
   let p16:=fun hu=>k234 p15 hu
   let p17:=nn (fun hu=>k494 a3 p4 p16 hu p2)
   let p18:=fun hu=>k222 hu p17
   let p19:=nn (fun hu=>k24 a5 p18 hu)
   let p20:=fun hu=>k162 hu p19
   k14 p0 p11 p20
  have k628:c 0 ≠ 1 → c 46 ≠ 1 → c 20 ≠ 1 → c 31 = 0 → c 44 ≠ 0 → c 29 ≠ 2 → c 14 ≠ 0 → c 16 ≠ 1 → c 49 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k627 hu a0 a2 a3 a5 a6 a7 a9
   let p1:=nn (fun hu=>k79 p0 a8 hu)
   let p2:=fun hu=>k101 hu p1
   let p3:=nn (fun hu=>k2 hu a0 p2)
   let p4:=fun hu=>k96 p3 hu
   let p5:=nn (fun hu=>k27 p4 a7 hu)
   let p6:=fun hu=>k233 p5 hu
   let p7:=nn (fun hu=>k75 a4 hu p6)
   let p8:=fun hu=>k358 hu p1
   let p9:=nn (fun hu=>k67 a9 hu p8)
   let p10:=fun hu=>k351 p9 hu
   let p11:=fun hu=>k236 p5 hu
   let p12:=nn (fun hu=>k77 hu a1 p11)
   let p13:=fun hu=>k365 hu p12
   k545 p7 p10 a5 p13
  have k629:c 46 ≠ 1 → c 20 ≠ 1 → c 31 = 0 → c 44 ≠ 0 → c 29 ≠ 2 → c 14 ≠ 0 → c 16 ≠ 1 → c 49 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k175 hu a2
   let p1:=nn (fun hu=>k628 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p2:=fun hu=>k94 p1 hu
   let p3:=nn (fun hu=>k15 p0 p2 hu)
   let p4:=fun hu=>k171 p3 hu
   let p5:=nn (fun hu=>k35 hu a1 p4)
   let p6:=fun hu=>k265 p5 hu
   let p7:=nn (fun hu=>k79 p6 a7 hu)
   let p8:=fun hu=>k358 hu p7
   let p9:=nn (fun hu=>k67 a8 hu p8)
   let p10:=fun hu=>k3 hu p1
   let p11:=nn (fun hu=>k418 p3 a0 p10 hu)
   let p12:=fun hu=>k233 p11 hu
   let p13:=nn (fun hu=>k75 a3 hu p12)
   let p14:=fun hu=>k180 p3 hu
   let p15:=nn (fun hu=>k77 hu a0 p14)
   let p16:=fun hu=>k365 hu p15
   let p17:=nn (fun hu=>k545 p13 hu a4 p16)
   k351 p9 p17
  have k630:c 20 ≠ 1 → c 31 = 0 → c 44 ≠ 0 → c 37 ≠ 0 → c 29 ≠ 2 → c 14 ≠ 0 → c 16 ≠ 1 → c 49 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k268 hu a1
   let p1:=nn (fun hu=>k629 hu a0 a1 a2 a4 a5 a6 a7 a8)
   let p2:=fun hu=>k272 hu p1
   let p3:=nn (fun hu=>k36 p0 p2 hu)
   let p4:=fun hu=>k223 hu p3
   let p5:=nn (fun hu=>k24 a5 hu p4)
   let p6:=fun hu=>k175 hu a1
   let p7:=fun hu=>k179 hu p1
   let p8:=nn (fun hu=>k15 p6 p7 hu)
   let p9:=fun hu=>k171 p8 hu
   let p10:=nn (fun hu=>k35 hu a0 p9)
   let p11:=fun hu=>k265 p10 hu
   let p12:=nn (fun hu=>k79 p11 a7 hu)
   let p13:=fun hu=>k349 hu p12
   let p14:=nn (fun hu=>k525 p5 p13 hu p0 p11)
   let p15:=nn (fun hu=>k64 a3 hu p13)
   k140 p14 p15
  have k631:c 49 ≠ 0 → c 21 ≠ 0 → c 37 ≠ 0 → c 31 ≠ 2 → c 18 ≠ 0 → c 14 ≠ 0 → c 39 ≠ 1 → c 16 ≠ 1 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k79 a0 a8 hu)
   let p1:=fun hu=>k349 hu p0
   let p2:=nn (fun hu=>k64 a2 hu p1)
   let p3:=fun hu=>k140 hu p2
   let p4:=fun hu=>k525 hu p1 p3 a1 a0
   let p5:=nn (fun hu=>k24 a5 p4 hu)
   let p6:=fun hu=>k226 p5 hu
   let p7:=nn (fun hu=>k68 hu a6 p6)
   let p8:=fun hu=>k223 p5 hu
   let p9:=nn (fun hu=>k536 p0 a2 a4 hu p8 a7 a3)
   k365 p7 p9
  have k632:c 31 = 0 → c 44 ≠ 0 → c 37 ≠ 0 → c 31 ≠ 2 → c 29 ≠ 2 → c 18 ≠ 0 → c 14 ≠ 0 → c 39 ≠ 1 → c 16 ≠ 1 → c 49 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k321 a0 hu
   let p1:=nn (fun hu=>k630 hu a0 a1 a2 a4 a6 a8 a9 a10)
   let p2:=fun hu=>k263 p1 hu
   let p3:=nn (fun hu=>k76 p0 p2 hu)
   let p4:=fun hu=>k355 hu p3
   let p5:=nn (fun hu=>k67 a10 hu p4)
   let p6:=fun hu=>k351 p5 hu
   let p7:=fun hu=>k268 hu a0
   let p8:=nn (fun hu=>k631 hu p7 a2 a3 a5 a6 a7 a8 a9)
   let p9:=fun hu=>k170 hu p1
   let p10:=fun hu=>k594 p8 p9 hu
   let p11:=nn (fun hu=>k36 p7 p10 hu)
   let p12:=fun hu=>k223 hu p11
   let p13:=nn (fun hu=>k24 a6 hu p12)
   let p14:=nn (fun hu=>k496 p13 hu a6 p8)
   let p15:=fun hu=>k69 hu p14
   let p16:=fun hu=>k545 hu p6 a4 p15
   let p17:=fun hu=>k364 p14 hu
   k75 a1 p16 p17
  have k633:c 39 = 2 → c 31 = 1 → c 44 ≠ 0 → c 37 ≠ 0 → c 29 ≠ 2 → c 4 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k364 a0 hu
   let p1:=nn (fun hu=>k75 a2 hu p0)
   let p2:=fun hu=>k69 hu a0
   let p3:=nn (fun hu=>k545 p1 hu a4 p2)
   let p4:=fun hu=>k351 hu p3
   let p5:=fun hu=>k312 hu p1
   let p6:=nn (fun hu=>k495 a1 hu p5 a2 a5 a3)
   let p7:=fun hu=>k355 hu p6
   k67 a6 p4 p7
  have k634:c 14 ≠ 0 → c 13 ≠ 1 → c 38 ≠ 0 → c 39 ≠ 1 → c 16 ≠ 1 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k626 hu a0 a2 a3 a4 a5 a1)
   let p1:=fun hu=>k205 hu p0
   let p2:=nn (fun hu=>k22 hu a1 p1)
   let p3:=fun hu=>k209 p2 hu
   let p4:=fun hu=>k206 p2 hu
   let p5:=fun hu=>k249 p0 hu
   let p6:=fun hu=>k246 p0 hu
   let p7:=fun hu=>k31 hu p0
   let p8:=fun hu=>k632 hu p3 p4 p5 p6 p7 a0 a3 a4 a5 a2
   let p9:=nn (fun hu=>k56 p8 hu p5)
   let p10:=fun hu=>k135 hu p0
   let p11:=fun hu=>k633 hu p9 p3 p4 p6 p10 a2
   let p12:=fun hu=>k517 p8 p11 a0 hu
   let p13:=nn (fun hu=>k79 p12 a5 hu)
   let p14:=nn (fun hu=>k68 hu a3 p11)
   let p15:=fun hu=>k365 p14 hu
   let p16:=nn (fun hu=>k631 p12 hu p4 p5 p7 a0 a3 a4 a5)
   let p17:=fun hu=>k37 p16 hu
   k536 p13 p4 p7 p15 p17 a4 p5
  have k635:c 35 ≠ 0 → c 54 ≠ 2 → c 41 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k402 hu
   let p2:=fun hu=>k372 a2 hu
   let p3:=fun hu=>k493 hu
   let p4:=nn (fun hu=>k92 p2 hu p3)
   let p5:=fun hu=>k384 hu p4
   let p6:=nn (fun hu=>k83 p1 p5 hu)
   let p7:=fun hu=>k157 hu p6
   let p8:=nn (fun hu=>k13 hu p0 p7)
   let p9:=fun hu=>k158 p8 hu
   let p10:=nn (fun hu=>k589 a2 hu)
   let p11:=fun hu=>k616 hu a0 p10
   let p12:=nn (fun hu=>k89 p9 hu p11)
   let p13:=fun hu=>k343 hu p12
   let p14:=nn (fun hu=>k61 a0 p13 hu)
   let p15:=fun hu=>k292 hu p14
   let p16:=fun hu=>k398 hu
   let p17:=fun hu=>k118 p10 hu
   let p18:=nn (fun hu=>k28 hu p16 p17)
   let p19:=fun hu=>k237 p18 hu
   let p20:=fun hu=>k534 hu p15 p19 a1
   let p21:=fun hu=>k255 hu p14
   let p22:=nn (fun hu=>k32 hu p20 p21)
   let p23:=fun hu=>k218 hu p22
   let p24:=fun hu=>k213 hu p12
   let p25:=fun hu=>k154 p8 hu
   let p26:=fun hu=>k341 p14 hu
   let p27:=nn (fun hu=>k506 p4 p26 hu)
   let p28:=fun hu=>k327 p27 hu
   let p29:=fun hu=>k231 hu p27
   let p30:=fun hu=>k379 hu p12
   k634 p23 p24 p25 p28 p29 p30
  have k636:c 54 ≠ 2 → c 41 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k635 hu a0 a1)
   let p1:=fun hu=>k369 a1 hu
   let p2:=fun hu=>k339 p0 hu
   let p3:=fun hu=>k372 a1 hu
   let p4:=fun hu=>k493 hu
   let p5:=nn (fun hu=>k92 p3 hu p4)
   let p6:=fun hu=>k390 hu p5
   let p7:=nn (fun hu=>k84 p2 p6 hu)
   let p8:=fun hu=>k388 p7 hu
   let p9:=nn (fun hu=>k87 p1 hu p8)
   let p10:=nn (fun hu=>k549 p0 p9 hu)
   let p11:=fun hu=>k153 hu p10
   let p12:=fun hu=>k615 hu
   let p13:=fun hu=>k290 hu p0
   let p14:=fun hu=>k253 hu p0
   let p15:=fun hu=>k260 hu p9
   let p16:=nn (fun hu=>k32 p14 p15 hu)
   let p17:=fun hu=>k252 p16 hu
   let p18:=fun hu=>k431 hu p13 p17
   k595 p11 a0 p12 p18 p17 p14
  have k637:c 55 = 2 → c 58 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k399 hu
   let p1:=fun hu=>k299 hu a0
   let p2:=nn (fun hu=>k47 p0 hu p1)
   let p3:=fun hu=>k388 hu a0
   let p4:=nn (fun hu=>k506 a1 p3 hu)
   k294 p2 p4
  have k638:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k369 a0 hu
   let p1:=fun hu=>k372 a0 hu
   let p2:=fun hu=>k493 hu
   let p3:=nn (fun hu=>k92 p1 hu p2)
   let p4:=fun hu=>k637 hu p3
   let p5:=nn (fun hu=>k87 p0 hu p4)
   let p6:=fun hu=>k260 hu p5
   let p7:=nn (fun hu=>k636 hu a0)
   let p8:=fun hu=>k258 hu p7
   let p9:=nn (fun hu=>k32 hu p6 p8)
   let p10:=fun hu=>k218 hu p9
   let p11:=fun hu=>k395 hu
   let p12:=fun hu=>k402 hu
   let p13:=fun hu=>k384 hu p3
   let p14:=nn (fun hu=>k83 p12 p13 hu)
   let p15:=fun hu=>k157 hu p14
   let p16:=nn (fun hu=>k13 hu p11 p15)
   let p17:=fun hu=>k158 p16 hu
   let p18:=fun hu=>k253 p9 hu
   let p19:=nn (fun hu=>k589 a0 hu)
   let p20:=fun hu=>k616 hu p18 p19
   let p21:=nn (fun hu=>k89 p17 hu p20)
   let p22:=fun hu=>k213 hu p21
   let p23:=fun hu=>k154 p16 hu
   let p24:=fun hu=>k343 hu p21
   let p25:=nn (fun hu=>k61 p18 p24 hu)
   let p26:=fun hu=>k341 p25 hu
   let p27:=nn (fun hu=>k506 p3 p26 hu)
   let p28:=fun hu=>k327 p27 hu
   let p29:=fun hu=>k231 hu p27
   let p30:=fun hu=>k379 hu p21
   k634 p10 p22 p23 p28 p29 p30
  have k639:c 56 = 2 → c 22 ≠ 0 → c 2 ≠ 0 → c 35 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k616 a0 a3 hu
   let p1:=nn (fun hu=>k6 a2 hu p0)
   let p2:=fun hu=>k120 p1 hu
   let p3:=fun hu=>k615 hu
   let p4:=nn (fun hu=>k574 hu p2 p3 a4)
   let p5:=fun hu=>k153 hu a0
   let p6:=nn (fun hu=>k10 hu p3 p5)
   let p7:=fun hu=>k148 p6 hu
   let p8:=fun hu=>k123 p1 hu
   let p9:=nn (fun hu=>k72 p7 p8 hu)
   k202 p4 p9
  have k640:c 55 = 1 → c 53 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k402 hu
   let p2:=fun hu=>k387 hu a0
   let p3:=nn (fun hu=>k84 hu p2 a1)
   let p4:=fun hu=>k331 hu p3
   let p5:=fun hu=>k399 hu
   let p6:=fun hu=>k298 hu a0
   let p7:=nn (fun hu=>k47 p5 p6 hu)
   let p8:=fun hu=>k295 p7 hu
   let p9:=nn (fun hu=>k59 p4 hu p8)
   let p10:=fun hu=>k329 p9 hu
   let p11:=nn (fun hu=>k83 p1 p10 hu)
   let p12:=fun hu=>k157 hu p11
   let p13:=nn (fun hu=>k13 hu p0 p12)
   let p14:=fun hu=>k158 p13 hu
   let p15:=fun hu=>k398 hu
   let p16:=fun hu=>k400 hu
   let p17:=fun hu=>k389 p3 hu
   let p18:=fun hu=>k426 a0 hu
   let p19:=nn (fun hu=>k92 p17 hu p18)
   let p20:=fun hu=>k304 hu p19
   let p21:=nn (fun hu=>k50 p16 p20 hu)
   let p22:=fun hu=>k239 hu p21
   let p23:=nn (fun hu=>k28 hu p15 p22)
   let p24:=fun hu=>k237 p23 hu
   let p25:=fun hu=>k638 hu
   let p26:=fun hu=>k370 hu a0
   let p27:=nn (fun hu=>k71 p25 p26 hu)
   let p28:=fun hu=>k190 hu p27
   let p29:=fun hu=>k555 hu p28
   let p30:=fun hu=>k339 hu p3
   let p31:=fun hu=>k302 hu p27
   let p32:=fun hu=>k639 hu p24 p29 p30 p31
   let p33:=nn (fun hu=>k89 p14 hu p32)
   let p34:=fun hu=>k213 hu p33
   let p35:=fun hu=>k154 p13 hu
   let p36:=fun hu=>k327 p9 hu
   let p37:=fun hu=>k231 hu p9
   let p38:=fun hu=>k379 hu p33
   let p39:=nn (fun hu=>k634 hu p34 p35 p36 p37 p38)
   let p40:=fun hu=>k218 p39 hu
   let p41:=fun hu=>k260 hu a0
   let p42:=fun hu=>k343 hu p33
   let p43:=nn (fun hu=>k61 p30 p42 hu)
   let p44:=fun hu=>k255 hu p43
   k32 p40 p41 p44
  have k641:c 53 = 0 → c 55 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k386 a0 hu
   let p1:=nn (fun hu=>k87 p0 a1 hu)
   let p2:=fun hu=>k389 a0 hu
   let p3:=fun hu=>k493 hu
   let p4:=nn (fun hu=>k92 p2 hu p3)
   k637 p1 p4
  have k642:c 22 ≠ 0 → c 35 = 2 → c 56 = 1 → c 56 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k382 hu a2
   let p1:=fun hu=>k640 hu a4
   let p2:=fun hu=>k638 hu
   let p3:=fun hu=>k641 hu p1
   let p4:=nn (fun hu=>k84 p3 hu a4)
   let p5:=fun hu=>k332 hu p4
   let p6:=nn (fun hu=>k540 p0 hu a0 a1 p1 p2 p5 a3)
   let p7:=fun hu=>k287 hu p6
   let p8:=fun hu=>k54 p6 hu
   let p9:=fun hu=>k292 hu a1
   k522 p7 p8 p9 a0
  have k643:c 35 = 2 → c 56 = 1 → c 56 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k642 hu a0 a1 a2 a3)
   let p1:=fun hu=>k152 hu a1
   let p2:=fun hu=>k40 p0 hu
   let p3:=fun hu=>k640 hu a3
   let p4:=fun hu=>k274 p0 hu
   let p5:=fun hu=>k255 hu a0
   let p6:=fun hu=>k638 hu
   let p7:=nn (fun hu=>k568 p2 p3 p1 hu p4 p5 p6)
   let p8:=fun hu=>k53 p7 hu
   let p9:=fun hu=>k250 hu p7
   k510 p0 p1 p8 p9 p3 p6
  have k644:c 30 ≠ 2 → c 22 ≠ 0 → c 30 ≠ 1 → c 24 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k522 a3 a0 hu a1)
   let p1:=fun hu=>k147 hu p0
   let p2:=nn (fun hu=>k52 hu a2 a0)
   let p3:=nn (fun hu=>k468 p2 hu)
   let p4:=fun hu=>k393 hu p3
   let p5:=fun hu=>k615 hu
   let p6:=fun hu=>k431 hu a3 a0
   k595 p1 p4 p5 p6 a0 a4
  have k645:c 56 = 1 → c 56 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k343 hu a0
   let p1:=fun hu=>k643 hu a0 a1 a2
   let p2:=nn (fun hu=>k61 hu p0 p1)
   let p3:=fun hu=>k253 hu p2
   let p4:=fun hu=>k152 hu a0
   let p5:=fun hu=>k586 hu p0 p4 a1 p3
   let p6:=fun hu=>k640 hu a2
   let p7:=fun hu=>k638 hu
   let p8:=fun hu=>k510 hu p4 p5 p3 p6 p7
   let p9:=fun hu=>k290 hu p2
   let p10:=nn (fun hu=>k644 hu p8 p5 p9 p3)
   let p11:=fun hu=>k54 hu p10
   let p12:=fun hu=>k382 hu a0
   let p13:=fun hu=>k641 hu p6
   let p14:=nn (fun hu=>k84 p13 hu a2)
   let p15:=fun hu=>k332 hu p14
   let p16:=fun hu=>k505 hu p11 p12 p8 a1 p15
   let p17:=fun hu=>k252 hu p10
   k32 p3 p16 p17
  have k646:c 54 = 2 → c 22 ≠ 0 → c 19 ≠ 2 → c 5 ≠ 0 → c 56 ≠ 2 → c 55 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k393 a0 hu
   let p1:=fun hu=>k468 hu p0
   let p2:=fun hu=>k404 hu
   let p3:=fun hu=>k377 hu a0
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k638 hu
   let p6:=fun hu=>k334 hu p4
   let p7:=fun hu=>k110 hu a0
   let p8:=fun hu=>k500 hu p5 p6 p7 a5
   let p9:=nn (fun hu=>k571 p1 p4 a5 a2 a4 a3 hu p8)
   let p10:=fun hu=>k501 hu p5 p7 a5
   let p11:=fun hu=>k606 a0 hu
   let p12:=nn (fun hu=>k574 p8 p10 p11 hu)
   let p13:=fun hu=>k121 hu p12
   k502 p9 p13 a1
  have k647:c 22 ≠ 0 → c 56 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k399 hu
   let p1:=fun hu=>k638 hu
   let p2:=fun hu=>k645 hu a1 a2
   let p3:=nn (fun hu=>k89 hu p2 a1)
   let p4:=fun hu=>k342 hu p3
   let p5:=fun hu=>k640 hu a2
   let p6:=fun hu=>k641 hu p5
   let p7:=nn (fun hu=>k84 p6 hu a2)
   let p8:=fun hu=>k340 hu p7
   let p9:=nn (fun hu=>k61 p4 p8 hu)
   let p10:=fun hu=>k255 hu p9
   let p11:=fun hu=>k151 hu p3
   let p12:=fun hu=>k646 hu a0 p10 p11 a1 p5
   let p13:=fun hu=>k615 hu
   let p14:=nn (fun hu=>k10 p11 p13 hu)
   let p15:=fun hu=>k147 p14 hu
   let p16:=nn (fun hu=>k570 p12 p5 p10 a0 p15 hu)
   let p17:=fun hu=>k105 p16 hu
   let p18:=fun hu=>k5 p16 hu
   let p19:=nn (fun hu=>k504 p1 p17 p18 p15 p5 hu a0 a1)
   let p20:=fun hu=>k296 hu p19
   let p21:=fun hu=>k111 p16 hu
   let p22:=nn (fun hu=>k87 p21 p5 hu)
   let p23:=fun hu=>k299 hu p22
   k47 p0 p20 p23
  have k648:c 56 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k647 hu a0 a1)
   let p1:=fun hu=>k615 hu
   let p2:=fun hu=>k40 p0 hu
   let p3:=fun hu=>k640 hu a1
   let p4:=fun hu=>k274 p0 hu
   let p5:=fun hu=>k645 hu a0 a1
   let p6:=nn (fun hu=>k89 hu p5 a0)
   let p7:=fun hu=>k342 hu p6
   let p8:=fun hu=>k641 hu p3
   let p9:=nn (fun hu=>k84 p8 hu a1)
   let p10:=fun hu=>k340 hu p9
   let p11:=nn (fun hu=>k61 p7 p10 hu)
   let p12:=fun hu=>k255 hu p11
   let p13:=fun hu=>k638 hu
   let p14:=nn (fun hu=>k568 p2 p3 p1 hu p4 p12 p13)
   let p15:=fun hu=>k53 p14 hu
   let p16:=fun hu=>k250 hu p14
   k510 p0 p1 p15 p16 p3 p13
  have k649:c 22 = 0 → c 53 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k40 a0 hu
   let p1:=fun hu=>k640 hu a1
   let p2:=fun hu=>k615 hu
   let p3:=fun hu=>k641 hu p1
   let p4:=nn (fun hu=>k84 p3 hu a1)
   let p5:=fun hu=>k340 hu p4
   let p6:=nn (fun hu=>k648 hu a1)
   let p7:=fun hu=>k344 hu p6
   let p8:=nn (fun hu=>k61 hu p5 p7)
   let p9:=fun hu=>k253 hu p8
   let p10:=fun hu=>k638 hu
   let p11:=nn (fun hu=>k510 a0 p2 hu p9 p1 p10)
   let p12:=fun hu=>k53 hu p11
   let p13:=fun hu=>k274 a0 hu
   let p14:=fun hu=>k153 hu p6
   let p15:=fun hu=>k277 a0 hu
   let p16:=fun hu=>k403 hu
   let p17:=nn (fun hu=>k63 p15 p16 hu)
   let p18:=fun hu=>k318 hu p17
   let p19:=nn (fun hu=>k595 p14 hu p2 p0 p18 p9)
   let p20:=fun hu=>k258 hu p19
   k568 p0 p1 p2 p12 p13 p20 p10
  have k650:c 19 = 2 → c 53 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k648 hu a1)
   let p1:=fun hu=>k153 hu p0
   let p2:=fun hu=>k258 a0 hu
   let p3:=fun hu=>k615 hu
   let p4:=fun hu=>k252 a0 hu
   let p5:=fun hu=>k34 hu a0
   let p6:=nn (fun hu=>k595 p1 p2 p3 hu p4 p5)
   let p7:=fun hu=>k640 hu a1
   let p8:=fun hu=>k641 hu p7
   let p9:=nn (fun hu=>k84 p8 hu a1)
   let p10:=fun hu=>k340 hu p9
   let p11:=fun hu=>k649 hu a1
   let p12:=nn (fun hu=>k533 a0 p10 hu p11)
   k276 p6 p12
  have k651:c 53 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k615 hu
   let p1:=nn (fun hu=>k84 a0 hu a1)
   let p2:=fun hu=>k340 hu p1
   let p3:=nn (fun hu=>k648 hu a1)
   let p4:=fun hu=>k344 hu p3
   let p5:=nn (fun hu=>k61 hu p2 p4)
   let p6:=fun hu=>k253 hu p5
   let p7:=fun hu=>k650 hu a1
   let p8:=nn (fun hu=>k32 p6 hu p7)
   let p9:=fun hu=>k251 p8 hu
   let p10:=fun hu=>k153 hu p3
   let p11:=nn (fun hu=>k596 hu p0 p9 p10 p6)
   let p12:=fun hu=>k320 p11 hu
   let p13:=fun hu=>k454 hu p12
   let p14:=fun hu=>k404 hu
   let p15:=fun hu=>k289 hu p11
   let p16:=fun hu=>k332 hu p1
   let p17:=fun hu=>k90 hu p3
   let p18:=fun hu=>k583 hu p15 p7 p9 p16 p0 p17 p6
   let p19:=nn (fun hu=>k78 hu p14 p18)
   let p20:=fun hu=>k334 hu p19
   let p21:=fun hu=>k387 p1 hu
   let p22:=fun hu=>k54 hu p11
   let p23:=nn (fun hu=>k10 hu p0 p10)
   let p24:=fun hu=>k145 p23 hu
   let p25:=fun hu=>k638 hu
   let p26:=nn (fun hu=>k568 hu p21 p0 p22 p24 p7 p25)
   let p27:=fun hu=>k41 hu p26
   k598 p0 p13 p20 p9 p27 p3 p6
  have k652:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k344 a0 hu
   let p1:=fun hu=>k341 a0 hu
   k648 p0 p1
  have k653:c 55 = 2 → False :=fun a0=>
   let p0:=fun hu=>k88 hu a0
   let p1:=fun hu=>k641 hu p0
   let p2:=fun hu=>k388 hu a0
   k651 p1 p2
  have k654:c 19 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k638 hu
   let p1:=fun hu=>k404 hu
   let p2:=nn (fun hu=>k32 a0 hu a1)
   let p3:=fun hu=>k615 hu
   let p4:=fun hu=>k251 p2 hu
   let p5:=fun hu=>k260 p2 hu
   let p6:=fun hu=>k510 hu p3 p4 a0 p5 p0
   let p7:=fun hu=>k254 p2 hu
   let p8:=fun hu=>k652 hu
   let p9:=nn (fun hu=>k61 hu p7 p8)
   let p10:=fun hu=>k290 hu p9
   let p11:=nn (fun hu=>k644 hu p6 p4 p10 a0)
   let p12:=fun hu=>k289 hu p11
   let p13:=nn (fun hu=>k534 p2 p12 p6 hu)
   let p14:=fun hu=>k377 hu p13
   let p15:=nn (fun hu=>k78 hu p1 p14)
   let p16:=fun hu=>k334 hu p15
   let p17:=fun hu=>k110 hu p13
   let p18:=fun hu=>k500 hu p0 p16 p17 p5
   let p19:=fun hu=>k501 hu p0 p17 p5
   let p20:=nn (fun hu=>k574 p18 p19 p3 hu)
   let p21:=fun hu=>k121 hu p20
   let p22:=fun hu=>k502 hu p21 p6
   let p23:=fun hu=>k342 p9 hu
   let p24:=fun hu=>k320 p11 hu
   let p25:=fun hu=>k454 hu p24
   let p26:=fun hu=>k54 hu p11
   let p27:=nn (fun hu=>k568 hu p5 p3 p26 p10 a1 p0)
   let p28:=fun hu=>k41 hu p27
   let p29:=fun hu=>k598 p3 p25 p16 p4 p28 hu a0
   let p30:=nn (fun hu=>k89 p23 hu p29)
   let p31:=fun hu=>k382 hu p30
   k503 p22 p18 p16 p12 p31 p6 p29
  have k655:c 24 ≠ 0 → c 19 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k638 hu
   let p1:=fun hu=>k259 a1 hu
   let p2:=fun hu=>k653 hu
   let p3:=nn (fun hu=>k87 p1 hu p2)
   let p4:=fun hu=>k370 hu p3
   let p5:=nn (fun hu=>k71 p0 p4 hu)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k555 hu p6
   let p8:=fun hu=>k615 hu
   let p9:=fun hu=>k253 a1 hu
   let p10:=fun hu=>k652 hu
   let p11:=nn (fun hu=>k61 p9 hu p10)
   let p12:=fun hu=>k291 hu p11
   let p13:=nn (fun hu=>k44 a0 p12 hu)
   let p14:=fun hu=>k147 hu p13
   let p15:=nn (fun hu=>k10 hu p8 p14)
   let p16:=fun hu=>k151 p15 hu
   let p17:=fun hu=>k343 p11 hu
   let p18:=nn (fun hu=>k89 p16 p17 hu)
   let p19:=fun hu=>k616 p18 p9 hu
   let p20:=nn (fun hu=>k6 p7 hu p19)
   let p21:=fun hu=>k120 p20 hu
   let p22:=fun hu=>k302 hu p5
   let p23:=nn (fun hu=>k639 p18 hu p7 p9 p22)
   let p24:=fun hu=>k433 hu p21 p23
   k574 p24 p21 p8 p22
  have k656:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k253 a0 hu
   let p1:=fun hu=>k652 hu
   let p2:=nn (fun hu=>k61 p0 hu p1)
   let p3:=fun hu=>k343 p2 hu
   let p4:=nn (fun hu=>k655 hu a0)
   let p5:=fun hu=>k145 hu p4
   let p6:=fun hu=>k615 hu
   let p7:=nn (fun hu=>k10 p5 p6 hu)
   let p8:=fun hu=>k153 p7 hu
   let p9:=nn (fun hu=>k89 hu p3 p8)
   let p10:=fun hu=>k381 hu p9
   let p11:=fun hu=>k399 hu
   let p12:=fun hu=>k259 a0 hu
   let p13:=fun hu=>k653 hu
   let p14:=nn (fun hu=>k87 p12 hu p13)
   let p15:=fun hu=>k298 hu p14
   let p16:=nn (fun hu=>k47 p11 p15 hu)
   let p17:=fun hu=>k297 p16 hu
   let p18:=nn (fun hu=>k81 p10 hu p17)
   let p19:=fun hu=>k283 hu p18
   let p20:=fun hu=>k144 p7 hu
   let p21:=nn (fun hu=>k42 hu p19 p20)
   let p22:=fun hu=>k191 hu p21
   let p23:=fun hu=>k638 hu
   let p24:=fun hu=>k370 hu p14
   let p25:=nn (fun hu=>k71 p23 p24 hu)
   let p26:=fun hu=>k302 hu p25
   let p27:=nn (fun hu=>k573 p14 p21 hu p26)
   let p28:=fun hu=>k102 p27 hu
   let p29:=nn (fun hu=>k48 p28 hu p26)
   let p30:=fun hu=>k195 hu p29
   let p31:=fun hu=>k105 p27 hu
   let p32:=nn (fun hu=>k425 p21 hu p17)
   let p33:=fun hu=>k337 hu p32
   let p34:=nn (fun hu=>k60 p31 p33 hu)
   let p35:=fun hu=>k199 hu p34
   k20 p22 p30 p35
  have k657:c 19 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k654 hu a0)
   k656 p0
  have k658:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k252 hu a0
   let p1:=nn (fun hu=>k654 hu p0)
   k656 p1
  have k659:c 54 = 2 → False :=fun a0=>
   let p0:=fun hu=>k258 hu a0
   let p1:=nn (fun hu=>k654 hu p0)
   k656 p1
  have k660:c 24 = 0 → False :=fun a0=>
   let p0:=fun hu=>k145 hu a0
   let p1:=fun hu=>k615 hu
   let p2:=nn (fun hu=>k10 p0 p1 hu)
   let p3:=nn (fun hu=>k657 hu)
   let p4:=fun hu=>k290 a0 hu
   let p5:=fun hu=>k652 hu
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k343 p6 hu
   let p8:=fun hu=>k274 hu a0
   k557 p2 p3 p7 p8
  have k661:c 22 = 2 → False :=fun a0=>
   let p0:=fun hu=>k660 hu
   let p1:=fun hu=>k658 hu
   k431 a0 p0 p1
  have k662:c 5 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k659 hu
   let p1:=fun hu=>k615 hu
   let p2:=fun hu=>k661 hu
   let p3:=fun hu=>k658 hu
   let p4:=fun hu=>k656 hu
   k595 a0 p0 p1 p2 p3 p4
  have k663:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k147 hu a0
   k662 p0
  have k664:c 24 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k660 hu
   let p1:=fun hu=>k663 hu
   k44 p0 a0 p1
  have k665:c 22 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k661 hu
   let p1:=nn (fun hu=>k39 a0 hu p0)
   let p2:=nn (fun hu=>k664 hu)
   k275 p1 p2
  have k666:c 41 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k638 hu
   let p1:=nn (fun hu=>k71 p0 hu a0)
   let p2:=fun hu=>k301 hu p1
   let p3:=fun hu=>k656 hu
   let p4:=fun hu=>k659 hu
   let p5:=fun hu=>k370 p1 hu
   let p6:=fun hu=>k436 hu p3 p4 p5
   let p7:=fun hu=>k615 hu
   let p8:=nn (fun hu=>k665 hu)
   k437 p2 p6 p7 p8 p4
  have k667:False :=
   let p0:=nn (fun hu=>k665 hu)
   let p1:=nn (fun hu=>k666 hu)
   let p2:=fun hu=>k615 hu
   let p3:=fun hu=>k659 hu
   k546 p0 p1 p2 p3
  exact k667
