import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27845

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

end PEqualNP.Outside.L_lib_27845

open PEqualNP.Outside.L_lib_27845 in
theorem PEqualNP.Outside.L_lib_27845 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 28), (0, 29), (0, 34), (0, 45), (1, 6), (1, 11), (1, 40), (1, 46), (2, 21), (2, 28), (2, 29), (2, 37), (3, 25), (3, 32), (3, 42), (4, 22), (4, 25), (4, 56), (5, 8), (5, 29), (5, 37), (5, 51), (6, 15), (6, 42), (7, 12), (7, 33), (7, 39), (7, 47), (8, 44), (8, 58), (8, 61), (9, 38), (9, 49), (9, 54), (9, 62), (10, 19), (10, 38), (10, 43), (10, 52), (11, 15), (11, 24), (11, 49), (11, 59), (12, 18), (12, 35), (12, 42), (13, 16), (13, 19), (13, 38), (13, 54), (14, 24), (14, 37), (14, 53), (14, 60), (14, 62), (15, 19), (15, 52), (16, 17), (16, 30), (16, 59), (17, 54), (17, 57), (18, 31), (18, 39), (18, 58), (19, 59), (20, 31), (20, 44), (20, 55), (20, 58), (21, 27), (21, 39), (21, 47), (22, 29), (22, 34), (22, 51), (23, 49), (23, 54), (23, 57), (24, 26), (24, 46), (25, 34), (25, 36), (25, 45), (25, 48), (25, 57), (26, 30), (26, 59), (26, 60), (27, 28), (27, 44), (27, 55), (28, 41), (30, 57), (31, 32), (31, 42), (32, 36), (32, 55), (33, 35), (33, 56), (33, 61), (35, 48), (35, 57), (36, 41), (37, 39), (37, 58), (38, 50), (40, 49), (40, 57), (41, 45), (41, 55), (43, 50), (43, 57), (44, 47), (46, 49), (46, 62), (47, 61), (48, 52), (48, 56), (50, 53), (50, 62), (51, 56), (51, 61), (52, 57), (53, 57), (57, 60)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 35) (col0 57) (col0 n)
  have h : ∀ e ∈ [(0, 28), (0, 29), (0, 34), (0, 45), (1, 6), (1, 11), (1, 40), (1, 46), (2, 21), (2, 28), (2, 29), (2, 37), (3, 25), (3, 32), (3, 42), (4, 22), (4, 25), (4, 56), (5, 8), (5, 29), (5, 37), (5, 51), (6, 15), (6, 42), (7, 12), (7, 33), (7, 39), (7, 47), (8, 44), (8, 58), (8, 61), (9, 38), (9, 49), (9, 54), (9, 62), (10, 19), (10, 38), (10, 43), (10, 52), (11, 15), (11, 24), (11, 49), (11, 59), (12, 18), (12, 35), (12, 42), (13, 16), (13, 19), (13, 38), (13, 54), (14, 24), (14, 37), (14, 53), (14, 60), (14, 62), (15, 19), (15, 52), (16, 17), (16, 30), (16, 59), (17, 54), (17, 57), (18, 31), (18, 39), (18, 58), (19, 59), (20, 31), (20, 44), (20, 55), (20, 58), (21, 27), (21, 39), (21, 47), (22, 29), (22, 34), (22, 51), (23, 49), (23, 54), (23, 57), (24, 26), (24, 46), (25, 34), (25, 36), (25, 45), (25, 48), (25, 57), (26, 30), (26, 59), (26, 60), (27, 28), (27, 44), (27, 55), (28, 41), (30, 57), (31, 32), (31, 42), (32, 36), (32, 55), (33, 35), (33, 56), (33, 61), (35, 48), (35, 57), (36, 41), (37, 39), (37, 58), (38, 50), (40, 49), (40, 57), (41, 45), (41, 55), (43, 50), (43, 57), (44, 47), (46, 49), (46, 62), (47, 61), (48, 52), (48, 56), (50, 53), (50, 62), (51, 56), (51, 61), (52, 57), (53, 57), (57, 60)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 35) (col0 57) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 35 = 0 := perm_left (col0 35) (col0 57)
  have cv0 : c 57 = 1 := perm_right (col0 35) (col0 57) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have e125 := (peel h).1
  have k0 : c 35 ≠ 0 → False := fun h => h cu0
  have k1 : c 57 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k6 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k16 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k18 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k20 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k21 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k22 : c 13 = 0 → c 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k23 : c 13 = 1 → c 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k24 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k25 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k26 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k27 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k28 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k29 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k30 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k31 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k32 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k33 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k34 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k35 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k36 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k39 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k40 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k41 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k42 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k43 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k44 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k45 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k46 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k49 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k50 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k51 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k53 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k55 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k56 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k57 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k58 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k59 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k61 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k62 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k63 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k64 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k65 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k66 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k67 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k68 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k69 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k70 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k71 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k72 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k73 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k74 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k75 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k76 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k77 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k78 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k79 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k80 : c 51 = 0 → c 51 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k81 : c 51 = 1 → c 51 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k82 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k83 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k84 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k85 : c 54 = 0 → c 54 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k86 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k87 : c 55 = 0 → c 55 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k88 : c 55 = 1 → c 55 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k90 : c 56 = 1 → c 56 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k91 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k92 : c 58 = 1 → c 58 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k93 : c 59 ≠ 0 → c 59 ≠ 1 → c 59 ≠ 2 → False := fun h0 h1 h2 => fc (c 59) h0 h1 h2
  have k94 : c 60 ≠ 0 → c 60 ≠ 1 → c 60 ≠ 2 → False := fun h0 h1 h2 => fc (c 60) h0 h1 h2
  have k95 : c 61 ≠ 0 → c 61 ≠ 1 → c 61 ≠ 2 → False := fun h0 h1 h2 => fc (c 61) h0 h1 h2
  have k96 : c 62 ≠ 0 → c 62 ≠ 1 → c 62 ≠ 2 → False := fun h0 h1 h2 => fc (c 62) h0 h1 h2
  have k97 : c 2 = 0 → c 28 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k98 : c 2 = 1 → c 28 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k99 : c 2 = 2 → c 28 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k100 : c 27 = 0 → c 44 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k101 : c 27 = 1 → c 44 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k102 : c 27 = 2 → c 44 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k103 : c 33 = 1 → c 61 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k104 : c 33 = 2 → c 61 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k105 : c 23 = 0 → c 49 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k106 : c 23 = 2 → c 49 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k107 : c 13 = 0 → c 54 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k108 : c 13 = 1 → c 54 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k109 : c 13 = 2 → c 54 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k110 : c 4 = 0 → c 25 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k111 : c 4 = 2 → c 25 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k112 : c 18 = 0 → c 31 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k113 : c 18 = 1 → c 31 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k114 : c 18 = 2 → c 31 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k115 : c 35 = 0 → c 48 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k116 : c 57 = 1 → c 60 = 1 → False := fun hu hv => e125 (hu.trans hv.symm)
  have k117 : c 13 = 0 → c 19 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k118 : c 13 = 1 → c 19 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k119 : c 13 = 2 → c 19 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k120 : c 5 = 0 → c 51 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k121 : c 5 = 1 → c 51 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k122 : c 5 = 2 → c 51 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k123 : c 8 = 0 → c 61 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k124 : c 8 = 1 → c 61 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k125 : c 8 = 2 → c 61 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k126 : c 25 = 1 → c 57 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k127 : c 9 = 0 → c 49 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k128 : c 9 = 1 → c 49 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k129 : c 9 = 2 → c 49 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k130 : c 14 = 0 → c 24 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k131 : c 14 = 1 → c 24 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k132 : c 14 = 2 → c 24 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k133 : c 18 = 0 → c 39 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k134 : c 18 = 1 → c 39 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k135 : c 18 = 2 → c 39 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k136 : c 50 = 0 → c 62 = 0 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k137 : c 50 = 1 → c 62 = 1 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k138 : c 50 = 2 → c 62 = 2 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k139 : c 46 = 0 → c 49 = 0 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k140 : c 46 = 1 → c 49 = 1 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k141 : c 46 = 2 → c 49 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k142 : c 5 = 0 → c 8 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k143 : c 5 = 1 → c 8 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k144 : c 5 = 2 → c 8 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k145 : c 22 = 0 → c 34 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k146 : c 22 = 1 → c 34 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k147 : c 22 = 2 → c 34 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k148 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k149 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k150 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k151 : c 20 = 0 → c 31 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k152 : c 20 = 1 → c 31 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k153 : c 20 = 2 → c 31 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k154 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k155 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k156 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k157 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k158 : c 10 = 1 → c 38 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k159 : c 10 = 2 → c 38 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k160 : c 25 = 2 → c 48 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k161 : c 1 = 1 → c 46 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k162 : c 0 = 0 → c 29 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k163 : c 0 = 1 → c 29 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k164 : c 0 = 2 → c 29 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k165 : c 46 = 0 → c 62 = 0 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k166 : c 46 = 1 → c 62 = 1 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k167 : c 46 = 2 → c 62 = 2 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k168 : c 23 = 1 → c 57 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k169 : c 7 = 0 → c 39 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k170 : c 7 = 1 → c 39 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k171 : c 7 = 2 → c 39 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k172 : c 32 = 0 → c 55 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k173 : c 32 = 2 → c 55 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k174 : c 17 = 0 → c 54 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k175 : c 17 = 2 → c 54 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k176 : c 22 = 0 → c 29 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k177 : c 22 = 1 → c 29 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k178 : c 22 = 2 → c 29 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k179 : c 30 = 1 → c 57 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k180 : c 16 = 0 → c 59 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k181 : c 16 = 1 → c 59 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k182 : c 16 = 2 → c 59 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k183 : c 11 = 0 → c 15 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k184 : c 11 = 1 → c 15 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k185 : c 11 = 2 → c 15 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k186 : c 21 = 0 → c 47 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k187 : c 21 = 1 → c 47 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k188 : c 21 = 2 → c 47 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k189 : c 9 = 0 → c 62 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k190 : c 9 = 1 → c 62 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k191 : c 9 = 2 → c 62 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k192 : c 17 = 1 → c 57 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k193 : c 10 = 0 → c 52 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k194 : c 10 = 2 → c 52 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k195 : c 41 = 0 → c 45 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k196 : c 41 = 1 → c 45 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k197 : c 41 = 2 → c 45 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k198 : c 11 = 0 → c 49 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k199 : c 11 = 1 → c 49 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k200 : c 11 = 2 → c 49 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k201 : c 33 = 0 → c 35 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k202 : c 36 = 0 → c 41 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k203 : c 36 = 1 → c 41 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k204 : c 36 = 2 → c 41 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k205 : c 15 = 0 → c 52 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k206 : c 15 = 2 → c 52 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k207 : c 11 = 0 → c 59 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k208 : c 11 = 1 → c 59 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k209 : c 11 = 2 → c 59 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k210 : c 25 = 0 → c 36 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k211 : c 25 = 2 → c 36 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k212 : c 6 = 0 → c 15 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k213 : c 6 = 2 → c 15 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k214 : c 14 = 0 → c 53 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k215 : c 14 = 2 → c 53 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k216 : c 21 = 0 → c 27 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k217 : c 21 = 1 → c 27 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k218 : c 21 = 2 → c 27 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k219 : c 6 = 1 → c 42 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k220 : c 31 = 0 → c 42 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k221 : c 31 = 2 → c 42 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k222 : c 11 = 0 → c 24 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k223 : c 11 = 1 → c 24 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k224 : c 11 = 2 → c 24 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k225 : c 37 = 0 → c 39 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k226 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k227 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k228 : c 48 = 1 → c 56 = 1 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k229 : c 20 = 0 → c 44 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k230 : c 20 = 1 → c 44 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k231 : c 20 = 2 → c 44 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k232 : c 1 = 0 → c 40 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k233 : c 1 = 2 → c 40 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k234 : c 15 = 0 → c 19 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k235 : c 15 = 1 → c 19 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k236 : c 15 = 2 → c 19 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k237 : c 53 = 1 → c 57 = 1 → False := fun hu hv => e124 (hu.trans hv.symm)
  have k238 : c 26 = 0 → c 60 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k239 : c 26 = 2 → c 60 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k240 : c 19 = 0 → c 59 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k241 : c 19 = 1 → c 59 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k242 : c 19 = 2 → c 59 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k243 : c 32 = 0 → c 36 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k244 : c 32 = 1 → c 36 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k245 : c 32 = 2 → c 36 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k246 : c 37 = 0 → c 58 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k247 : c 37 = 1 → c 58 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k248 : c 37 = 2 → c 58 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k249 : c 28 = 0 → c 41 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k250 : c 28 = 1 → c 41 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k251 : c 28 = 2 → c 41 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k252 : c 2 = 0 → c 21 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k253 : c 2 = 1 → c 21 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k254 : c 2 = 2 → c 21 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k255 : c 7 = 1 → c 12 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k256 : c 7 = 2 → c 12 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k257 : c 13 = 0 → c 16 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k258 : c 13 = 1 → c 16 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k259 : c 13 = 2 → c 16 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k260 : c 10 = 0 → c 43 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k261 : c 10 = 2 → c 43 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k262 : c 2 = 0 → c 29 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k263 : c 2 = 1 → c 29 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k264 : c 2 = 2 → c 29 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k265 : c 24 = 0 → c 46 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k266 : c 24 = 1 → c 46 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k267 : c 24 = 2 → c 46 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k268 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k269 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k270 : c 20 = 0 → c 55 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k271 : c 20 = 1 → c 55 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k272 : c 20 = 2 → c 55 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k273 : c 16 = 0 → c 30 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k274 : c 16 = 2 → c 30 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k275 : c 1 = 1 → c 11 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k276 : c 9 = 0 → c 54 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k277 : c 9 = 1 → c 54 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k278 : c 9 = 2 → c 54 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k279 : c 12 = 0 → c 35 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k280 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k281 : c 3 = 0 → c 25 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k282 : c 3 = 2 → c 25 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k283 : c 13 = 0 → c 38 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k284 : c 13 = 1 → c 38 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k285 : c 13 = 2 → c 38 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k286 : c 40 = 0 → c 49 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k287 : c 40 = 2 → c 49 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k288 : c 47 = 0 → c 61 = 0 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k289 : c 47 = 1 → c 61 = 1 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k290 : c 47 = 2 → c 61 = 2 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k291 : c 26 = 0 → c 59 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k292 : c 26 = 1 → c 59 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k293 : c 26 = 2 → c 59 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k294 : c 38 = 0 → c 50 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k295 : c 38 = 1 → c 50 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k296 : c 38 = 2 → c 50 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k297 : c 5 = 0 → c 29 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k298 : c 5 = 1 → c 29 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k299 : c 5 = 2 → c 29 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k300 : c 33 = 1 → c 56 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k301 : c 33 = 2 → c 56 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k302 : c 12 = 1 → c 18 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k303 : c 12 = 2 → c 18 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k304 : c 41 = 0 → c 55 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k305 : c 41 = 1 → c 55 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k306 : c 41 = 2 → c 55 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k307 : c 5 = 0 → c 37 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k308 : c 5 = 1 → c 37 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k309 : c 5 = 2 → c 37 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k310 : c 0 = 0 → c 28 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k311 : c 0 = 1 → c 28 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k312 : c 0 = 2 → c 28 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k313 : c 51 = 0 → c 56 = 0 → False := fun hu hv => e121 (hu.trans hv.symm)
  have k314 : c 51 = 2 → c 56 = 2 → False := fun hu hv => e121 (hu.trans hv.symm)
  have k315 : c 43 = 0 → c 50 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k316 : c 43 = 2 → c 50 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k317 : c 16 = 0 → c 17 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k318 : c 16 = 2 → c 17 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k319 : c 50 = 0 → c 53 = 0 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k320 : c 50 = 2 → c 53 = 2 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k321 : c 14 = 0 → c 60 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k322 : c 14 = 2 → c 60 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k323 : c 44 = 0 → c 47 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k324 : c 44 = 1 → c 47 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k325 : c 44 = 2 → c 47 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k326 : c 27 = 0 → c 28 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k327 : c 27 = 1 → c 28 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k328 : c 27 = 2 → c 28 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k329 : c 25 = 0 → c 45 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k330 : c 25 = 2 → c 45 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k331 : c 27 = 0 → c 55 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k332 : c 27 = 1 → c 55 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k333 : c 27 = 2 → c 55 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k334 : c 7 = 1 → c 33 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k335 : c 7 = 2 → c 33 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k336 : c 21 = 0 → c 39 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k337 : c 21 = 1 → c 39 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k338 : c 21 = 2 → c 39 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k339 : c 40 = 1 → c 57 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k340 : c 23 = 0 → c 54 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k341 : c 23 = 2 → c 54 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k342 : c 18 = 0 → c 58 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k343 : c 18 = 1 → c 58 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k344 : c 18 = 2 → c 58 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k345 : c 8 = 0 → c 58 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k346 : c 8 = 1 → c 58 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k347 : c 8 = 2 → c 58 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k348 : c 7 = 0 → c 47 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k349 : c 7 = 1 → c 47 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k350 : c 7 = 2 → c 47 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k351 : c 43 = 1 → c 57 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k352 : c 52 = 1 → c 57 = 1 → False := fun hu hv => e123 (hu.trans hv.symm)
  have k353 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k354 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k355 : c 14 = 0 → c 62 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k356 : c 14 = 1 → c 62 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k357 : c 14 = 2 → c 62 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k358 : c 22 = 0 → c 51 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k359 : c 22 = 1 → c 51 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k360 : c 22 = 2 → c 51 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k361 : c 2 = 0 → c 37 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k362 : c 2 = 1 → c 37 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k363 : c 2 = 2 → c 37 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k364 : c 20 = 0 → c 58 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k365 : c 20 = 1 → c 58 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k366 : c 20 = 2 → c 58 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k367 : c 48 = 2 → c 52 = 2 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k368 : c 26 = 0 → c 30 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k369 : c 26 = 2 → c 30 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k370 : c 3 = 0 → c 32 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k371 : c 3 = 1 → c 32 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k372 : c 3 = 2 → c 32 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k373 : c 51 = 0 → c 61 = 0 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k374 : c 51 = 1 → c 61 = 1 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k375 : c 51 = 2 → c 61 = 2 → False := fun hu hv => e122 (hu.trans hv.symm)
  have k376 : c 4 = 0 → c 56 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k377 : c 4 = 1 → c 56 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k378 : c 4 = 2 → c 56 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k379 : c 8 = 0 → c 44 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k380 : c 8 = 1 → c 44 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k381 : c 8 = 2 → c 44 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k382 : c 9 = 0 → c 38 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k383 : c 9 = 1 → c 38 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k384 : c 9 = 2 → c 38 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k385 : c 10 = 0 → c 19 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k386 : c 10 = 1 → c 19 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k387 : c 10 = 2 → c 19 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k388 : c 31 = 0 → c 32 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k389 : c 31 = 1 → c 32 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k390 : c 31 = 2 → c 32 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k391 : c 0 = 0 → c 45 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k392 : c 0 = 1 → c 45 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k393 : c 0 = 2 → c 45 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k394 : c 3 = 0 → c 42 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k395 : c 3 = 2 → c 42 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k396 : c 25 = 0 → c 34 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k397 : c 25 = 2 → c 34 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k398:c 48 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k115 p0 a0
  have k399:c 60 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k116 p0 a0
  have k400:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k126 a0 p0
  have k401:c 23 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k168 a0 p0
  have k402:c 30 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k179 a0 p0
  have k403:c 17 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k192 a0 p0
  have k404:c 33 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k201 a0 p0
  have k405:c 53 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k237 a0 p0
  have k406:c 12 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k279 a0 p0
  have k407:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k339 a0 p0
  have k408:c 43 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k351 a0 p0
  have k409:c 52 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k352 a0 p0
  have k410:c 2 = 2 → c 28 ≠ 1 → c 45 = 2 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k99 a0 hu
   let p1:=nn (fun hu=>k45 hu a1 p0)
   let p2:=fun hu=>k310 hu p1
   let p3:=fun hu=>k393 hu a2
   let p4:=nn (fun hu=>k2 p2 hu p3)
   let p5:=fun hu=>k163 p4 hu
   let p6:=fun hu=>k264 a0 hu
   let p7:=nn (fun hu=>k48 hu p5 p6)
   let p8:=fun hu=>k176 hu p7
   let p9:=fun hu=>k400 hu
   let p10:=fun hu=>k330 hu a2
   let p11:=nn (fun hu=>k40 hu p9 p10)
   let p12:=fun hu=>k396 p11 hu
   let p13:=fun hu=>k149 p4 hu
   let p14:=nn (fun hu=>k55 p12 p13 hu)
   let p15:=fun hu=>k147 hu p14
   k34 p8 a3 p15
  have k411:c 29 = 0 → c 45 = 2 → c 22 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k330 hu a1
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k396 p2 hu
   let p4:=fun hu=>k162 hu a0
   let p5:=fun hu=>k393 hu a1
   let p6:=nn (fun hu=>k2 p4 hu p5)
   let p7:=fun hu=>k149 p6 hu
   let p8:=fun hu=>k176 hu a0
   let p9:=nn (fun hu=>k34 p8 a2 hu)
   let p10:=fun hu=>k147 p9 hu
   k55 p3 p7 p10
  have k412:c 2 = 0 → c 39 ≠ 0 → c 21 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k361 a0 hu
   let p1:=nn (fun hu=>k57 p0 hu a3)
   let p2:=fun hu=>k226 p1 hu
   let p3:=fun hu=>k252 a0 hu
   let p4:=nn (fun hu=>k33 p3 a2 hu)
   let p5:=fun hu=>k338 p4 hu
   k61 a1 p2 p5
  have k413:c 2 = 1 → c 29 ≠ 0 → c 5 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=nn (fun hu=>k57 hu p0 a3)
   let p2:=fun hu=>k307 hu p1
   let p3:=fun hu=>k263 a0 hu
   let p4:=nn (fun hu=>k48 a1 p3 hu)
   let p5:=fun hu=>k299 hu p4
   k9 p2 a2 p5
  have k414:c 2 = 2 → c 45 = 2 → c 21 ≠ 1 → c 22 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k33 hu a2 p0)
   let p2:=fun hu=>k216 p1 hu
   let p3:=nn (fun hu=>k410 a0 hu a1 a3)
   let p4:=fun hu=>k327 hu p3
   k43 p2 p4 a4
  have k415:c 39 = 0 → c 18 ≠ 2 → c 7 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k406 hu
   let p1:=fun hu=>k133 hu a0
   let p2:=nn (fun hu=>k28 p1 hu a1)
   let p3:=fun hu=>k302 hu p2
   let p4:=fun hu=>k169 hu a0
   let p5:=nn (fun hu=>k11 p4 a2 hu)
   let p6:=fun hu=>k256 p5 hu
   k19 p0 p3 p6
  have k416:c 41 = 1 → c 45 ≠ 2 → c 3 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 hu a0
   let p1:=fun hu=>k196 a0 hu
   let p2:=nn (fun hu=>k70 hu p1 a1)
   let p3:=fun hu=>k329 hu p2
   let p4:=fun hu=>k400 hu
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k211 p5 hu
   let p7:=nn (fun hu=>k56 hu p0 p6)
   let p8:=fun hu=>k243 hu p7
   let p9:=fun hu=>k282 hu p5
   let p10:=nn (fun hu=>k7 a2 hu p9)
   let p11:=fun hu=>k371 p10 hu
   k52 p8 p11 a3
  have k417:c 29 = 0 → c 28 ≠ 1 → c 3 ≠ 0 → c 22 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k162 hu a0
   let p1:=fun hu=>k411 a0 hu a3
   let p2:=fun hu=>k173 hu a4
   let p3:=fun hu=>k416 hu p1 a2 p2
   let p4:=fun hu=>k306 hu a4
   let p5:=nn (fun hu=>k64 hu p3 p4)
   let p6:=fun hu=>k195 p5 hu
   let p7:=nn (fun hu=>k70 p6 hu p1)
   let p8:=fun hu=>k392 hu p7
   let p9:=fun hu=>k249 hu p5
   let p10:=nn (fun hu=>k45 p9 a1 hu)
   let p11:=fun hu=>k312 hu p10
   k2 p0 p8 p11
  have k418:c 18 = 1 → c 21 ≠ 1 → c 51 = 1 → c 42 ≠ 1 → c 55 = 2 → c 39 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=nn (fun hu=>k61 a5 p0 hu)
   let p2:=fun hu=>k338 hu p1
   let p3:=nn (fun hu=>k33 hu a1 p2)
   let p4:=fun hu=>k216 p3 hu
   let p5:=fun hu=>k333 hu a4
   let p6:=nn (fun hu=>k43 p4 hu p5)
   let p7:=fun hu=>k327 p6 hu
   let p8:=fun hu=>k412 hu a5 a1 a6
   let p9:=fun hu=>k406 hu
   let p10:=fun hu=>k302 hu a0
   let p11:=nn (fun hu=>k19 p9 p10 hu)
   let p12:=fun hu=>k280 p11 hu
   let p13:=nn (fun hu=>k65 hu a3 p12)
   let p14:=fun hu=>k394 hu p13
   let p15:=fun hu=>k359 hu a2
   let p16:=fun hu=>k417 hu p7 p14 p15 a4
   let p17:=fun hu=>k121 hu a2
   let p18:=fun hu=>k413 hu p16 p17 a6
   let p19:=nn (fun hu=>k4 p8 p18 hu)
   let p20:=fun hu=>k99 p19 hu
   let p21:=nn (fun hu=>k45 hu p7 p20)
   let p22:=fun hu=>k410 p19 p7 hu p15
   let p23:=fun hu=>k173 hu a4
   let p24:=fun hu=>k416 hu p22 p14 p23
   let p25:=fun hu=>k306 hu a4
   let p26:=nn (fun hu=>k64 hu p24 p25)
   k249 p21 p26
  have k419:c 3 = 0 → c 31 ≠ 0 → c 42 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k370 a0 hu
   let p1:=nn (fun hu=>k52 p0 hu a3)
   let p2:=fun hu=>k389 hu p1
   let p3:=fun hu=>k394 a0 hu
   let p4:=nn (fun hu=>k65 p3 a2 hu)
   let p5:=fun hu=>k221 hu p4
   k50 a1 p2 p5
  have k420:c 2 = 2 → c 28 ≠ 0 → c 21 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k33 hu a2 p0)
   let p2:=fun hu=>k216 p1 hu
   let p3:=fun hu=>k99 a0 hu
   let p4:=nn (fun hu=>k45 a1 hu p3)
   let p5:=fun hu=>k327 hu p4
   k43 p2 p5 a3
  have k421:c 2 = 1 → c 3 ≠ 0 → c 51 = 1 → c 55 = 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k121 hu a2
   let p1:=nn (fun hu=>k413 a0 hu p0 a4)
   let p2:=fun hu=>k98 a0 hu
   let p3:=fun hu=>k359 hu a2
   k417 p1 p2 a1 p3 a3
  have k422:c 21 ≠ 1 → c 51 = 1 → c 42 ≠ 1 → c 55 = 2 → c 39 ≠ 0 → c 18 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k412 hu a4 a0 a6
   let p1:=fun hu=>k418 hu a0 a1 a2 a3 a4 a6
   let p2:=nn (fun hu=>k28 hu p1 a5)
   let p3:=fun hu=>k112 p2 hu
   let p4:=fun hu=>k173 hu a3
   let p5:=fun hu=>k419 hu p3 a2 p4
   let p6:=fun hu=>k421 hu p5 a1 a3 a6
   let p7:=nn (fun hu=>k4 p0 p6 hu)
   let p8:=fun hu=>k333 hu a3
   let p9:=nn (fun hu=>k420 p7 hu a0 p8)
   let p10:=fun hu=>k359 hu a1
   let p11:=fun hu=>k414 p7 hu a0 p10 p8
   let p12:=fun hu=>k416 hu p11 p5 p4
   let p13:=fun hu=>k306 hu a3
   let p14:=nn (fun hu=>k64 hu p12 p13)
   k249 p9 p14
  have k423:c 21 = 1 → c 39 ≠ 0 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=fun hu=>k290 hu a2
   let p2:=nn (fun hu=>k73 hu p0 p1)
   let p3:=fun hu=>k348 hu p2
   let p4:=fun hu=>k404 hu
   let p5:=fun hu=>k104 hu a2
   let p6:=nn (fun hu=>k54 p4 hu p5)
   let p7:=fun hu=>k334 hu p6
   let p8:=fun hu=>k337 a0 hu
   let p9:=nn (fun hu=>k61 a1 p8 hu)
   let p10:=fun hu=>k171 hu p9
   k11 p3 p7 p10
  have k424:c 22 ≠ 1 → c 3 ≠ 0 → c 29 ≠ 1 → c 28 ≠ 1 → c 22 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k417 hu a3 a1 a0 a5
   let p1:=nn (fun hu=>k34 a4 a0 hu)
   let p2:=fun hu=>k178 p1 hu
   k48 p0 a2 p2
  have k425:c 21 = 2 → c 22 ≠ 0 → c 42 ≠ 1 → c 55 = 2 → c 4 ≠ 2 → c 2 ≠ 0 → c 39 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k338 a0 hu
   let p1:=nn (fun hu=>k61 a6 hu p0)
   let p2:=fun hu=>k134 hu p1
   let p3:=nn (fun hu=>k28 hu p2 a7)
   let p4:=fun hu=>k112 p3 hu
   let p5:=fun hu=>k173 hu a3
   let p6:=fun hu=>k419 hu p4 a2 p5
   let p7:=fun hu=>k254 hu a0
   let p8:=nn (fun hu=>k4 a5 hu p7)
   let p9:=fun hu=>k263 p8 hu
   let p10:=fun hu=>k98 p8 hu
   let p11:=nn (fun hu=>k424 hu p6 p9 p10 a1 a3)
   let p12:=fun hu=>k146 p11 hu
   let p13:=fun hu=>k268 hu p11
   let p14:=nn (fun hu=>k8 hu p13 a4)
   let p15:=fun hu=>k110 p14 hu
   let p16:=fun hu=>k400 hu
   let p17:=nn (fun hu=>k40 p15 p16 hu)
   let p18:=fun hu=>k397 p17 hu
   let p19:=nn (fun hu=>k55 hu p12 p18)
   let p20:=fun hu=>k148 hu p19
   let p21:=fun hu=>k330 p17 hu
   let p22:=fun hu=>k416 hu p21 p6 p5
   let p23:=fun hu=>k306 hu a3
   let p24:=nn (fun hu=>k64 hu p22 p23)
   let p25:=fun hu=>k195 p24 hu
   let p26:=nn (fun hu=>k70 p25 hu p21)
   let p27:=fun hu=>k392 hu p26
   let p28:=fun hu=>k249 hu p24
   let p29:=nn (fun hu=>k45 p28 p10 hu)
   let p30:=fun hu=>k312 hu p29
   k2 p20 p27 p30
  have k426:c 3 ≠ 0 → c 29 ≠ 1 → c 28 ≠ 1 → c 22 ≠ 0 → c 55 = 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k424 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k146 p0 hu
   let p2:=fun hu=>k268 hu p0
   let p3:=nn (fun hu=>k8 hu p2 a5)
   let p4:=fun hu=>k110 p3 hu
   let p5:=fun hu=>k400 hu
   let p6:=nn (fun hu=>k40 p4 p5 hu)
   let p7:=fun hu=>k397 p6 hu
   let p8:=nn (fun hu=>k55 hu p1 p7)
   let p9:=fun hu=>k148 hu p8
   let p10:=fun hu=>k330 p6 hu
   let p11:=fun hu=>k173 hu a4
   let p12:=fun hu=>k416 hu p10 a0 p11
   let p13:=fun hu=>k306 hu a4
   let p14:=nn (fun hu=>k64 hu p12 p13)
   let p15:=fun hu=>k195 p14 hu
   let p16:=nn (fun hu=>k70 p15 hu p10)
   let p17:=fun hu=>k392 hu p16
   let p18:=fun hu=>k249 hu p14
   let p19:=nn (fun hu=>k45 p18 a2 hu)
   let p20:=fun hu=>k312 hu p19
   k2 p9 p17 p20
  have k427:c 3 = 0 → c 42 ≠ 1 → c 32 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k406 hu
   let p1:=fun hu=>k394 a0 hu
   let p2:=nn (fun hu=>k65 p1 a1 hu)
   let p3:=fun hu=>k280 hu p2
   let p4:=nn (fun hu=>k19 p0 hu p3)
   let p5:=nn (fun hu=>k419 a0 hu a1 a2)
   let p6:=fun hu=>k112 hu p5
   let p7:=nn (fun hu=>k28 p6 hu a3)
   k302 p4 p7
  have k428:c 42 ≠ 1 → c 55 = 2 → c 4 ≠ 2 → c 21 ≠ 1 → c 39 ≠ 0 → c 18 ≠ 2 → c 37 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k412 hu a4 a3 a6
   let p1:=fun hu=>k173 hu a1
   let p2:=fun hu=>k427 hu a0 p1 a5
   let p3:=fun hu=>k422 a3 hu a0 a1 a4 a5 a6
   let p4:=nn (fun hu=>k79 hu p3 a7)
   let p5:=fun hu=>k358 hu p4
   let p6:=fun hu=>k425 hu p5 a0 a1 a2 p0 a4 a5
   let p7:=nn (fun hu=>k33 hu a3 p6)
   let p8:=fun hu=>k216 p7 hu
   let p9:=fun hu=>k333 hu a1
   let p10:=nn (fun hu=>k43 p8 hu p9)
   let p11:=fun hu=>k327 p10 hu
   let p12:=nn (fun hu=>k426 p2 hu p11 p5 a1 a2)
   let p13:=fun hu=>k263 hu p12
   let p14:=nn (fun hu=>k4 p0 p13 hu)
   let p15:=nn (fun hu=>k420 p14 hu a3 p9)
   let p16:=fun hu=>k177 hu p12
   let p17:=fun hu=>k410 p14 p11 hu p16
   let p18:=fun hu=>k416 hu p17 p2 p1
   let p19:=fun hu=>k306 hu a1
   let p20:=nn (fun hu=>k64 hu p18 p19)
   k249 p15 p20
  have k429:c 2 = 2 → c 22 ≠ 1 → c 3 ≠ 0 → c 55 = 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k333 hu a3
   let p1:=nn (fun hu=>k420 a0 hu a4 p0)
   let p2:=fun hu=>k414 a0 hu a4 a1 p0
   let p3:=fun hu=>k173 hu a3
   let p4:=fun hu=>k416 hu p2 a2 p3
   let p5:=fun hu=>k306 hu a3
   let p6:=nn (fun hu=>k64 hu p4 p5)
   k249 p1 p6
  have k430:c 15 = 0 → c 49 ≠ 0 → c 6 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k183 hu a0
   let p1:=nn (fun hu=>k17 p0 hu a3)
   let p2:=fun hu=>k275 hu p1
   let p3:=fun hu=>k212 hu a0
   let p4:=nn (fun hu=>k10 p3 a2 hu)
   let p5:=fun hu=>k354 hu p4
   let p6:=nn (fun hu=>k3 hu p2 p5)
   let p7:=fun hu=>k232 p6 hu
   let p8:=fun hu=>k407 hu
   let p9:=fun hu=>k199 p1 hu
   let p10:=nn (fun hu=>k75 a1 p9 hu)
   let p11:=fun hu=>k287 hu p10
   k63 p7 p8 p11
  have k431:c 54 = 2 → c 6 ≠ 1 → c 59 = 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k408 hu
   let p1:=fun hu=>k409 hu
   let p2:=fun hu=>k401 hu
   let p3:=fun hu=>k341 hu a0
   let p4:=nn (fun hu=>k38 hu p2 p3)
   let p5:=fun hu=>k105 p4 hu
   let p6:=fun hu=>k209 hu a2
   let p7:=fun hu=>k430 hu p5 a1 p6
   let p8:=fun hu=>k403 hu
   let p9:=fun hu=>k175 hu a0
   let p10:=nn (fun hu=>k27 hu p8 p9)
   let p11:=fun hu=>k317 hu p10
   let p12:=fun hu=>k182 hu a2
   let p13:=nn (fun hu=>k26 p11 hu p12)
   let p14:=fun hu=>k258 hu p13
   let p15:=fun hu=>k109 hu a0
   let p16:=nn (fun hu=>k20 hu p14 p15)
   let p17:=fun hu=>k117 p16 hu
   let p18:=fun hu=>k242 hu a2
   let p19:=nn (fun hu=>k30 p17 hu p18)
   let p20:=fun hu=>k235 hu p19
   let p21:=nn (fun hu=>k25 p7 p20 hu)
   let p22:=fun hu=>k206 p21 hu
   let p23:=nn (fun hu=>k82 hu p1 p22)
   let p24:=fun hu=>k193 hu p23
   let p25:=fun hu=>k386 hu p19
   let p26:=nn (fun hu=>k15 p24 p25 hu)
   let p27:=fun hu=>k261 p26 hu
   let p28:=nn (fun hu=>k66 hu p0 p27)
   let p29:=fun hu=>k315 p28 hu
   let p30:=fun hu=>k283 p16 hu
   let p31:=fun hu=>k159 p26 hu
   let p32:=nn (fun hu=>k60 p30 hu p31)
   let p33:=fun hu=>k295 p32 hu
   k77 p29 p33 a3
  have k432:c 10 = 1 → c 38 ≠ 0 → c 13 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k386 a0 hu
   let p1:=nn (fun hu=>k30 hu p0 a3)
   let p2:=fun hu=>k117 hu p1
   let p3:=fun hu=>k158 a0 hu
   let p4:=nn (fun hu=>k60 a1 p3 hu)
   let p5:=fun hu=>k285 hu p4
   k20 p2 a2 p5
  have k433:c 10 = 2 → c 38 ≠ 0 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k408 hu
   let p1:=fun hu=>k261 a0 hu
   let p2:=nn (fun hu=>k66 hu p0 p1)
   let p3:=fun hu=>k315 p2 hu
   let p4:=fun hu=>k159 a0 hu
   let p5:=nn (fun hu=>k60 a1 hu p4)
   let p6:=fun hu=>k295 p5 hu
   k77 p3 p6 a2
  have k434:c 10 = 0 → c 15 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k385 a0 hu
   let p1:=nn (fun hu=>k30 p0 hu a2)
   let p2:=fun hu=>k235 hu p1
   let p3:=fun hu=>k193 a0 hu
   let p4:=fun hu=>k409 hu
   let p5:=nn (fun hu=>k82 p3 p4 hu)
   let p6:=fun hu=>k206 hu p5
   k25 a1 p2 p6
  have k435:c 9 = 1 → c 49 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k277 a0 hu
   let p1:=nn (fun hu=>k84 hu p0 a2)
   let p2:=fun hu=>k340 hu p1
   let p3:=fun hu=>k401 hu
   let p4:=fun hu=>k128 a0 hu
   let p5:=nn (fun hu=>k75 a1 p4 hu)
   let p6:=fun hu=>k106 hu p5
   k38 p2 p3 p6
  have k436:c 49 ≠ 0 → c 6 ≠ 1 → c 59 = 2 → c 62 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k209 hu a2
   let p1:=fun hu=>k430 hu a0 a1 p0
   let p2:=fun hu=>k242 hu a2
   let p3:=fun hu=>k434 hu p1 p2
   let p4:=fun hu=>k138 hu a3
   let p5:=fun hu=>k431 hu a1 a2 p4
   let p6:=fun hu=>k435 hu a0 p5
   let p7:=fun hu=>k191 hu a3
   let p8:=nn (fun hu=>k14 hu p6 p7)
   let p9:=fun hu=>k382 p8 hu
   let p10:=fun hu=>k433 hu p9 p4
   let p11:=nn (fun hu=>k15 p3 hu p10)
   let p12:=fun hu=>k276 p8 hu
   let p13:=nn (fun hu=>k84 p12 hu p5)
   let p14:=fun hu=>k108 hu p13
   k432 p11 p9 p14 p2
  have k437:c 6 ≠ 1 → c 59 = 2 → c 62 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k436 hu a0 a1 a2)
   let p1:=fun hu=>k198 hu p0
   let p2:=fun hu=>k209 hu a1
   let p3:=nn (fun hu=>k17 p1 hu p2)
   let p4:=fun hu=>k184 p3 hu
   let p5:=fun hu=>k139 hu p0
   let p6:=fun hu=>k167 hu a2
   let p7:=nn (fun hu=>k71 p5 hu p6)
   let p8:=fun hu=>k161 hu p7
   let p9:=fun hu=>k286 hu p0
   let p10:=fun hu=>k407 hu
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k233 hu p11
   let p13:=nn (fun hu=>k3 hu p8 p12)
   let p14:=fun hu=>k353 p13 hu
   let p15:=nn (fun hu=>k10 p14 a0 hu)
   let p16:=fun hu=>k213 p15 hu
   let p17:=nn (fun hu=>k25 hu p4 p16)
   let p18:=fun hu=>k234 p17 hu
   let p19:=fun hu=>k242 hu a1
   let p20:=nn (fun hu=>k30 p18 hu p19)
   let p21:=fun hu=>k386 hu p20
   let p22:=fun hu=>k205 p17 hu
   let p23:=fun hu=>k409 hu
   let p24:=nn (fun hu=>k82 p22 p23 hu)
   let p25:=fun hu=>k194 hu p24
   let p26:=nn (fun hu=>k15 hu p21 p25)
   let p27:=fun hu=>k157 p26 hu
   let p28:=fun hu=>k127 hu p0
   let p29:=fun hu=>k191 hu a2
   let p30:=nn (fun hu=>k14 p28 hu p29)
   let p31:=fun hu=>k383 p30 hu
   let p32:=fun hu=>k277 p30 hu
   let p33:=fun hu=>k138 hu a2
   let p34:=fun hu=>k431 hu a0 a1 p33
   let p35:=nn (fun hu=>k84 hu p32 p34)
   let p36:=fun hu=>k107 hu p35
   let p37:=fun hu=>k118 hu p20
   let p38:=nn (fun hu=>k20 p36 p37 hu)
   let p39:=fun hu=>k285 p38 hu
   k60 p27 p31 p39
  have k438:c 10 = 0 → c 13 ≠ 0 → c 38 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k385 a0 hu
   let p1:=nn (fun hu=>k30 p0 hu a3)
   let p2:=fun hu=>k118 hu p1
   let p3:=fun hu=>k157 a0 hu
   let p4:=nn (fun hu=>k60 p3 a2 hu)
   let p5:=fun hu=>k285 hu p4
   k20 a1 p2 p5
  have k439:c 27 = 2 → c 44 ≠ 0 → c 21 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 hu a0
   let p1:=nn (fun hu=>k33 hu a2 p0)
   let p2:=fun hu=>k186 p1 hu
   let p3:=fun hu=>k102 a0 hu
   let p4:=nn (fun hu=>k67 a1 hu p3)
   let p5:=fun hu=>k324 p4 hu
   k73 p2 p5 a3
  have k440:c 2 = 1 → c 28 ≠ 0 → c 41 ≠ 1 → c 34 ≠ 2 → c 45 ≠ 2 → c 37 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k98 a0 hu
   let p1:=nn (fun hu=>k45 a1 p0 hu)
   let p2:=fun hu=>k251 p1 hu
   let p3:=nn (fun hu=>k64 hu a2 p2)
   let p4:=fun hu=>k195 p3 hu
   let p5:=nn (fun hu=>k70 p4 hu a4)
   let p6:=fun hu=>k392 hu p5
   let p7:=fun hu=>k312 hu p1
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k148 p8 hu
   let p10:=nn (fun hu=>k55 p9 hu a3)
   let p11:=fun hu=>k146 hu p10
   let p12:=fun hu=>k162 p8 hu
   let p13:=fun hu=>k263 a0 hu
   let p14:=nn (fun hu=>k48 p12 p13 hu)
   let p15:=fun hu=>k178 hu p14
   let p16:=nn (fun hu=>k34 hu p11 p15)
   let p17:=nn (fun hu=>k413 a0 p12 hu a5)
   let p18:=fun hu=>k121 p17 hu
   let p19:=nn (fun hu=>k79 hu p18 a6)
   k358 p16 p19
  have k441:c 3 = 0 → c 55 ≠ 2 → c 58 = 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k344 hu a2
   let p1:=fun hu=>k404 hu
   let p2:=fun hu=>k104 hu a4
   let p3:=nn (fun hu=>k54 p1 hu p2)
   let p4:=fun hu=>k334 hu p3
   let p5:=fun hu=>k415 hu p0 p4
   let p6:=fun hu=>k423 hu p5 a4
   let p7:=fun hu=>k248 hu a2
   let p8:=fun hu=>k412 hu p5 p6 p7
   let p9:=fun hu=>k406 hu
   let p10:=fun hu=>k394 a0 hu
   let p11:=nn (fun hu=>k65 p10 a3 hu)
   let p12:=fun hu=>k280 hu p11
   let p13:=nn (fun hu=>k19 p9 hu p12)
   let p14:=fun hu=>k302 p13 hu
   let p15:=nn (fun hu=>k28 hu p14 p0)
   let p16:=fun hu=>k112 p15 hu
   let p17:=fun hu=>k221 hu p11
   let p18:=nn (fun hu=>k50 p16 hu p17)
   let p19:=fun hu=>k152 hu p18
   let p20:=fun hu=>k366 hu a2
   let p21:=nn (fun hu=>k31 hu p19 p20)
   let p22:=fun hu=>k270 p21 hu
   let p23:=nn (fun hu=>k86 p22 hu a1)
   let p24:=fun hu=>k332 hu p23
   let p25:=fun hu=>k229 p21 hu
   let p26:=fun hu=>k290 hu a4
   let p27:=fun hu=>k439 hu p25 p6 p26
   let p28:=nn (fun hu=>k43 hu p24 p27)
   let p29:=fun hu=>k326 p28 hu
   let p30:=fun hu=>k305 hu p23
   let p31:=fun hu=>k281 a0 hu
   let p32:=fun hu=>k400 hu
   let p33:=nn (fun hu=>k40 p31 p32 hu)
   let p34:=fun hu=>k397 p33 hu
   let p35:=fun hu=>k330 p33 hu
   let p36:=fun hu=>k375 hu a4
   let p37:=fun hu=>k440 hu p29 p30 p34 p35 p7 p36
   let p38:=fun hu=>k420 hu p29 p6 p27
   k4 p8 p37 p38
  have k442:c 25 = 2 → c 41 ≠ 1 → c 2 = 1 → c 28 ≠ 0 → c 37 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k397 a0 hu
   let p1:=fun hu=>k330 a0 hu
   k440 a2 a3 a1 p0 p1 a4 a5
  have k443:c 22 = 0 → c 2 = 1 → c 37 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=nn (fun hu=>k413 a1 p0 hu a2)
   let p2:=fun hu=>k358 a0 hu
   let p3:=nn (fun hu=>k79 p2 hu a3)
   k121 p1 p3
  have k444:c 27 = 0 → c 55 ≠ 2 → c 4 ≠ 2 → c 2 ≠ 0 → c 21 ≠ 1 → c 37 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k326 a0 hu
   let p1:=fun hu=>k44 a0 hu
   let p2:=fun hu=>k420 hu p0 a4 p1
   let p3:=nn (fun hu=>k4 a3 hu p2)
   let p4:=fun hu=>k263 p3 hu
   let p5:=fun hu=>k443 hu p3 a5 a6
   let p6:=fun hu=>k400 hu
   let p7:=fun hu=>k331 a0 hu
   let p8:=nn (fun hu=>k86 p7 hu a1)
   let p9:=fun hu=>k305 hu p8
   let p10:=fun hu=>k442 hu p9 p3 p0 a5 a6
   let p11:=nn (fun hu=>k40 hu p6 p10)
   let p12:=fun hu=>k110 hu p11
   let p13:=nn (fun hu=>k8 p12 hu a2)
   let p14:=fun hu=>k268 p13 hu
   let p15:=nn (fun hu=>k34 p5 p14 hu)
   let p16:=fun hu=>k178 p15 hu
   let p17:=nn (fun hu=>k48 hu p4 p16)
   let p18:=fun hu=>k147 p15 hu
   let p19:=nn (fun hu=>k440 p3 p0 p9 p18 hu a5 a6)
   k411 p17 p19 p14
  have k445:c 55 = 1 → c 27 ≠ 0 → c 21 ≠ 1 → c 20 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k332 hu a0
   let p1:=nn (fun hu=>k43 a1 p0 hu)
   let p2:=fun hu=>k271 hu a0
   let p3:=nn (fun hu=>k31 hu p2 a3)
   let p4:=fun hu=>k229 p3 hu
   k439 p1 p4 a2 a4
  have k446:c 31 = 0 → c 18 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k406 hu
   let p1:=fun hu=>k112 hu a0
   let p2:=nn (fun hu=>k28 p1 hu a1)
   let p3:=fun hu=>k302 hu p2
   let p4:=fun hu=>k220 a0 hu
   let p5:=nn (fun hu=>k65 p4 a2 hu)
   let p6:=fun hu=>k280 hu p5
   k19 p0 p3 p6
  have k447:c 4 ≠ 2 → c 58 = 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k344 hu a1
   let p1:=fun hu=>k404 hu
   let p2:=fun hu=>k104 hu a3
   let p3:=nn (fun hu=>k54 p1 hu p2)
   let p4:=fun hu=>k334 hu p3
   let p5:=fun hu=>k415 hu p0 p4
   let p6:=fun hu=>k423 hu p5 a3
   let p7:=fun hu=>k248 hu a1
   let p8:=fun hu=>k412 hu p5 p6 p7
   let p9:=fun hu=>k375 hu a3
   let p10:=fun hu=>k428 a2 hu a0 p6 p5 p0 p7 p9
   let p11:=fun hu=>k444 hu p10 a0 p8 p6 p7 p9
   let p12:=fun hu=>k366 hu a1
   let p13:=fun hu=>k290 hu a3
   let p14:=fun hu=>k445 hu p11 p6 p12 p13
   let p15:=nn (fun hu=>k86 hu p14 p10)
   let p16:=fun hu=>k304 hu p15
   let p17:=fun hu=>k400 hu
   let p18:=fun hu=>k441 hu p10 a1 a2 a3
   let p19:=fun hu=>k172 hu p15
   let p20:=fun hu=>k446 hu p0 a2
   let p21:=fun hu=>k270 hu p15
   let p22:=nn (fun hu=>k31 p21 hu p12)
   let p23:=fun hu=>k152 p22 hu
   let p24:=nn (fun hu=>k50 p20 p23 hu)
   let p25:=fun hu=>k390 p24 hu
   let p26:=nn (fun hu=>k52 p19 hu p25)
   let p27:=fun hu=>k371 hu p26
   let p28:=nn (fun hu=>k7 p18 p27 hu)
   let p29:=fun hu=>k282 p28 hu
   let p30:=nn (fun hu=>k40 hu p17 p29)
   let p31:=fun hu=>k210 p30 hu
   let p32:=fun hu=>k244 p26 hu
   let p33:=nn (fun hu=>k56 p31 p32 hu)
   let p34:=fun hu=>k204 p33 hu
   let p35:=nn (fun hu=>k64 p16 hu p34)
   let p36:=fun hu=>k250 hu p35
   let p37:=nn (fun hu=>k416 p35 hu p18 p25)
   let p38:=fun hu=>k110 hu p30
   let p39:=nn (fun hu=>k8 p38 hu a0)
   let p40:=fun hu=>k268 p39 hu
   let p41:=fun hu=>k410 hu p36 p37 p40
   let p42:=nn (fun hu=>k4 p8 hu p41)
   let p43:=fun hu=>k443 hu p42 p7 p9
   let p44:=nn (fun hu=>k34 p43 p40 hu)
   let p45:=fun hu=>k411 hu p37 p40
   let p46:=fun hu=>k263 p42 hu
   let p47:=nn (fun hu=>k48 p45 p46 hu)
   k178 p44 p47
  have k448:c 58 = 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k344 hu a0
   let p1:=fun hu=>k404 hu
   let p2:=fun hu=>k104 hu a2
   let p3:=nn (fun hu=>k54 p1 hu p2)
   let p4:=fun hu=>k334 hu p3
   let p5:=fun hu=>k415 hu p0 p4
   let p6:=fun hu=>k423 hu p5 a2
   let p7:=fun hu=>k248 hu a0
   let p8:=fun hu=>k412 hu p5 p6 p7
   let p9:=fun hu=>k300 p3 hu
   let p10:=nn (fun hu=>k447 hu a0 a1 a2)
   let p11:=fun hu=>k378 p10 hu
   let p12:=nn (fun hu=>k89 hu p9 p11)
   let p13:=fun hu=>k313 hu p12
   let p14:=fun hu=>k375 hu a2
   let p15:=nn (fun hu=>k79 p13 hu p14)
   let p16:=fun hu=>k359 hu p15
   let p17:=fun hu=>k269 p10 hu
   let p18:=nn (fun hu=>k34 hu p16 p17)
   let p19:=fun hu=>k176 p18 hu
   let p20:=fun hu=>k121 hu p15
   let p21:=fun hu=>k413 hu p19 p20 p7
   let p22:=nn (fun hu=>k4 p8 p21 hu)
   let p23:=fun hu=>k254 p22 hu
   let p24:=nn (fun hu=>k33 hu p6 p23)
   let p25:=fun hu=>k216 p24 hu
   let p26:=fun hu=>k366 hu a0
   let p27:=fun hu=>k290 hu a2
   let p28:=fun hu=>k445 hu p25 p6 p26 p27
   let p29:=fun hu=>k422 p6 p15 a1 hu p5 p0 p7
   let p30:=nn (fun hu=>k86 hu p28 p29)
   let p31:=fun hu=>k304 hu p30
   let p32:=fun hu=>k400 hu
   let p33:=fun hu=>k111 p10 hu
   let p34:=nn (fun hu=>k40 hu p32 p33)
   let p35:=fun hu=>k210 p34 hu
   let p36:=fun hu=>k172 hu p30
   let p37:=fun hu=>k446 hu p0 a1
   let p38:=fun hu=>k270 hu p30
   let p39:=nn (fun hu=>k31 p38 hu p26)
   let p40:=fun hu=>k152 p39 hu
   let p41:=nn (fun hu=>k50 p37 p40 hu)
   let p42:=fun hu=>k390 p41 hu
   let p43:=nn (fun hu=>k52 p36 hu p42)
   let p44:=fun hu=>k244 p43 hu
   let p45:=nn (fun hu=>k56 p35 p44 hu)
   let p46:=fun hu=>k204 p45 hu
   let p47:=nn (fun hu=>k64 p31 hu p46)
   let p48:=fun hu=>k250 hu p47
   let p49:=fun hu=>k410 p22 p48 hu p16
   let p50:=fun hu=>k281 hu p34
   k416 p47 p49 p50 p42
  have k449:c 55 = 0 → c 2 ≠ 0 → c 37 ≠ 2 → c 3 ≠ 0 → c 32 ≠ 2 → c 20 ≠ 2 → c 58 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k31 p0 hu a5)
   let p2:=fun hu=>k365 p1 hu
   let p3:=nn (fun hu=>k91 hu p2 a6)
   let p4:=fun hu=>k246 hu p3
   let p5:=nn (fun hu=>k57 p4 hu a2)
   let p6:=fun hu=>k362 hu p5
   let p7:=nn (fun hu=>k4 a1 p6 hu)
   let p8:=fun hu=>k304 hu a0
   let p9:=fun hu=>k400 hu
   let p10:=fun hu=>k172 hu a0
   let p11:=nn (fun hu=>k52 p10 hu a4)
   let p12:=fun hu=>k371 hu p11
   let p13:=nn (fun hu=>k7 a3 p12 hu)
   let p14:=fun hu=>k282 p13 hu
   let p15:=nn (fun hu=>k40 hu p9 p14)
   let p16:=fun hu=>k210 p15 hu
   let p17:=fun hu=>k244 p11 hu
   let p18:=nn (fun hu=>k56 p16 p17 hu)
   let p19:=fun hu=>k204 p18 hu
   let p20:=nn (fun hu=>k64 p8 hu p19)
   let p21:=fun hu=>k250 hu p20
   let p22:=nn (fun hu=>k416 p20 hu a3 a4)
   let p23:=nn (fun hu=>k410 p7 p21 p22 hu)
   let p24:=fun hu=>k359 p23 hu
   let p25:=fun hu=>k375 hu a7
   let p26:=nn (fun hu=>k79 hu p24 p25)
   let p27:=fun hu=>k313 p26 hu
   let p28:=fun hu=>k404 hu
   let p29:=fun hu=>k104 hu a7
   let p30:=nn (fun hu=>k54 p28 hu p29)
   let p31:=fun hu=>k300 p30 hu
   let p32:=fun hu=>k110 hu p15
   let p33:=fun hu=>k268 hu p23
   let p34:=nn (fun hu=>k8 p32 p33 hu)
   let p35:=fun hu=>k378 p34 hu
   k89 p27 p31 p35
  have k450:c 55 = 2 → c 37 ≠ 2 → c 18 ≠ 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k104 hu a4
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k334 hu p2
   let p4:=fun hu=>k415 hu a2 p3
   let p5:=fun hu=>k423 hu p4 a4
   let p6:=fun hu=>k422 p5 hu a3 a0 p4 a2 a1
   let p7:=fun hu=>k375 hu a4
   let p8:=nn (fun hu=>k79 hu p6 p7)
   let p9:=fun hu=>k300 p2 hu
   let p10:=nn (fun hu=>k428 a3 a0 hu p5 p4 a2 a1 p7)
   let p11:=fun hu=>k378 p10 hu
   let p12:=nn (fun hu=>k89 hu p9 p11)
   k313 p8 p12
  have k451:c 37 ≠ 2 → c 31 = 2 → c 18 ≠ 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k104 hu a4
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k300 p2 hu
   let p4:=fun hu=>k334 hu p2
   let p5:=fun hu=>k415 hu a2 p4
   let p6:=fun hu=>k423 hu p5 a4
   let p7:=fun hu=>k412 hu p5 p6 a0
   let p8:=fun hu=>k51 hu a1
   let p9:=fun hu=>k390 a1 hu
   let p10:=fun hu=>k419 hu p8 a3 p9
   let p11:=fun hu=>k153 hu a1
   let p12:=fun hu=>k448 hu a3 a4
   let p13:=fun hu=>k449 hu p7 a0 p10 p9 p11 p12 a4
   let p14:=fun hu=>k450 hu a0 a2 a3 a4
   let p15:=nn (fun hu=>k86 p13 hu p14)
   let p16:=fun hu=>k290 hu a4
   let p17:=nn (fun hu=>k445 p15 hu p6 p11 p16)
   let p18:=fun hu=>k375 hu a4
   let p19:=nn (fun hu=>k444 p17 p14 hu p7 p6 a0 p18)
   let p20:=fun hu=>k378 p19 hu
   let p21:=nn (fun hu=>k89 hu p3 p20)
   let p22:=fun hu=>k313 hu p21
   let p23:=fun hu=>k326 p17 hu
   let p24:=fun hu=>k44 p17 hu
   let p25:=fun hu=>k420 hu p23 p6 p24
   let p26:=nn (fun hu=>k4 p7 hu p25)
   let p27:=fun hu=>k443 hu p26 a0 p18
   let p28:=fun hu=>k269 p19 hu
   let p29:=nn (fun hu=>k34 p27 hu p28)
   let p30:=fun hu=>k359 p29 hu
   k79 p22 p30 p18
  have k452:c 22 = 1 → c 45 ≠ 0 → c 0 ≠ 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k146 a0 hu
   let p1:=fun hu=>k268 hu a0
   let p2:=nn (fun hu=>k8 hu p1 a3)
   let p3:=fun hu=>k110 p2 hu
   let p4:=fun hu=>k400 hu
   let p5:=nn (fun hu=>k40 p3 p4 hu)
   let p6:=fun hu=>k397 p5 hu
   let p7:=nn (fun hu=>k55 hu p0 p6)
   let p8:=fun hu=>k148 hu p7
   let p9:=fun hu=>k330 p5 hu
   let p10:=nn (fun hu=>k70 a1 hu p9)
   let p11:=fun hu=>k392 hu p10
   k2 p8 p11 a2
  have k453:c 28 = 2 → c 41 ≠ 1 → c 4 ≠ 2 → c 22 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k64 hu a1 p0)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k312 hu a0
   let p4:=fun hu=>k452 hu p2 p3 a2
   let p5:=nn (fun hu=>k34 a3 p4 hu)
   let p6:=fun hu=>k178 p5 hu
   let p7:=nn (fun hu=>k48 hu a4 p6)
   let p8:=fun hu=>k162 hu p7
   let p9:=nn (fun hu=>k2 p8 hu p3)
   let p10:=fun hu=>k411 p7 hu p4
   let p11:=nn (fun hu=>k70 p2 hu p10)
   k392 p9 p11
  have k454:c 28 = 1 → c 4 ≠ 2 → c 22 ≠ 0 → c 29 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k98 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a4)
   let p2:=fun hu=>k262 p1 hu
   let p3:=nn (fun hu=>k48 p2 a3 hu)
   let p4:=fun hu=>k178 hu p3
   let p5:=nn (fun hu=>k34 a2 hu p4)
   let p6:=fun hu=>k311 hu a0
   let p7:=fun hu=>k164 hu p3
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k391 p8 hu
   k452 p5 p9 p7 a1
  have k455:c 31 = 2 → c 18 ≠ 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k104 hu a3
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k334 hu p2
   let p4:=fun hu=>k415 hu a1 p3
   let p5:=nn (fun hu=>k451 hu a0 a1 a2 a3)
   let p6:=fun hu=>k227 p5 hu
   let p7:=nn (fun hu=>k61 p4 hu p6)
   let p8:=fun hu=>k134 hu p7
   let p9:=nn (fun hu=>k28 hu p8 a1)
   let p10:=fun hu=>k342 p9 hu
   let p11:=fun hu=>k448 hu a2 a3
   let p12:=nn (fun hu=>k91 p10 hu p11)
   let p13:=fun hu=>k365 hu p12
   let p14:=fun hu=>k153 hu a0
   let p15:=nn (fun hu=>k31 hu p13 p14)
   let p16:=fun hu=>k270 p15 hu
   let p17:=fun hu=>k51 hu a0
   let p18:=fun hu=>k390 a0 hu
   let p19:=fun hu=>k419 hu p17 a2 p18
   let p20:=fun hu=>k346 hu p12
   let p21:=fun hu=>k125 hu a3
   let p22:=nn (fun hu=>k12 hu p20 p21)
   let p23:=fun hu=>k142 hu p22
   let p24:=fun hu=>k309 hu p5
   let p25:=nn (fun hu=>k9 p23 hu p24)
   let p26:=fun hu=>k298 p25 hu
   let p27:=fun hu=>k121 p25 hu
   let p28:=fun hu=>k375 hu a3
   let p29:=nn (fun hu=>k79 hu p27 p28)
   let p30:=fun hu=>k313 p29 hu
   let p31:=fun hu=>k300 p2 hu
   let p32:=nn (fun hu=>k89 p30 p31 hu)
   let p33:=fun hu=>k378 hu p32
   let p34:=fun hu=>k358 hu p29
   let p35:=fun hu=>k363 hu p5
   let p36:=fun hu=>k454 hu p33 p34 p26 p35
   let p37:=fun hu=>k426 p19 p26 p36 p34 hu p33
   let p38:=nn (fun hu=>k86 p16 hu p37)
   let p39:=fun hu=>k423 hu p4 a3
   let p40:=fun hu=>k290 hu a3
   let p41:=nn (fun hu=>k445 p38 hu p39 p14 p40)
   let p42:=fun hu=>k305 hu p38
   let p43:=fun hu=>k453 hu p42 p33 p34 p26
   let p44:=nn (fun hu=>k45 hu p36 p43)
   k326 p41 p44
  have k456:c 28 ≠ 0 → c 22 ≠ 0 → c 28 ≠ 2 → c 4 ≠ 2 → c 27 ≠ 2 → c 5 ≠ 0 → c 21 ≠ 1 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k45 a0 hu a2)
   let p1:=fun hu=>k420 hu a0 a6 a4
   let p2:=nn (fun hu=>k454 p0 a3 a1 hu p1)
   let p3:=fun hu=>k298 hu p2
   let p4:=nn (fun hu=>k9 a5 p3 hu)
   let p5:=fun hu=>k98 hu p0
   let p6:=nn (fun hu=>k4 hu p5 p1)
   let p7:=nn (fun hu=>k412 p6 a7 a6 hu)
   k309 p4 p7
  have k457:c 22 ≠ 0 → c 28 ≠ 2 → c 4 ≠ 2 → c 27 ≠ 2 → c 44 ≠ 0 → c 5 ≠ 0 → c 20 ≠ 1 → c 21 ≠ 1 → c 39 ≠ 0 → c 18 ≠ 2 → c 42 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k456 hu a0 a1 a2 a3 a5 a7 a8)
   let p1:=fun hu=>k97 hu p0
   let p2:=fun hu=>k446 hu a9 a10
   let p3:=fun hu=>k326 hu p0
   let p4:=nn (fun hu=>k43 p3 hu a3)
   let p5:=fun hu=>k101 p4 hu
   let p6:=nn (fun hu=>k67 a4 p5 hu)
   let p7:=fun hu=>k231 hu p6
   let p8:=nn (fun hu=>k31 hu a6 p7)
   let p9:=fun hu=>k270 p8 hu
   let p10:=fun hu=>k332 p4 hu
   let p11:=nn (fun hu=>k86 p9 p10 hu)
   let p12:=fun hu=>k173 hu p11
   let p13:=fun hu=>k419 hu p2 a10 p12
   let p14:=fun hu=>k46 p0 hu
   let p15:=nn (fun hu=>k426 p13 hu p14 a0 p11 a2)
   let p16:=fun hu=>k263 hu p15
   let p17:=nn (fun hu=>k428 a10 p11 a2 a7 a8 a9 hu a11)
   let p18:=fun hu=>k363 hu p17
   k4 p1 p16 p18
  have k458:c 37 ≠ 2 → c 4 ≠ 2 → c 18 ≠ 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k450 hu a0 a2 a3 a4
   let p1:=fun hu=>k404 hu
   let p2:=fun hu=>k104 hu a4
   let p3:=nn (fun hu=>k54 p1 hu p2)
   let p4:=fun hu=>k334 hu p3
   let p5:=fun hu=>k415 hu a2 p4
   let p6:=fun hu=>k423 hu p5 a4
   let p7:=fun hu=>k412 hu p5 p6 a0
   let p8:=fun hu=>k375 hu a4
   let p9:=fun hu=>k444 hu p0 a1 p7 p6 a0 p8
   let p10:=fun hu=>k446 hu a2 a3
   let p11:=fun hu=>k455 hu a2 a3 a4
   let p12:=nn (fun hu=>k50 p10 hu p11)
   let p13:=fun hu=>k113 hu p12
   let p14:=nn (fun hu=>k28 hu p13 a2)
   let p15:=fun hu=>k342 p14 hu
   let p16:=fun hu=>k448 hu a3 a4
   let p17:=nn (fun hu=>k91 p15 hu p16)
   let p18:=fun hu=>k346 hu p17
   let p19:=fun hu=>k125 hu a4
   let p20:=nn (fun hu=>k12 hu p18 p19)
   let p21:=fun hu=>k379 p20 hu
   let p22:=fun hu=>k290 hu a4
   let p23:=fun hu=>k439 hu p21 p6 p22
   let p24:=nn (fun hu=>k43 p9 hu p23)
   let p25:=fun hu=>k332 p24 hu
   let p26:=nn (fun hu=>k86 hu p25 p0)
   let p27:=fun hu=>k270 hu p26
   let p28:=fun hu=>k152 hu p12
   let p29:=fun hu=>k101 p24 hu
   let p30:=nn (fun hu=>k67 p21 p29 hu)
   let p31:=fun hu=>k231 hu p30
   k31 p27 p28 p31
  have k459:c 55 = 0 → c 27 ≠ 2 → c 44 ≠ 0 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k43 p0 hu a1)
   let p2:=fun hu=>k101 p1 hu
   let p3:=fun hu=>k270 hu a0
   let p4:=nn (fun hu=>k31 p3 a3 hu)
   let p5:=fun hu=>k231 p4 hu
   k67 a2 p2 p5
  have k460:c 4 ≠ 2 → c 18 ≠ 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k446 hu a1 a2
   let p1:=fun hu=>k455 hu a1 a2 a3
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k113 hu p2
   let p4:=nn (fun hu=>k28 hu p3 a1)
   let p5:=fun hu=>k342 p4 hu
   let p6:=fun hu=>k448 hu a2 a3
   let p7:=nn (fun hu=>k91 p5 hu p6)
   let p8:=fun hu=>k346 hu p7
   let p9:=fun hu=>k125 hu a3
   let p10:=nn (fun hu=>k12 hu p8 p9)
   let p11:=fun hu=>k379 p10 hu
   let p12:=fun hu=>k404 hu
   let p13:=fun hu=>k104 hu a3
   let p14:=nn (fun hu=>k54 p12 hu p13)
   let p15:=fun hu=>k334 hu p14
   let p16:=fun hu=>k415 hu a1 p15
   let p17:=fun hu=>k423 hu p16 a3
   let p18:=fun hu=>k290 hu a3
   let p19:=fun hu=>k439 hu p11 p17 p18
   let p20:=fun hu=>k152 hu p2
   let p21:=fun hu=>k459 hu p19 p11 p20
   let p22:=fun hu=>k142 hu p10
   let p23:=nn (fun hu=>k458 hu a0 a1 a2 a3)
   let p24:=fun hu=>k309 hu p23
   let p25:=nn (fun hu=>k9 p22 hu p24)
   let p26:=fun hu=>k121 p25 hu
   let p27:=fun hu=>k375 hu a3
   let p28:=nn (fun hu=>k79 hu p26 p27)
   let p29:=fun hu=>k358 hu p28
   let p30:=nn (fun hu=>k457 p29 hu a0 p19 p11 p22 p20 p17 p16 a1 a2 p27)
   let p31:=fun hu=>k298 p25 hu
   let p32:=nn (fun hu=>k453 p30 hu a0 p29 p31)
   let p33:=fun hu=>k305 p32 hu
   let p34:=nn (fun hu=>k86 p21 p33 hu)
   let p35:=fun hu=>k173 hu p34
   let p36:=fun hu=>k419 hu p0 a2 p35
   let p37:=fun hu=>k363 hu p23
   let p38:=fun hu=>k454 hu a0 p29 p31 p37
   k426 p36 p31 p38 p29 p34 a0
  have k461:c 18 ≠ 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k104 hu a2
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k334 hu p2
   let p4:=fun hu=>k415 hu a0 p3
   let p5:=fun hu=>k423 hu p4 a2
   let p6:=fun hu=>k446 hu a0 a1
   let p7:=fun hu=>k455 hu a0 a1 a2
   let p8:=nn (fun hu=>k50 p6 hu p7)
   let p9:=fun hu=>k113 hu p8
   let p10:=nn (fun hu=>k28 hu p9 a0)
   let p11:=fun hu=>k342 p10 hu
   let p12:=fun hu=>k448 hu a1 a2
   let p13:=nn (fun hu=>k91 p11 hu p12)
   let p14:=fun hu=>k346 hu p13
   let p15:=fun hu=>k125 hu a2
   let p16:=nn (fun hu=>k12 hu p14 p15)
   let p17:=fun hu=>k142 hu p16
   let p18:=fun hu=>k300 p2 hu
   let p19:=nn (fun hu=>k460 hu a0 a1 a2)
   let p20:=fun hu=>k378 p19 hu
   let p21:=nn (fun hu=>k89 hu p18 p20)
   let p22:=fun hu=>k313 hu p21
   let p23:=fun hu=>k375 hu a2
   let p24:=nn (fun hu=>k79 p22 hu p23)
   let p25:=fun hu=>k121 hu p24
   let p26:=nn (fun hu=>k9 p17 p25 hu)
   let p27:=fun hu=>k309 p26 hu
   let p28:=fun hu=>k412 hu p4 p5 p27
   let p29:=fun hu=>k359 hu p24
   let p30:=fun hu=>k269 p19 hu
   let p31:=nn (fun hu=>k34 hu p29 p30)
   let p32:=fun hu=>k176 p31 hu
   let p33:=fun hu=>k413 hu p32 p25 p27
   let p34:=nn (fun hu=>k4 p28 p33 hu)
   let p35:=fun hu=>k254 p34 hu
   let p36:=nn (fun hu=>k33 hu p5 p35)
   let p37:=fun hu=>k379 p16 hu
   let p38:=fun hu=>k290 hu a2
   let p39:=fun hu=>k439 hu p37 p5 p38
   let p40:=fun hu=>k152 hu p8
   let p41:=fun hu=>k459 hu p39 p37 p40
   let p42:=fun hu=>k422 p5 p24 a1 hu p4 a0 p27
   let p43:=nn (fun hu=>k86 p41 hu p42)
   let p44:=fun hu=>k332 hu p43
   let p45:=nn (fun hu=>k43 hu p44 p39)
   k216 p36 p45
  have k462:c 58 = 0 → c 20 ≠ 1 → c 44 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k345 hu a0
   let p1:=nn (fun hu=>k12 p0 hu a3)
   let p2:=fun hu=>k380 p1 hu
   let p3:=fun hu=>k364 hu a0
   let p4:=nn (fun hu=>k31 p3 a1 hu)
   let p5:=fun hu=>k231 p4 hu
   k67 a2 p2 p5
  have k463:c 4 = 2 → c 5 ≠ 0 → c 37 ≠ 1 → c 2 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k104 hu a4
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k300 p2 hu
   let p4:=fun hu=>k378 a0 hu
   let p5:=nn (fun hu=>k89 hu p3 p4)
   let p6:=fun hu=>k313 hu p5
   let p7:=fun hu=>k375 hu a4
   let p8:=nn (fun hu=>k79 p6 hu p7)
   let p9:=fun hu=>k359 hu p8
   let p10:=fun hu=>k269 a0 hu
   let p11:=nn (fun hu=>k34 hu p9 p10)
   let p12:=fun hu=>k176 p11 hu
   let p13:=fun hu=>k121 hu p8
   let p14:=nn (fun hu=>k9 a1 p13 hu)
   let p15:=fun hu=>k309 p14 hu
   let p16:=fun hu=>k413 hu p12 p13 p15
   let p17:=nn (fun hu=>k4 hu p16 a3)
   let p18:=nn (fun hu=>k57 hu a2 p15)
   k361 p17 p18
  have k464:c 37 ≠ 2 → c 4 ≠ 2 → c 37 ≠ 1 → c 27 = 0 → c 55 ≠ 2 → c 21 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k57 hu a2 a0)
   let p1:=fun hu=>k361 hu p0
   k444 a3 a4 a1 p1 a5 a0 a6
  have k465:c 55 = 1 → c 44 ≠ 0 → c 27 ≠ 2 → c 21 ≠ 1 → c 58 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k332 hu a0
   let p1:=nn (fun hu=>k43 hu p0 a2)
   let p2:=fun hu=>k326 p1 hu
   let p3:=fun hu=>k271 hu a0
   let p4:=fun hu=>k125 hu a5
   let p5:=fun hu=>k462 hu p3 a1 p4
   let p6:=nn (fun hu=>k91 p5 hu a4)
   let p7:=fun hu=>k346 hu p6
   let p8:=nn (fun hu=>k12 hu p7 p4)
   let p9:=fun hu=>k142 hu p8
   let p10:=fun hu=>k247 hu p6
   let p11:=fun hu=>k420 hu p2 a3 a2
   let p12:=fun hu=>k463 hu p9 p10 p11 a5
   let p13:=fun hu=>k88 a0 hu
   let p14:=fun hu=>k375 hu a5
   let p15:=nn (fun hu=>k464 hu p12 p10 p1 p13 a3 p14)
   let p16:=fun hu=>k309 hu p15
   let p17:=nn (fun hu=>k9 p9 hu p16)
   let p18:=fun hu=>k121 p17 hu
   let p19:=nn (fun hu=>k79 hu p18 p14)
   let p20:=fun hu=>k358 hu p19
   let p21:=fun hu=>k298 p17 hu
   let p22:=fun hu=>k454 hu p12 p20 p21 p11
   let p23:=fun hu=>k305 hu a0
   let p24:=fun hu=>k453 hu p23 p12 p20 p21
   k45 p2 p22 p24
  have k466:c 37 = 2 → c 4 ≠ 2 → c 3 ≠ 0 → c 55 = 2 → c 5 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k309 hu a0
   let p1:=nn (fun hu=>k9 a4 hu p0)
   let p2:=fun hu=>k298 p1 hu
   let p3:=fun hu=>k121 p1 hu
   let p4:=nn (fun hu=>k79 hu p3 a5)
   let p5:=fun hu=>k358 hu p4
   let p6:=nn (fun hu=>k426 a2 p2 hu p5 a3 a1)
   let p7:=fun hu=>k363 hu a0
   k454 p6 a1 p5 p2 p7
  have k467:c 2 = 1 → c 37 ≠ 2 → c 4 ≠ 2 → c 3 ≠ 0 → c 55 = 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=fun hu=>k98 a0 hu
   let p2:=nn (fun hu=>k426 a3 p0 p1 hu a4 a2)
   k443 p2 a0 a1 a5
  have k468:c 4 ≠ 2 → c 3 ≠ 0 → c 55 = 2 → c 5 ≠ 0 → c 37 ≠ 1 → c 27 ≠ 2 → c 21 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k466 hu a0 a1 a2 a3 a7
   let p1:=nn (fun hu=>k57 hu a4 p0)
   let p2:=fun hu=>k361 hu p1
   let p3:=fun hu=>k467 hu p0 a0 a1 a2 a7
   let p4:=nn (fun hu=>k4 p2 p3 hu)
   let p5:=nn (fun hu=>k429 p4 hu a1 a2 a6)
   let p6:=fun hu=>k177 p5 hu
   let p7:=nn (fun hu=>k420 p4 hu a6 a5)
   let p8:=fun hu=>k46 p7 hu
   let p9:=fun hu=>k35 hu p5
   k426 a1 p6 p8 p9 a2 a0
  have k469:c 58 = 1 → c 44 ≠ 0 → c 27 ≠ 2 → c 21 ≠ 1 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k365 hu a0
   let p1:=fun hu=>k459 hu a2 a1 p0
   let p2:=fun hu=>k92 a0 hu
   let p3:=fun hu=>k465 hu a1 a2 a3 p2 a5
   let p4:=nn (fun hu=>k86 p1 p3 hu)
   let p5:=fun hu=>k272 hu p4
   let p6:=nn (fun hu=>k31 hu p0 p5)
   let p7:=fun hu=>k151 p6 hu
   let p8:=fun hu=>k173 hu p4
   let p9:=fun hu=>k419 hu p7 a4 p8
   let p10:=fun hu=>k346 hu a0
   let p11:=fun hu=>k125 hu a5
   let p12:=nn (fun hu=>k12 hu p10 p11)
   let p13:=fun hu=>k142 hu p12
   let p14:=fun hu=>k247 hu a0
   let p15:=fun hu=>k375 hu a5
   let p16:=nn (fun hu=>k468 hu p9 p4 p13 p14 a2 a3 p15)
   let p17:=nn (fun hu=>k463 p16 p13 p14 hu a5)
   let p18:=nn (fun hu=>k429 p17 hu p9 p4 a3)
   let p19:=fun hu=>k404 hu
   let p20:=fun hu=>k104 hu a5
   let p21:=nn (fun hu=>k54 p19 hu p20)
   let p22:=fun hu=>k300 p21 hu
   let p23:=fun hu=>k378 p16 hu
   let p24:=nn (fun hu=>k89 hu p22 p23)
   let p25:=fun hu=>k313 hu p24
   let p26:=nn (fun hu=>k79 p25 hu p15)
   k359 p18 p26
  have k470:c 2 = 2 → c 37 ≠ 0 → c 21 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k33 hu a2 p0)
   let p2:=fun hu=>k336 p1 hu
   let p3:=fun hu=>k363 a0 hu
   let p4:=nn (fun hu=>k57 a1 hu p3)
   let p5:=fun hu=>k226 p4 hu
   k61 p2 p5 a3
  have k471:c 25 = 0 → c 28 ≠ 0 → c 3 ≠ 2 → c 32 ≠ 0 → c 55 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k281 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a2)
   let p2:=fun hu=>k371 p1 hu
   let p3:=nn (fun hu=>k52 a3 p2 hu)
   let p4:=fun hu=>k173 p3 hu
   let p5:=nn (fun hu=>k86 hu a4 p4)
   let p6:=fun hu=>k331 hu p5
   let p7:=nn (fun hu=>k43 p6 hu a5)
   let p8:=fun hu=>k327 p7 hu
   let p9:=fun hu=>k304 hu p5
   let p10:=fun hu=>k210 a0 hu
   let p11:=fun hu=>k245 p3 hu
   let p12:=nn (fun hu=>k56 p10 hu p11)
   let p13:=fun hu=>k203 p12 hu
   let p14:=nn (fun hu=>k64 p9 p13 hu)
   let p15:=fun hu=>k251 hu p14
   k45 a1 p8 p15
  have k472:c 0 = 1 → c 34 ≠ 2 → c 29 ≠ 0 → c 5 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k48 a2 p0 hu)
   let p2:=fun hu=>k299 hu p1
   let p3:=nn (fun hu=>k9 hu a3 p2)
   let p4:=fun hu=>k120 p3 hu
   let p5:=fun hu=>k149 a0 hu
   let p6:=nn (fun hu=>k55 hu p5 a1)
   let p7:=fun hu=>k145 hu p6
   let p8:=fun hu=>k178 hu p1
   let p9:=nn (fun hu=>k34 p7 hu p8)
   let p10:=fun hu=>k359 p9 hu
   k79 p4 p10 a4
  have k473:c 55 = 0 → c 41 ≠ 1 → c 28 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k43 p0 hu a3)
   let p2:=fun hu=>k327 p1 hu
   let p3:=fun hu=>k304 hu a0
   let p4:=nn (fun hu=>k64 p3 a1 hu)
   let p5:=fun hu=>k251 hu p4
   k45 a2 p2 p5
  have k474:c 41 ≠ 1 → c 36 ≠ 2 → c 28 ≠ 0 → c 32 ≠ 0 → c 55 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k473 hu a0 a2 a5
   let p1:=nn (fun hu=>k86 p0 a4 hu)
   let p2:=fun hu=>k306 hu p1
   let p3:=nn (fun hu=>k64 hu a0 p2)
   let p4:=fun hu=>k202 hu p3
   let p5:=fun hu=>k173 hu p1
   let p6:=nn (fun hu=>k52 a3 hu p5)
   let p7:=fun hu=>k244 p6 hu
   k56 p4 p7 a1
  have k475:c 2 = 0 → c 3 ≠ 2 → c 32 ≠ 0 → c 5 ≠ 1 → c 55 ≠ 1 → c 27 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=fun hu=>k471 hu p0 a1 a2 a4 a5
   let p2:=fun hu=>k400 hu
   let p3:=nn (fun hu=>k40 p1 p2 hu)
   let p4:=fun hu=>k211 p3 hu
   let p5:=nn (fun hu=>k474 hu p4 p0 a2 a4 a5)
   let p6:=fun hu=>k196 p5 hu
   let p7:=fun hu=>k330 p3 hu
   let p8:=nn (fun hu=>k70 hu p6 p7)
   let p9:=fun hu=>k391 hu p8
   let p10:=fun hu=>k397 p3 hu
   let p11:=fun hu=>k262 a0 hu
   let p12:=fun hu=>k472 hu p10 p11 a3 a6
   let p13:=fun hu=>k250 hu p5
   let p14:=nn (fun hu=>k45 p0 p13 hu)
   let p15:=fun hu=>k312 hu p14
   k2 p9 p12 p15
  have k476:c 28 ≠ 0 → c 0 ≠ 2 → c 29 ≠ 0 → c 3 ≠ 2 → c 32 ≠ 0 → c 5 ≠ 1 → c 55 ≠ 1 → c 27 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k471 hu a0 a3 a4 a6 a7
   let p1:=fun hu=>k400 hu
   let p2:=nn (fun hu=>k40 p0 p1 hu)
   let p3:=fun hu=>k397 p2 hu
   let p4:=fun hu=>k472 hu p3 a2 a5 a8
   let p5:=nn (fun hu=>k2 hu p4 a1)
   let p6:=fun hu=>k391 p5 hu
   let p7:=fun hu=>k211 p2 hu
   let p8:=nn (fun hu=>k474 hu p7 a0 a4 a6 a7)
   let p9:=fun hu=>k196 p8 hu
   let p10:=fun hu=>k330 p2 hu
   k70 p6 p9 p10
  have k477:c 0 ≠ 2 → c 29 ≠ 0 → c 51 ≠ 2 → c 3 ≠ 2 → c 32 ≠ 0 → c 5 ≠ 1 → c 55 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k400 hu
   let p1:=nn (fun hu=>k476 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p2:=fun hu=>k310 hu p1
   let p3:=nn (fun hu=>k2 p2 hu a0)
   let p4:=nn (fun hu=>k472 p3 hu a1 a5 a2)
   let p5:=fun hu=>k397 hu p4
   let p6:=nn (fun hu=>k40 hu p0 p5)
   let p7:=fun hu=>k210 p6 hu
   let p8:=fun hu=>k249 p1 hu
   let p9:=fun hu=>k329 p6 hu
   let p10:=fun hu=>k392 p3 hu
   let p11:=nn (fun hu=>k70 p9 p10 hu)
   let p12:=fun hu=>k197 hu p11
   let p13:=nn (fun hu=>k64 p8 hu p12)
   let p14:=fun hu=>k203 hu p13
   let p15:=fun hu=>k281 hu p6
   let p16:=nn (fun hu=>k7 p15 hu a3)
   let p17:=fun hu=>k371 p16 hu
   let p18:=nn (fun hu=>k52 a4 p17 hu)
   let p19:=fun hu=>k245 p18 hu
   k56 p7 p14 p19
  have k478:c 44 ≠ 0 → c 27 ≠ 2 → c 21 ≠ 1 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k469 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k448 hu a3 a4
   let p2:=nn (fun hu=>k91 hu p0 p1)
   let p3:=fun hu=>k345 hu p2
   let p4:=fun hu=>k125 hu a4
   let p5:=nn (fun hu=>k12 p3 hu p4)
   let p6:=fun hu=>k143 hu p5
   let p7:=fun hu=>k246 hu p2
   let p8:=nn (fun hu=>k462 p2 hu a0 p4)
   let p9:=fun hu=>k152 p8 hu
   let p10:=nn (fun hu=>k461 hu a3 a4)
   let p11:=fun hu=>k114 p10 hu
   let p12:=nn (fun hu=>k50 hu p9 p11)
   let p13:=fun hu=>k220 p12 hu
   let p14:=nn (fun hu=>k65 p13 a3 hu)
   let p15:=fun hu=>k395 hu p14
   let p16:=fun hu=>k388 p12 hu
   let p17:=fun hu=>k465 hu a0 a1 a2 p1 a4
   let p18:=fun hu=>k375 hu a4
   let p19:=fun hu=>k475 hu p15 p16 p6 p17 a1 p18
   let p20:=fun hu=>k135 p10 hu
   let p21:=fun hu=>k470 hu p7 a2 p20
   let p22:=nn (fun hu=>k4 p19 hu p21)
   let p23:=fun hu=>k362 p22 hu
   let p24:=nn (fun hu=>k57 p7 p23 hu)
   let p25:=fun hu=>k309 hu p24
   let p26:=nn (fun hu=>k9 hu p6 p25)
   let p27:=fun hu=>k297 p26 hu
   let p28:=nn (fun hu=>k477 hu p27 p18 p15 p16 p6 p17 a1)
   let p29:=fun hu=>k263 p22 hu
   let p30:=nn (fun hu=>k48 p27 p29 hu)
   k164 p28 p30
  have k479:c 3 = 2 → c 32 ≠ 0 → c 31 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k395 a0 hu
   let p1:=nn (fun hu=>k65 hu a3 p0)
   let p2:=fun hu=>k220 hu p1
   let p3:=fun hu=>k372 a0 hu
   let p4:=nn (fun hu=>k52 a1 hu p3)
   let p5:=fun hu=>k389 hu p4
   k50 p2 p5 a2
  have k480:c 32 ≠ 0 → c 2 ≠ 2 → c 37 ≠ 0 → c 5 ≠ 1 → c 55 ≠ 1 → c 27 ≠ 2 → c 31 ≠ 2 → c 42 ≠ 1 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k479 hu a0 a6 a7
   let p1:=fun hu=>k475 hu p0 a0 a3 a4 a5 a8
   let p2:=nn (fun hu=>k4 p1 hu a1)
   let p3:=fun hu=>k362 p2 hu
   let p4:=nn (fun hu=>k57 a2 p3 hu)
   let p5:=fun hu=>k309 hu p4
   let p6:=nn (fun hu=>k9 hu a3 p5)
   let p7:=fun hu=>k297 p6 hu
   let p8:=nn (fun hu=>k477 hu p7 a8 p0 a0 a3 a4 a5)
   let p9:=fun hu=>k263 p2 hu
   let p10:=nn (fun hu=>k48 p7 p9 hu)
   k164 p8 p10
  have k481:c 27 ≠ 2 → c 21 ≠ 1 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k478 hu a0 a1 a2 a3)
   let p1:=fun hu=>k229 hu p0
   let p2:=fun hu=>k379 hu p0
   let p3:=fun hu=>k125 hu a3
   let p4:=nn (fun hu=>k12 p2 hu p3)
   let p5:=fun hu=>k346 p4 hu
   let p6:=fun hu=>k448 hu a2 a3
   let p7:=nn (fun hu=>k91 hu p5 p6)
   let p8:=fun hu=>k246 hu p7
   let p9:=nn (fun hu=>k461 hu a2 a3)
   let p10:=fun hu=>k135 p9 hu
   let p11:=fun hu=>k470 hu p8 a1 p10
   let p12:=fun hu=>k143 hu p4
   let p13:=fun hu=>k100 hu p0
   let p14:=nn (fun hu=>k43 p13 hu a0)
   let p15:=fun hu=>k332 p14 hu
   let p16:=fun hu=>k114 p9 hu
   let p17:=fun hu=>k375 hu a3
   let p18:=nn (fun hu=>k480 hu p11 p8 p12 p15 a0 p16 a2 p17)
   let p19:=fun hu=>k388 hu p18
   let p20:=nn (fun hu=>k50 p19 hu p16)
   let p21:=fun hu=>k152 hu p20
   let p22:=fun hu=>k172 p18 hu
   let p23:=nn (fun hu=>k86 p22 p15 hu)
   let p24:=fun hu=>k272 hu p23
   k31 p1 p21 p24
  have k482:c 21 ≠ 1 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 hu
   let p1:=nn (fun hu=>k481 hu a0 a1 a2)
   let p2:=fun hu=>k218 hu p1
   let p3:=nn (fun hu=>k33 hu a0 p2)
   let p4:=fun hu=>k252 hu p3
   let p5:=fun hu=>k290 hu a2
   let p6:=nn (fun hu=>k439 p1 hu a0 p5)
   let p7:=fun hu=>k379 hu p6
   let p8:=fun hu=>k125 hu a2
   let p9:=nn (fun hu=>k12 p7 hu p8)
   let p10:=fun hu=>k346 p9 hu
   let p11:=fun hu=>k448 hu a1 a2
   let p12:=nn (fun hu=>k91 hu p10 p11)
   let p13:=fun hu=>k246 hu p12
   let p14:=nn (fun hu=>k461 hu a1 a2)
   let p15:=fun hu=>k135 p14 hu
   let p16:=fun hu=>k470 hu p13 a0 p15
   let p17:=nn (fun hu=>k4 p4 hu p16)
   let p18:=fun hu=>k98 p17 hu
   let p19:=fun hu=>k328 p1 hu
   let p20:=nn (fun hu=>k45 hu p18 p19)
   let p21:=fun hu=>k310 hu p20
   let p22:=fun hu=>k143 hu p9
   let p23:=fun hu=>k336 p3 hu
   let p24:=nn (fun hu=>k61 p23 hu p15)
   let p25:=fun hu=>k226 hu p24
   let p26:=nn (fun hu=>k57 p13 p25 hu)
   let p27:=fun hu=>k309 hu p26
   let p28:=nn (fun hu=>k9 hu p22 p27)
   let p29:=fun hu=>k297 p28 hu
   let p30:=fun hu=>k263 p17 hu
   let p31:=nn (fun hu=>k48 p29 p30 hu)
   let p32:=fun hu=>k164 hu p31
   let p33:=nn (fun hu=>k2 p21 hu p32)
   let p34:=fun hu=>k375 hu a2
   let p35:=nn (fun hu=>k472 p33 hu p29 p22 p34)
   let p36:=fun hu=>k397 hu p35
   let p37:=nn (fun hu=>k40 hu p0 p36)
   let p38:=fun hu=>k281 hu p37
   let p39:=fun hu=>k249 p20 hu
   let p40:=fun hu=>k329 p37 hu
   let p41:=fun hu=>k392 p33 hu
   let p42:=nn (fun hu=>k70 p40 p41 hu)
   let p43:=fun hu=>k197 hu p42
   let p44:=nn (fun hu=>k64 p39 hu p43)
   let p45:=fun hu=>k305 p44 hu
   let p46:=fun hu=>k333 p1 hu
   let p47:=nn (fun hu=>k86 hu p45 p46)
   let p48:=fun hu=>k172 hu p47
   let p49:=fun hu=>k114 p14 hu
   let p50:=fun hu=>k479 hu p48 p49 a1
   let p51:=nn (fun hu=>k7 p38 hu p50)
   let p52:=fun hu=>k210 p37 hu
   let p53:=fun hu=>k203 hu p44
   let p54:=nn (fun hu=>k56 p52 p53 hu)
   let p55:=fun hu=>k245 hu p54
   let p56:=nn (fun hu=>k52 p48 hu p55)
   k371 p51 p56
  have k483:c 27 = 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k482 hu a1 a2)
   let p1:=fun hu=>k253 hu p0
   let p2:=nn (fun hu=>k423 p0 hu a2)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k187 p0 hu
   let p5:=fun hu=>k290 hu a2
   let p6:=nn (fun hu=>k73 hu p4 p5)
   let p7:=fun hu=>k323 hu p6
   let p8:=fun hu=>k102 a0 hu
   let p9:=nn (fun hu=>k67 p7 hu p8)
   let p10:=fun hu=>k230 hu p9
   let p11:=fun hu=>k125 hu a2
   let p12:=fun hu=>k462 hu p10 p7 p11
   let p13:=fun hu=>k448 hu a1 a2
   let p14:=nn (fun hu=>k91 p12 hu p13)
   let p15:=fun hu=>k247 hu p14
   let p16:=nn (fun hu=>k57 p3 p15 hu)
   let p17:=fun hu=>k363 hu p16
   let p18:=nn (fun hu=>k4 hu p1 p17)
   let p19:=fun hu=>k97 p18 hu
   let p20:=fun hu=>k328 a0 hu
   let p21:=nn (fun hu=>k45 p19 hu p20)
   let p22:=fun hu=>k380 hu p9
   let p23:=nn (fun hu=>k12 hu p22 p11)
   let p24:=fun hu=>k142 hu p23
   let p25:=fun hu=>k463 hu p24 p15 p17 a2
   let p26:=fun hu=>k309 hu p16
   let p27:=nn (fun hu=>k9 p24 hu p26)
   let p28:=fun hu=>k121 p27 hu
   let p29:=fun hu=>k375 hu a2
   let p30:=nn (fun hu=>k79 hu p28 p29)
   let p31:=fun hu=>k358 hu p30
   let p32:=fun hu=>k298 p27 hu
   k454 p21 p25 p31 p32 p17
  have k484:c 5 = 1 → c 55 = 2 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=fun hu=>k125 hu a3
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k345 p2 hu
   let p4:=fun hu=>k448 hu a2 a3
   let p5:=nn (fun hu=>k91 p3 hu p4)
   let p6:=fun hu=>k365 hu p5
   let p7:=fun hu=>k272 hu a1
   let p8:=nn (fun hu=>k31 hu p6 p7)
   let p9:=fun hu=>k151 p8 hu
   let p10:=fun hu=>k173 hu a1
   let p11:=fun hu=>k419 hu p9 a2 p10
   let p12:=fun hu=>k298 a0 hu
   let p13:=fun hu=>k121 a0 hu
   let p14:=fun hu=>k375 hu a3
   let p15:=nn (fun hu=>k79 hu p13 p14)
   let p16:=fun hu=>k358 hu p15
   let p17:=fun hu=>k313 p15 hu
   let p18:=fun hu=>k404 hu
   let p19:=fun hu=>k104 hu a3
   let p20:=nn (fun hu=>k54 p18 hu p19)
   let p21:=fun hu=>k300 p20 hu
   let p22:=nn (fun hu=>k89 p17 p21 hu)
   let p23:=fun hu=>k378 hu p22
   let p24:=nn (fun hu=>k426 p11 p12 hu p16 a1 p23)
   let p25:=nn (fun hu=>k482 hu a2 a3)
   let p26:=nn (fun hu=>k423 p25 hu a3)
   let p27:=fun hu=>k225 hu p26
   let p28:=fun hu=>k308 a0 hu
   let p29:=nn (fun hu=>k57 p27 p28 hu)
   let p30:=fun hu=>k363 hu p29
   k454 p24 p23 p16 p12 p30
  have k485:c 8 = 0 → c 5 ≠ 1 → c 37 ≠ 0 → c 58 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k345 a0 hu
   let p1:=nn (fun hu=>k91 p0 hu a3)
   let p2:=fun hu=>k247 hu p1
   let p3:=fun hu=>k142 hu a0
   let p4:=nn (fun hu=>k9 p3 a1 hu)
   let p5:=fun hu=>k309 p4 hu
   k57 a2 p2 p5
  have k486:c 55 ≠ 1 → c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k482 hu a1 a2)
   let p1:=fun hu=>k217 p0 hu
   let p2:=fun hu=>k483 hu a1 a2
   let p3:=nn (fun hu=>k43 hu p1 p2)
   let p4:=fun hu=>k326 p3 hu
   let p5:=fun hu=>k331 p3 hu
   let p6:=nn (fun hu=>k86 p5 a0 hu)
   let p7:=fun hu=>k484 hu p6 a1 a2
   let p8:=nn (fun hu=>k423 p0 hu a2)
   let p9:=fun hu=>k225 hu p8
   let p10:=fun hu=>k448 hu a1 a2
   let p11:=fun hu=>k485 hu p7 p9 p10
   let p12:=fun hu=>k125 hu a2
   let p13:=nn (fun hu=>k12 p11 hu p12)
   let p14:=fun hu=>k346 p13 hu
   let p15:=nn (fun hu=>k91 hu p14 p10)
   let p16:=fun hu=>k100 p3 hu
   let p17:=nn (fun hu=>k462 p15 hu p16 p12)
   let p18:=fun hu=>k152 p17 hu
   let p19:=nn (fun hu=>k461 hu a1 a2)
   let p20:=fun hu=>k114 p19 hu
   let p21:=nn (fun hu=>k50 hu p18 p20)
   let p22:=fun hu=>k388 p21 hu
   let p23:=fun hu=>k375 hu a2
   let p24:=nn (fun hu=>k480 p22 hu p9 p7 a0 p2 p20 a1 p23)
   let p25:=fun hu=>k99 p24 hu
   let p26:=nn (fun hu=>k45 p4 hu p25)
   let p27:=fun hu=>k250 p26 hu
   let p28:=fun hu=>k479 hu p22 p20 a1
   let p29:=fun hu=>k471 hu p4 p28 p22 a0 p2
   let p30:=fun hu=>k400 hu
   let p31:=nn (fun hu=>k40 p29 p30 hu)
   let p32:=fun hu=>k211 p31 hu
   k474 p27 p32 p4 p22 a0 p2
  have k487:c 42 ≠ 1 → c 61 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k482 hu a0 a1)
   let p1:=fun hu=>k217 p0 hu
   let p2:=fun hu=>k483 hu a0 a1
   let p3:=nn (fun hu=>k43 hu p1 p2)
   let p4:=fun hu=>k326 p3 hu
   let p5:=nn (fun hu=>k486 hu a0 a1)
   let p6:=fun hu=>k271 hu p5
   let p7:=fun hu=>k100 p3 hu
   let p8:=fun hu=>k125 hu a1
   let p9:=fun hu=>k462 hu p6 p7 p8
   let p10:=fun hu=>k448 hu a0 a1
   let p11:=nn (fun hu=>k91 p9 hu p10)
   let p12:=fun hu=>k346 hu p11
   let p13:=nn (fun hu=>k12 hu p12 p8)
   let p14:=fun hu=>k142 hu p13
   let p15:=fun hu=>k247 hu p11
   let p16:=nn (fun hu=>k423 p0 hu a1)
   let p17:=fun hu=>k225 hu p16
   let p18:=nn (fun hu=>k57 p17 p15 hu)
   let p19:=fun hu=>k363 hu p18
   let p20:=fun hu=>k463 hu p14 p15 p19 a1
   let p21:=nn (fun hu=>k485 p13 hu p17 p10)
   let p22:=fun hu=>k121 p21 hu
   let p23:=fun hu=>k375 hu a1
   let p24:=nn (fun hu=>k79 hu p22 p23)
   let p25:=fun hu=>k358 hu p24
   let p26:=fun hu=>k298 p21 hu
   let p27:=fun hu=>k454 hu p20 p25 p26 p19
   let p28:=fun hu=>k305 hu p5
   let p29:=fun hu=>k453 hu p28 p20 p25 p26
   k45 p4 p27 p29
  have k488:c 59 = 1 → c 24 ≠ 1 → c 11 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k41 hu p0 a3)
   let p2:=fun hu=>k154 hu p1
   let p3:=fun hu=>k208 hu a0
   let p4:=nn (fun hu=>k17 a2 p3 hu)
   let p5:=fun hu=>k224 p4 hu
   k39 p2 a1 p5
  have k489:c 54 = 0 → c 26 ≠ 2 → c 6 ≠ 1 → c 62 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k276 hu a0
   let p1:=fun hu=>k191 hu a3
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k85 a0 hu
   let p4:=nn (fun hu=>k435 p2 hu p3)
   let p5:=fun hu=>k139 hu p4
   let p6:=fun hu=>k167 hu a3
   let p7:=nn (fun hu=>k71 p5 hu p6)
   let p8:=fun hu=>k266 hu p7
   let p9:=fun hu=>k198 hu p4
   let p10:=fun hu=>k488 hu p8 p9 a1
   let p11:=fun hu=>k437 a2 hu a3
   let p12:=nn (fun hu=>k93 hu p10 p11)
   let p13:=fun hu=>k240 hu p12
   let p14:=fun hu=>k107 hu a0
   let p15:=fun hu=>k180 hu p12
   let p16:=fun hu=>k174 hu a0
   let p17:=fun hu=>k403 hu
   let p18:=nn (fun hu=>k27 p16 p17 hu)
   let p19:=fun hu=>k318 hu p18
   let p20:=nn (fun hu=>k26 p15 hu p19)
   let p21:=fun hu=>k258 hu p20
   let p22:=nn (fun hu=>k20 p14 p21 hu)
   let p23:=fun hu=>k119 p22 hu
   let p24:=nn (fun hu=>k30 p13 hu p23)
   let p25:=fun hu=>k235 hu p24
   let p26:=fun hu=>k161 hu p7
   let p27:=fun hu=>k286 hu p4
   let p28:=fun hu=>k407 hu
   let p29:=nn (fun hu=>k63 p27 p28 hu)
   let p30:=fun hu=>k233 hu p29
   let p31:=nn (fun hu=>k3 hu p26 p30)
   let p32:=fun hu=>k353 p31 hu
   let p33:=nn (fun hu=>k10 p32 a2 hu)
   let p34:=fun hu=>k213 p33 hu
   let p35:=nn (fun hu=>k25 hu p25 p34)
   let p36:=fun hu=>k205 p35 hu
   let p37:=fun hu=>k409 hu
   let p38:=fun hu=>k383 p2 hu
   let p39:=fun hu=>k438 hu p14 p38 p23
   let p40:=fun hu=>k386 hu p24
   let p41:=nn (fun hu=>k15 p39 p40 hu)
   let p42:=fun hu=>k194 p41 hu
   k82 p36 p37 p42
  have k490:c 49 = 0 → c 54 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a2)
   let p2:=fun hu=>k277 p1 hu
   let p3:=fun hu=>k105 hu a0
   let p4:=fun hu=>k401 hu
   let p5:=nn (fun hu=>k38 p3 p4 hu)
   let p6:=fun hu=>k341 p5 hu
   k84 a1 p2 p6
  have k491:c 11 = 1 → c 15 ≠ 0 → c 13 ≠ 2 → c 59 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k184 a0 hu
   let p1:=nn (fun hu=>k25 a1 p0 hu)
   let p2:=fun hu=>k236 p1 hu
   let p3:=fun hu=>k434 hu a1 p2
   let p4:=fun hu=>k208 a0 hu
   let p5:=nn (fun hu=>k93 hu p4 a3)
   let p6:=fun hu=>k240 hu p5
   let p7:=nn (fun hu=>k30 p6 hu p2)
   let p8:=fun hu=>k386 hu p7
   let p9:=nn (fun hu=>k15 p3 p8 hu)
   let p10:=fun hu=>k118 hu p7
   let p11:=nn (fun hu=>k20 hu p10 a2)
   let p12:=fun hu=>k283 p11 hu
   k433 p9 p12 a4
  have k492:c 9 = 1 → c 49 ≠ 0 → c 26 ≠ 2 → c 59 ≠ 2 → c 6 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k128 a0 hu
   let p1:=nn (fun hu=>k75 a1 p0 hu)
   let p2:=fun hu=>k200 hu p1
   let p3:=fun hu=>k430 hu a1 a4 p2
   let p4:=nn (fun hu=>k435 a0 a1 hu)
   let p5:=fun hu=>k109 hu p4
   let p6:=fun hu=>k491 hu p3 p5 a3 a5
   let p7:=nn (fun hu=>k17 hu p6 p2)
   let p8:=fun hu=>k207 p7 hu
   let p9:=nn (fun hu=>k93 p8 hu a3)
   let p10:=fun hu=>k292 hu p9
   let p11:=nn (fun hu=>k41 hu p10 a2)
   let p12:=fun hu=>k368 p11 hu
   let p13:=fun hu=>k402 hu
   let p14:=fun hu=>k403 hu
   let p15:=fun hu=>k175 hu p4
   let p16:=nn (fun hu=>k27 hu p14 p15)
   let p17:=fun hu=>k317 hu p16
   let p18:=fun hu=>k181 hu p9
   let p19:=nn (fun hu=>k26 p17 p18 hu)
   let p20:=fun hu=>k274 p19 hu
   k49 p12 p13 p20
  have k493:c 59 = 1 → c 16 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k41 hu p0 a2)
   let p2:=fun hu=>k368 p1 hu
   let p3:=fun hu=>k402 hu
   let p4:=fun hu=>k181 hu a0
   let p5:=nn (fun hu=>k26 a1 p4 hu)
   let p6:=fun hu=>k274 p5 hu
   k49 p2 p3 p6
  have k494:c 11 = 2 → c 24 ≠ 1 → c 49 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=nn (fun hu=>k39 hu a1 p0)
   let p2:=fun hu=>k265 p1 hu
   let p3:=fun hu=>k200 a0 hu
   let p4:=nn (fun hu=>k75 a2 hu p3)
   let p5:=fun hu=>k140 hu p4
   k71 p2 p5 a3
  have k495:c 54 = 2 → c 26 ≠ 2 → c 6 ≠ 1 → c 62 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k403 hu
   let p1:=fun hu=>k175 hu a0
   let p2:=nn (fun hu=>k27 hu p0 p1)
   let p3:=fun hu=>k317 hu p2
   let p4:=fun hu=>k493 hu p3 a1
   let p5:=fun hu=>k138 hu a3
   let p6:=fun hu=>k431 a0 a2 hu p5
   let p7:=nn (fun hu=>k93 hu p4 p6)
   let p8:=fun hu=>k207 hu p7
   let p9:=fun hu=>k291 hu p7
   let p10:=nn (fun hu=>k41 p9 hu a1)
   let p11:=fun hu=>k155 hu p10
   let p12:=fun hu=>k85 hu a0
   let p13:=fun hu=>k191 hu a3
   let p14:=fun hu=>k490 hu p12 p13
   let p15:=fun hu=>k167 hu a3
   let p16:=fun hu=>k494 hu p11 p14 p15
   let p17:=nn (fun hu=>k17 p8 hu p16)
   let p18:=fun hu=>k430 hu p14 a2 p16
   let p19:=fun hu=>k109 hu a0
   k491 p17 p18 p19 p6 p5
  have k496:c 26 = 1 → c 26 ≠ 2 → c 6 ≠ 1 → c 62 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k489 hu a1 a2 a3
   let p1:=fun hu=>k191 hu a3
   let p2:=fun hu=>k490 hu p0 p1
   let p3:=fun hu=>k155 hu a0
   let p4:=fun hu=>k167 hu a3
   let p5:=fun hu=>k494 hu p3 p2 p4
   let p6:=fun hu=>k430 hu p2 a2 p5
   let p7:=fun hu=>k292 a0 hu
   let p8:=fun hu=>k437 a2 hu a3
   let p9:=nn (fun hu=>k93 hu p7 p8)
   let p10:=fun hu=>k207 hu p9
   let p11:=nn (fun hu=>k17 p10 hu p5)
   let p12:=fun hu=>k138 hu a3
   let p13:=nn (fun hu=>k491 p11 p6 hu p8 p12)
   let p14:=fun hu=>k119 p13 hu
   let p15:=fun hu=>k434 hu p6 p14
   let p16:=fun hu=>k492 hu p2 a1 p8 a2 p12
   let p17:=nn (fun hu=>k14 hu p16 p1)
   let p18:=fun hu=>k382 p17 hu
   let p19:=fun hu=>k495 hu a1 a2 a3
   let p20:=nn (fun hu=>k84 p0 hu p19)
   let p21:=fun hu=>k108 hu p20
   let p22:=fun hu=>k432 hu p18 p21 p14
   let p23:=fun hu=>k433 hu p18 p12
   k15 p15 p22 p23
  have k497:c 26 ≠ 2 → c 6 ≠ 1 → c 62 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k489 hu a0 a1 a2
   let p1:=fun hu=>k191 hu a2
   let p2:=fun hu=>k490 hu p0 p1
   let p3:=fun hu=>k437 a1 hu a2
   let p4:=fun hu=>k138 hu a2
   let p5:=fun hu=>k492 hu p2 a0 p3 a1 p4
   let p6:=nn (fun hu=>k14 hu p5 p1)
   let p7:=fun hu=>k382 p6 hu
   let p8:=fun hu=>k495 hu a0 a1 a2
   let p9:=nn (fun hu=>k84 p0 hu p8)
   let p10:=fun hu=>k108 hu p9
   let p11:=fun hu=>k496 hu a0 a1 a2
   let p12:=nn (fun hu=>k41 hu p11 a0)
   let p13:=fun hu=>k291 p12 hu
   let p14:=nn (fun hu=>k93 p13 hu p3)
   let p15:=nn (fun hu=>k493 p14 hu a0)
   let p16:=fun hu=>k257 hu p15
   let p17:=nn (fun hu=>k20 p16 p10 hu)
   let p18:=fun hu=>k119 p17 hu
   let p19:=fun hu=>k432 hu p7 p10 p18
   let p20:=fun hu=>k433 hu p7 p4
   let p21:=nn (fun hu=>k15 hu p19 p20)
   let p22:=fun hu=>k241 hu p14
   let p23:=nn (fun hu=>k30 hu p22 p18)
   k385 p21 p23
  have k498:c 49 ≠ 0 → c 6 ≠ 1 → c 62 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k399 hu
   let p1:=nn (fun hu=>k497 hu a1 a2)
   let p2:=fun hu=>k239 p1 hu
   let p3:=nn (fun hu=>k94 hu p0 p2)
   let p4:=fun hu=>k321 hu p3
   let p5:=fun hu=>k357 hu a2
   let p6:=nn (fun hu=>k24 p4 hu p5)
   let p7:=fun hu=>k131 p6 hu
   let p8:=fun hu=>k167 hu a2
   let p9:=fun hu=>k494 hu p7 a0 p8
   let p10:=fun hu=>k430 hu a0 a1 p9
   let p11:=fun hu=>k156 hu p1
   let p12:=nn (fun hu=>k39 hu p7 p11)
   let p13:=fun hu=>k222 hu p12
   let p14:=nn (fun hu=>k17 p13 hu p9)
   let p15:=fun hu=>k437 a1 hu a2
   let p16:=fun hu=>k138 hu a2
   let p17:=nn (fun hu=>k491 p14 p10 hu p15 p16)
   let p18:=fun hu=>k119 p17 hu
   let p19:=fun hu=>k434 hu p10 p18
   let p20:=fun hu=>k208 p14 hu
   let p21:=nn (fun hu=>k93 hu p20 p15)
   let p22:=fun hu=>k240 hu p21
   let p23:=nn (fun hu=>k30 p22 hu p18)
   let p24:=fun hu=>k386 hu p23
   let p25:=fun hu=>k109 p17 hu
   let p26:=fun hu=>k435 hu a0 p25
   let p27:=fun hu=>k191 hu a2
   let p28:=nn (fun hu=>k14 hu p26 p27)
   let p29:=fun hu=>k382 p28 hu
   let p30:=fun hu=>k433 hu p29 p16
   k15 p19 p24 p30
  have k499:c 6 ≠ 1 → c 62 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k402 hu
   let p1:=nn (fun hu=>k497 hu a0 a1)
   let p2:=fun hu=>k369 p1 hu
   let p3:=nn (fun hu=>k49 hu p0 p2)
   let p4:=fun hu=>k273 hu p3
   let p5:=nn (fun hu=>k498 hu a0 a1)
   let p6:=fun hu=>k191 hu a1
   let p7:=nn (fun hu=>k490 p5 hu p6)
   let p8:=fun hu=>k174 hu p7
   let p9:=fun hu=>k403 hu
   let p10:=nn (fun hu=>k27 p8 p9 hu)
   let p11:=fun hu=>k318 hu p10
   let p12:=nn (fun hu=>k26 p4 hu p11)
   let p13:=fun hu=>k181 p12 hu
   let p14:=fun hu=>k437 a0 hu a1
   let p15:=nn (fun hu=>k93 hu p13 p14)
   let p16:=fun hu=>k240 hu p15
   let p17:=fun hu=>k107 hu p7
   let p18:=fun hu=>k258 hu p12
   let p19:=nn (fun hu=>k20 p17 p18 hu)
   let p20:=fun hu=>k119 p19 hu
   let p21:=nn (fun hu=>k30 p16 hu p20)
   let p22:=fun hu=>k235 hu p21
   let p23:=fun hu=>k139 hu p5
   let p24:=fun hu=>k167 hu a1
   let p25:=nn (fun hu=>k71 p23 hu p24)
   let p26:=fun hu=>k161 hu p25
   let p27:=fun hu=>k286 hu p5
   let p28:=fun hu=>k407 hu
   let p29:=nn (fun hu=>k63 p27 p28 hu)
   let p30:=fun hu=>k233 hu p29
   let p31:=nn (fun hu=>k3 hu p26 p30)
   let p32:=fun hu=>k353 p31 hu
   let p33:=nn (fun hu=>k10 p32 a0 hu)
   let p34:=fun hu=>k213 p33 hu
   let p35:=nn (fun hu=>k25 hu p22 p34)
   let p36:=fun hu=>k205 p35 hu
   let p37:=fun hu=>k409 hu
   let p38:=fun hu=>k127 hu p5
   let p39:=nn (fun hu=>k14 p38 hu p6)
   let p40:=fun hu=>k383 p39 hu
   let p41:=fun hu=>k438 hu p17 p40 p20
   let p42:=fun hu=>k386 hu p21
   let p43:=nn (fun hu=>k15 p41 p42 hu)
   let p44:=fun hu=>k194 p43 hu
   k82 p36 p37 p44
  have k500:c 39 = 1 → c 27 ≠ 2 → c 7 ≠ 2 → c 47 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k337 hu a0
   let p1:=fun hu=>k170 hu a0
   let p2:=nn (fun hu=>k11 hu p1 a2)
   let p3:=fun hu=>k348 p2 hu
   let p4:=nn (fun hu=>k73 p3 a3 hu)
   let p5:=fun hu=>k188 hu p4
   let p6:=nn (fun hu=>k33 hu p0 p5)
   let p7:=fun hu=>k216 p6 hu
   let p8:=fun hu=>k325 hu p4
   let p9:=nn (fun hu=>k67 a4 hu p8)
   let p10:=fun hu=>k101 hu p9
   k43 p7 p10 a1
  have k501:c 39 = 0 → c 7 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k406 hu
   let p1:=fun hu=>k169 hu a0
   let p2:=nn (fun hu=>k11 p1 hu a1)
   let p3:=fun hu=>k255 p2 hu
   let p4:=fun hu=>k133 hu a0
   let p5:=nn (fun hu=>k28 p4 a2 hu)
   let p6:=fun hu=>k303 hu p5
   k19 p0 p3 p6
  have k502:c 55 = 0 → c 41 ≠ 2 → c 3 ≠ 0 → c 36 ≠ 0 → c 20 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k172 hu a0
   let p1:=fun hu=>k270 hu a0
   let p2:=nn (fun hu=>k31 p1 a4 hu)
   let p3:=fun hu=>k153 p2 hu
   let p4:=fun hu=>k479 hu p0 p3 a5
   let p5:=nn (fun hu=>k7 a2 hu p4)
   let p6:=fun hu=>k371 p5 hu
   let p7:=fun hu=>k304 hu a0
   let p8:=nn (fun hu=>k64 p7 hu a1)
   let p9:=fun hu=>k203 hu p8
   let p10:=nn (fun hu=>k56 a3 p9 hu)
   let p11:=fun hu=>k245 hu p10
   k52 p0 p6 p11
  have k503:c 51 = 0 → c 41 ≠ 0 → c 0 ≠ 0 → c 55 ≠ 2 → c 56 ≠ 2 → c 20 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k398 hu
   let p2:=fun hu=>k313 a0 hu
   let p3:=nn (fun hu=>k89 p2 hu a4)
   let p4:=fun hu=>k228 hu p3
   let p5:=nn (fun hu=>k74 p1 p4 hu)
   let p6:=fun hu=>k160 hu p5
   let p7:=nn (fun hu=>k40 hu p0 p6)
   let p8:=fun hu=>k329 p7 hu
   let p9:=fun hu=>k396 p7 hu
   let p10:=fun hu=>k358 hu a0
   let p11:=fun hu=>k110 hu p7
   let p12:=fun hu=>k377 hu p3
   let p13:=nn (fun hu=>k8 p11 p12 hu)
   let p14:=fun hu=>k269 p13 hu
   let p15:=nn (fun hu=>k34 p10 hu p14)
   let p16:=fun hu=>k146 p15 hu
   let p17:=nn (fun hu=>k55 p9 p16 hu)
   let p18:=fun hu=>k150 hu p17
   let p19:=nn (fun hu=>k2 a2 hu p18)
   let p20:=fun hu=>k392 p19 hu
   let p21:=nn (fun hu=>k70 p8 p20 hu)
   let p22:=fun hu=>k197 hu p21
   let p23:=nn (fun hu=>k64 a1 hu p22)
   let p24:=fun hu=>k281 hu p7
   let p25:=fun hu=>k210 p7 hu
   let p26:=fun hu=>k502 hu p22 p24 p25 a5 a6
   let p27:=nn (fun hu=>k86 p26 hu a3)
   k305 p23 p27
  have k504:c 25 = 0 → c 45 ≠ 2 → c 22 ≠ 2 → c 0 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 a0 hu
   let p1:=nn (fun hu=>k70 p0 hu a1)
   let p2:=fun hu=>k392 hu p1
   let p3:=nn (fun hu=>k2 a3 p2 hu)
   let p4:=fun hu=>k164 p3 hu
   let p5:=nn (fun hu=>k48 hu a4 p4)
   let p6:=fun hu=>k176 hu p5
   let p7:=fun hu=>k396 a0 hu
   let p8:=fun hu=>k150 p3 hu
   let p9:=nn (fun hu=>k55 p7 hu p8)
   let p10:=fun hu=>k146 hu p9
   k34 p6 p10 a2
  have k505:c 25 = 2 → c 22 ≠ 2 → c 0 ≠ 0 → c 56 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k160 a0 hu
   let p2:=nn (fun hu=>k74 p0 hu p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=nn (fun hu=>k89 hu p3 a3)
   let p5:=fun hu=>k376 hu p4
   let p6:=fun hu=>k111 hu a0
   let p7:=nn (fun hu=>k8 p5 hu p6)
   let p8:=fun hu=>k268 p7 hu
   let p9:=nn (fun hu=>k34 hu p8 a1)
   let p10:=fun hu=>k145 p9 hu
   let p11:=fun hu=>k397 a0 hu
   let p12:=nn (fun hu=>k55 p10 hu p11)
   let p13:=fun hu=>k149 hu p12
   let p14:=fun hu=>k176 p9 hu
   let p15:=nn (fun hu=>k48 p14 a4 hu)
   let p16:=fun hu=>k164 hu p15
   k2 a2 p13 p16
  have k506:c 8 = 0 → c 58 = 1 → c 37 = 2 → c 5 = 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k123 a0 hu
   let p2:=fun hu=>k487 a4 hu
   let p3:=nn (fun hu=>k95 p1 hu p2)
   let p4:=fun hu=>k103 hu p3
   let p5:=nn (fun hu=>k54 p0 p4 hu)
   let p6:=fun hu=>k335 hu p5
   let p7:=fun hu=>k343 hu a1
   let p8:=fun hu=>k501 hu p6 p7
   let p9:=fun hu=>k227 a2 hu
   let p10:=nn (fun hu=>k61 p8 hu p9)
   let p11:=fun hu=>k337 hu p10
   let p12:=fun hu=>k289 hu p3
   let p13:=fun hu=>k379 a0 hu
   let p14:=nn (fun hu=>k500 p10 hu p6 p12 p13)
   let p15:=fun hu=>k218 hu p14
   let p16:=nn (fun hu=>k33 hu p11 p15)
   let p17:=fun hu=>k252 hu p16
   let p18:=fun hu=>k363 hu a2
   let p19:=nn (fun hu=>k4 p17 hu p18)
   let p20:=fun hu=>k98 p19 hu
   let p21:=fun hu=>k328 p14 hu
   let p22:=nn (fun hu=>k45 hu p20 p21)
   let p23:=fun hu=>k249 p22 hu
   let p24:=fun hu=>k400 hu
   let p25:=fun hu=>k310 hu p22
   let p26:=fun hu=>k333 p14 hu
   let p27:=fun hu=>k301 p5 hu
   let p28:=fun hu=>k365 hu a1
   let p29:=fun hu=>k503 hu p23 p25 p26 p27 p28 a4
   let p30:=fun hu=>k121 a3 hu
   let p31:=nn (fun hu=>k79 p29 p30 hu)
   let p32:=fun hu=>k360 hu p31
   let p33:=fun hu=>k298 a3 hu
   let p34:=fun hu=>k505 hu p32 p25 p27 p33
   let p35:=nn (fun hu=>k40 hu p24 p34)
   let p36:=nn (fun hu=>k504 p35 hu p32 p25 p33)
   let p37:=fun hu=>k197 hu p36
   let p38:=nn (fun hu=>k64 p23 hu p37)
   let p39:=fun hu=>k281 hu p35
   let p40:=fun hu=>k210 p35 hu
   let p41:=fun hu=>k502 hu p37 p39 p40 p28 a4
   let p42:=nn (fun hu=>k86 p41 hu p26)
   k305 p38 p42
  have k507:c 28 = 0 → c 22 ≠ 2 → c 25 = 0 → c 44 ≠ 2 → c 20 ≠ 1 → c 29 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k310 hu a0
   let p1:=nn (fun hu=>k504 a2 hu a1 p0 a5)
   let p2:=fun hu=>k197 hu p1
   let p3:=fun hu=>k281 hu a2
   let p4:=fun hu=>k210 a2 hu
   let p5:=fun hu=>k502 hu p2 p3 p4 a4 a6
   let p6:=fun hu=>k249 a0 hu
   let p7:=nn (fun hu=>k64 p6 hu p2)
   let p8:=fun hu=>k305 p7 hu
   let p9:=nn (fun hu=>k86 p5 p8 hu)
   let p10:=fun hu=>k272 hu p9
   let p11:=nn (fun hu=>k31 hu a4 p10)
   let p12:=fun hu=>k229 p11 hu
   let p13:=fun hu=>k326 hu a0
   let p14:=fun hu=>k333 hu p9
   let p15:=nn (fun hu=>k43 p13 hu p14)
   let p16:=fun hu=>k101 p15 hu
   k67 p12 p16 a3
  have k508:c 7 ≠ 2 → c 47 ≠ 1 → c 44 ≠ 0 → c 27 ≠ 2 → c 18 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k501 hu a0 a4
   let p1:=fun hu=>k500 hu a3 a0 a1 a2
   k61 p0 p1 a5
  have k509:c 44 ≠ 0 → c 27 ≠ 2 → c 44 ≠ 2 → c 18 ≠ 1 → c 39 ≠ 2 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k67 a0 hu a2)
   let p1:=fun hu=>k324 p0 hu
   let p2:=nn (fun hu=>k508 hu p1 a0 a1 a3 a4)
   let p3:=fun hu=>k350 p2 hu
   let p4:=nn (fun hu=>k73 hu p1 p3)
   let p5:=fun hu=>k288 p4 hu
   let p6:=fun hu=>k404 hu
   let p7:=fun hu=>k335 p2 hu
   let p8:=nn (fun hu=>k54 p6 hu p7)
   let p9:=fun hu=>k103 p8 hu
   k95 p5 p9 a5
  have k510:c 27 ≠ 2 → c 28 ≠ 0 → c 25 = 0 → c 44 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 1 → c 39 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k487 a7 hu
   let p1:=nn (fun hu=>k509 hu a0 a3 a5 a6 p0)
   let p2:=fun hu=>k100 hu p1
   let p3:=nn (fun hu=>k43 p2 hu a0)
   let p4:=fun hu=>k332 p3 hu
   let p5:=fun hu=>k229 hu p1
   let p6:=nn (fun hu=>k31 p5 a4 hu)
   let p7:=fun hu=>k272 p6 hu
   let p8:=nn (fun hu=>k86 hu p4 p7)
   let p9:=fun hu=>k172 hu p8
   let p10:=nn (fun hu=>k471 a2 a1 hu p9 p4 a0)
   let p11:=fun hu=>k153 p6 hu
   k479 p10 p9 p11 a7
  have k511:c 21 = 1 → c 18 ≠ 1 → c 39 ≠ 2 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=fun hu=>k337 a0 hu
   let p2:=nn (fun hu=>k61 hu p1 a2)
   let p3:=nn (fun hu=>k501 p2 hu a1)
   let p4:=fun hu=>k350 p3 hu
   let p5:=nn (fun hu=>k73 hu p0 p4)
   let p6:=fun hu=>k288 p5 hu
   let p7:=fun hu=>k404 hu
   let p8:=fun hu=>k335 p3 hu
   let p9:=nn (fun hu=>k54 p7 hu p8)
   let p10:=fun hu=>k103 p9 hu
   k95 p6 p10 a3
  have k512:c 28 ≠ 0 → c 25 = 0 → c 44 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 1 → c 37 = 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k227 a5 hu
   let p1:=fun hu=>k487 a6 hu
   let p2:=fun hu=>k511 hu a4 p0 p1
   let p3:=nn (fun hu=>k510 hu a0 a1 a2 a3 a4 p0 a6)
   let p4:=fun hu=>k218 hu p3
   let p5:=nn (fun hu=>k33 hu p2 p4)
   let p6:=fun hu=>k252 hu p5
   let p7:=fun hu=>k328 p3 hu
   let p8:=nn (fun hu=>k45 a0 hu p7)
   let p9:=fun hu=>k98 hu p8
   let p10:=fun hu=>k363 hu a5
   k4 p6 p9 p10
  have k513:c 25 = 0 → c 58 = 1 → c 37 = 2 → c 5 = 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k121 a3 hu
   let p2:=fun hu=>k506 hu a1 a2 a3 a4
   let p3:=fun hu=>k143 a3 hu
   let p4:=nn (fun hu=>k12 p2 p3 hu)
   let p5:=fun hu=>k381 p4 hu
   let p6:=fun hu=>k365 hu a1
   let p7:=fun hu=>k343 hu a1
   let p8:=nn (fun hu=>k512 hu a0 p5 p6 p7 a2 a4)
   let p9:=fun hu=>k298 a3 hu
   let p10:=nn (fun hu=>k507 p8 hu a0 p5 p6 p9 a4)
   let p11:=fun hu=>k360 p10 hu
   let p12:=nn (fun hu=>k79 hu p1 p11)
   let p13:=fun hu=>k373 p12 hu
   let p14:=fun hu=>k487 a4 hu
   let p15:=nn (fun hu=>k95 p13 hu p14)
   let p16:=fun hu=>k103 hu p15
   let p17:=fun hu=>k249 p8 hu
   let p18:=fun hu=>k310 hu p8
   let p19:=fun hu=>k37 hu p10
   let p20:=fun hu=>k281 hu a0
   let p21:=fun hu=>k46 p8 hu
   let p22:=fun hu=>k36 hu p10
   let p23:=fun hu=>k424 p19 p20 p9 p21 p22 hu
   let p24:=nn (fun hu=>k503 p12 p17 p18 p23 hu p6 a4)
   let p25:=fun hu=>k301 hu p24
   k54 p0 p16 p25
  have k514:c 51 = 0 → c 56 ≠ 1 → c 61 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k404 hu
   let p1:=fun hu=>k373 a0 hu
   let p2:=nn (fun hu=>k95 p1 hu a2)
   let p3:=fun hu=>k103 hu p2
   let p4:=fun hu=>k313 a0 hu
   let p5:=nn (fun hu=>k89 p4 a1 hu)
   let p6:=fun hu=>k301 hu p5
   k54 p0 p3 p6
  have k515:c 27 ≠ 2 → c 41 ≠ 1 → c 28 ≠ 0 → c 44 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 1 → c 39 ≠ 2 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k473 hu a1 a2 a0
   let p1:=nn (fun hu=>k509 hu a0 a3 a5 a6 a7)
   let p2:=fun hu=>k100 hu p1
   let p3:=nn (fun hu=>k43 p2 hu a0)
   let p4:=fun hu=>k332 p3 hu
   let p5:=fun hu=>k229 hu p1
   let p6:=nn (fun hu=>k31 p5 a4 hu)
   let p7:=fun hu=>k272 p6 hu
   k86 p0 p4 p7
  have k516:c 58 = 1 → c 37 = 2 → c 5 = 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 hu a0
   let p1:=fun hu=>k227 a1 hu
   let p2:=fun hu=>k487 a3 hu
   let p3:=fun hu=>k511 hu p0 p1 p2
   let p4:=fun hu=>k513 hu a0 a1 a2 a3
   let p5:=fun hu=>k400 hu
   let p6:=nn (fun hu=>k40 p4 p5 hu)
   let p7:=fun hu=>k398 hu
   let p8:=fun hu=>k160 p6 hu
   let p9:=nn (fun hu=>k74 p7 hu p8)
   let p10:=fun hu=>k228 p9 hu
   let p11:=fun hu=>k514 hu p10 p2
   let p12:=fun hu=>k121 a2 hu
   let p13:=nn (fun hu=>k79 p11 p12 hu)
   let p14:=fun hu=>k360 hu p13
   let p15:=fun hu=>k314 p13 hu
   let p16:=fun hu=>k298 a2 hu
   let p17:=nn (fun hu=>k505 p6 p14 hu p15 p16)
   let p18:=fun hu=>k391 p17 hu
   let p19:=fun hu=>k330 p6 hu
   let p20:=nn (fun hu=>k70 p18 hu p19)
   let p21:=fun hu=>k196 hu p20
   let p22:=fun hu=>k310 p17 hu
   let p23:=fun hu=>k506 hu a0 a1 a2 a3
   let p24:=fun hu=>k143 a2 hu
   let p25:=nn (fun hu=>k12 p23 p24 hu)
   let p26:=fun hu=>k381 p25 hu
   let p27:=fun hu=>k365 hu a0
   let p28:=nn (fun hu=>k515 hu p21 p22 p26 p27 p0 p1 p2)
   let p29:=fun hu=>k218 hu p28
   let p30:=nn (fun hu=>k33 hu p3 p29)
   let p31:=fun hu=>k252 hu p30
   let p32:=fun hu=>k328 p28 hu
   let p33:=nn (fun hu=>k45 p22 hu p32)
   let p34:=fun hu=>k98 hu p33
   let p35:=fun hu=>k363 hu a1
   k4 p31 p34 p35
  have k517:c 27 = 2 → c 28 ≠ 0 → c 21 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 hu a0
   let p1:=nn (fun hu=>k33 hu a2 p0)
   let p2:=fun hu=>k252 hu p1
   let p3:=fun hu=>k328 a0 hu
   let p4:=nn (fun hu=>k45 a1 hu p3)
   let p5:=fun hu=>k98 hu p4
   k4 p2 p5 a3
  have k518:c 20 ≠ 1 → c 28 ≠ 0 → c 18 ≠ 1 → c 37 = 2 → c 5 = 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k227 a3 hu
   let p1:=fun hu=>k487 a5 hu
   let p2:=fun hu=>k511 hu a2 p0 p1
   let p3:=fun hu=>k363 hu a3
   let p4:=fun hu=>k517 hu a1 p2 p3
   let p5:=fun hu=>k516 hu a3 a4 a5
   let p6:=fun hu=>k248 a3 hu
   let p7:=nn (fun hu=>k91 hu p5 p6)
   let p8:=fun hu=>k364 hu p7
   let p9:=nn (fun hu=>k31 p8 a0 hu)
   let p10:=fun hu=>k231 p9 hu
   let p11:=fun hu=>k510 p4 a1 hu p10 a0 a2 p0 a5
   let p12:=fun hu=>k400 hu
   let p13:=nn (fun hu=>k40 p11 p12 hu)
   let p14:=fun hu=>k398 hu
   let p15:=fun hu=>k160 p13 hu
   let p16:=nn (fun hu=>k74 p14 hu p15)
   let p17:=fun hu=>k228 p16 hu
   let p18:=fun hu=>k514 hu p17 p1
   let p19:=fun hu=>k121 a4 hu
   let p20:=nn (fun hu=>k79 p18 p19 hu)
   let p21:=fun hu=>k360 hu p20
   let p22:=nn (fun hu=>k515 p4 hu a1 p10 a0 a2 p0 p1)
   let p23:=fun hu=>k196 p22 hu
   let p24:=fun hu=>k330 p13 hu
   let p25:=nn (fun hu=>k70 hu p23 p24)
   let p26:=fun hu=>k391 hu p25
   let p27:=fun hu=>k314 p20 hu
   let p28:=fun hu=>k298 a4 hu
   k505 p13 p21 p26 p27 p28
  have k519:c 28 ≠ 0 → c 18 ≠ 1 → c 37 = 2 → c 5 = 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k518 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k152 p0 hu
   let p2:=fun hu=>k516 hu a2 a3 a4
   let p3:=fun hu=>k248 a2 hu
   let p4:=nn (fun hu=>k91 hu p2 p3)
   let p5:=fun hu=>k342 hu p4
   let p6:=nn (fun hu=>k28 p5 a1 hu)
   let p7:=fun hu=>k114 p6 hu
   let p8:=nn (fun hu=>k50 hu p1 p7)
   let p9:=fun hu=>k388 p8 hu
   let p10:=fun hu=>k479 hu p9 p7 a4
   let p11:=fun hu=>k271 p0 hu
   let p12:=fun hu=>k227 a2 hu
   let p13:=fun hu=>k487 a4 hu
   let p14:=fun hu=>k511 hu a1 p12 p13
   let p15:=fun hu=>k363 hu a2
   let p16:=fun hu=>k517 hu a0 p14 p15
   let p17:=fun hu=>k471 hu a0 p10 p9 p11 p16
   let p18:=fun hu=>k400 hu
   let p19:=nn (fun hu=>k40 p17 p18 hu)
   let p20:=fun hu=>k398 hu
   let p21:=fun hu=>k160 p19 hu
   let p22:=nn (fun hu=>k74 p20 hu p21)
   let p23:=fun hu=>k228 p22 hu
   let p24:=fun hu=>k514 hu p23 p13
   let p25:=fun hu=>k121 a3 hu
   let p26:=nn (fun hu=>k79 p24 p25 hu)
   let p27:=fun hu=>k360 hu p26
   let p28:=fun hu=>k211 p19 hu
   let p29:=nn (fun hu=>k474 hu p28 a0 p9 p11 p16)
   let p30:=fun hu=>k196 p29 hu
   let p31:=fun hu=>k330 p19 hu
   let p32:=nn (fun hu=>k70 hu p30 p31)
   let p33:=fun hu=>k391 hu p32
   let p34:=fun hu=>k314 p26 hu
   let p35:=fun hu=>k298 a3 hu
   k505 p19 p27 p33 p34 p35
  have k520:c 25 = 0 → c 36 ≠ 1 → c 3 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu a0
   let p1:=nn (fun hu=>k7 p0 hu a2)
   let p2:=fun hu=>k371 p1 hu
   let p3:=fun hu=>k210 a0 hu
   let p4:=nn (fun hu=>k56 p3 a1 hu)
   let p5:=fun hu=>k245 hu p4
   k52 a3 p2 p5
  have k521:c 25 = 2 → c 0 ≠ 0 → c 5 = 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k160 a0 hu
   let p2:=nn (fun hu=>k74 p0 hu p1)
   let p3:=fun hu=>k228 p2 hu
   let p4:=fun hu=>k514 hu p3 a3
   let p5:=fun hu=>k121 a2 hu
   let p6:=nn (fun hu=>k79 p4 p5 hu)
   let p7:=fun hu=>k360 hu p6
   let p8:=fun hu=>k314 p6 hu
   let p9:=fun hu=>k298 a2 hu
   k505 a0 p7 a1 p8 p9
  have k522:c 22 = 2 → c 4 ≠ 0 → c 51 ≠ 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 a0 hu
   let p1:=nn (fun hu=>k79 hu a2 p0)
   let p2:=fun hu=>k269 hu a0
   let p3:=nn (fun hu=>k8 a1 hu p2)
   let p4:=fun hu=>k377 p3 hu
   k514 p1 p4 a3
  have k523:c 18 ≠ 1 → c 37 = 2 → c 5 = 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k400 hu
   let p1:=nn (fun hu=>k519 hu a0 a1 a2 a3)
   let p2:=fun hu=>k310 hu p1
   let p3:=fun hu=>k487 a3 hu
   let p4:=fun hu=>k521 hu p2 a2 p3
   let p5:=nn (fun hu=>k40 hu p0 p4)
   let p6:=fun hu=>k249 p1 hu
   let p7:=fun hu=>k110 hu p5
   let p8:=fun hu=>k121 a2 hu
   let p9:=fun hu=>k522 hu p7 p8 p3
   let p10:=fun hu=>k298 a2 hu
   let p11:=nn (fun hu=>k504 p5 hu p9 p2 p10)
   let p12:=fun hu=>k197 hu p11
   let p13:=nn (fun hu=>k64 p6 hu p12)
   let p14:=fun hu=>k203 hu p13
   let p15:=fun hu=>k516 hu a1 a2 a3
   let p16:=fun hu=>k248 a1 hu
   let p17:=nn (fun hu=>k91 hu p15 p16)
   let p18:=fun hu=>k345 hu p17
   let p19:=fun hu=>k143 a2 hu
   let p20:=nn (fun hu=>k12 p18 p19 hu)
   let p21:=fun hu=>k381 p20 hu
   let p22:=nn (fun hu=>k507 p1 p9 p5 p21 hu p10 a3)
   let p23:=fun hu=>k152 p22 hu
   let p24:=fun hu=>k342 hu p17
   let p25:=nn (fun hu=>k28 p24 a0 hu)
   let p26:=fun hu=>k114 p25 hu
   let p27:=nn (fun hu=>k50 hu p23 p26)
   let p28:=fun hu=>k388 p27 hu
   let p29:=fun hu=>k479 hu p28 p26 a3
   k520 p5 p14 p29 p28
  have k524:c 37 = 2 → c 5 = 1 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k516 hu a0 a1 a2
   let p1:=fun hu=>k248 a0 hu
   let p2:=nn (fun hu=>k91 hu p0 p1)
   let p3:=fun hu=>k364 hu p2
   let p4:=nn (fun hu=>k523 hu a0 a1 a2)
   let p5:=fun hu=>k29 p4 hu
   let p6:=fun hu=>k446 hu p5 a2
   let p7:=fun hu=>k113 p4 hu
   let p8:=nn (fun hu=>k50 p6 p7 hu)
   let p9:=fun hu=>k153 hu p8
   let p10:=nn (fun hu=>k31 p3 hu p9)
   let p11:=fun hu=>k271 p10 hu
   let p12:=fun hu=>k230 p10 hu
   let p13:=fun hu=>k345 hu p2
   let p14:=fun hu=>k143 a1 hu
   let p15:=nn (fun hu=>k12 p13 p14 hu)
   let p16:=fun hu=>k381 p15 hu
   let p17:=nn (fun hu=>k67 hu p12 p16)
   let p18:=fun hu=>k100 hu p17
   let p19:=fun hu=>k134 p4 hu
   let p20:=fun hu=>k227 a0 hu
   let p21:=nn (fun hu=>k61 hu p19 p20)
   let p22:=fun hu=>k336 hu p21
   let p23:=fun hu=>k323 p17 hu
   let p24:=nn (fun hu=>k415 p21 p5 hu)
   let p25:=fun hu=>k349 p24 hu
   let p26:=nn (fun hu=>k73 p23 p25 hu)
   let p27:=fun hu=>k188 hu p26
   let p28:=nn (fun hu=>k33 p22 hu p27)
   let p29:=fun hu=>k217 p28 hu
   let p30:=nn (fun hu=>k43 p18 p29 hu)
   let p31:=fun hu=>k333 p30 hu
   let p32:=nn (fun hu=>k86 hu p11 p31)
   let p33:=fun hu=>k172 hu p32
   let p34:=fun hu=>k390 p8 hu
   let p35:=nn (fun hu=>k52 p33 hu p34)
   let p36:=fun hu=>k244 p35 hu
   let p37:=fun hu=>k304 hu p32
   let p38:=fun hu=>k253 hu p28
   let p39:=fun hu=>k363 hu a0
   let p40:=nn (fun hu=>k4 hu p38 p39)
   let p41:=fun hu=>k97 p40 hu
   let p42:=fun hu=>k328 p30 hu
   let p43:=nn (fun hu=>k45 p41 hu p42)
   let p44:=fun hu=>k250 p43 hu
   let p45:=nn (fun hu=>k64 p37 p44 hu)
   let p46:=fun hu=>k204 hu p45
   let p47:=nn (fun hu=>k56 hu p36 p46)
   let p48:=fun hu=>k210 hu p47
   let p49:=fun hu=>k400 hu
   let p50:=fun hu=>k419 hu p6 a2 p34
   let p51:=fun hu=>k371 hu p35
   let p52:=nn (fun hu=>k7 p50 p51 hu)
   let p53:=fun hu=>k282 p52 hu
   k40 p48 p49 p53
  have k525:c 55 = 1 → c 27 ≠ 2 → c 21 ≠ 1 → c 41 ≠ 1 → c 28 ≠ 0 → c 39 ≠ 0 → c 8 ≠ 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k332 hu a0
   let p1:=nn (fun hu=>k43 hu p0 a1)
   let p2:=fun hu=>k216 hu p1
   let p3:=nn (fun hu=>k33 p2 a2 hu)
   let p4:=fun hu=>k338 p3 hu
   let p5:=nn (fun hu=>k61 a5 hu p4)
   let p6:=fun hu=>k100 p1 hu
   let p7:=fun hu=>k134 hu p5
   let p8:=nn (fun hu=>k509 p6 a1 hu p7 p4 a7)
   let p9:=fun hu=>k381 hu p8
   let p10:=nn (fun hu=>k12 hu a6 p9)
   let p11:=fun hu=>k123 p10 hu
   let p12:=nn (fun hu=>k95 p11 hu a7)
   let p13:=fun hu=>k289 hu p12
   let p14:=nn (fun hu=>k500 p5 a1 hu p13 p6)
   let p15:=fun hu=>k404 hu
   let p16:=fun hu=>k103 hu p12
   let p17:=nn (fun hu=>k54 p15 p16 hu)
   k335 p14 p17
  have k526:c 44 = 2 → c 18 ≠ 1 → c 27 ≠ 2 → c 21 ≠ 1 → c 8 ≠ 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k381 hu a0
   let p1:=nn (fun hu=>k12 hu a4 p0)
   let p2:=fun hu=>k123 p1 hu
   let p3:=nn (fun hu=>k95 p2 hu a5)
   let p4:=fun hu=>k289 hu p3
   let p5:=fun hu=>k325 a0 hu
   let p6:=nn (fun hu=>k73 hu p4 p5)
   let p7:=fun hu=>k186 hu p6
   let p8:=nn (fun hu=>k33 p7 a3 hu)
   let p9:=fun hu=>k404 hu
   let p10:=fun hu=>k103 hu p3
   let p11:=nn (fun hu=>k54 p9 p10 hu)
   let p12:=fun hu=>k335 hu p11
   let p13:=fun hu=>k68 hu a0
   let p14:=nn (fun hu=>k508 p12 p4 p13 a2 a1 hu)
   k338 p8 p14
  have k527:c 44 = 0 → c 20 ≠ 2 → c 58 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 hu a0
   let p1:=nn (fun hu=>k31 p0 hu a1)
   let p2:=fun hu=>k365 p1 hu
   let p3:=fun hu=>k379 hu a0
   let p4:=nn (fun hu=>k12 p3 a3 hu)
   let p5:=fun hu=>k347 p4 hu
   k91 a2 p2 p5
  have k528:c 18 ≠ 1 → c 44 ≠ 0 → c 27 ≠ 2 → c 21 ≠ 1 → c 8 ≠ 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k526 hu a0 a2 a3 a4 a5
   let p1:=nn (fun hu=>k67 a1 hu p0)
   let p2:=fun hu=>k101 hu p1
   let p3:=nn (fun hu=>k43 hu p2 a2)
   let p4:=fun hu=>k216 hu p3
   let p5:=nn (fun hu=>k509 a1 a2 p0 a0 hu a5)
   let p6:=fun hu=>k338 hu p5
   k33 p4 a3 p6
  have k529:c 25 = 2 → c 2 ≠ 0 → c 58 ≠ 0 → c 39 ≠ 0 → c 5 = 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k521 a0 hu a4 a5)
   let p1:=fun hu=>k391 p0 hu
   let p2:=fun hu=>k330 a0 hu
   let p3:=nn (fun hu=>k70 p1 hu p2)
   let p4:=fun hu=>k196 hu p3
   let p5:=fun hu=>k310 p0 hu
   let p6:=fun hu=>k162 p0 hu
   let p7:=fun hu=>k298 a4 hu
   let p8:=nn (fun hu=>k48 p6 p7 hu)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k4 a1 hu p9)
   let p11:=fun hu=>k253 p10 hu
   let p12:=fun hu=>k517 hu p5 p11 p9
   let p13:=fun hu=>k473 hu p4 p5 p12
   let p14:=fun hu=>k143 a4 hu
   let p15:=fun hu=>k525 hu p12 p11 p4 p5 a3 p14 a5
   let p16:=nn (fun hu=>k86 p13 p15 hu)
   let p17:=fun hu=>k272 hu p16
   let p18:=fun hu=>k527 hu p17 a2 p14
   let p19:=nn (fun hu=>k528 hu p18 p12 p11 p14 a5)
   let p20:=fun hu=>k134 p19 hu
   let p21:=nn (fun hu=>k61 a3 p20 hu)
   let p22:=fun hu=>k338 hu p21
   let p23:=nn (fun hu=>k33 hu p11 p22)
   let p24:=fun hu=>k216 p23 hu
   let p25:=nn (fun hu=>k43 p24 hu p12)
   let p26:=fun hu=>k101 p25 hu
   let p27:=nn (fun hu=>k67 p18 p26 hu)
   let p28:=fun hu=>k186 p23 hu
   let p29:=fun hu=>k343 p19 hu
   let p30:=nn (fun hu=>k91 a2 p29 hu)
   let p31:=fun hu=>k347 hu p30
   let p32:=nn (fun hu=>k12 hu p14 p31)
   let p33:=fun hu=>k123 p32 hu
   let p34:=nn (fun hu=>k95 p33 hu a5)
   let p35:=fun hu=>k289 hu p34
   let p36:=nn (fun hu=>k73 p28 p35 hu)
   k325 p27 p36
  have k530:c 44 = 2 → c 22 ≠ 2 → c 25 = 0 → c 2 ≠ 0 → c 39 ≠ 0 → c 29 ≠ 1 → c 8 ≠ 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k381 hu a0
   let p1:=nn (fun hu=>k12 hu a6 p0)
   let p2:=fun hu=>k123 p1 hu
   let p3:=nn (fun hu=>k95 p2 hu a7)
   let p4:=fun hu=>k289 hu p3
   let p5:=fun hu=>k325 a0 hu
   let p6:=nn (fun hu=>k73 hu p4 p5)
   let p7:=fun hu=>k186 hu p6
   let p8:=fun hu=>k102 hu a0
   let p9:=fun hu=>k404 hu
   let p10:=fun hu=>k103 hu p3
   let p11:=nn (fun hu=>k54 p9 p10 hu)
   let p12:=fun hu=>k335 hu p11
   let p13:=fun hu=>k68 hu a0
   let p14:=fun hu=>k500 hu p8 p12 p4 p13
   let p15:=nn (fun hu=>k61 a4 p14 hu)
   let p16:=fun hu=>k338 hu p15
   let p17:=nn (fun hu=>k33 p7 hu p16)
   let p18:=fun hu=>k253 hu p17
   let p19:=nn (fun hu=>k4 a3 p18 hu)
   let p20:=fun hu=>k264 p19 hu
   let p21:=nn (fun hu=>k48 hu a5 p20)
   let p22:=fun hu=>k162 hu p21
   let p23:=fun hu=>k217 p17 hu
   let p24:=nn (fun hu=>k43 hu p23 p8)
   let p25:=fun hu=>k326 p24 hu
   let p26:=fun hu=>k99 p19 hu
   let p27:=nn (fun hu=>k45 p25 hu p26)
   let p28:=fun hu=>k311 hu p27
   let p29:=nn (fun hu=>k2 p22 p28 hu)
   let p30:=nn (fun hu=>k504 a2 hu a1 p22 a5)
   k393 p29 p30
  have k531:c 2 = 2 → c 28 ≠ 0 → c 22 ≠ 2 → c 25 = 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k264 a0 hu
   let p1:=nn (fun hu=>k48 hu a4 p0)
   let p2:=fun hu=>k162 hu p1
   let p3:=fun hu=>k99 a0 hu
   let p4:=nn (fun hu=>k45 a1 hu p3)
   let p5:=fun hu=>k311 hu p4
   let p6:=nn (fun hu=>k2 p2 p5 hu)
   let p7:=nn (fun hu=>k504 a3 hu a2 p2 a4)
   k393 p6 p7
  have k532:c 44 ≠ 0 → c 22 ≠ 2 → c 25 = 0 → c 2 ≠ 0 → c 39 ≠ 0 → c 29 ≠ 1 → c 8 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k487 a7 hu
   let p1:=fun hu=>k530 hu a1 a2 a3 a4 a5 a6 p0
   let p2:=nn (fun hu=>k67 a0 hu p1)
   let p3:=fun hu=>k101 hu p2
   let p4:=fun hu=>k230 hu p2
   let p5:=fun hu=>k507 hu a1 a2 p1 p4 a5 a7
   let p6:=fun hu=>k531 hu p5 a1 a2 a5
   let p7:=nn (fun hu=>k4 a3 hu p6)
   let p8:=fun hu=>k253 p7 hu
   let p9:=fun hu=>k517 hu p5 p8 p6
   let p10:=nn (fun hu=>k43 hu p3 p9)
   let p11:=fun hu=>k216 hu p10
   let p12:=nn (fun hu=>k33 p11 p8 hu)
   let p13:=nn (fun hu=>k528 hu a0 p9 p8 a6 p0)
   let p14:=fun hu=>k134 p13 hu
   let p15:=nn (fun hu=>k61 a4 p14 hu)
   k338 p12 p15
  have k533:c 5 = 1 → c 37 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k524 hu a0 a2
   let p2:=nn (fun hu=>k57 hu a1 p1)
   let p3:=fun hu=>k361 hu p2
   let p4:=fun hu=>k246 p2 hu
   let p5:=fun hu=>k225 p2 hu
   let p6:=fun hu=>k487 a2 hu
   let p7:=fun hu=>k529 hu p3 p4 p5 a0 p6
   let p8:=nn (fun hu=>k40 hu p0 p7)
   let p9:=fun hu=>k110 hu p8
   let p10:=fun hu=>k121 a0 hu
   let p11:=fun hu=>k522 hu p9 p10 p6
   let p12:=fun hu=>k298 a0 hu
   let p13:=fun hu=>k143 a0 hu
   let p14:=fun hu=>k530 hu p11 p8 p3 p5 p12 p13 p6
   let p15:=nn (fun hu=>k532 hu p11 p8 p3 p5 p12 p13 a2)
   let p16:=nn (fun hu=>k527 p15 hu p4 p13)
   let p17:=fun hu=>k32 hu p16
   let p18:=fun hu=>k507 hu p11 p8 p14 p17 p12 a2
   let p19:=fun hu=>k531 hu p18 p11 p8 p12
   let p20:=nn (fun hu=>k4 p3 hu p19)
   let p21:=fun hu=>k98 p20 hu
   let p22:=nn (fun hu=>k45 p18 p21 hu)
   let p23:=fun hu=>k251 p22 hu
   let p24:=fun hu=>k281 hu p8
   let p25:=fun hu=>k210 p8 hu
   let p26:=fun hu=>k502 hu p23 p24 p25 p17 a2
   let p27:=fun hu=>k100 hu p15
   let p28:=fun hu=>k253 p20 hu
   let p29:=fun hu=>k517 hu p18 p28 p19
   let p30:=nn (fun hu=>k43 p27 hu p29)
   let p31:=fun hu=>k332 p30 hu
   let p32:=fun hu=>k272 p16 hu
   k86 p26 p31 p32
  have k534:c 44 = 0 → c 55 ≠ 0 → c 20 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k100 hu a0
   let p1:=nn (fun hu=>k43 p0 hu a3)
   let p2:=fun hu=>k332 p1 hu
   let p3:=fun hu=>k229 hu a0
   let p4:=nn (fun hu=>k31 p3 a2 hu)
   let p5:=fun hu=>k272 p4 hu
   k86 a1 p2 p5
  have k535:c 20 ≠ 1 → c 22 ≠ 2 → c 25 = 0 → c 41 ≠ 2 → c 27 ≠ 2 → c 29 ≠ 1 → c 21 ≠ 1 → c 2 ≠ 0 → c 44 ≠ 2 → c 37 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k281 hu a2
   let p1:=fun hu=>k210 a2 hu
   let p2:=fun hu=>k502 hu a3 p0 p1 a0 a10
   let p3:=fun hu=>k534 hu p2 a0 a4
   let p4:=nn (fun hu=>k67 p3 hu a8)
   let p5:=fun hu=>k380 hu p4
   let p6:=fun hu=>k487 a10 hu
   let p7:=nn (fun hu=>k528 hu p3 a4 a6 p5 p6)
   let p8:=fun hu=>k29 p7 hu
   let p9:=fun hu=>k446 hu p8 a10
   let p10:=fun hu=>k113 p7 hu
   let p11:=nn (fun hu=>k50 p9 p10 hu)
   let p12:=fun hu=>k153 hu p11
   let p13:=nn (fun hu=>k31 hu a0 p12)
   let p14:=fun hu=>k343 p7 hu
   let p15:=nn (fun hu=>k532 p3 a1 a2 a7 hu a5 p5 a10)
   let p16:=fun hu=>k225 hu p15
   let p17:=nn (fun hu=>k57 p16 a9 hu)
   let p18:=fun hu=>k248 p17 hu
   let p19:=nn (fun hu=>k91 hu p14 p18)
   k364 p13 p19
  have k536:c 31 ≠ 2 → c 20 = 1 → c 25 = 0 → c 27 ≠ 2 → c 28 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k152 a1 hu
   let p1:=nn (fun hu=>k50 hu p0 a0)
   let p2:=fun hu=>k388 p1 hu
   let p3:=fun hu=>k271 a1 hu
   let p4:=nn (fun hu=>k471 a2 a4 hu p2 p3 a3)
   k479 p4 p2 a0 a5
  have k537:c 39 = 0 → c 18 ≠ 2 → c 47 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k415 a0 a1 hu)
   let p1:=fun hu=>k349 p0 hu
   let p2:=fun hu=>k336 hu a0
   let p3:=nn (fun hu=>k33 p2 a3 hu)
   let p4:=fun hu=>k188 p3 hu
   k73 a2 p1 p4
  have k538:c 58 ≠ 0 → c 44 = 0 → c 58 ≠ 1 → c 20 ≠ 2 → c 51 ≠ 1 → c 5 ≠ 1 → c 37 ≠ 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k527 a1 a3 a0 hu)
   let p1:=fun hu=>k124 p0 hu
   let p2:=nn (fun hu=>k95 hu p1 a7)
   let p3:=fun hu=>k373 hu p2
   let p4:=nn (fun hu=>k91 a0 a2 hu)
   let p5:=fun hu=>k248 hu p4
   let p6:=nn (fun hu=>k57 hu a6 p5)
   let p7:=fun hu=>k307 hu p6
   let p8:=nn (fun hu=>k9 p7 a5 hu)
   let p9:=fun hu=>k122 p8 hu
   k79 p3 a4 p9
  have k539:c 51 ≠ 1 → c 25 = 0 → c 41 ≠ 2 → c 27 ≠ 2 → c 29 ≠ 1 → c 21 ≠ 1 → c 2 ≠ 0 → c 28 ≠ 0 → c 44 ≠ 2 → c 37 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k110 hu a1
   let p1:=fun hu=>k487 a10 hu
   let p2:=fun hu=>k522 hu p0 a0 p1
   let p3:=nn (fun hu=>k535 hu p2 a1 a2 a3 a4 a5 a6 a8 a9 a10)
   let p4:=nn (fun hu=>k536 hu p3 a1 a3 a7 a10)
   let p5:=fun hu=>k114 hu p4
   let p6:=fun hu=>k230 p3 hu
   let p7:=nn (fun hu=>k67 hu p6 a8)
   let p8:=fun hu=>k323 p7 hu
   let p9:=fun hu=>k537 hu p5 p8 a5
   let p10:=fun hu=>k365 p3 hu
   let p11:=fun hu=>k32 p3 hu
   let p12:=fun hu=>k533 hu a9 a10
   let p13:=nn (fun hu=>k538 hu p7 p10 p11 a0 p12 a9 p1)
   let p14:=fun hu=>k342 hu p13
   let p15:=nn (fun hu=>k28 p14 hu p5)
   let p16:=fun hu=>k134 p15 hu
   let p17:=fun hu=>k246 hu p13
   let p18:=nn (fun hu=>k57 p17 a9 hu)
   let p19:=fun hu=>k227 p18 hu
   k61 p9 p16 p19
  have k540:c 37 = 2 → c 39 ≠ 0 → c 18 ≠ 2 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k91 hu a3 p0)
   let p2:=fun hu=>k342 hu p1
   let p3:=fun hu=>k227 a0 hu
   let p4:=nn (fun hu=>k61 a1 hu p3)
   let p5:=fun hu=>k134 hu p4
   k28 p2 p5 a2
  have k541:c 20 = 1 → c 55 ≠ 1 → c 51 = 1 → c 25 = 0 → c 27 ≠ 2 → c 2 = 1 → c 28 ≠ 0 → c 5 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k536 hu a0 a3 a4 a6 a8)
   let p1:=fun hu=>k114 hu p0
   let p2:=fun hu=>k374 a2 hu
   let p3:=fun hu=>k487 a8 hu
   let p4:=nn (fun hu=>k95 hu p2 p3)
   let p5:=fun hu=>k288 hu p4
   let p6:=fun hu=>k253 a5 hu
   let p7:=fun hu=>k537 hu p1 p5 p6
   let p8:=fun hu=>k365 a0 hu
   let p9:=fun hu=>k540 hu p7 p1 p8
   let p10:=nn (fun hu=>k413 a5 hu a7 p9)
   let p11:=fun hu=>k359 hu a2
   let p12:=fun hu=>k411 p10 hu p11
   let p13:=fun hu=>k281 hu a3
   let p14:=fun hu=>k390 p0 hu
   let p15:=fun hu=>k416 hu p12 p13 p14
   let p16:=fun hu=>k81 a2 hu
   let p17:=fun hu=>k443 hu a5 p9 p16
   let p18:=nn (fun hu=>k34 p17 p11 hu)
   let p19:=fun hu=>k147 p18 hu
   k440 a5 a6 p15 p19 p12 p9 p16
  have k542:c 44 = 0 → c 51 = 1 → c 25 = 0 → c 27 ≠ 2 → c 2 = 1 → c 28 ≠ 0 → c 5 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k98 a4 hu
   let p1:=nn (fun hu=>k45 a5 p0 hu)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k281 hu a2
   let p4:=fun hu=>k210 a2 hu
   let p5:=fun hu=>k100 hu a0
   let p6:=nn (fun hu=>k43 p5 hu a3)
   let p7:=fun hu=>k332 p6 hu
   let p8:=fun hu=>k541 hu p7 a1 a2 a3 a4 a5 a6 a7
   let p9:=fun hu=>k502 hu p2 p3 p4 p8 a7
   k534 a0 p9 p8 a3
  have k543:c 25 = 0 → c 27 ≠ 2 → c 2 = 1 → c 28 ≠ 0 → c 44 ≠ 2 → c 37 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k98 a2 hu
   let p1:=nn (fun hu=>k45 a3 p0 hu)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k263 a2 hu
   let p4:=fun hu=>k253 a2 hu
   let p5:=fun hu=>k5 hu a2
   let p6:=nn (fun hu=>k539 hu a0 p2 a1 p3 p4 p5 a3 a4 a5 a6)
   let p7:=fun hu=>k533 hu a5 a6
   let p8:=fun hu=>k542 hu p6 a0 a1 a2 a3 p7 a6
   let p9:=nn (fun hu=>k67 p8 hu a4)
   let p10:=fun hu=>k101 hu p9
   let p11:=nn (fun hu=>k43 hu p10 a1)
   let p12:=fun hu=>k359 hu p6
   let p13:=fun hu=>k281 hu a0
   let p14:=fun hu=>k230 hu p9
   let p15:=nn (fun hu=>k535 p14 hu a0 p2 a1 p3 p4 p5 a4 a5 a6)
   let p16:=fun hu=>k36 hu p15
   let p17:=fun hu=>k424 p12 p13 p3 p0 p16 hu
   let p18:=fun hu=>k269 hu p15
   let p19:=fun hu=>k81 p6 hu
   let p20:=nn (fun hu=>k444 p11 p17 p18 p5 p4 hu p19)
   let p21:=fun hu=>k380 hu p9
   let p22:=fun hu=>k487 a6 hu
   let p23:=nn (fun hu=>k528 hu p8 a1 p4 p21 p22)
   let p24:=fun hu=>k29 p23 hu
   let p25:=fun hu=>k374 p6 hu
   let p26:=nn (fun hu=>k95 hu p25 p22)
   let p27:=fun hu=>k288 hu p26
   let p28:=fun hu=>k537 hu p24 p27 p4
   let p29:=fun hu=>k343 p23 hu
   k540 p20 p28 p24 p29
  have k544:c 27 = 0 → c 47 ≠ 0 → c 21 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a3)
   let p2:=fun hu=>k324 p1 hu
   let p3:=fun hu=>k216 hu a0
   let p4:=nn (fun hu=>k33 p3 a2 hu)
   let p5:=fun hu=>k188 p4 hu
   k73 a1 p2 p5
  have k545:c 20 ≠ 1 → c 44 = 0 → c 55 ≠ 1 → c 8 ≠ 0 → c 51 ≠ 2 → c 3 ≠ 2 → c 0 ≠ 2 → c 27 ≠ 2 → c 2 ≠ 2 → c 5 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k534 a1 hu a0 a7)
   let p1:=fun hu=>k172 hu p0
   let p2:=fun hu=>k229 hu a1
   let p3:=nn (fun hu=>k31 p2 a0 hu)
   let p4:=fun hu=>k153 p3 hu
   let p5:=nn (fun hu=>k480 p1 a8 hu a9 a2 a7 p4 a10 a4)
   let p6:=fun hu=>k246 p5 hu
   let p7:=fun hu=>k366 p3 hu
   let p8:=nn (fun hu=>k91 p6 hu p7)
   let p9:=fun hu=>k346 hu p8
   let p10:=nn (fun hu=>k477 a6 hu a4 a5 p1 a9 a2 a7)
   let p11:=fun hu=>k297 hu p10
   let p12:=nn (fun hu=>k9 p11 a9 hu)
   let p13:=fun hu=>k144 p12 hu
   k12 a3 p9 p13
  have k546:c 55 = 0 → c 58 ≠ 1 → c 31 ≠ 1 → c 55 ≠ 1 → c 51 ≠ 2 → c 45 ≠ 2 → c 3 ≠ 2 → c 0 ≠ 2 → c 27 ≠ 2 → c 28 ≠ 0 → c 37 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k473 a0 hu a9 a8)
   let p1:=fun hu=>k172 hu a0
   let p2:=fun hu=>k533 hu a10 a11
   let p3:=nn (fun hu=>k477 a7 hu a4 a6 p1 p2 a3 a8)
   let p4:=fun hu=>k297 hu p3
   let p5:=nn (fun hu=>k9 p4 p2 hu)
   let p6:=fun hu=>k309 p5 hu
   let p7:=nn (fun hu=>k57 hu a10 p6)
   let p8:=fun hu=>k246 p7 hu
   let p9:=nn (fun hu=>k91 p8 a1 hu)
   let p10:=fun hu=>k344 hu p9
   let p11:=fun hu=>k446 hu p10 a11
   let p12:=nn (fun hu=>k50 p11 a2 hu)
   let p13:=fun hu=>k390 p12 hu
   let p14:=nn (fun hu=>k416 p0 a5 hu p13)
   k419 p14 p11 a11 p13
  have k547:c 18 ≠ 2 → c 55 = 2 → c 58 ≠ 1 → c 47 ≠ 0 → c 51 ≠ 2 → c 4 ≠ 2 → c 21 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k537 hu a0 a3 a6
   let p1:=fun hu=>k540 hu p0 a0 a2
   k428 a7 a1 a5 a6 p0 a0 p1 a4
  have k548:c 51 = 1 → c 2 = 1 → c 2 ≠ 2 → c 28 ≠ 0 → c 44 ≠ 2 → c 37 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k374 a0 hu
   let p1:=fun hu=>k487 a6 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k288 hu p2
   let p4:=fun hu=>k253 a1 hu
   let p5:=fun hu=>k544 hu p3 p4 a4
   let p6:=fun hu=>k517 hu a3 p4 a2
   let p7:=nn (fun hu=>k43 p5 hu p6)
   let p8:=fun hu=>k101 p7 hu
   let p9:=nn (fun hu=>k67 hu p8 a4)
   let p10:=fun hu=>k332 p7 hu
   let p11:=fun hu=>k123 hu p2
   let p12:=fun hu=>k81 a0 hu
   let p13:=fun hu=>k543 hu p6 a1 a3 a4 a5 a6
   let p14:=fun hu=>k400 hu
   let p15:=nn (fun hu=>k40 p13 p14 hu)
   let p16:=fun hu=>k282 hu p15
   let p17:=fun hu=>k98 a1 hu
   let p18:=nn (fun hu=>k45 a3 p17 hu)
   let p19:=fun hu=>k312 hu p18
   let p20:=fun hu=>k121 hu a0
   let p21:=nn (fun hu=>k545 hu p9 p10 p11 p12 p16 p19 p6 a2 p20 a6)
   let p22:=fun hu=>k152 p21 hu
   let p23:=fun hu=>k365 p21 hu
   let p24:=fun hu=>k330 p15 hu
   let p25:=fun hu=>k546 hu p23 p22 p10 p12 p24 p16 p19 p6 a3 a5 a6
   let p26:=nn (fun hu=>k86 p25 p10 hu)
   let p27:=fun hu=>k111 hu p15
   let p28:=nn (fun hu=>k547 hu p26 p23 p3 p12 p27 p4 a6)
   let p29:=fun hu=>k114 p28 hu
   let p30:=nn (fun hu=>k50 hu p22 p29)
   let p31:=fun hu=>k388 p30 hu
   let p32:=fun hu=>k344 p28 hu
   let p33:=nn (fun hu=>k91 hu p23 p32)
   let p34:=fun hu=>k246 hu p33
   k480 p31 a2 p34 p20 p10 p6 p29 a6 p12
  have k549:c 31 ≠ 2 → c 55 = 2 → c 20 = 1 → c 51 ≠ 1 → c 42 ≠ 1 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k152 a2 hu
   let p1:=nn (fun hu=>k50 hu p0 a0)
   let p2:=fun hu=>k388 p1 hu
   let p3:=fun hu=>k173 hu a1
   let p4:=nn (fun hu=>k52 p2 hu p3)
   let p5:=fun hu=>k244 p4 hu
   let p6:=fun hu=>k479 hu p2 a0 a4
   let p7:=fun hu=>k520 hu p5 p6 p2
   let p8:=fun hu=>k400 hu
   let p9:=nn (fun hu=>k40 p7 p8 hu)
   let p10:=fun hu=>k398 hu
   let p11:=fun hu=>k160 p9 hu
   let p12:=nn (fun hu=>k74 p10 hu p11)
   let p13:=fun hu=>k228 p12 hu
   let p14:=fun hu=>k487 a4 hu
   let p15:=fun hu=>k514 hu p13 p14
   let p16:=nn (fun hu=>k79 p15 a3 hu)
   let p17:=fun hu=>k360 hu p16
   let p18:=fun hu=>k211 p9 hu
   let p19:=nn (fun hu=>k56 hu p5 p18)
   let p20:=fun hu=>k202 p19 hu
   let p21:=fun hu=>k306 hu a1
   let p22:=nn (fun hu=>k64 p20 hu p21)
   let p23:=fun hu=>k196 p22 hu
   let p24:=fun hu=>k330 p9 hu
   let p25:=nn (fun hu=>k70 hu p23 p24)
   let p26:=fun hu=>k391 hu p25
   let p27:=fun hu=>k314 p16 hu
   let p28:=nn (fun hu=>k505 p9 p17 p26 p27 hu)
   let p29:=fun hu=>k263 hu p28
   let p30:=fun hu=>k365 a2 hu
   let p31:=nn (fun hu=>k446 p1 hu a4)
   let p32:=fun hu=>k344 p31 hu
   let p33:=nn (fun hu=>k91 hu p30 p32)
   let p34:=fun hu=>k246 hu p33
   let p35:=fun hu=>k135 p31 hu
   let p36:=fun hu=>k470 hu p34 a5 p35
   let p37:=nn (fun hu=>k4 hu p29 p36)
   let p38:=fun hu=>k97 p37 hu
   let p39:=fun hu=>k250 hu p22
   let p40:=fun hu=>k163 hu p28
   let p41:=nn (fun hu=>k2 p26 p40 hu)
   let p42:=fun hu=>k312 p41 hu
   k45 p38 p39 p42
  have k550:c 58 = 0 → c 39 ≠ 2 → c 18 ≠ 2 → c 44 ≠ 1 → c 61 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k345 hu a0
   let p1:=fun hu=>k342 hu a0
   let p2:=nn (fun hu=>k28 p1 hu a2)
   let p3:=fun hu=>k134 p2 hu
   let p4:=nn (fun hu=>k61 hu p3 a1)
   let p5:=nn (fun hu=>k537 p4 a2 hu a5)
   let p6:=fun hu=>k288 p5 hu
   let p7:=nn (fun hu=>k95 p6 hu a4)
   let p8:=fun hu=>k124 hu p7
   let p9:=fun hu=>k323 hu p5
   let p10:=nn (fun hu=>k67 p9 a3 hu)
   let p11:=fun hu=>k381 hu p10
   k12 p0 p8 p11
  have k551:c 5 = 1 → c 42 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k308 a0 hu
   k533 a0 p0 a1
  have k552:c 0 ≠ 0 → c 29 ≠ 1 → c 41 ≠ 0 → c 22 ≠ 2 → c 56 ≠ 2 → c 3 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k400 hu
   let p1:=fun hu=>k505 hu a3 a0 a4 a1
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=nn (fun hu=>k520 p2 hu a5 a6)
   let p4:=fun hu=>k203 p3 hu
   let p5:=nn (fun hu=>k504 p2 hu a3 a0 a1)
   let p6:=fun hu=>k197 hu p5
   k64 a2 p4 p6
  have k553:c 0 = 0 → c 55 = 0 → c 31 ≠ 2 → c 20 = 1 → c 21 ≠ 1 → c 2 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k310 a0 hu
   let p1:=fun hu=>k517 hu p0 a4 a5
   let p2:=nn (fun hu=>k473 a1 hu p0 p1)
   let p3:=fun hu=>k391 a0 hu
   let p4:=fun hu=>k536 a2 a3 hu p1 p0 a6
   let p5:=fun hu=>k400 hu
   let p6:=nn (fun hu=>k40 p4 p5 hu)
   let p7:=fun hu=>k330 p6 hu
   let p8:=nn (fun hu=>k70 p3 hu p7)
   k196 p2 p8
  have k554:c 51 = 2 → c 31 ≠ 2 → c 20 = 1 → c 21 ≠ 1 → c 2 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k271 a2 hu
   let p1:=fun hu=>k81 hu a0
   let p2:=fun hu=>k549 a1 hu a2 p1 a5 a3
   let p3:=nn (fun hu=>k86 hu p0 p2)
   let p4:=fun hu=>k331 hu p3
   let p5:=fun hu=>k553 hu p3 a1 a2 a3 a4 a5
   let p6:=fun hu=>k304 hu p3
   let p7:=fun hu=>k360 hu a0
   let p8:=fun hu=>k314 a0 hu
   let p9:=fun hu=>k172 hu p3
   let p10:=fun hu=>k479 hu p9 a1 a5
   let p11:=nn (fun hu=>k552 p5 hu p6 p7 p8 p10 p9)
   let p12:=fun hu=>k263 hu p11
   let p13:=nn (fun hu=>k4 hu p12 a4)
   let p14:=fun hu=>k97 p13 hu
   let p15:=fun hu=>k517 hu p14 a3 a4
   let p16:=nn (fun hu=>k43 p4 hu p15)
   let p17:=fun hu=>k163 hu p11
   let p18:=nn (fun hu=>k2 p5 p17 hu)
   let p19:=fun hu=>k312 p18 hu
   let p20:=nn (fun hu=>k45 p14 hu p19)
   k327 p16 p20
  have k555:c 20 = 1 → c 21 ≠ 1 → c 2 ≠ 2 → c 58 ≠ 2 → c 39 ≠ 2 → c 37 ≠ 0 → c 29 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=fun hu=>k365 a0 hu
   let p2:=nn (fun hu=>k91 hu p1 a3)
   let p3:=fun hu=>k230 a0 hu
   let p4:=fun hu=>k487 a7 hu
   let p5:=nn (fun hu=>k550 p2 a4 hu p3 p4 a1)
   let p6:=fun hu=>k114 p5 hu
   let p7:=nn (fun hu=>k50 hu p0 p6)
   let p8:=fun hu=>k388 p7 hu
   let p9:=fun hu=>k551 hu a7
   let p10:=fun hu=>k271 a0 hu
   let p11:=fun hu=>k554 hu p6 a0 a1 a2 a7
   let p12:=nn (fun hu=>k480 p8 a2 a5 p9 p10 hu p6 a7 p11)
   let p13:=nn (fun hu=>k517 p12 hu a1 a2)
   let p14:=fun hu=>k249 p13 hu
   let p15:=fun hu=>k400 hu
   let p16:=fun hu=>k310 hu p13
   let p17:=fun hu=>k97 hu p13
   let p18:=nn (fun hu=>k4 p17 hu a2)
   let p19:=fun hu=>k263 p18 hu
   let p20:=nn (fun hu=>k48 a6 p19 hu)
   let p21:=fun hu=>k164 hu p20
   let p22:=nn (fun hu=>k2 p16 hu p21)
   let p23:=nn (fun hu=>k472 p22 hu a6 p9 p11)
   let p24:=fun hu=>k397 hu p23
   let p25:=nn (fun hu=>k40 hu p15 p24)
   let p26:=fun hu=>k479 hu p8 p6 a7
   let p27:=nn (fun hu=>k520 p25 hu p26 p8)
   let p28:=fun hu=>k203 p27 hu
   let p29:=fun hu=>k178 hu p20
   let p30:=nn (fun hu=>k504 p25 hu p29 p16 p19)
   let p31:=fun hu=>k197 hu p30
   k64 p14 p28 p31
  have k556:c 22 ≠ 2 → c 29 ≠ 1 → c 3 ≠ 2 → c 32 ≠ 0 → c 28 = 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k310 hu a4
   let p1:=fun hu=>k249 a4 hu
   let p2:=nn (fun hu=>k552 p0 a1 p1 a0 hu a2 a3)
   let p3:=fun hu=>k90 hu p2
   let p4:=fun hu=>k487 a5 hu
   let p5:=fun hu=>k514 hu p3 p4
   let p6:=fun hu=>k314 hu p2
   let p7:=nn (fun hu=>k79 p5 hu p6)
   let p8:=fun hu=>k359 hu p7
   let p9:=nn (fun hu=>k34 hu p8 a0)
   let p10:=fun hu=>k176 p9 hu
   let p11:=nn (fun hu=>k48 p10 a1 hu)
   let p12:=fun hu=>k164 hu p11
   let p13:=fun hu=>k551 hu a5
   let p14:=fun hu=>k326 hu a4
   let p15:=fun hu=>k97 hu a4
   let p16:=fun hu=>k264 hu p11
   let p17:=nn (fun hu=>k4 p15 hu p16)
   let p18:=fun hu=>k253 p17 hu
   let p19:=fun hu=>k400 hu
   let p20:=nn (fun hu=>k2 p0 hu p12)
   let p21:=nn (fun hu=>k472 p20 hu p10 p13 p6)
   let p22:=fun hu=>k397 hu p21
   let p23:=nn (fun hu=>k40 hu p19 p22)
   let p24:=nn (fun hu=>k413 p17 p10 p13 hu)
   let p25:=fun hu=>k248 p24 hu
   let p26:=fun hu=>k227 p24 hu
   let p27:=fun hu=>k299 hu p11
   let p28:=nn (fun hu=>k9 hu p13 p27)
   let p29:=fun hu=>k307 p28 hu
   let p30:=fun hu=>k555 hu p18 p16 p25 p26 p29 p10 a5
   let p31:=nn (fun hu=>k507 a4 a0 p23 hu p30 a1 a5)
   let p32:=fun hu=>k231 hu p31
   let p33:=fun hu=>k325 p31 hu
   let p34:=fun hu=>k445 hu p14 p18 p32 p33
   let p35:=fun hu=>k102 hu p31
   k477 p12 p10 p6 a2 a3 p13 p34 p35
  have k557:c 18 = 2 → c 21 ≠ 1 → c 58 ≠ 1 → c 37 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k344 a0 hu
   let p1:=nn (fun hu=>k91 hu a2 p0)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k135 a0 hu
   let p4:=fun hu=>k470 hu p2 a1 p3
   let p5:=nn (fun hu=>k4 a4 hu p4)
   let p6:=nn (fun hu=>k57 p2 hu a3)
   k362 p5 p6
  have k558:c 20 ≠ 1 → c 20 ≠ 2 → c 39 ≠ 0 → c 18 ≠ 2 → c 21 ≠ 1 → c 44 ≠ 1 → c 5 ≠ 0 → c 51 ≠ 2 → c 4 ≠ 2 → c 22 ≠ 0 → c 28 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k31 hu a0 a1)
   let p1:=fun hu=>k229 p0 hu
   let p2:=nn (fun hu=>k457 a9 a10 a8 hu p1 a6 a0 a4 a2 a3 a11 a7)
   let p3:=nn (fun hu=>k67 p1 a5 hu)
   k102 p2 p3
  have k559:c 21 ≠ 1 → c 7 ≠ 1 → c 8 = 1 → c 5 ≠ 0 → c 51 ≠ 2 → c 4 ≠ 2 → c 22 ≠ 0 → c 28 = 0 → c 31 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k346 a2 hu
   let p1:=fun hu=>k143 hu a2
   let p2:=nn (fun hu=>k9 a3 p1 hu)
   let p3:=fun hu=>k309 p2 hu
   let p4:=fun hu=>k97 hu a7
   let p5:=fun hu=>k557 hu a0 p0 p3 p4
   let p6:=fun hu=>k446 hu p5 a9
   let p7:=nn (fun hu=>k50 p6 hu a8)
   let p8:=fun hu=>k113 hu p7
   let p9:=nn (fun hu=>k28 hu p8 p5)
   let p10:=fun hu=>k342 p9 hu
   let p11:=fun hu=>k152 hu p7
   let p12:=fun hu=>k415 hu p5 a1
   let p13:=fun hu=>k380 a2 hu
   let p14:=fun hu=>k47 a7 hu
   let p15:=nn (fun hu=>k558 p11 hu p12 p5 a0 p13 a3 a4 a5 a6 p14 a9)
   let p16:=fun hu=>k366 p15 hu
   k91 p10 p0 p16
  have k560:c 7 ≠ 1 → c 61 = 0 → c 5 ≠ 0 → c 51 ≠ 2 → c 4 ≠ 2 → c 22 ≠ 0 → c 28 = 0 → c 31 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k288 hu a1
   let p1:=fun hu=>k123 hu a1
   let p2:=fun hu=>k551 hu a8
   let p3:=nn (fun hu=>k9 a2 p2 hu)
   let p4:=fun hu=>k144 p3 hu
   let p5:=nn (fun hu=>k12 p1 hu p4)
   let p6:=nn (fun hu=>k559 hu a0 p5 a2 a3 a4 a5 a6 a7 a8)
   let p7:=fun hu=>k187 p6 hu
   let p8:=nn (fun hu=>k73 p0 p7 hu)
   let p9:=fun hu=>k350 hu p8
   let p10:=nn (fun hu=>k11 hu a0 p9)
   let p11:=fun hu=>k169 p10 hu
   let p12:=fun hu=>k337 p6 hu
   let p13:=nn (fun hu=>k61 p11 p12 hu)
   let p14:=fun hu=>k135 hu p13
   let p15:=fun hu=>k446 hu p14 a8
   let p16:=nn (fun hu=>k50 p15 hu a7)
   let p17:=fun hu=>k113 hu p16
   let p18:=nn (fun hu=>k28 hu p17 p14)
   let p19:=fun hu=>k342 p18 hu
   let p20:=fun hu=>k346 p5 hu
   let p21:=fun hu=>k380 p5 hu
   let p22:=fun hu=>k326 hu a6
   let p23:=fun hu=>k217 p6 hu
   let p24:=nn (fun hu=>k43 p22 p23 hu)
   let p25:=fun hu=>k102 p24 hu
   let p26:=nn (fun hu=>k67 hu p21 p25)
   let p27:=fun hu=>k229 hu p26
   let p28:=fun hu=>k152 hu p16
   let p29:=nn (fun hu=>k31 p27 p28 hu)
   let p30:=fun hu=>k366 p29 hu
   k91 p19 p20 p30
  have k561:c 61 = 0 → c 5 ≠ 0 → c 51 ≠ 2 → c 4 ≠ 2 → c 22 ≠ 0 → c 28 = 0 → c 31 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k406 hu
   let p1:=nn (fun hu=>k560 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p2:=fun hu=>k255 p1 hu
   let p3:=nn (fun hu=>k19 p0 p2 hu)
   let p4:=fun hu=>k303 p3 hu
   let p5:=fun hu=>k446 hu p4 a7
   let p6:=nn (fun hu=>k50 p5 hu a6)
   let p7:=fun hu=>k113 hu p6
   let p8:=nn (fun hu=>k28 hu p7 p4)
   let p9:=fun hu=>k342 p8 hu
   let p10:=fun hu=>k123 hu a0
   let p11:=fun hu=>k551 hu a7
   let p12:=nn (fun hu=>k9 a1 p11 hu)
   let p13:=fun hu=>k144 p12 hu
   let p14:=nn (fun hu=>k12 p10 hu p13)
   let p15:=fun hu=>k346 p14 hu
   let p16:=fun hu=>k380 p14 hu
   let p17:=fun hu=>k288 hu a0
   let p18:=fun hu=>k349 p1 hu
   let p19:=nn (fun hu=>k73 p17 p18 hu)
   let p20:=fun hu=>k325 hu p19
   let p21:=nn (fun hu=>k67 hu p16 p20)
   let p22:=fun hu=>k229 hu p21
   let p23:=fun hu=>k152 hu p6
   let p24:=nn (fun hu=>k31 p22 p23 hu)
   let p25:=fun hu=>k366 p24 hu
   k91 p9 p15 p25
  have k562:c 29 ≠ 1 → c 32 ≠ 0 → c 28 = 0 → c 31 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k479 hu a1 a3 a4
   let p2:=nn (fun hu=>k556 hu a0 p1 a1 a2 a4)
   let p3:=fun hu=>k178 p2 hu
   let p4:=nn (fun hu=>k48 hu a0 p3)
   let p5:=fun hu=>k297 hu p4
   let p6:=fun hu=>k360 p2 hu
   let p7:=fun hu=>k269 hu p2
   let p8:=fun hu=>k36 hu p2
   let p9:=fun hu=>k561 hu p5 p6 p7 p8 a2 a3 a4
   let p10:=fun hu=>k487 a4 hu
   let p11:=nn (fun hu=>k95 p9 hu p10)
   let p12:=fun hu=>k374 hu p11
   let p13:=nn (fun hu=>k79 hu p12 p6)
   let p14:=nn (fun hu=>k514 p13 hu p10)
   let p15:=fun hu=>k228 hu p14
   let p16:=nn (fun hu=>k522 p2 hu p12 p10)
   let p17:=fun hu=>k110 p16 hu
   let p18:=fun hu=>k400 hu
   let p19:=nn (fun hu=>k40 p17 p18 hu)
   let p20:=fun hu=>k160 p19 hu
   k74 p0 p15 p20
  have k563:c 51 ≠ 1 → c 22 = 2 → c 61 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k360 a1 hu
   let p2:=nn (fun hu=>k79 hu a0 p1)
   let p3:=nn (fun hu=>k514 p2 hu a2)
   let p4:=fun hu=>k228 hu p3
   let p5:=nn (fun hu=>k522 a1 hu a0 a2)
   let p6:=fun hu=>k110 p5 hu
   let p7:=fun hu=>k400 hu
   let p8:=nn (fun hu=>k40 p6 p7 hu)
   let p9:=fun hu=>k160 p8 hu
   k74 p0 p4 p9
  have k564:c 55 = 1 → c 44 ≠ 1 → c 20 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k271 hu a0
   let p1:=nn (fun hu=>k31 hu p0 a2)
   let p2:=fun hu=>k229 p1 hu
   let p3:=fun hu=>k332 hu a0
   let p4:=nn (fun hu=>k43 a3 p3 hu)
   let p5:=fun hu=>k102 p4 hu
   k67 p2 a1 p5
  have k565:c 22 ≠ 1 → c 45 = 2 → c 47 ≠ 0 → c 8 = 1 → c 18 ≠ 2 → c 28 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k97 hu a5
   let p1:=fun hu=>k46 a5 hu
   let p2:=fun hu=>k410 hu p1 a1 a0
   let p3:=nn (fun hu=>k4 p0 hu p2)
   let p4:=fun hu=>k411 hu a1 a0
   let p5:=fun hu=>k143 hu a3
   let p6:=nn (fun hu=>k413 p3 p4 p5 hu)
   let p7:=fun hu=>k253 p3 hu
   let p8:=fun hu=>k537 hu a4 a2 p7
   let p9:=fun hu=>k346 a3 hu
   k540 p6 p8 a4 p9
  have k566:c 42 ≠ 1 → c 32 = 1 → c 8 = 1 → c 31 = 2 → c 28 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k97 hu a4
   let p1:=fun hu=>k143 hu a2
   let p2:=fun hu=>k124 a2 hu
   let p3:=fun hu=>k114 hu a3
   let p4:=fun hu=>k461 p3 a0 hu
   let p5:=nn (fun hu=>k95 hu p2 p4)
   let p6:=fun hu=>k373 hu p5
   let p7:=fun hu=>k249 a4 hu
   let p8:=fun hu=>k400 hu
   let p9:=fun hu=>k51 hu a3
   let p10:=fun hu=>k53 a1 hu
   let p11:=fun hu=>k419 hu p9 a0 p10
   let p12:=fun hu=>k371 hu a1
   let p13:=nn (fun hu=>k7 p11 p12 hu)
   let p14:=fun hu=>k282 p13 hu
   let p15:=nn (fun hu=>k40 hu p8 p14)
   let p16:=fun hu=>k210 p15 hu
   let p17:=fun hu=>k244 a1 hu
   let p18:=nn (fun hu=>k56 p16 p17 hu)
   let p19:=fun hu=>k204 p18 hu
   let p20:=nn (fun hu=>k64 p7 hu p19)
   let p21:=nn (fun hu=>k416 p20 hu p11 p10)
   let p22:=fun hu=>k288 hu p5
   let p23:=nn (fun hu=>k565 hu p21 p22 a2 p3 a4)
   let p24:=fun hu=>k359 p23 hu
   let p25:=nn (fun hu=>k79 p6 p24 hu)
   let p26:=fun hu=>k122 hu p25
   let p27:=nn (fun hu=>k9 hu p1 p26)
   let p28:=fun hu=>k297 p27 hu
   let p29:=fun hu=>k177 p23 hu
   let p30:=nn (fun hu=>k48 p28 p29 hu)
   let p31:=fun hu=>k264 hu p30
   let p32:=nn (fun hu=>k4 p0 hu p31)
   let p33:=nn (fun hu=>k413 p32 p28 p1 hu)
   let p34:=fun hu=>k253 p32 hu
   let p35:=fun hu=>k537 hu p3 p22 p34
   let p36:=fun hu=>k346 a2 hu
   k540 p33 p35 p3 p36
  have k567:c 22 = 1 → c 61 = 0 → c 8 = 1 → c 18 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k143 hu a2
   let p1:=fun hu=>k373 hu a1
   let p2:=fun hu=>k359 a0 hu
   let p3:=nn (fun hu=>k79 p1 p2 hu)
   let p4:=fun hu=>k122 hu p3
   let p5:=nn (fun hu=>k9 hu p0 p4)
   let p6:=fun hu=>k297 p5 hu
   let p7:=fun hu=>k177 a0 hu
   let p8:=nn (fun hu=>k48 p6 p7 hu)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k4 a4 hu p9)
   let p11:=nn (fun hu=>k413 p10 p6 p0 hu)
   let p12:=fun hu=>k288 hu a1
   let p13:=fun hu=>k253 p10 hu
   let p14:=fun hu=>k537 hu a3 p12 p13
   let p15:=fun hu=>k346 a2 hu
   k540 p11 p14 a3 p15
  have k568:c 15 = 2 → c 49 = 0 → c 6 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 hu a0
   let p1:=nn (fun hu=>k10 hu a2 p0)
   let p2:=fun hu=>k353 hu p1
   let p3:=fun hu=>k198 hu a1
   let p4:=fun hu=>k185 hu a0
   let p5:=nn (fun hu=>k17 p3 hu p4)
   let p6:=fun hu=>k275 hu p5
   let p7:=fun hu=>k286 hu a1
   let p8:=fun hu=>k407 hu
   let p9:=nn (fun hu=>k63 p7 p8 hu)
   let p10:=fun hu=>k233 hu p9
   k3 p2 p6 p10
  have k569:c 50 = 0 → c 26 ≠ 0 → c 46 ≠ 0 → c 62 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 a0 hu
   let p1:=fun hu=>k405 hu
   let p2:=nn (fun hu=>k83 p0 p1 hu)
   let p3:=fun hu=>k215 hu p2
   let p4:=nn (fun hu=>k24 hu a4 p3)
   let p5:=fun hu=>k130 p4 hu
   let p6:=fun hu=>k136 a0 hu
   let p7:=nn (fun hu=>k96 p6 hu a3)
   let p8:=fun hu=>k166 hu p7
   let p9:=nn (fun hu=>k71 a2 p8 hu)
   let p10:=fun hu=>k267 hu p9
   let p11:=nn (fun hu=>k39 p5 hu p10)
   let p12:=fun hu=>k155 p11 hu
   let p13:=fun hu=>k321 p4 hu
   let p14:=fun hu=>k399 hu
   let p15:=nn (fun hu=>k94 p13 p14 hu)
   let p16:=fun hu=>k239 hu p15
   k41 a1 p12 p16
  have k570:c 13 = 2 → c 10 ≠ 2 → c 38 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k22 hu a0
   let p1:=fun hu=>k119 a0 hu
   let p2:=fun hu=>k438 hu p0 a2 p1
   let p3:=nn (fun hu=>k15 p2 hu a1)
   let p4:=nn (fun hu=>k30 a3 hu p1)
   k386 p3 p4
  have k571:c 6 ≠ 1 → c 49 ≠ 0 → c 15 = 0 → c 9 ≠ 2 → c 62 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k499 a0 hu
   let p1:=nn (fun hu=>k96 hu a4 p0)
   let p2:=fun hu=>k189 hu p1
   let p3:=nn (fun hu=>k14 p2 hu a3)
   let p4:=nn (fun hu=>k430 a2 a1 a0 hu)
   let p5:=fun hu=>k200 p4 hu
   let p6:=nn (fun hu=>k75 a1 hu p5)
   k128 p3 p6
  have k572:c 8 = 1 → c 31 = 2 → c 28 = 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k249 a2 hu
   let p1:=fun hu=>k566 a3 hu a0 a1 a2
   let p2:=fun hu=>k390 a1 hu
   let p3:=nn (fun hu=>k52 hu p1 p2)
   let p4:=fun hu=>k172 p3 hu
   let p5:=fun hu=>k380 a0 hu
   let p6:=fun hu=>k153 hu a1
   let p7:=fun hu=>k326 hu a2
   let p8:=fun hu=>k564 hu p5 p6 p7
   let p9:=nn (fun hu=>k86 p4 p8 hu)
   let p10:=fun hu=>k306 hu p9
   let p11:=nn (fun hu=>k64 p0 hu p10)
   let p12:=fun hu=>k124 a0 hu
   let p13:=fun hu=>k114 hu a1
   let p14:=fun hu=>k461 p13 a3 hu
   let p15:=nn (fun hu=>k95 hu p12 p14)
   let p16:=fun hu=>k97 hu a2
   let p17:=fun hu=>k567 hu p15 a0 p13 p16
   let p18:=fun hu=>k288 hu p15
   let p19:=fun hu=>k565 p17 hu p18 a0 p13 a2
   let p20:=fun hu=>k51 hu a1
   let p21:=fun hu=>k419 hu p20 a3 p2
   k416 p11 p19 p21 p2
  have k573:c 8 = 2 → c 3 ≠ 0 → c 32 ≠ 2 → c 20 ≠ 2 → c 2 = 2 → c 41 ≠ 0 → c 28 ≠ 1 → c 58 ≠ 1 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k347 a0 hu
   let p1:=nn (fun hu=>k91 hu a7 p0)
   let p2:=fun hu=>k364 hu p1
   let p3:=nn (fun hu=>k31 p2 hu a3)
   let p4:=fun hu=>k271 p3 hu
   let p5:=fun hu=>k144 hu a0
   let p6:=nn (fun hu=>k9 hu a8 p5)
   let p7:=fun hu=>k297 p6 hu
   let p8:=fun hu=>k264 a4 hu
   let p9:=nn (fun hu=>k48 p7 hu p8)
   let p10:=fun hu=>k177 hu p9
   let p11:=fun hu=>k410 a4 a6 hu p10
   let p12:=fun hu=>k416 hu p11 a1 a2
   let p13:=nn (fun hu=>k64 a5 p12 hu)
   let p14:=fun hu=>k306 p13 hu
   let p15:=nn (fun hu=>k86 hu p4 p14)
   let p16:=fun hu=>k172 hu p15
   let p17:=nn (fun hu=>k52 p16 hu a2)
   let p18:=fun hu=>k244 p17 hu
   let p19:=fun hu=>k204 hu p13
   let p20:=nn (fun hu=>k56 hu p18 p19)
   let p21:=fun hu=>k210 hu p20
   let p22:=fun hu=>k400 hu
   let p23:=fun hu=>k371 hu p17
   let p24:=nn (fun hu=>k7 a1 p23 hu)
   let p25:=fun hu=>k282 p24 hu
   k40 p21 p22 p25
  have k574:c 8 = 0 → c 51 ≠ 0 → c 5 ≠ 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=nn (fun hu=>k95 p0 hu a3)
   let p2:=fun hu=>k374 hu p1
   let p3:=fun hu=>k142 hu a0
   let p4:=nn (fun hu=>k9 p3 a2 hu)
   let p5:=fun hu=>k122 p4 hu
   k79 a1 p2 p5
  have k575:c 31 = 2 → c 8 = 2 → c 2 = 2 → c 41 ≠ 0 → c 28 ≠ 1 → c 58 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k51 hu a0
   let p1:=fun hu=>k390 a0 hu
   let p2:=fun hu=>k419 hu p0 a6 p1
   let p3:=fun hu=>k153 hu a0
   let p4:=fun hu=>k551 hu a6
   k573 a1 p2 p1 p3 a2 a3 a4 a5 p4
  have k576:c 18 = 1 → c 31 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k29 a0 hu
   let p1:=fun hu=>k446 hu p0 a2
   let p2:=fun hu=>k113 a0 hu
   k50 p1 p2 a1
  have k577:c 8 = 2 → c 28 = 0 → c 37 = 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 hu a1
   let p1:=fun hu=>k362 hu a2
   let p2:=nn (fun hu=>k4 p0 p1 hu)
   let p3:=fun hu=>k58 hu a2
   let p4:=fun hu=>k247 a2 hu
   let p5:=fun hu=>k347 a0 hu
   let p6:=nn (fun hu=>k91 hu p4 p5)
   let p7:=fun hu=>k342 hu p6
   let p8:=fun hu=>k249 a1 hu
   let p9:=fun hu=>k46 a1 hu
   let p10:=fun hu=>k575 hu a0 p2 p8 p9 p4 a3
   let p11:=fun hu=>k576 hu p10 a3
   let p12:=nn (fun hu=>k28 p7 p11 hu)
   let p13:=fun hu=>k135 p12 hu
   let p14:=nn (fun hu=>k470 p2 p3 hu p13)
   let p15:=fun hu=>k125 a0 hu
   k511 p14 p11 p13 p15
  have k578:c 18 = 2 → c 18 ≠ 1 → c 2 ≠ 0 → c 37 = 1 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k135 a0 hu
   let p1:=fun hu=>k511 hu a1 p0 a4
   let p2:=fun hu=>k247 a3 hu
   let p3:=fun hu=>k59 a3 hu
   k557 a0 p1 p2 p3 a2
  have k579:c 28 = 0 → c 37 = 1 → c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 hu a0
   let p1:=fun hu=>k362 hu a1
   let p2:=nn (fun hu=>k4 p0 p1 hu)
   let p3:=fun hu=>k577 hu a0 a1 a3
   let p4:=nn (fun hu=>k12 a2 hu p3)
   let p5:=fun hu=>k124 p4 hu
   let p6:=fun hu=>k487 a3 hu
   let p7:=nn (fun hu=>k95 hu p5 p6)
   let p8:=fun hu=>k572 p4 hu a0 a3
   let p9:=fun hu=>k576 hu p8 a3
   let p10:=fun hu=>k578 hu p9 p0 a1 p6
   let p11:=fun hu=>k567 hu p7 p4 p10 p0
   let p12:=nn (fun hu=>k28 hu p9 p10)
   let p13:=fun hu=>k112 p12 hu
   let p14:=nn (fun hu=>k50 p13 hu p8)
   let p15:=fun hu=>k152 hu p14
   let p16:=fun hu=>k342 p12 hu
   let p17:=fun hu=>k247 a1 hu
   let p18:=nn (fun hu=>k91 p16 p17 hu)
   let p19:=fun hu=>k366 hu p18
   let p20:=nn (fun hu=>k31 hu p15 p19)
   let p21:=fun hu=>k270 p20 hu
   let p22:=fun hu=>k380 p4 hu
   let p23:=fun hu=>k326 hu a0
   let p24:=fun hu=>k564 hu p22 p19 p23
   let p25:=nn (fun hu=>k86 p21 p24 hu)
   let p26:=fun hu=>k173 hu p25
   let p27:=fun hu=>k419 hu p13 a3 p26
   let p28:=nn (fun hu=>k429 p2 p11 p27 p25 hu)
   let p29:=fun hu=>k288 hu p7
   let p30:=fun hu=>k229 p20 hu
   let p31:=nn (fun hu=>k67 p30 p22 hu)
   let p32:=fun hu=>k325 p31 hu
   let p33:=nn (fun hu=>k73 p29 hu p32)
   k187 p28 p33
  have k580:c 44 = 2 → c 47 ≠ 0 → c 39 ≠ 0 → c 28 ≠ 0 → c 2 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k325 a0 hu
   let p1:=nn (fun hu=>k73 a1 hu p0)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k412 hu a2 p2 a5
   let p4:=fun hu=>k102 hu a0
   let p5:=fun hu=>k420 hu a3 p2 p4
   k4 p3 a4 p5
  have k581:c 28 = 1 → c 3 ≠ 0 → c 32 ≠ 2 → c 55 ≠ 1 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k327 hu a0
   let p1:=nn (fun hu=>k43 a4 p0 hu)
   let p2:=fun hu=>k333 p1 hu
   let p3:=nn (fun hu=>k86 hu a3 p2)
   let p4:=fun hu=>k172 hu p3
   let p5:=nn (fun hu=>k52 p4 hu a2)
   let p6:=fun hu=>k244 p5 hu
   let p7:=fun hu=>k304 hu p3
   let p8:=fun hu=>k250 a0 hu
   let p9:=nn (fun hu=>k64 p7 p8 hu)
   let p10:=fun hu=>k204 hu p9
   let p11:=nn (fun hu=>k56 hu p6 p10)
   let p12:=fun hu=>k210 hu p11
   let p13:=fun hu=>k400 hu
   let p14:=fun hu=>k371 hu p5
   let p15:=nn (fun hu=>k7 a1 p14 hu)
   let p16:=fun hu=>k282 p15 hu
   k40 p12 p13 p16
  have k582:c 18 = 0 → c 18 ≠ 2 → c 37 = 1 → c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 hu a2
   let p1:=fun hu=>k579 hu a2 a3 a4
   let p2:=fun hu=>k112 a0 hu
   let p3:=fun hu=>k342 a0 hu
   let p4:=fun hu=>k247 a2 hu
   let p5:=nn (fun hu=>k91 p3 p4 hu)
   let p6:=fun hu=>k347 hu p5
   let p7:=nn (fun hu=>k12 a3 hu p6)
   let p8:=fun hu=>k380 p7 hu
   let p9:=fun hu=>k124 p7 hu
   let p10:=fun hu=>k461 a1 a4 hu
   let p11:=nn (fun hu=>k95 hu p9 p10)
   let p12:=fun hu=>k288 hu p11
   let p13:=fun hu=>k133 a0 hu
   let p14:=fun hu=>k59 a2 hu
   let p15:=fun hu=>k580 hu p12 p13 p1 p0 p14
   let p16:=nn (fun hu=>k67 hu p8 p15)
   let p17:=fun hu=>k229 hu p16
   let p18:=fun hu=>k366 hu p5
   let p19:=nn (fun hu=>k31 p17 hu p18)
   let p20:=fun hu=>k152 p19 hu
   let p21:=nn (fun hu=>k50 p2 p20 hu)
   let p22:=fun hu=>k390 p21 hu
   let p23:=fun hu=>k419 hu p2 a4 p22
   let p24:=fun hu=>k100 hu p16
   let p25:=fun hu=>k564 hu p8 p18 p24
   let p26:=fun hu=>k581 hu p23 p22 p25 p24
   let p27:=nn (fun hu=>k45 p1 p26 hu)
   let p28:=fun hu=>k99 hu p27
   let p29:=nn (fun hu=>k4 hu p0 p28)
   let p30:=fun hu=>k328 hu p27
   let p31:=nn (fun hu=>k43 p24 hu p30)
   let p32:=fun hu=>k217 hu p31
   k412 p29 p13 p32 p14
  have k583:c 44 = 0 → c 44 ≠ 1 → c 3 ≠ 0 → c 32 ≠ 2 → c 20 ≠ 2 → c 18 ≠ 2 → c 28 ≠ 0 → c 2 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k100 hu a0
   let p1:=fun hu=>k564 hu a1 a4 p0
   let p2:=fun hu=>k581 hu a2 a3 p1 p0
   let p3:=nn (fun hu=>k45 a6 p2 hu)
   let p4:=fun hu=>k99 hu p3
   let p5:=nn (fun hu=>k4 hu a7 p4)
   let p6:=fun hu=>k328 hu p3
   let p7:=nn (fun hu=>k43 p0 hu p6)
   let p8:=fun hu=>k217 hu p7
   let p9:=nn (fun hu=>k412 p5 hu p8 a8)
   let p10:=fun hu=>k323 a0 hu
   k537 p9 a5 p10 p8
  have k584:c 44 = 2 → c 18 ≠ 2 → c 28 ≠ 0 → c 2 ≠ 1 → c 37 ≠ 2 → c 8 ≠ 0 → c 61 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k381 hu a0
   let p1:=nn (fun hu=>k12 a5 hu p0)
   let p2:=fun hu=>k124 p1 hu
   let p3:=nn (fun hu=>k95 hu p2 a6)
   let p4:=fun hu=>k288 hu p3
   let p5:=nn (fun hu=>k580 a0 p4 hu a2 a3 a4)
   let p6:=fun hu=>k325 a0 hu
   let p7:=nn (fun hu=>k73 p4 hu p6)
   let p8:=fun hu=>k349 hu p7
   k415 p5 a1 p8
  have k585:c 44 ≠ 1 → c 44 ≠ 2 → c 3 ≠ 0 → c 32 ≠ 2 → c 20 ≠ 2 → c 18 ≠ 2 → c 28 ≠ 0 → c 2 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k67 hu a0 a1)
   k583 p0 a0 a2 a3 a4 a5 a6 a7 a8
  have k586:c 18 ≠ 2 → c 37 = 1 → c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k579 hu a1 a2 a3
   let p1:=fun hu=>k362 hu a1
   let p2:=fun hu=>k59 a1 hu
   let p3:=fun hu=>k461 a0 a3 hu
   let p4:=fun hu=>k584 hu a0 p0 p1 p2 a2 p3
   let p5:=fun hu=>k446 hu a0 a3
   let p6:=fun hu=>k582 hu a0 a1 a2 a3
   let p7:=nn (fun hu=>k28 p6 hu a0)
   let p8:=nn (fun hu=>k576 p7 hu a3)
   let p9:=fun hu=>k390 p8 hu
   let p10:=fun hu=>k419 hu p5 a3 p9
   let p11:=fun hu=>k153 hu p8
   let p12:=nn (fun hu=>k585 hu p4 p10 p9 p11 a0 p0 p1 p2)
   let p13:=fun hu=>k230 hu p12
   let p14:=nn (fun hu=>k31 hu p13 p11)
   let p15:=fun hu=>k364 p14 hu
   let p16:=fun hu=>k247 a1 hu
   let p17:=fun hu=>k380 hu p12
   let p18:=nn (fun hu=>k12 a2 p17 hu)
   let p19:=fun hu=>k347 p18 hu
   k91 p15 p16 p19
  have k587:c 37 = 1 → c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k579 hu a0 a1 a2
   let p1:=nn (fun hu=>k586 hu a0 a1 a2)
   let p2:=fun hu=>k29 hu p1
   let p3:=fun hu=>k135 p1 hu
   let p4:=fun hu=>k487 a2 hu
   let p5:=fun hu=>k511 hu p2 p3 p4
   let p6:=fun hu=>k247 a0 hu
   let p7:=fun hu=>k59 a0 hu
   let p8:=nn (fun hu=>k557 p1 p5 p6 p7 hu)
   let p9:=fun hu=>k6 p8 hu
   let p10:=fun hu=>k517 hu p0 p5 p9
   let p11:=fun hu=>k344 p1 hu
   let p12:=nn (fun hu=>k91 hu p6 p11)
   let p13:=fun hu=>k364 hu p12
   let p14:=fun hu=>k58 hu a0
   let p15:=fun hu=>k262 p8 hu
   let p16:=fun hu=>k555 hu p5 p9 p11 p3 p14 p15 a2
   let p17:=nn (fun hu=>k31 p13 p16 hu)
   let p18:=fun hu=>k231 p17 hu
   let p19:=nn (fun hu=>k515 p10 hu p0 p18 p16 p2 p3 p4)
   let p20:=fun hu=>k196 p19 hu
   let p21:=fun hu=>k510 p10 p0 hu p18 p16 p2 p3 a2
   let p22:=fun hu=>k400 hu
   let p23:=nn (fun hu=>k40 p21 p22 hu)
   let p24:=fun hu=>k330 p23 hu
   let p25:=nn (fun hu=>k70 hu p20 p24)
   let p26:=fun hu=>k391 hu p25
   let p27:=fun hu=>k250 hu p19
   let p28:=nn (fun hu=>k45 p0 p27 hu)
   let p29:=fun hu=>k312 hu p28
   let p30:=nn (fun hu=>k2 p26 hu p29)
   let p31:=fun hu=>k282 hu p23
   let p32:=nn (fun hu=>k509 hu p10 p18 p2 p3 p4)
   let p33:=nn (fun hu=>k534 p32 hu p16 p10)
   let p34:=fun hu=>k172 hu p33
   let p35:=fun hu=>k308 hu a0
   let p36:=fun hu=>k87 p33 hu
   let p37:=nn (fun hu=>k475 p8 p31 p34 p35 p36 p10 hu)
   let p38:=fun hu=>k360 hu p37
   let p39:=fun hu=>k314 p37 hu
   let p40:=nn (fun hu=>k505 p23 p38 p26 p39 hu)
   k163 p30 p40
  have k588:c 37 ≠ 0 → c 20 ≠ 1 → c 44 ≠ 2 → c 18 = 2 → c 28 ≠ 0 → c 37 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k29 hu a3
   let p1:=fun hu=>k135 a3 hu
   let p2:=fun hu=>k487 a6 hu
   let p3:=fun hu=>k511 hu p0 p1 p2
   let p4:=nn (fun hu=>k57 a0 a5 hu)
   let p5:=fun hu=>k363 hu p4
   let p6:=fun hu=>k517 hu a4 p3 p5
   let p7:=nn (fun hu=>k515 p6 hu a4 a2 a1 p0 p1 p2)
   let p8:=fun hu=>k196 p7 hu
   let p9:=fun hu=>k512 a4 hu a2 a1 p0 p4 a6
   let p10:=fun hu=>k400 hu
   let p11:=nn (fun hu=>k40 p9 p10 hu)
   let p12:=fun hu=>k330 p11 hu
   let p13:=nn (fun hu=>k70 hu p8 p12)
   let p14:=fun hu=>k391 hu p13
   let p15:=fun hu=>k250 hu p7
   let p16:=nn (fun hu=>k45 a4 p15 hu)
   let p17:=fun hu=>k312 hu p16
   let p18:=nn (fun hu=>k2 p14 hu p17)
   let p19:=nn (fun hu=>k509 hu p6 a2 p0 p1 p2)
   let p20:=nn (fun hu=>k534 p19 hu a1 p6)
   let p21:=fun hu=>k172 hu p20
   let p22:=fun hu=>k524 p4 hu a6
   let p23:=fun hu=>k87 p20 hu
   let p24:=fun hu=>k114 a3 hu
   let p25:=nn (fun hu=>k480 p21 p5 a0 p22 p23 p6 p24 a6 hu)
   let p26:=fun hu=>k360 hu p25
   let p27:=fun hu=>k314 p25 hu
   let p28:=nn (fun hu=>k505 p11 p26 p14 p27 hu)
   k163 p18 p28
  have k589:c 37 = 0 → c 58 ≠ 2 → c 8 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=nn (fun hu=>k91 p0 hu a1)
   let p2:=fun hu=>k346 hu p1
   let p3:=fun hu=>k307 hu a0
   let p4:=nn (fun hu=>k9 p3 a3 hu)
   let p5:=fun hu=>k144 p4 hu
   k12 a2 p2 p5
  have k590:c 18 = 2 → c 28 ≠ 0 → c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k344 a0 hu
   let p1:=fun hu=>k551 hu a3
   let p2:=fun hu=>k589 hu p0 a2 p1
   let p3:=fun hu=>k29 hu a0
   let p4:=fun hu=>k135 a0 hu
   let p5:=fun hu=>k487 a3 hu
   let p6:=fun hu=>k511 hu p3 p4 p5
   let p7:=fun hu=>k587 hu a2 a3
   let p8:=nn (fun hu=>k57 p2 p7 hu)
   let p9:=fun hu=>k363 hu p8
   let p10:=fun hu=>k309 hu p8
   let p11:=nn (fun hu=>k9 hu p1 p10)
   let p12:=fun hu=>k297 p11 hu
   let p13:=fun hu=>k555 hu p6 p9 p0 p4 p2 p12 a3
   let p14:=nn (fun hu=>k588 p2 p13 hu a0 a1 p7 a3)
   let p15:=fun hu=>k517 hu a1 p6 p9
   let p16:=nn (fun hu=>k526 p14 p3 p15 p6 hu p5)
   let p17:=fun hu=>k68 hu p14
   let p18:=fun hu=>k381 hu p14
   let p19:=fun hu=>k462 hu p13 p17 p18
   let p20:=nn (fun hu=>k91 p19 hu p0)
   k346 p16 p20
  have k591:c 44 = 2 → c 28 ≠ 0 → c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k381 hu a0
   let p1:=nn (fun hu=>k12 a2 hu p0)
   let p2:=fun hu=>k124 p1 hu
   let p3:=fun hu=>k487 a3 hu
   let p4:=nn (fun hu=>k95 hu p2 p3)
   let p5:=fun hu=>k288 hu p4
   let p6:=fun hu=>k325 a0 hu
   let p7:=nn (fun hu=>k73 p5 hu p6)
   let p8:=fun hu=>k187 hu p7
   let p9:=fun hu=>k373 hu p4
   let p10:=fun hu=>k587 hu a2 a3
   let p11:=fun hu=>k590 hu a1 a2 a3
   let p12:=fun hu=>k349 hu p7
   let p13:=fun hu=>k415 hu p11 p12
   let p14:=fun hu=>k346 p1 hu
   let p15:=fun hu=>k540 hu p13 p11 p14
   let p16:=nn (fun hu=>k57 hu p10 p15)
   let p17:=fun hu=>k307 hu p16
   let p18:=fun hu=>k551 hu a3
   let p19:=nn (fun hu=>k9 p17 p18 hu)
   let p20:=fun hu=>k122 p19 hu
   let p21:=nn (fun hu=>k79 p9 hu p20)
   let p22:=fun hu=>k422 p8 p21 a3 hu p13 p11 p15
   let p23:=nn (fun hu=>k580 a0 p5 p13 a1 hu p15)
   let p24:=nn (fun hu=>k413 p23 hu p18 p15)
   let p25:=fun hu=>k176 hu p24
   let p26:=fun hu=>k5 hu p23
   let p27:=fun hu=>k567 hu p4 p1 p11 p26
   let p28:=nn (fun hu=>k34 p25 p27 hu)
   let p29:=fun hu=>k269 hu p28
   let p30:=fun hu=>k444 hu p22 p29 p26 p8 p15 p20
   let p31:=fun hu=>k231 hu a0
   let p32:=fun hu=>k445 hu p30 p8 p31 p6
   let p33:=nn (fun hu=>k86 hu p32 p22)
   let p34:=fun hu=>k102 hu a0
   let p35:=fun hu=>k68 hu a0
   let p36:=nn (fun hu=>k459 p33 p34 p35 hu)
   let p37:=fun hu=>k152 p36 hu
   let p38:=fun hu=>k411 p24 hu p27
   let p39:=fun hu=>k162 hu p24
   let p40:=fun hu=>k98 p23 hu
   let p41:=nn (fun hu=>k45 a1 p40 hu)
   let p42:=fun hu=>k312 hu p41
   let p43:=nn (fun hu=>k2 p39 hu p42)
   let p44:=fun hu=>k392 p43 hu
   let p45:=nn (fun hu=>k70 hu p44 p38)
   let p46:=fun hu=>k329 hu p45
   let p47:=fun hu=>k400 hu
   let p48:=nn (fun hu=>k40 p46 p47 hu)
   let p49:=fun hu=>k282 hu p48
   k546 p33 p14 p37 p32 p20 p38 p49 p42 p34 a1 p10 a3
  have k592:c 20 = 1 → c 44 ≠ 2 → c 18 ≠ 2 → c 28 ≠ 0 → c 37 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k230 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a1)
   let p2:=fun hu=>k323 p1 hu
   let p3:=fun hu=>k100 hu p1
   let p4:=fun hu=>k446 hu a2 a5
   let p5:=fun hu=>k152 a0 hu
   let p6:=nn (fun hu=>k50 p4 p5 hu)
   let p7:=fun hu=>k390 p6 hu
   let p8:=fun hu=>k419 hu p4 a5 p7
   let p9:=fun hu=>k271 a0 hu
   let p10:=fun hu=>k581 hu p8 p7 p9 p3
   let p11:=nn (fun hu=>k45 a3 p10 hu)
   let p12:=fun hu=>k328 hu p11
   let p13:=nn (fun hu=>k43 p3 hu p12)
   let p14:=fun hu=>k217 hu p13
   let p15:=fun hu=>k537 hu a2 p2 p14
   let p16:=fun hu=>k365 a0 hu
   let p17:=fun hu=>k540 hu p15 a2 p16
   let p18:=nn (fun hu=>k57 hu a4 p17)
   let p19:=fun hu=>k246 p18 hu
   let p20:=fun hu=>k32 a0 hu
   let p21:=fun hu=>k551 hu a5
   let p22:=fun hu=>k461 a2 a5 hu
   let p23:=nn (fun hu=>k538 p19 p1 p16 p20 hu p21 a4 p22)
   let p24:=nn (fun hu=>k583 p1 p0 p8 p7 p20 a2 a3 hu p17)
   let p25:=fun hu=>k99 hu p11
   k548 p23 p24 p25 a3 a1 a4 a5
  have k593:c 58 = 2 → c 20 ≠ 1 → c 44 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k366 hu a0
   let p1:=nn (fun hu=>k31 hu a1 p0)
   let p2:=fun hu=>k229 p1 hu
   let p3:=fun hu=>k347 hu a0
   let p4:=nn (fun hu=>k12 a3 hu p3)
   let p5:=fun hu=>k380 p4 hu
   k67 p2 p5 a2
  have k594:c 18 = 1 → c 58 ≠ 2 → c 20 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 a0 hu
   let p1:=nn (fun hu=>k91 hu p0 a1)
   let p2:=fun hu=>k364 hu p1
   let p3:=nn (fun hu=>k576 a0 hu a3)
   let p4:=fun hu=>k153 hu p3
   k31 p2 a2 p4
  have k595:c 28 ≠ 0 → c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k591 hu a0 a1 a2
   let p1:=fun hu=>k590 hu a0 a1 a2
   let p2:=fun hu=>k587 hu a1 a2
   let p3:=fun hu=>k592 hu p0 p1 a0 p2 a2
   let p4:=fun hu=>k593 hu p3 p0 a1
   let p5:=fun hu=>k594 hu p4 p3 a2
   let p6:=fun hu=>k551 hu a2
   let p7:=fun hu=>k589 hu p4 a1 p6
   let p8:=nn (fun hu=>k57 p7 p2 hu)
   let p9:=fun hu=>k227 p8 hu
   let p10:=fun hu=>k487 a2 hu
   let p11:=fun hu=>k511 hu p5 p9 p10
   let p12:=fun hu=>k363 hu p8
   let p13:=fun hu=>k517 hu a0 p11 p12
   let p14:=nn (fun hu=>k28 hu p5 p1)
   let p15:=fun hu=>k342 p14 hu
   let p16:=nn (fun hu=>k91 p15 hu p4)
   let p17:=fun hu=>k346 hu p16
   let p18:=nn (fun hu=>k528 p5 hu p13 p11 p17 p10)
   let p19:=nn (fun hu=>k534 p18 hu p3 p13)
   let p20:=nn (fun hu=>k473 p19 hu a0 p13)
   let p21:=fun hu=>k196 p20 hu
   let p22:=fun hu=>k512 a0 hu p0 p3 p5 p8 a2
   let p23:=fun hu=>k400 hu
   let p24:=nn (fun hu=>k40 p22 p23 hu)
   let p25:=fun hu=>k330 p24 hu
   let p26:=nn (fun hu=>k70 hu p21 p25)
   let p27:=fun hu=>k391 hu p26
   let p28:=fun hu=>k250 hu p20
   let p29:=nn (fun hu=>k45 a0 p28 hu)
   let p30:=fun hu=>k312 hu p29
   let p31:=nn (fun hu=>k2 p27 hu p30)
   let p32:=fun hu=>k172 hu p19
   let p33:=fun hu=>k87 p19 hu
   let p34:=nn (fun hu=>k527 p18 hu p15 p17)
   let p35:=fun hu=>k153 p34 hu
   let p36:=nn (fun hu=>k480 p32 p12 p7 p6 p33 p13 p35 a2 hu)
   let p37:=fun hu=>k360 hu p36
   let p38:=fun hu=>k314 p36 hu
   let p39:=nn (fun hu=>k505 p24 p37 p27 p38 hu)
   k163 p31 p39
  have k596:c 31 ≠ 2 → c 31 ≠ 1 → c 29 ≠ 1 → c 28 = 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k50 hu a1 a0)
   let p1:=fun hu=>k388 p0 hu
   k562 a2 p1 a3 a0 a4
  have k597:c 58 = 2 → c 44 ≠ 2 → c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k344 hu a0
   let p1:=fun hu=>k446 hu p0 a3
   let p2:=nn (fun hu=>k593 a0 hu a1 a2)
   let p3:=fun hu=>k152 p2 hu
   let p4:=fun hu=>k347 hu a0
   let p5:=nn (fun hu=>k12 a2 hu p4)
   let p6:=nn (fun hu=>k595 hu a2 a3)
   let p7:=fun hu=>k572 p5 hu p6 a3
   k50 p1 p3 p7
  have k598:c 44 ≠ 2 → c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k595 hu a1 a2)
   let p1:=fun hu=>k310 hu p0
   let p2:=fun hu=>k551 hu a2
   let p3:=fun hu=>k597 hu a0 a1 a2
   let p4:=fun hu=>k589 hu p3 a1 p2
   let p5:=fun hu=>k587 hu a1 a2
   let p6:=nn (fun hu=>k57 p4 p5 hu)
   let p7:=fun hu=>k309 hu p6
   let p8:=nn (fun hu=>k9 hu p2 p7)
   let p9:=fun hu=>k297 p8 hu
   let p10:=fun hu=>k97 hu p0
   let p11:=fun hu=>k363 hu p6
   let p12:=nn (fun hu=>k4 p10 hu p11)
   let p13:=fun hu=>k263 p12 hu
   let p14:=nn (fun hu=>k48 p9 p13 hu)
   let p15:=fun hu=>k164 hu p14
   let p16:=nn (fun hu=>k2 p1 hu p15)
   let p17:=fun hu=>k178 hu p14
   let p18:=fun hu=>k253 p12 hu
   let p19:=fun hu=>k227 p6 hu
   let p20:=fun hu=>k555 hu p18 p11 p3 p19 p4 p9 a2
   let p21:=fun hu=>k507 p0 p17 hu a0 p20 p13 a2
   let p22:=fun hu=>k400 hu
   let p23:=nn (fun hu=>k40 p21 p22 hu)
   let p24:=fun hu=>k397 p23 hu
   let p25:=nn (fun hu=>k472 p16 p24 p9 p2 hu)
   let p26:=nn (fun hu=>k505 p23 p17 p1 hu p13)
   k314 p25 p26
  have k599:c 20 ≠ 1 → c 8 = 1 → c 55 ≠ 1 → c 8 ≠ 2 → c 27 ≠ 2 → c 44 ≠ 0 → c 28 = 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k124 a1 hu
   let p1:=fun hu=>k487 a7 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k462 hu a0 a5 a3
   let p4:=fun hu=>k346 a1 hu
   let p5:=nn (fun hu=>k91 p3 p4 hu)
   let p6:=fun hu=>k344 hu p5
   let p7:=fun hu=>k97 hu a6
   let p8:=fun hu=>k567 hu p2 a1 p6 p7
   let p9:=fun hu=>k249 a6 hu
   let p10:=fun hu=>k459 hu a4 a5 a0
   let p11:=nn (fun hu=>k86 p10 a2 hu)
   let p12:=fun hu=>k306 hu p11
   let p13:=nn (fun hu=>k64 p9 hu p12)
   let p14:=fun hu=>k173 hu p11
   let p15:=fun hu=>k427 hu a7 p14 p6
   let p16:=nn (fun hu=>k416 p13 hu p15 p14)
   let p17:=fun hu=>k288 hu p2
   k565 p8 p16 p17 a1 p6 a6
  have k600:c 8 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k595 hu a0 a1)
   let p1:=fun hu=>k97 hu p0
   let p2:=nn (fun hu=>k598 hu a0 a1)
   let p3:=fun hu=>k381 hu p2
   let p4:=nn (fun hu=>k12 a0 hu p3)
   let p5:=fun hu=>k572 p4 hu p0 a1
   let p6:=fun hu=>k69 hu p2
   let p7:=fun hu=>k231 hu p2
   let p8:=fun hu=>k326 hu p0
   let p9:=fun hu=>k564 hu p6 p7 p8
   let p10:=fun hu=>k102 hu p2
   let p11:=fun hu=>k68 hu p2
   let p12:=nn (fun hu=>k599 hu p4 p9 p3 p10 p11 p0 a1)
   let p13:=fun hu=>k152 p12 hu
   let p14:=nn (fun hu=>k596 p5 p13 hu p0 a1)
   let p15:=fun hu=>k263 hu p14
   let p16:=nn (fun hu=>k4 p1 p15 hu)
   let p17:=nn (fun hu=>k50 hu p13 p5)
   let p18:=nn (fun hu=>k446 p17 hu a1)
   let p19:=nn (fun hu=>k43 p8 hu p10)
   let p20:=fun hu=>k217 hu p19
   let p21:=fun hu=>k346 p4 hu
   let p22:=nn (fun hu=>k557 p18 p20 p21 hu p1)
   k363 p16 p22
  have k601:c 19 ≠ 2 → c 13 ≠ 2 → c 50 = 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k30 a3 hu a0)
   let p1:=fun hu=>k118 hu p0
   let p2:=nn (fun hu=>k20 hu p1 a1)
   let p3:=fun hu=>k107 p2 hu
   let p4:=fun hu=>k283 p2 hu
   let p5:=fun hu=>k295 hu a2
   let p6:=nn (fun hu=>k60 p4 p5 hu)
   let p7:=fun hu=>k384 hu p6
   let p8:=fun hu=>k490 hu p3 p7
   let p9:=fun hu=>k386 hu p0
   let p10:=fun hu=>k78 a2 hu
   let p11:=fun hu=>k433 hu p4 p10
   let p12:=nn (fun hu=>k15 hu p9 p11)
   let p13:=nn (fun hu=>k434 p12 hu a0)
   let p14:=fun hu=>k137 a2 hu
   let p15:=nn (fun hu=>k571 hu p8 p13 p7 p14)
   let p16:=fun hu=>k219 p15 hu
   let p17:=nn (fun hu=>k600 hu p16)
   let p18:=fun hu=>k398 hu
   let p19:=fun hu=>k193 p12 hu
   let p20:=fun hu=>k409 hu
   let p21:=nn (fun hu=>k82 p19 p20 hu)
   let p22:=fun hu=>k367 hu p21
   let p23:=nn (fun hu=>k74 p18 hu p22)
   let p24:=fun hu=>k228 p23 hu
   let p25:=fun hu=>k487 p16 hu
   let p26:=fun hu=>k514 hu p24 p25
   let p27:=fun hu=>k551 hu p16
   k574 p17 p26 p27 p25
  have k602:c 42 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k600 hu a0)
   let p1:=fun hu=>k551 hu a0
   let p2:=fun hu=>k487 a0 hu
   let p3:=nn (fun hu=>k574 p0 hu p1 p2)
   let p4:=fun hu=>k358 hu p3
   let p5:=fun hu=>k80 p3 hu
   let p6:=fun hu=>k563 p5 hu p2
   let p7:=nn (fun hu=>k34 p4 hu p6)
   let p8:=fun hu=>k177 p7 hu
   let p9:=fun hu=>k142 hu p0
   let p10:=nn (fun hu=>k9 p9 p1 hu)
   let p11:=fun hu=>k299 p10 hu
   let p12:=nn (fun hu=>k48 hu p8 p11)
   let p13:=fun hu=>k262 hu p12
   let p14:=fun hu=>k379 p0 hu
   let p15:=fun hu=>k400 hu
   let p16:=fun hu=>k398 hu
   let p17:=nn (fun hu=>k514 p3 hu p2)
   let p18:=fun hu=>k228 hu p17
   let p19:=nn (fun hu=>k74 p16 p18 hu)
   let p20:=fun hu=>k160 hu p19
   let p21:=nn (fun hu=>k40 hu p15 p20)
   let p22:=fun hu=>k13 p0 hu
   let p23:=nn (fun hu=>k532 p14 p6 p21 p13 hu p8 p22 a0)
   let p24:=fun hu=>k225 hu p23
   let p25:=fun hu=>k309 p10 hu
   let p26:=nn (fun hu=>k57 p24 hu p25)
   let p27:=fun hu=>k362 hu p26
   let p28:=nn (fun hu=>k4 p13 p27 hu)
   let p29:=nn (fun hu=>k531 p28 hu p6 p21 p8)
   let p30:=fun hu=>k249 p29 hu
   let p31:=fun hu=>k162 hu p12
   let p32:=fun hu=>k326 hu p29
   let p33:=fun hu=>k62 p23 hu
   let p34:=nn (fun hu=>k470 p28 p24 hu p33)
   let p35:=fun hu=>k217 p34 hu
   let p36:=nn (fun hu=>k43 p32 p35 hu)
   let p37:=fun hu=>k333 p36 hu
   let p38:=fun hu=>k90 p17 hu
   let p39:=nn (fun hu=>k503 p3 p30 p31 p37 p38 hu a0)
   let p40:=fun hu=>k102 p36 hu
   let p41:=nn (fun hu=>k67 p14 hu p40)
   k230 p39 p41
  have k603:c 6 = 1 → False :=fun a0=>
   let p0:=fun hu=>k219 a0 hu
   k602 p0
  have k604:c 62 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k499 hu a0)
   k603 p0
  have k605:c 9 = 2 → c 13 ≠ 2 → c 38 ≠ 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k384 a0 hu
   let p1:=nn (fun hu=>k60 hu a2 p0)
   let p2:=fun hu=>k283 hu p1
   let p3:=nn (fun hu=>k20 p2 hu a1)
   let p4:=fun hu=>k108 p3 hu
   let p5:=fun hu=>k278 a0 hu
   let p6:=nn (fun hu=>k84 hu p4 p5)
   let p7:=fun hu=>k174 hu p6
   let p8:=fun hu=>k403 hu
   let p9:=fun hu=>k258 p3 hu
   let p10:=nn (fun hu=>k26 a3 p9 hu)
   let p11:=fun hu=>k318 p10 hu
   k27 p7 p8 p11
  have k606:c 54 = 0 → c 13 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k20 p0 hu a1)
   let p2:=fun hu=>k258 p1 hu
   let p3:=fun hu=>k174 hu a0
   let p4:=fun hu=>k403 hu
   let p5:=nn (fun hu=>k27 p3 p4 hu)
   let p6:=fun hu=>k318 hu p5
   k26 a2 p2 p6
  have k607:c 13 ≠ 2 → c 50 = 1 → c 59 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k207 hu a2
   let p1:=fun hu=>k603 hu
   let p2:=fun hu=>k180 hu a2
   let p3:=fun hu=>k606 hu a0 p2
   let p4:=fun hu=>k295 hu a1
   let p5:=fun hu=>k605 hu a0 p4 p2
   let p6:=fun hu=>k490 hu p3 p5
   let p7:=fun hu=>k137 a1 hu
   let p8:=fun hu=>k571 p1 p6 hu p5 p7
   let p9:=fun hu=>k240 hu a2
   let p10:=nn (fun hu=>k601 hu a0 a1 p9)
   let p11:=fun hu=>k236 hu p10
   let p12:=nn (fun hu=>k25 p8 hu p11)
   let p13:=fun hu=>k184 hu p12
   let p14:=nn (fun hu=>k17 p0 p13 hu)
   let p15:=fun hu=>k604 hu
   let p16:=nn (fun hu=>k96 hu p7 p15)
   let p17:=fun hu=>k189 hu p16
   let p18:=nn (fun hu=>k14 p17 hu p5)
   let p19:=fun hu=>k128 p18 hu
   let p20:=nn (fun hu=>k75 p6 p19 hu)
   k200 p14 p20
  have k608:c 50 = 1 → c 59 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=fun hu=>k604 hu
   let p2:=nn (fun hu=>k96 hu p0 p1)
   let p3:=fun hu=>k189 hu p2
   let p4:=fun hu=>k409 hu
   let p5:=nn (fun hu=>k607 hu a0 a1)
   let p6:=fun hu=>k295 hu a0
   let p7:=fun hu=>k240 hu a1
   let p8:=nn (fun hu=>k570 p5 hu p6 p7)
   let p9:=fun hu=>k194 p8 hu
   let p10:=nn (fun hu=>k82 hu p4 p9)
   let p11:=fun hu=>k205 hu p10
   let p12:=fun hu=>k119 p5 hu
   let p13:=nn (fun hu=>k30 p7 hu p12)
   let p14:=fun hu=>k235 hu p13
   let p15:=nn (fun hu=>k25 p11 p14 hu)
   let p16:=fun hu=>k603 hu
   let p17:=fun hu=>k568 p15 hu p16
   let p18:=fun hu=>k109 p5 hu
   let p19:=fun hu=>k435 hu p17 p18
   let p20:=nn (fun hu=>k14 p3 p19 hu)
   let p21:=fun hu=>k207 hu a1
   let p22:=fun hu=>k185 hu p15
   let p23:=nn (fun hu=>k17 p21 hu p22)
   let p24:=fun hu=>k199 p23 hu
   let p25:=nn (fun hu=>k75 p17 p24 hu)
   k129 p20 p25
  have k609:c 49 ≠ 0 → c 19 = 1 → c 49 ≠ 2 → c 59 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu a3
   let p1:=fun hu=>k207 hu a3
   let p2:=nn (fun hu=>k75 a0 hu a2)
   let p3:=fun hu=>k199 hu p2
   let p4:=nn (fun hu=>k17 p1 p3 hu)
   let p5:=fun hu=>k608 hu a3
   let p6:=fun hu=>k386 hu a1
   let p7:=fun hu=>k235 hu a1
   let p8:=fun hu=>k185 p4 hu
   let p9:=nn (fun hu=>k25 hu p7 p8)
   let p10:=fun hu=>k205 p9 hu
   let p11:=fun hu=>k409 hu
   let p12:=nn (fun hu=>k82 p10 p11 hu)
   let p13:=fun hu=>k194 hu p12
   let p14:=nn (fun hu=>k15 hu p6 p13)
   let p15:=fun hu=>k260 p14 hu
   let p16:=fun hu=>k408 hu
   let p17:=nn (fun hu=>k66 p15 p16 hu)
   let p18:=fun hu=>k316 p17 hu
   let p19:=nn (fun hu=>k77 hu p5 p18)
   let p20:=fun hu=>k604 hu
   let p21:=fun hu=>k136 p19 hu
   let p22:=nn (fun hu=>k96 p21 hu p20)
   let p23:=fun hu=>k356 hu p22
   let p24:=nn (fun hu=>k569 p19 p0 hu p20 p23)
   let p25:=fun hu=>k72 p24 hu
   let p26:=nn (fun hu=>k494 p4 hu a0 p25)
   let p27:=fun hu=>k155 p26 hu
   let p28:=fun hu=>k319 p19 hu
   let p29:=fun hu=>k405 hu
   let p30:=nn (fun hu=>k83 p28 p29 hu)
   let p31:=fun hu=>k215 hu p30
   let p32:=nn (fun hu=>k24 hu p23 p31)
   let p33:=fun hu=>k321 p32 hu
   let p34:=fun hu=>k399 hu
   let p35:=nn (fun hu=>k94 p33 p34 hu)
   let p36:=fun hu=>k239 hu p35
   k41 p0 p27 p36
  have k610:c 19 = 1 → c 49 ≠ 2 → c 59 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k608 hu a2
   let p1:=fun hu=>k386 hu a0
   let p2:=fun hu=>k235 hu a0
   let p3:=nn (fun hu=>k609 hu a0 a1 a2)
   let p4:=fun hu=>k603 hu
   let p5:=fun hu=>k568 hu p3 p4
   let p6:=nn (fun hu=>k25 hu p2 p5)
   let p7:=fun hu=>k205 p6 hu
   let p8:=fun hu=>k409 hu
   let p9:=nn (fun hu=>k82 p7 p8 hu)
   let p10:=fun hu=>k194 hu p9
   let p11:=nn (fun hu=>k15 hu p1 p10)
   let p12:=fun hu=>k260 p11 hu
   let p13:=fun hu=>k408 hu
   let p14:=nn (fun hu=>k66 p12 p13 hu)
   let p15:=fun hu=>k316 p14 hu
   let p16:=nn (fun hu=>k77 hu p0 p15)
   let p17:=fun hu=>k291 hu a2
   let p18:=fun hu=>k139 hu p3
   let p19:=fun hu=>k604 hu
   let p20:=nn (fun hu=>k569 p16 p17 p18 p19 hu)
   let p21:=fun hu=>k136 p16 hu
   let p22:=nn (fun hu=>k96 p21 hu p19)
   k356 p20 p22
  have k611:c 9 = 2 → c 59 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k207 hu a1
   let p1:=fun hu=>k608 hu a1
   let p2:=fun hu=>k240 hu a1
   let p3:=fun hu=>k129 a0 hu
   let p4:=fun hu=>k610 hu p3 a1
   let p5:=nn (fun hu=>k30 p2 p4 hu)
   let p6:=fun hu=>k119 hu p5
   let p7:=fun hu=>k180 hu a1
   let p8:=nn (fun hu=>k605 a0 p6 hu p7)
   let p9:=fun hu=>k158 hu p8
   let p10:=fun hu=>k387 hu p5
   let p11:=nn (fun hu=>k15 hu p9 p10)
   let p12:=fun hu=>k260 p11 hu
   let p13:=fun hu=>k408 hu
   let p14:=nn (fun hu=>k66 p12 p13 hu)
   let p15:=fun hu=>k316 p14 hu
   let p16:=nn (fun hu=>k77 hu p1 p15)
   let p17:=fun hu=>k291 hu a1
   let p18:=fun hu=>k191 a0 hu
   let p19:=fun hu=>k136 p16 hu
   let p20:=nn (fun hu=>k96 p19 hu p18)
   let p21:=fun hu=>k356 hu p20
   let p22:=nn (fun hu=>k569 p16 p17 hu p18 p21)
   let p23:=fun hu=>k139 p22 hu
   let p24:=nn (fun hu=>k75 p23 hu p3)
   let p25:=fun hu=>k199 hu p24
   let p26:=nn (fun hu=>k17 p0 p25 hu)
   let p27:=fun hu=>k319 p16 hu
   let p28:=fun hu=>k405 hu
   let p29:=nn (fun hu=>k83 p27 p28 hu)
   let p30:=fun hu=>k215 hu p29
   let p31:=nn (fun hu=>k24 hu p21 p30)
   let p32:=fun hu=>k321 p31 hu
   let p33:=fun hu=>k399 hu
   let p34:=nn (fun hu=>k94 p32 p33 hu)
   let p35:=fun hu=>k239 hu p34
   let p36:=nn (fun hu=>k41 p17 hu p35)
   let p37:=fun hu=>k155 hu p36
   let p38:=fun hu=>k72 p22 hu
   k494 p26 p37 p23 p38
  have k612:c 50 = 0 → c 11 = 2 → c 14 ≠ 1 → c 49 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k604 hu
   let p1:=nn (fun hu=>k569 a0 a4 hu p0 a2)
   let p2:=fun hu=>k72 p1 hu
   let p3:=nn (fun hu=>k494 a1 hu a3 p2)
   let p4:=fun hu=>k155 p3 hu
   let p5:=fun hu=>k319 a0 hu
   let p6:=fun hu=>k405 hu
   let p7:=nn (fun hu=>k83 p5 p6 hu)
   let p8:=fun hu=>k215 hu p7
   let p9:=nn (fun hu=>k24 hu a2 p8)
   let p10:=fun hu=>k321 p9 hu
   let p11:=fun hu=>k399 hu
   let p12:=nn (fun hu=>k94 p10 p11 hu)
   let p13:=fun hu=>k239 hu p12
   k41 a4 p4 p13
  have k613:c 49 ≠ 2 → c 62 = 1 → c 49 ≠ 0 → c 59 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k408 hu
   let p1:=fun hu=>k207 hu a3
   let p2:=nn (fun hu=>k75 a2 hu a0)
   let p3:=fun hu=>k199 hu p2
   let p4:=nn (fun hu=>k17 p1 p3 hu)
   let p5:=fun hu=>k356 hu a1
   let p6:=fun hu=>k291 hu a3
   let p7:=fun hu=>k612 hu p4 p5 a2 p6
   let p8:=fun hu=>k137 hu a1
   let p9:=nn (fun hu=>k77 p7 p8 hu)
   let p10:=fun hu=>k316 hu p9
   let p11:=nn (fun hu=>k66 hu p0 p10)
   let p12:=fun hu=>k260 hu p11
   let p13:=fun hu=>k128 hu p2
   let p14:=fun hu=>k611 hu a3
   let p15:=nn (fun hu=>k14 hu p13 p14)
   let p16:=fun hu=>k382 p15 hu
   let p17:=fun hu=>k296 hu p9
   let p18:=nn (fun hu=>k60 p16 hu p17)
   let p19:=fun hu=>k158 hu p18
   let p20:=fun hu=>k240 hu a3
   let p21:=fun hu=>k610 hu a0 a3
   let p22:=nn (fun hu=>k30 p20 p21 hu)
   let p23:=fun hu=>k387 hu p22
   k15 p12 p19 p23
  have k614:c 62 = 1 → c 49 ≠ 0 → c 59 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k603 hu
   let p1:=nn (fun hu=>k613 hu a0 a1 a2)
   let p2:=fun hu=>k200 hu p1
   let p3:=fun hu=>k430 hu a1 p0 p2
   let p4:=fun hu=>k207 hu a2
   let p5:=nn (fun hu=>k17 p4 hu p2)
   let p6:=fun hu=>k184 p5 hu
   let p7:=nn (fun hu=>k25 p3 p6 hu)
   let p8:=fun hu=>k236 p7 hu
   let p9:=fun hu=>k434 hu p3 p8
   let p10:=fun hu=>k240 hu a2
   let p11:=nn (fun hu=>k30 p10 hu p8)
   let p12:=fun hu=>k386 hu p11
   let p13:=nn (fun hu=>k15 p9 p12 hu)
   let p14:=fun hu=>k190 hu a0
   let p15:=fun hu=>k611 hu a2
   let p16:=nn (fun hu=>k14 hu p14 p15)
   let p17:=fun hu=>k382 p16 hu
   let p18:=fun hu=>k356 hu a0
   let p19:=fun hu=>k166 hu a0
   let p20:=fun hu=>k141 hu p1
   let p21:=nn (fun hu=>k71 hu p19 p20)
   let p22:=fun hu=>k265 hu p21
   let p23:=fun hu=>k223 p5 hu
   let p24:=nn (fun hu=>k39 p22 p23 hu)
   let p25:=fun hu=>k132 hu p24
   let p26:=nn (fun hu=>k24 hu p18 p25)
   let p27:=fun hu=>k214 p26 hu
   let p28:=fun hu=>k405 hu
   let p29:=nn (fun hu=>k83 p27 p28 hu)
   let p30:=fun hu=>k320 hu p29
   k433 p13 p17 p30
  have k615:c 49 ≠ 0 → c 59 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k603 hu
   let p1:=fun hu=>k611 hu a1
   let p2:=fun hu=>k614 hu a0 a1
   let p3:=fun hu=>k571 p0 a0 hu p1 p2
   let p4:=fun hu=>k207 hu a1
   let p5:=fun hu=>k604 hu
   let p6:=nn (fun hu=>k96 hu p2 p5)
   let p7:=fun hu=>k189 hu p6
   let p8:=nn (fun hu=>k14 p7 hu p1)
   let p9:=fun hu=>k128 p8 hu
   let p10:=nn (fun hu=>k75 a0 p9 hu)
   let p11:=fun hu=>k200 hu p10
   let p12:=nn (fun hu=>k17 p4 hu p11)
   let p13:=fun hu=>k184 p12 hu
   let p14:=nn (fun hu=>k25 p3 p13 hu)
   let p15:=fun hu=>k240 hu a1
   let p16:=fun hu=>k383 p8 hu
   let p17:=fun hu=>k136 hu p6
   let p18:=fun hu=>k608 hu a1
   let p19:=nn (fun hu=>k77 p17 p18 hu)
   let p20:=fun hu=>k296 hu p19
   let p21:=nn (fun hu=>k60 hu p16 p20)
   let p22:=fun hu=>k283 hu p21
   let p23:=nn (fun hu=>k435 p8 a0 hu)
   let p24:=fun hu=>k109 hu p23
   let p25:=nn (fun hu=>k20 p22 hu p24)
   let p26:=fun hu=>k118 p25 hu
   let p27:=nn (fun hu=>k30 p15 p26 hu)
   k236 p14 p27
  have k616:c 59 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k615 hu a0)
   let p1:=fun hu=>k611 hu a0
   let p2:=nn (fun hu=>k490 p0 hu p1)
   let p3:=fun hu=>k180 hu a0
   let p4:=nn (fun hu=>k606 p2 hu p3)
   let p5:=fun hu=>k240 hu a0
   let p6:=fun hu=>k76 p0 hu
   let p7:=fun hu=>k610 hu p6 a0
   let p8:=nn (fun hu=>k30 p5 p7 hu)
   k119 p4 p8
  have k617:c 11 = 1 → c 10 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k184 a0 hu
   let p1:=nn (fun hu=>k25 hu p0 a2)
   let p2:=fun hu=>k234 p1 hu
   let p3:=fun hu=>k616 hu
   let p4:=fun hu=>k208 a0 hu
   let p5:=nn (fun hu=>k93 p3 p4 hu)
   let p6:=fun hu=>k242 hu p5
   let p7:=nn (fun hu=>k30 p2 hu p6)
   let p8:=fun hu=>k386 hu p7
   let p9:=fun hu=>k205 p1 hu
   let p10:=fun hu=>k409 hu
   let p11:=nn (fun hu=>k82 p9 p10 hu)
   let p12:=fun hu=>k194 hu p11
   k15 a1 p8 p12
  have k618:c 26 ≠ 2 → c 59 = 1 → c 14 ≠ 0 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k488 a1 hu a3 a0)
   let p1:=fun hu=>k131 hu p0
   let p2:=nn (fun hu=>k24 a2 p1 hu)
   let p3:=fun hu=>k292 hu a1
   let p4:=nn (fun hu=>k41 hu p3 a0)
   let p5:=fun hu=>k238 p4 hu
   let p6:=fun hu=>k399 hu
   let p7:=nn (fun hu=>k94 p5 p6 hu)
   k322 p2 p7
  have k619:c 10 ≠ 0 → c 14 ≠ 0 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k402 hu
   let p1:=fun hu=>k616 hu
   let p2:=fun hu=>k198 hu a2
   let p3:=fun hu=>k603 hu
   let p4:=fun hu=>k568 hu a2 p3
   let p5:=fun hu=>k617 hu a0 p4
   let p6:=nn (fun hu=>k17 p2 p5 hu)
   let p7:=fun hu=>k209 p6 hu
   let p8:=nn (fun hu=>k93 p1 hu p7)
   let p9:=nn (fun hu=>k618 hu p8 a1 p2)
   let p10:=fun hu=>k369 p9 hu
   let p11:=nn (fun hu=>k49 hu p0 p10)
   let p12:=fun hu=>k273 hu p11
   let p13:=fun hu=>k181 hu p8
   let p14:=nn (fun hu=>k26 p12 p13 hu)
   let p15:=fun hu=>k259 hu p14
   let p16:=fun hu=>k606 hu p15 p12
   let p17:=nn (fun hu=>k490 a2 p16 hu)
   let p18:=nn (fun hu=>k605 p17 p15 hu p12)
   let p19:=fun hu=>k158 hu p18
   let p20:=nn (fun hu=>k15 a0 p19 hu)
   let p21:=fun hu=>k105 hu a2
   let p22:=fun hu=>k401 hu
   let p23:=nn (fun hu=>k38 p21 p22 hu)
   let p24:=fun hu=>k341 p23 hu
   let p25:=nn (fun hu=>k84 p16 hu p24)
   let p26:=fun hu=>k108 hu p25
   let p27:=nn (fun hu=>k20 hu p26 p15)
   let p28:=fun hu=>k117 p27 hu
   let p29:=fun hu=>k241 hu p8
   let p30:=nn (fun hu=>k30 p28 p29 hu)
   k387 p20 p30
  have k620:c 62 = 0 → c 49 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k616 hu
   let p1:=fun hu=>k355 hu a0
   let p2:=nn (fun hu=>k619 hu p1 a1)
   let p3:=fun hu=>k16 p2 hu
   let p4:=fun hu=>k136 hu a0
   let p5:=fun hu=>k260 p2 hu
   let p6:=fun hu=>k408 hu
   let p7:=nn (fun hu=>k66 p5 p6 hu)
   let p8:=fun hu=>k316 p7 hu
   let p9:=nn (fun hu=>k77 p4 hu p8)
   let p10:=fun hu=>k295 hu p9
   let p11:=fun hu=>k385 p2 hu
   let p12:=fun hu=>k570 hu p3 p10 p11
   let p13:=nn (fun hu=>k601 hu p12 p9 p11)
   let p14:=fun hu=>k242 p13 hu
   let p15:=nn (fun hu=>k93 p0 hu p14)
   let p16:=fun hu=>k198 hu a1
   let p17:=nn (fun hu=>k618 hu p15 p1 p16)
   let p18:=fun hu=>k157 p2 hu
   let p19:=nn (fun hu=>k60 p18 p10 hu)
   let p20:=fun hu=>k384 hu p19
   let p21:=nn (fun hu=>k490 a1 hu p20)
   let p22:=nn (fun hu=>k606 p21 p12 hu)
   let p23:=fun hu=>k273 p22 hu
   let p24:=fun hu=>k402 hu
   let p25:=nn (fun hu=>k49 p23 p24 hu)
   k369 p17 p25
  have k621:c 14 ≠ 0 → c 59 = 1 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k619 hu a0 a2)
   let p1:=fun hu=>k260 p0 hu
   let p2:=fun hu=>k408 hu
   let p3:=nn (fun hu=>k66 p1 p2 hu)
   let p4:=fun hu=>k198 hu a2
   let p5:=nn (fun hu=>k618 hu a1 a0 p4)
   let p6:=fun hu=>k42 hu p5
   let p7:=fun hu=>k139 hu a2
   let p8:=fun hu=>k604 hu
   let p9:=fun hu=>k620 hu a2
   let p10:=nn (fun hu=>k96 p9 hu p8)
   let p11:=fun hu=>k356 hu p10
   let p12:=fun hu=>k569 hu p6 p7 p8 p11
   let p13:=fun hu=>k137 hu p10
   let p14:=nn (fun hu=>k77 p12 p13 hu)
   k316 p3 p14
  have k622:c 59 = 1 → c 49 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k620 hu a1
   let p1:=fun hu=>k604 hu
   let p2:=nn (fun hu=>k96 p0 hu p1)
   let p3:=fun hu=>k137 hu p2
   let p4:=nn (fun hu=>k621 hu a0 a1)
   let p5:=fun hu=>k214 p4 hu
   let p6:=fun hu=>k405 hu
   let p7:=nn (fun hu=>k83 p5 p6 hu)
   let p8:=fun hu=>k320 hu p7
   let p9:=nn (fun hu=>k77 hu p3 p8)
   let p10:=fun hu=>k294 hu p9
   let p11:=fun hu=>k127 hu a1
   let p12:=fun hu=>k190 hu p2
   let p13:=nn (fun hu=>k14 p11 p12 hu)
   let p14:=fun hu=>k384 p13 hu
   let p15:=nn (fun hu=>k60 p10 hu p14)
   let p16:=fun hu=>k158 hu p15
   let p17:=fun hu=>k433 hu p10 p8
   let p18:=nn (fun hu=>k15 hu p16 p17)
   let p19:=fun hu=>k385 p18 hu
   let p20:=fun hu=>k241 hu a0
   let p21:=fun hu=>k321 p4 hu
   let p22:=fun hu=>k399 hu
   let p23:=nn (fun hu=>k94 p21 p22 hu)
   let p24:=fun hu=>k239 hu p23
   let p25:=nn (fun hu=>k493 a0 hu p24)
   let p26:=fun hu=>k257 hu p25
   let p27:=fun hu=>k284 hu p15
   let p28:=nn (fun hu=>k20 p26 p27 hu)
   let p29:=fun hu=>k119 p28 hu
   k30 p19 p20 p29
  have k623:c 49 = 0 → False :=fun a0=>
   let p0:=fun hu=>k198 hu a0
   let p1:=fun hu=>k616 hu
   let p2:=fun hu=>k622 hu a0
   let p3:=nn (fun hu=>k93 p1 p2 hu)
   let p4:=fun hu=>k209 hu p3
   let p5:=nn (fun hu=>k17 p0 hu p4)
   let p6:=fun hu=>k603 hu
   let p7:=fun hu=>k568 hu a0 p6
   let p8:=nn (fun hu=>k617 p5 hu p7)
   let p9:=fun hu=>k260 p8 hu
   let p10:=fun hu=>k408 hu
   let p11:=nn (fun hu=>k66 p9 p10 hu)
   let p12:=fun hu=>k223 p5 hu
   let p13:=fun hu=>k139 hu a0
   let p14:=fun hu=>k620 hu a0
   let p15:=fun hu=>k604 hu
   let p16:=nn (fun hu=>k96 p14 hu p15)
   let p17:=fun hu=>k166 hu p16
   let p18:=nn (fun hu=>k71 p13 p17 hu)
   let p19:=fun hu=>k267 hu p18
   let p20:=nn (fun hu=>k39 hu p12 p19)
   let p21:=fun hu=>k154 p20 hu
   let p22:=fun hu=>k356 hu p16
   let p23:=fun hu=>k569 hu p21 p13 p15 p22
   let p24:=fun hu=>k137 hu p16
   let p25:=nn (fun hu=>k77 p23 p24 hu)
   k316 p11 p25
  have k624:c 50 = 0 → c 14 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k136 a0 hu
   let p1:=fun hu=>k604 hu
   let p2:=nn (fun hu=>k96 p0 hu p1)
   let p3:=fun hu=>k356 hu p2
   let p4:=fun hu=>k319 a0 hu
   let p5:=fun hu=>k405 hu
   let p6:=nn (fun hu=>k83 p4 p5 hu)
   let p7:=fun hu=>k215 hu p6
   k24 a1 p3 p7
  have k625:c 24 = 1 → c 14 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=nn (fun hu=>k41 hu p0 a2)
   let p2:=fun hu=>k238 p1 hu
   let p3:=fun hu=>k399 hu
   let p4:=fun hu=>k131 hu a0
   let p5:=nn (fun hu=>k24 a1 p4 hu)
   let p6:=fun hu=>k322 p5 hu
   k94 p2 p3 p6
  have k626:c 9 = 1 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k383 a0 hu
   let p1:=fun hu=>k623 hu
   let p2:=nn (fun hu=>k435 a0 p1 hu)
   let p3:=fun hu=>k603 hu
   let p4:=nn (fun hu=>k431 p2 p3 a1 hu)
   let p5:=fun hu=>k296 hu p4
   let p6:=nn (fun hu=>k60 hu p0 p5)
   let p7:=fun hu=>k283 hu p6
   let p8:=fun hu=>k403 hu
   let p9:=fun hu=>k175 hu p2
   let p10:=nn (fun hu=>k27 hu p8 p9)
   let p11:=fun hu=>k317 hu p10
   let p12:=fun hu=>k182 hu a1
   let p13:=nn (fun hu=>k26 p11 hu p12)
   let p14:=fun hu=>k258 hu p13
   let p15:=fun hu=>k109 hu p2
   k20 p7 p14 p15
  have k627:c 49 = 1 → c 24 ≠ 1 → c 14 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 hu a0
   let p1:=fun hu=>k199 hu a0
   let p2:=nn (fun hu=>k17 hu p1 a3)
   let p3:=fun hu=>k222 p2 hu
   let p4:=nn (fun hu=>k39 p3 a1 hu)
   let p5:=fun hu=>k267 p4 hu
   let p6:=nn (fun hu=>k71 hu p0 p5)
   let p7:=fun hu=>k165 p6 hu
   let p8:=fun hu=>k132 hu p4
   let p9:=nn (fun hu=>k24 a2 hu p8)
   let p10:=fun hu=>k356 p9 hu
   let p11:=fun hu=>k604 hu
   k96 p7 p10 p11
  have k628:c 14 ≠ 0 → c 59 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k626 hu a1
   let p1:=fun hu=>k623 hu
   let p2:=fun hu=>k293 hu a1
   let p3:=fun hu=>k625 hu a0 p2
   let p4:=fun hu=>k209 hu a1
   let p5:=fun hu=>k627 hu p3 a0 p4
   let p6:=nn (fun hu=>k75 p1 p5 hu)
   let p7:=fun hu=>k129 hu p6
   let p8:=nn (fun hu=>k14 hu p0 p7)
   let p9:=fun hu=>k189 p8 hu
   let p10:=fun hu=>k604 hu
   let p11:=nn (fun hu=>k96 p9 hu p10)
   let p12:=fun hu=>k166 hu p11
   let p13:=fun hu=>k141 hu p6
   let p14:=nn (fun hu=>k71 hu p12 p13)
   let p15:=fun hu=>k265 hu p14
   let p16:=fun hu=>k356 hu p11
   let p17:=nn (fun hu=>k24 a0 p16 hu)
   let p18:=fun hu=>k132 p17 hu
   k39 p15 p3 p18
  have k629:c 59 = 2 → False :=fun a0=>
   let p0:=fun hu=>k626 hu a0
   let p1:=nn (fun hu=>k628 hu a0)
   let p2:=fun hu=>k355 p1 hu
   let p3:=fun hu=>k604 hu
   let p4:=nn (fun hu=>k96 p2 hu p3)
   let p5:=fun hu=>k137 hu p4
   let p6:=fun hu=>k214 p1 hu
   let p7:=fun hu=>k405 hu
   let p8:=nn (fun hu=>k83 p6 p7 hu)
   let p9:=fun hu=>k320 hu p8
   let p10:=nn (fun hu=>k77 hu p5 p9)
   let p11:=fun hu=>k294 hu p10
   let p12:=fun hu=>k623 hu
   let p13:=fun hu=>k603 hu
   let p14:=fun hu=>k209 hu a0
   let p15:=fun hu=>k430 hu p12 p13 p14
   let p16:=fun hu=>k242 hu a0
   let p17:=fun hu=>k434 hu p15 p16
   let p18:=fun hu=>k433 hu p11 p9
   let p19:=nn (fun hu=>k15 p17 hu p18)
   let p20:=fun hu=>k158 p19 hu
   let p21:=nn (fun hu=>k60 p11 p20 hu)
   let p22:=fun hu=>k384 hu p21
   let p23:=nn (fun hu=>k14 hu p0 p22)
   let p24:=nn (fun hu=>k432 p19 p11 hu p16)
   let p25:=fun hu=>k108 p24 hu
   let p26:=fun hu=>k431 hu p13 a0 p9
   let p27:=nn (fun hu=>k84 hu p25 p26)
   k276 p23 p27
  have k630:c 59 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k616 hu
   let p1:=fun hu=>k629 hu
   k93 p0 a0 p1
  have k631:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k181 a0 hu
   k630 p0
  have k632:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k208 a0 hu
   k630 p0
  have k633:c 19 = 1 → False :=fun a0=>
   let p0:=fun hu=>k241 a0 hu
   k630 p0
  have k634:c 26 = 1 → False :=fun a0=>
   let p0:=fun hu=>k292 a0 hu
   k630 p0
  have k635:c 13 ≠ 1 → c 15 ≠ 0 → c 14 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k630 hu)
   let p1:=fun hu=>k321 a2 hu
   let p2:=fun hu=>k399 hu
   let p3:=nn (fun hu=>k94 p1 p2 hu)
   let p4:=fun hu=>k239 hu p3
   let p5:=nn (fun hu=>k493 p0 hu p4)
   let p6:=fun hu=>k257 hu p5
   let p7:=nn (fun hu=>k20 p6 a0 hu)
   let p8:=fun hu=>k119 p7 hu
   let p9:=fun hu=>k434 hu a1 p8
   let p10:=fun hu=>k355 a2 hu
   let p11:=fun hu=>k604 hu
   let p12:=nn (fun hu=>k96 p10 hu p11)
   let p13:=fun hu=>k137 hu p12
   let p14:=fun hu=>k214 a2 hu
   let p15:=fun hu=>k405 hu
   let p16:=nn (fun hu=>k83 p14 p15 hu)
   let p17:=fun hu=>k320 hu p16
   let p18:=nn (fun hu=>k77 hu p13 p17)
   let p19:=fun hu=>k294 hu p18
   let p20:=fun hu=>k432 hu p19 a0 p8
   let p21:=fun hu=>k433 hu p19 p17
   k15 p9 p20 p21
  have k636:c 13 = 1 → c 14 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k355 a1 hu
   let p1:=fun hu=>k604 hu
   let p2:=nn (fun hu=>k96 p0 hu p1)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k137 hu p2
   let p5:=fun hu=>k214 a1 hu
   let p6:=fun hu=>k405 hu
   let p7:=nn (fun hu=>k83 p5 p6 hu)
   let p8:=fun hu=>k320 hu p7
   let p9:=nn (fun hu=>k77 hu p4 p8)
   let p10:=fun hu=>k294 hu p9
   let p11:=fun hu=>k284 a0 hu
   let p12:=nn (fun hu=>k60 p10 p11 hu)
   let p13:=fun hu=>k384 hu p12
   let p14:=nn (fun hu=>k14 hu p3 p13)
   let p15:=fun hu=>k108 a0 hu
   let p16:=nn (fun hu=>k630 hu)
   let p17:=fun hu=>k321 a1 hu
   let p18:=fun hu=>k399 hu
   let p19:=nn (fun hu=>k94 p17 p18 hu)
   let p20:=fun hu=>k239 hu p19
   let p21:=nn (fun hu=>k493 p16 hu p20)
   let p22:=fun hu=>k317 p21 hu
   let p23:=fun hu=>k403 hu
   let p24:=nn (fun hu=>k27 p22 p23 hu)
   let p25:=fun hu=>k175 p24 hu
   let p26:=nn (fun hu=>k84 hu p15 p25)
   k276 p14 p26
  have k637:c 14 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k630 hu)
   let p1:=fun hu=>k321 a0 hu
   let p2:=fun hu=>k399 hu
   let p3:=nn (fun hu=>k94 p1 p2 hu)
   let p4:=fun hu=>k239 hu p3
   let p5:=nn (fun hu=>k493 p0 hu p4)
   let p6:=fun hu=>k257 hu p5
   let p7:=fun hu=>k636 hu a0
   let p8:=nn (fun hu=>k20 p6 p7 hu)
   let p9:=nn (fun hu=>k635 p7 hu a0)
   let p10:=fun hu=>k234 p9 hu
   let p11:=fun hu=>k633 hu
   let p12:=nn (fun hu=>k30 p10 p11 hu)
   k119 p8 p12
  have k638:c 50 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k624 a0 hu)
   k637 p0
  have k639:c 38 = 1 → c 9 ≠ 2 → c 54 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k383 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a1)
   let p2:=fun hu=>k276 p1 hu
   let p3:=nn (fun hu=>k84 p2 a2 hu)
   let p4:=fun hu=>k109 hu p3
   let p5:=nn (fun hu=>k20 hu a3 p4)
   let p6:=fun hu=>k117 p5 hu
   let p7:=fun hu=>k633 hu
   let p8:=fun hu=>k408 hu
   let p9:=fun hu=>k638 hu
   let p10:=fun hu=>k295 a0 hu
   let p11:=nn (fun hu=>k77 p9 p10 hu)
   let p12:=fun hu=>k316 hu p11
   let p13:=nn (fun hu=>k66 hu p8 p12)
   let p14:=fun hu=>k260 hu p13
   let p15:=fun hu=>k158 hu a0
   let p16:=nn (fun hu=>k15 p14 p15 hu)
   let p17:=fun hu=>k387 p16 hu
   k30 p6 p7 p17
  have k640:c 9 ≠ 2 → c 54 ≠ 1 → c 13 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k632 hu
   let p1:=fun hu=>k623 hu
   let p2:=fun hu=>k638 hu
   let p3:=fun hu=>k639 hu a0 a1 a2
   let p4:=nn (fun hu=>k60 a3 p3 hu)
   let p5:=fun hu=>k296 p4 hu
   let p6:=nn (fun hu=>k77 p2 hu p5)
   let p7:=fun hu=>k137 p6 hu
   let p8:=fun hu=>k604 hu
   let p9:=nn (fun hu=>k96 hu p7 p8)
   let p10:=fun hu=>k189 hu p9
   let p11:=nn (fun hu=>k14 p10 hu a0)
   let p12:=fun hu=>k128 p11 hu
   let p13:=nn (fun hu=>k75 p1 p12 hu)
   let p14:=fun hu=>k200 hu p13
   let p15:=nn (fun hu=>k17 hu p0 p14)
   let p16:=fun hu=>k222 p15 hu
   let p17:=fun hu=>k165 hu p9
   let p18:=fun hu=>k141 hu p13
   let p19:=nn (fun hu=>k71 p17 hu p18)
   let p20:=fun hu=>k266 hu p19
   let p21:=nn (fun hu=>k630 hu)
   let p22:=fun hu=>k285 hu p4
   let p23:=nn (fun hu=>k20 hu a2 p22)
   let p24:=fun hu=>k257 p23 hu
   let p25:=nn (fun hu=>k493 p21 p24 hu)
   let p26:=fun hu=>k156 hu p25
   k39 p16 p20 p26
  have k641:c 54 ≠ 1 → c 13 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k631 hu
   let p1:=nn (fun hu=>k640 hu a0 a1 a2)
   let p2:=fun hu=>k278 p1 hu
   let p3:=nn (fun hu=>k84 hu a0 p2)
   let p4:=fun hu=>k107 hu p3
   let p5:=nn (fun hu=>k20 p4 a1 hu)
   let p6:=fun hu=>k259 p5 hu
   let p7:=nn (fun hu=>k26 hu p0 p6)
   let p8:=fun hu=>k273 p7 hu
   let p9:=fun hu=>k402 hu
   let p10:=nn (fun hu=>k49 p8 p9 hu)
   let p11:=fun hu=>k369 hu p10
   let p12:=nn (fun hu=>k630 hu)
   let p13:=fun hu=>k637 hu
   let p14:=nn (fun hu=>k618 p11 p12 p13 hu)
   let p15:=fun hu=>k623 hu
   let p16:=fun hu=>k129 p1 hu
   let p17:=nn (fun hu=>k75 p15 hu p16)
   let p18:=fun hu=>k625 hu p13 p11
   let p19:=nn (fun hu=>k627 p17 p18 p13 hu)
   k18 p14 p19
  have k642:c 9 = 2 → c 13 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k631 hu
   let p1:=fun hu=>k633 hu
   let p2:=fun hu=>k408 hu
   let p3:=fun hu=>k638 hu
   let p4:=fun hu=>k384 a0 hu
   let p5:=nn (fun hu=>k60 a2 hu p4)
   let p6:=fun hu=>k295 p5 hu
   let p7:=nn (fun hu=>k77 p3 p6 hu)
   let p8:=fun hu=>k316 hu p7
   let p9:=nn (fun hu=>k66 hu p2 p8)
   let p10:=fun hu=>k260 hu p9
   let p11:=fun hu=>k158 hu p5
   let p12:=nn (fun hu=>k15 p10 p11 hu)
   let p13:=fun hu=>k387 p12 hu
   let p14:=nn (fun hu=>k30 hu p1 p13)
   let p15:=fun hu=>k117 hu p14
   let p16:=nn (fun hu=>k20 p15 a1 hu)
   let p17:=fun hu=>k259 p16 hu
   let p18:=nn (fun hu=>k26 hu p0 p17)
   let p19:=fun hu=>k273 p18 hu
   let p20:=fun hu=>k402 hu
   let p21:=nn (fun hu=>k49 p19 p20 hu)
   let p22:=fun hu=>k369 hu p21
   let p23:=nn (fun hu=>k630 hu)
   let p24:=fun hu=>k637 hu
   let p25:=nn (fun hu=>k618 p22 p23 p24 hu)
   let p26:=fun hu=>k623 hu
   let p27:=fun hu=>k129 a0 hu
   let p28:=nn (fun hu=>k75 p26 hu p27)
   let p29:=fun hu=>k625 hu p24 p22
   let p30:=nn (fun hu=>k627 p28 p29 p24 hu)
   k18 p25 p30
  have k643:c 13 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k633 hu
   let p1:=fun hu=>k408 hu
   let p2:=fun hu=>k638 hu
   let p3:=nn (fun hu=>k641 hu a0 a1)
   let p4:=fun hu=>k277 hu p3
   let p5:=fun hu=>k642 hu a0 a1
   let p6:=nn (fun hu=>k14 hu p4 p5)
   let p7:=fun hu=>k189 p6 hu
   let p8:=fun hu=>k604 hu
   let p9:=nn (fun hu=>k96 p7 hu p8)
   let p10:=fun hu=>k137 hu p9
   let p11:=nn (fun hu=>k77 p2 p10 hu)
   let p12:=fun hu=>k316 hu p11
   let p13:=nn (fun hu=>k66 hu p1 p12)
   let p14:=fun hu=>k260 hu p13
   let p15:=fun hu=>k296 hu p11
   let p16:=nn (fun hu=>k60 a1 hu p15)
   let p17:=fun hu=>k158 hu p16
   let p18:=nn (fun hu=>k15 p14 p17 hu)
   let p19:=fun hu=>k387 p18 hu
   let p20:=nn (fun hu=>k30 hu p0 p19)
   let p21:=fun hu=>k117 hu p20
   let p22:=nn (fun hu=>k20 p21 a0 hu)
   let p23:=fun hu=>k402 hu
   let p24:=fun hu=>k399 hu
   let p25:=fun hu=>k637 hu
   let p26:=fun hu=>k356 hu p9
   let p27:=nn (fun hu=>k24 p25 p26 hu)
   let p28:=fun hu=>k322 p27 hu
   let p29:=nn (fun hu=>k94 hu p24 p28)
   let p30:=fun hu=>k238 hu p29
   let p31:=fun hu=>k634 hu
   let p32:=nn (fun hu=>k41 p30 p31 hu)
   let p33:=fun hu=>k369 p32 hu
   let p34:=nn (fun hu=>k49 hu p23 p33)
   let p35:=fun hu=>k273 hu p34
   let p36:=fun hu=>k631 hu
   let p37:=nn (fun hu=>k26 p35 p36 hu)
   k259 p22 p37
  have k644:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k632 hu
   let p1:=fun hu=>k623 hu
   let p2:=fun hu=>k638 hu
   let p3:=fun hu=>k296 a0 hu
   let p4:=nn (fun hu=>k77 p2 hu p3)
   let p5:=fun hu=>k137 p4 hu
   let p6:=fun hu=>k604 hu
   let p7:=nn (fun hu=>k96 hu p5 p6)
   let p8:=fun hu=>k189 hu p7
   let p9:=fun hu=>k384 hu a0
   let p10:=nn (fun hu=>k14 p8 hu p9)
   let p11:=fun hu=>k128 p10 hu
   let p12:=nn (fun hu=>k75 p1 p11 hu)
   let p13:=fun hu=>k200 hu p12
   let p14:=nn (fun hu=>k17 hu p0 p13)
   let p15:=fun hu=>k222 p14 hu
   let p16:=fun hu=>k165 hu p7
   let p17:=fun hu=>k141 hu p12
   let p18:=nn (fun hu=>k71 p16 hu p17)
   let p19:=fun hu=>k266 hu p18
   let p20:=fun hu=>k629 hu
   let p21:=fun hu=>k603 hu
   let p22:=nn (fun hu=>k492 p10 p1 hu p20 p21 p3)
   let p23:=fun hu=>k156 hu p22
   k39 p15 p19 p23
  have k645:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k630 hu)
   let p1:=fun hu=>k403 hu
   let p2:=fun hu=>k623 hu
   let p3:=nn (fun hu=>k435 a0 p2 hu)
   let p4:=fun hu=>k175 hu p3
   let p5:=nn (fun hu=>k27 hu p1 p4)
   let p6:=fun hu=>k317 hu p5
   let p7:=fun hu=>k632 hu
   let p8:=fun hu=>k128 a0 hu
   let p9:=nn (fun hu=>k75 p2 p8 hu)
   let p10:=fun hu=>k200 hu p9
   let p11:=nn (fun hu=>k17 hu p7 p10)
   let p12:=fun hu=>k222 p11 hu
   let p13:=fun hu=>k190 a0 hu
   let p14:=fun hu=>k604 hu
   let p15:=nn (fun hu=>k96 hu p13 p14)
   let p16:=fun hu=>k165 hu p15
   let p17:=fun hu=>k141 hu p9
   let p18:=nn (fun hu=>k71 p16 hu p17)
   let p19:=fun hu=>k266 hu p18
   let p20:=nn (fun hu=>k39 p12 p19 hu)
   let p21:=fun hu=>k156 p20 hu
   k493 p0 p6 p21
  have k646:c 13 = 1 → False :=fun a0=>
   let p0:=fun hu=>k284 a0 hu
   let p1:=fun hu=>k644 hu
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k382 hu p2
   let p4:=fun hu=>k645 hu
   let p5:=nn (fun hu=>k14 p3 p4 hu)
   let p6:=fun hu=>k23 a0 hu
   let p7:=nn (fun hu=>k605 p5 p6 p0 hu)
   let p8:=fun hu=>k273 p7 hu
   let p9:=fun hu=>k402 hu
   let p10:=nn (fun hu=>k49 p8 p9 hu)
   let p11:=fun hu=>k369 hu p10
   let p12:=nn (fun hu=>k630 hu)
   let p13:=fun hu=>k636 a0 hu
   let p14:=nn (fun hu=>k618 p11 p12 p13 hu)
   let p15:=fun hu=>k623 hu
   let p16:=fun hu=>k129 p5 hu
   let p17:=nn (fun hu=>k75 p15 hu p16)
   let p18:=fun hu=>k625 hu p13 p11
   let p19:=nn (fun hu=>k627 p17 p18 p13 hu)
   k18 p14 p19
  have k647:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k21 a0 hu
   let p1:=fun hu=>k283 a0 hu
   k643 p0 p1
  have k648:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k382 a0 hu
   let p1:=nn (fun hu=>k643 hu p0)
   k646 p1
  have k649:c 13 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k647 hu
   let p1:=fun hu=>k646 hu
   k20 p0 p1 a0
  have k650:c 9 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k648 hu
   let p1:=fun hu=>k645 hu
   k14 p0 p1 a0
  have k651:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k259 hu a0
   k649 p0
  have k652:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k129 hu a0
   k650 p0
  have k653:c 16 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k631 hu
   let p1:=fun hu=>k651 hu
   k26 a0 p0 p1
  have k654:c 49 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k623 hu
   let p1:=fun hu=>k652 hu
   k75 p0 a0 p1
  have k655:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k273 hu a0
   k653 p0
  have k656:c 30 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k655 hu
   let p1:=fun hu=>k402 hu
   k49 p0 p1 a0
  have k657:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k369 a0 hu
   k656 p0
  have k658:c 11 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k657 hu
   let p1:=nn (fun hu=>k630 hu)
   let p2:=fun hu=>k637 hu
   k618 p0 p1 p2 a0
  have k659:c 24 = 1 → False :=fun a0=>
   let p0:=fun hu=>k637 hu
   let p1:=fun hu=>k657 hu
   k625 a0 p0 p1
  have k660:c 11 = 2 → False :=fun a0=>
   let p0:=fun hu=>k18 hu a0
   k658 p0
  have k661:False :=
   let p0:=nn (fun hu=>k654 hu)
   let p1:=fun hu=>k659 hu
   let p2:=fun hu=>k637 hu
   let p3:=fun hu=>k660 hu
   k627 p0 p1 p2 p3
  exact k661
