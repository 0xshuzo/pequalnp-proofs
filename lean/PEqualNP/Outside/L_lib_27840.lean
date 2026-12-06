import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27840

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

end PEqualNP.Outside.L_lib_27840

open PEqualNP.Outside.L_lib_27840 in
theorem PEqualNP.Outside.L_lib_27840 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 17), (0, 18), (0, 50), (0, 56), (1, 24), (1, 28), (1, 40), (1, 50), (2, 35), (2, 37), (2, 38), (2, 41), (3, 13), (3, 19), (3, 48), (3, 59), (4, 9), (4, 24), (4, 50), (4, 56), (5, 6), (5, 21), (5, 35), (5, 37), (6, 19), (6, 33), (6, 59), (7, 16), (7, 25), (7, 49), (7, 58), (8, 36), (8, 39), (8, 49), (8, 58), (9, 25), (9, 29), (9, 54), (10, 22), (10, 34), (10, 43), (10, 46), (11, 27), (11, 40), (11, 54), (11, 57), (12, 38), (12, 41), (12, 47), (12, 50), (13, 23), (13, 43), (13, 46), (14, 18), (14, 36), (14, 39), (14, 56), (15, 16), (15, 17), (15, 18), (15, 27), (15, 36), (15, 49), (15, 57), (16, 20), (17, 61), (19, 31), (20, 25), (20, 54), (20, 57), (21, 32), (21, 55), (21, 59), (22, 31), (22, 55), (23, 44), (23, 48), (23, 50), (24, 25), (24, 58), (26, 30), (26, 35), (26, 38), (26, 45), (27, 61), (28, 39), (28, 58), (28, 60), (29, 39), (29, 56), (29, 60), (30, 31), (30, 32), (31, 33), (31, 34), (31, 42), (31, 44), (31, 45), (31, 48), (31, 51), (31, 53), (32, 35), (32, 42), (33, 37), (34, 47), (37, 51), (38, 52), (40, 60), (40, 61), (41, 51), (41, 53), (42, 55), (43, 47), (43, 50), (44, 52), (45, 52), (46, 55), (46, 59), (47, 53), (52, 61), (54, 60)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 30) (col0 31) (col0 n)
  have h : ∀ e ∈ [(0, 17), (0, 18), (0, 50), (0, 56), (1, 24), (1, 28), (1, 40), (1, 50), (2, 35), (2, 37), (2, 38), (2, 41), (3, 13), (3, 19), (3, 48), (3, 59), (4, 9), (4, 24), (4, 50), (4, 56), (5, 6), (5, 21), (5, 35), (5, 37), (6, 19), (6, 33), (6, 59), (7, 16), (7, 25), (7, 49), (7, 58), (8, 36), (8, 39), (8, 49), (8, 58), (9, 25), (9, 29), (9, 54), (10, 22), (10, 34), (10, 43), (10, 46), (11, 27), (11, 40), (11, 54), (11, 57), (12, 38), (12, 41), (12, 47), (12, 50), (13, 23), (13, 43), (13, 46), (14, 18), (14, 36), (14, 39), (14, 56), (15, 16), (15, 17), (15, 18), (15, 27), (15, 36), (15, 49), (15, 57), (16, 20), (17, 61), (19, 31), (20, 25), (20, 54), (20, 57), (21, 32), (21, 55), (21, 59), (22, 31), (22, 55), (23, 44), (23, 48), (23, 50), (24, 25), (24, 58), (26, 30), (26, 35), (26, 38), (26, 45), (27, 61), (28, 39), (28, 58), (28, 60), (29, 39), (29, 56), (29, 60), (30, 31), (30, 32), (31, 33), (31, 34), (31, 42), (31, 44), (31, 45), (31, 48), (31, 51), (31, 53), (32, 35), (32, 42), (33, 37), (34, 47), (37, 51), (38, 52), (40, 60), (40, 61), (41, 51), (41, 53), (42, 55), (43, 47), (43, 50), (44, 52), (45, 52), (46, 55), (46, 59), (47, 53), (52, 61), (54, 60)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 30) (col0 31) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 30 = 0 := perm_left (col0 30) (col0 31)
  have cv0 : c 31 = 1 := perm_right (col0 30) (col0 31) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e120 := (peel h).1
  have k0 : c 30 ≠ 0 → False := fun h => h cu0
  have k1 : c 31 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 1 → c 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k6 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k7 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k8 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k9 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k10 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k11 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k13 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k14 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k15 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k16 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k18 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k19 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k21 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k22 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k23 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k24 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k25 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k27 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k28 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k30 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k31 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k32 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k33 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k34 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k35 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k36 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k39 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k41 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k42 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k43 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k44 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k45 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k48 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k49 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k50 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k51 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k52 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k53 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k54 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k56 : c 25 = 0 → c 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k57 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k59 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k60 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k61 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k62 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k63 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k64 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k65 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k66 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k67 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k68 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k69 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k70 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k71 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k72 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k73 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k74 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k75 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k77 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k78 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k79 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k80 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k81 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k82 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k83 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k84 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k85 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k86 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k87 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k88 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k89 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k90 : c 49 = 0 → c 49 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k91 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k92 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k93 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k94 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k95 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k96 : c 54 = 0 → c 54 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k97 : c 54 = 1 → c 54 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k98 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k99 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k100 : c 56 = 0 → c 56 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k101 : c 56 = 0 → c 56 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k102 : c 57 ≠ 0 → c 57 ≠ 1 → c 57 ≠ 2 → False := fun h0 h1 h2 => fc (c 57) h0 h1 h2
  have k103 : c 57 = 1 → c 57 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k104 : c 58 ≠ 0 → c 58 ≠ 1 → c 58 ≠ 2 → False := fun h0 h1 h2 => fc (c 58) h0 h1 h2
  have k105 : c 59 ≠ 0 → c 59 ≠ 1 → c 59 ≠ 2 → False := fun h0 h1 h2 => fc (c 59) h0 h1 h2
  have k106 : c 60 ≠ 0 → c 60 ≠ 1 → c 60 ≠ 2 → False := fun h0 h1 h2 => fc (c 60) h0 h1 h2
  have k107 : c 60 = 0 → c 60 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k108 : c 60 = 1 → c 60 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k109 : c 61 ≠ 0 → c 61 ≠ 1 → c 61 ≠ 2 → False := fun h0 h1 h2 => fc (c 61) h0 h1 h2
  have k110 : c 15 = 0 → c 27 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k111 : c 15 = 1 → c 27 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k112 : c 15 = 2 → c 27 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k113 : c 27 = 0 → c 61 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k114 : c 27 = 1 → c 61 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k115 : c 27 = 2 → c 61 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k116 : c 10 = 0 → c 43 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k117 : c 10 = 1 → c 43 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k118 : c 10 = 2 → c 43 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k119 : c 2 = 0 → c 37 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k120 : c 2 = 1 → c 37 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k121 : c 2 = 2 → c 37 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k122 : c 45 = 0 → c 52 = 0 → False := fun hu hv => e115 (hu.trans hv.symm)
  have k123 : c 6 = 0 → c 59 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k124 : c 6 = 1 → c 59 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k125 : c 6 = 2 → c 59 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k126 : c 46 = 0 → c 59 = 0 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k127 : c 46 = 1 → c 59 = 1 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k128 : c 46 = 2 → c 59 = 2 → False := fun hu hv => e117 (hu.trans hv.symm)
  have k129 : c 28 = 0 → c 58 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k130 : c 28 = 1 → c 58 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k131 : c 28 = 2 → c 58 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k132 : c 14 = 0 → c 18 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k133 : c 14 = 1 → c 18 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k134 : c 14 = 2 → c 18 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k135 : c 11 = 0 → c 57 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k136 : c 11 = 1 → c 57 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k137 : c 11 = 2 → c 57 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k138 : c 22 = 1 → c 31 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k139 : c 31 = 1 → c 42 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k140 : c 41 = 0 → c 51 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k141 : c 41 = 2 → c 51 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k142 : c 11 = 0 → c 54 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k143 : c 11 = 1 → c 54 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k144 : c 11 = 2 → c 54 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k145 : c 52 = 1 → c 61 = 1 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k146 : c 52 = 2 → c 61 = 2 → False := fun hu hv => e119 (hu.trans hv.symm)
  have k147 : c 5 = 0 → c 21 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k148 : c 5 = 1 → c 21 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k149 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k150 : c 21 = 0 → c 59 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k151 : c 21 = 1 → c 59 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k152 : c 21 = 2 → c 59 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k153 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k154 : c 47 = 0 → c 53 = 0 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k155 : c 47 = 2 → c 53 = 2 → False := fun hu hv => e118 (hu.trans hv.symm)
  have k156 : c 31 = 1 → c 33 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k157 : c 42 = 0 → c 55 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k158 : c 6 = 0 → c 19 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k159 : c 6 = 2 → c 19 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k160 : c 40 = 0 → c 60 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k161 : c 40 = 1 → c 60 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k162 : c 40 = 2 → c 60 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k163 : c 54 = 0 → c 60 = 0 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k164 : c 54 = 1 → c 60 = 1 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k165 : c 54 = 2 → c 60 = 2 → False := fun hu hv => e120 (hu.trans hv.symm)
  have k166 : c 4 = 0 → c 50 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k167 : c 4 = 1 → c 50 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k168 : c 4 = 2 → c 50 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k169 : c 21 = 0 → c 55 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k170 : c 21 = 1 → c 55 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k171 : c 21 = 2 → c 55 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k172 : c 29 = 0 → c 56 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k173 : c 29 = 1 → c 56 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k174 : c 29 = 2 → c 56 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k175 : c 19 = 1 → c 31 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k176 : c 7 = 0 → c 49 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k177 : c 7 = 1 → c 49 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k178 : c 7 = 2 → c 49 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k179 : c 1 = 1 → c 50 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k180 : c 1 = 2 → c 50 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k181 : c 15 = 0 → c 36 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k182 : c 15 = 1 → c 36 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k183 : c 15 = 2 → c 36 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k184 : c 31 = 1 → c 51 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k185 : c 7 = 0 → c 25 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k186 : c 7 = 1 → c 25 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k187 : c 7 = 2 → c 25 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k188 : c 5 = 0 → c 37 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k189 : c 5 = 1 → c 37 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k190 : c 5 = 2 → c 37 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k191 : c 23 = 0 → c 44 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k192 : c 23 = 2 → c 44 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k193 : c 22 = 0 → c 55 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k194 : c 22 = 2 → c 55 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k195 : c 3 = 0 → c 13 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k196 : c 3 = 1 → c 13 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k197 : c 3 = 2 → c 13 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k198 : c 13 = 0 → c 23 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k199 : c 13 = 1 → c 23 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k200 : c 13 = 2 → c 23 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k201 : c 24 = 0 → c 25 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k202 : c 24 = 1 → c 25 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k203 : c 24 = 2 → c 25 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k204 : c 7 = 0 → c 16 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k205 : c 7 = 1 → c 16 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k206 : c 7 = 2 → c 16 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k207 : c 23 = 0 → c 50 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k208 : c 23 = 1 → c 50 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k209 : c 23 = 2 → c 50 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k210 : c 29 = 0 → c 60 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k211 : c 29 = 1 → c 60 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k212 : c 29 = 2 → c 60 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k213 : c 4 = 0 → c 9 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k214 : c 4 = 1 → c 9 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k215 : c 4 = 2 → c 9 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k216 : c 2 = 0 → c 38 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k217 : c 2 = 1 → c 38 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k218 : c 2 = 2 → c 38 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k219 : c 9 = 0 → c 25 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k220 : c 9 = 1 → c 25 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k221 : c 9 = 2 → c 25 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k222 : c 7 = 0 → c 58 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k223 : c 7 = 1 → c 58 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k224 : c 7 = 2 → c 58 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k225 : c 11 = 0 → c 27 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k226 : c 11 = 1 → c 27 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k227 : c 11 = 2 → c 27 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k228 : c 13 = 0 → c 43 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k229 : c 13 = 1 → c 43 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k230 : c 13 = 2 → c 43 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k231 : c 37 = 0 → c 51 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k232 : c 37 = 2 → c 51 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k233 : c 34 = 0 → c 47 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k234 : c 34 = 2 → c 47 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k235 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k236 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k237 : c 1 = 0 → c 24 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k238 : c 1 = 1 → c 24 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k239 : c 1 = 2 → c 24 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k240 : c 13 = 0 → c 46 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k241 : c 13 = 1 → c 46 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k242 : c 13 = 2 → c 46 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k243 : c 8 = 0 → c 36 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k244 : c 8 = 1 → c 36 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k245 : c 8 = 2 → c 36 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k246 : c 32 = 2 → c 42 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k247 : c 15 = 0 → c 16 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k248 : c 15 = 1 → c 16 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k249 : c 15 = 2 → c 16 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k250 : c 1 = 0 → c 28 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k251 : c 1 = 1 → c 28 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k252 : c 1 = 2 → c 28 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k253 : c 9 = 0 → c 29 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k254 : c 9 = 1 → c 29 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k255 : c 9 = 2 → c 29 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k256 : c 14 = 0 → c 56 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k257 : c 14 = 1 → c 56 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k258 : c 14 = 2 → c 56 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k259 : c 31 = 1 → c 48 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k260 : c 0 = 0 → c 56 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k261 : c 0 = 1 → c 56 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k262 : c 0 = 2 → c 56 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k263 : c 3 = 0 → c 59 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k264 : c 3 = 1 → c 59 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k265 : c 3 = 2 → c 59 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k266 : c 10 = 0 → c 34 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k267 : c 10 = 2 → c 34 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k268 : c 12 = 0 → c 38 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k269 : c 12 = 1 → c 38 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k270 : c 12 = 2 → c 38 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k271 : c 29 = 0 → c 39 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k272 : c 29 = 1 → c 39 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k273 : c 29 = 2 → c 39 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k274 : c 0 = 0 → c 50 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k275 : c 0 = 1 → c 50 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k276 : c 0 = 2 → c 50 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k277 : c 15 = 0 → c 49 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k278 : c 15 = 1 → c 49 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k279 : c 15 = 2 → c 49 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k280 : c 10 = 0 → c 46 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k281 : c 10 = 1 → c 46 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k282 : c 10 = 2 → c 46 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k283 : c 26 = 2 → c 45 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k284 : c 31 = 1 → c 53 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k285 : c 20 = 0 → c 57 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k286 : c 20 = 1 → c 57 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k287 : c 20 = 2 → c 57 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k288 : c 28 = 0 → c 39 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k289 : c 28 = 1 → c 39 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k290 : c 28 = 2 → c 39 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k291 : c 12 = 0 → c 41 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k292 : c 12 = 1 → c 41 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k293 : c 12 = 2 → c 41 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k294 : c 43 = 0 → c 47 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k295 : c 43 = 1 → c 47 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k296 : c 43 = 2 → c 47 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k297 : c 6 = 0 → c 33 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k298 : c 6 = 2 → c 33 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k299 : c 24 = 0 → c 58 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k300 : c 24 = 1 → c 58 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k301 : c 24 = 2 → c 58 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k302 : c 10 = 0 → c 22 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k303 : c 10 = 2 → c 22 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k304 : c 3 = 0 → c 19 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k305 : c 3 = 2 → c 19 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k306 : c 26 = 1 → c 35 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k307 : c 26 = 2 → c 35 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k308 : c 5 = 0 → c 35 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k309 : c 5 = 1 → c 35 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k310 : c 5 = 2 → c 35 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k311 : c 16 = 0 → c 20 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k312 : c 16 = 1 → c 20 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k313 : c 16 = 2 → c 20 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k314 : c 8 = 0 → c 49 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k315 : c 8 = 1 → c 49 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k316 : c 8 = 2 → c 49 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k317 : c 0 = 0 → c 17 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k318 : c 0 = 1 → c 17 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k319 : c 0 = 2 → c 17 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k320 : c 15 = 0 → c 17 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k321 : c 15 = 1 → c 17 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k322 : c 15 = 2 → c 17 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k323 : c 44 = 0 → c 52 = 0 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k324 : c 44 = 2 → c 52 = 2 → False := fun hu hv => e114 (hu.trans hv.symm)
  have k325 : c 14 = 0 → c 39 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k326 : c 14 = 1 → c 39 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k327 : c 14 = 2 → c 39 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k328 : c 9 = 0 → c 54 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k329 : c 9 = 1 → c 54 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k330 : c 9 = 2 → c 54 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k331 : c 31 = 1 → c 34 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k332 : c 11 = 0 → c 40 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k333 : c 11 = 1 → c 40 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k334 : c 11 = 2 → c 40 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k335 : c 26 = 1 → c 38 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k336 : c 26 = 2 → c 38 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k337 : c 8 = 0 → c 58 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k338 : c 8 = 1 → c 58 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k339 : c 8 = 2 → c 58 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k340 : c 20 = 0 → c 54 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k341 : c 20 = 1 → c 54 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k342 : c 20 = 2 → c 54 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k343 : c 46 = 1 → c 55 = 1 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k344 : c 46 = 2 → c 55 = 2 → False := fun hu hv => e116 (hu.trans hv.symm)
  have k345 : c 43 = 0 → c 50 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k346 : c 43 = 1 → c 50 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k347 : c 43 = 2 → c 50 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k348 : c 30 = 0 → c 32 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k349 : c 40 = 0 → c 61 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k350 : c 40 = 1 → c 61 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k351 : c 40 = 2 → c 61 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k352 : c 0 = 0 → c 18 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k353 : c 0 = 1 → c 18 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k354 : c 0 = 2 → c 18 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k355 : c 21 = 1 → c 32 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k356 : c 21 = 2 → c 32 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k357 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k358 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k359 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k360 : c 20 = 0 → c 25 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k361 : c 20 = 1 → c 25 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k362 : c 20 = 2 → c 25 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k363 : c 15 = 0 → c 18 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k364 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k365 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k366 : c 38 = 0 → c 52 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k367 : c 38 = 1 → c 52 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k368 : c 38 = 2 → c 52 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k369 : c 12 = 0 → c 47 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k370 : c 12 = 1 → c 47 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k371 : c 12 = 2 → c 47 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k372 : c 12 = 0 → c 50 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k373 : c 12 = 1 → c 50 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k374 : c 12 = 2 → c 50 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k375 : c 2 = 0 → c 35 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k376 : c 2 = 1 → c 35 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k377 : c 2 = 2 → c 35 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k378 : c 23 = 0 → c 48 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k379 : c 23 = 2 → c 48 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k380 : c 14 = 0 → c 36 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k381 : c 14 = 1 → c 36 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k382 : c 14 = 2 → c 36 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k383 : c 28 = 0 → c 60 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k384 : c 28 = 1 → c 60 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k385 : c 28 = 2 → c 60 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k386 : c 32 = 1 → c 35 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k387 : c 32 = 2 → c 35 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k388 : c 5 = 0 → c 6 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k389 : c 5 = 1 → c 6 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k390 : c 5 = 2 → c 6 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k391 : c 26 = 0 → c 30 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k392 : c 4 = 0 → c 56 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k393 : c 4 = 1 → c 56 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k394 : c 4 = 2 → c 56 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k395 : c 3 = 0 → c 48 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k396 : c 3 = 2 → c 48 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k397 : c 41 = 0 → c 53 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k398 : c 41 = 2 → c 53 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k399 : c 1 = 0 → c 40 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k400 : c 1 = 1 → c 40 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k401 : c 1 = 2 → c 40 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k402 : c 31 = 1 → c 44 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k403 : c 2 = 0 → c 41 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k404 : c 2 = 1 → c 41 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k405 : c 2 = 2 → c 41 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k406 : c 15 = 0 → c 57 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k407 : c 15 = 1 → c 57 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k408 : c 15 = 2 → c 57 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k409 : c 17 = 0 → c 61 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k410 : c 17 = 1 → c 61 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k411 : c 17 = 2 → c 61 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k412 : c 4 = 0 → c 24 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k413 : c 4 = 1 → c 24 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k414 : c 4 = 2 → c 24 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k415:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k138 a0 p0
  have k416:c 42 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k139 p0 a0
  have k417:c 45 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k153 p0 a0
  have k418:c 33 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k156 p0 a0
  have k419:c 19 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k175 a0 p0
  have k420:c 51 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k184 p0 a0
  have k421:c 48 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k259 p0 a0
  have k422:c 53 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k284 p0 a0
  have k423:c 34 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k331 p0 a0
  have k424:c 32 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k348 p0 a0
  have k425:c 26 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k391 a0 p0
  have k426:c 44 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k402 p0 a0
  have k427:c 24 = 1 → c 25 ≠ 0 → c 9 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k413 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a3)
   let p2:=fun hu=>k213 p1 hu
   let p3:=fun hu=>k202 a0 hu
   let p4:=nn (fun hu=>k55 a1 p3 hu)
   let p5:=fun hu=>k221 hu p4
   k20 p2 a2 p5
  have k428:c 54 = 1 → c 56 = 2 → c 57 = 2 → c 24 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k341 hu a0
   let p1:=fun hu=>k287 hu a2
   let p2:=nn (fun hu=>k44 hu p0 p1)
   let p3:=fun hu=>k360 p2 hu
   let p4:=fun hu=>k329 hu a0
   let p5:=fun hu=>k394 hu a1
   let p6:=fun hu=>k427 hu p3 p4 p5
   let p7:=nn (fun hu=>k51 hu p6 a3)
   let p8:=fun hu=>k412 hu p7
   let p9:=nn (fun hu=>k10 p8 hu p5)
   let p10:=fun hu=>k167 p9 hu
   let p11:=fun hu=>k237 hu p7
   let p12:=fun hu=>k143 hu a0
   let p13:=fun hu=>k137 hu a2
   let p14:=nn (fun hu=>k26 hu p12 p13)
   let p15:=fun hu=>k332 p14 hu
   let p16:=fun hu=>k351 hu a4
   let p17:=nn (fun hu=>k77 p15 hu p16)
   let p18:=fun hu=>k400 hu p17
   let p19:=nn (fun hu=>k4 p11 p18 hu)
   let p20:=fun hu=>k180 p19 hu
   let p21:=nn (fun hu=>k91 hu p10 p20)
   let p22:=fun hu=>k274 hu p21
   let p23:=fun hu=>k225 p14 hu
   let p24:=fun hu=>k115 hu a4
   let p25:=nn (fun hu=>k59 p23 hu p24)
   let p26:=fun hu=>k111 hu p25
   let p27:=fun hu=>k408 hu a2
   let p28:=nn (fun hu=>k35 hu p26 p27)
   let p29:=fun hu=>k320 p28 hu
   let p30:=fun hu=>k411 hu a4
   let p31:=nn (fun hu=>k40 p29 hu p30)
   let p32:=fun hu=>k318 hu p31
   let p33:=fun hu=>k262 hu a1
   k2 p22 p32 p33
  have k429:c 4 = 0 → c 50 ≠ 1 → c 1 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k412 a0 hu
   let p1:=nn (fun hu=>k51 p0 hu a3)
   let p2:=fun hu=>k238 hu p1
   let p3:=fun hu=>k166 a0 hu
   let p4:=nn (fun hu=>k91 p3 a1 hu)
   let p5:=fun hu=>k180 hu p4
   k4 a2 p2 p5
  have k430:c 56 = 2 → c 57 = 2 → c 24 ≠ 2 → c 54 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k428 hu a0 a1 a2 a4
   let p1:=nn (fun hu=>k95 hu p0 a3)
   let p2:=fun hu=>k142 hu p1
   let p3:=fun hu=>k137 hu a1
   let p4:=nn (fun hu=>k26 p2 hu p3)
   let p5:=fun hu=>k226 p4 hu
   let p6:=fun hu=>k115 hu a4
   let p7:=nn (fun hu=>k59 hu p5 p6)
   let p8:=fun hu=>k110 hu p7
   let p9:=fun hu=>k408 hu a1
   let p10:=nn (fun hu=>k35 p8 hu p9)
   let p11:=fun hu=>k321 p10 hu
   let p12:=fun hu=>k411 hu a4
   let p13:=nn (fun hu=>k40 hu p11 p12)
   let p14:=fun hu=>k317 hu p13
   let p15:=fun hu=>k262 hu a0
   let p16:=nn (fun hu=>k2 p14 hu p15)
   let p17:=fun hu=>k275 p16 hu
   let p18:=fun hu=>k333 p4 hu
   let p19:=fun hu=>k351 hu a4
   let p20:=nn (fun hu=>k77 hu p18 p19)
   let p21:=fun hu=>k399 hu p20
   let p22:=fun hu=>k429 hu p17 p21 a2
   let p23:=fun hu=>k394 hu a0
   let p24:=nn (fun hu=>k10 p22 hu p23)
   let p25:=fun hu=>k413 p24 hu
   let p26:=nn (fun hu=>k51 hu p25 a2)
   let p27:=fun hu=>k201 p26 hu
   let p28:=fun hu=>k340 hu p1
   let p29:=fun hu=>k287 hu a1
   let p30:=nn (fun hu=>k44 p28 hu p29)
   let p31:=fun hu=>k361 p30 hu
   let p32:=fun hu=>k328 hu p1
   let p33:=fun hu=>k214 p24 hu
   let p34:=nn (fun hu=>k20 p32 p33 hu)
   let p35:=fun hu=>k221 p34 hu
   k55 p27 p31 p35
  have k431:c 54 = 0 → c 9 ≠ 1 → c 25 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k340 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a3)
   let p2:=fun hu=>k361 p1 hu
   let p3:=fun hu=>k328 hu a0
   let p4:=nn (fun hu=>k20 p3 a1 hu)
   let p5:=fun hu=>k221 p4 hu
   k55 a2 p2 p5
  have k432:c 4 = 1 → c 25 ≠ 0 → c 56 ≠ 2 → c 15 ≠ 2 → c 20 ≠ 2 → c 11 ≠ 2 → c 8 ≠ 2 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k393 a0 hu
   let p1:=nn (fun hu=>k99 hu p0 a2)
   let p2:=fun hu=>k172 hu p1
   let p3:=fun hu=>k212 hu a7
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k272 p4 hu
   let p6:=fun hu=>k256 hu p1
   let p7:=fun hu=>k214 a0 hu
   let p8:=fun hu=>k431 hu p7 a1 a4
   let p9:=fun hu=>k165 hu a7
   let p10:=nn (fun hu=>k95 p8 hu p9)
   let p11:=fun hu=>k143 hu p10
   let p12:=nn (fun hu=>k26 hu p11 a5)
   let p13:=fun hu=>k225 p12 hu
   let p14:=fun hu=>k115 hu a8
   let p15:=nn (fun hu=>k59 p13 hu p14)
   let p16:=fun hu=>k111 hu p15
   let p17:=nn (fun hu=>k35 hu p16 a3)
   let p18:=fun hu=>k363 p17 hu
   let p19:=fun hu=>k260 hu p1
   let p20:=fun hu=>k320 p17 hu
   let p21:=fun hu=>k411 hu a8
   let p22:=nn (fun hu=>k40 p20 hu p21)
   let p23:=fun hu=>k318 hu p22
   let p24:=nn (fun hu=>k2 p19 p23 hu)
   let p25:=fun hu=>k354 p24 hu
   let p26:=nn (fun hu=>k41 p18 hu p25)
   let p27:=fun hu=>k133 hu p26
   let p28:=nn (fun hu=>k31 p6 p27 hu)
   let p29:=fun hu=>k327 p28 hu
   let p30:=nn (fun hu=>k73 hu p5 p29)
   let p31:=fun hu=>k357 hu p30
   let p32:=fun hu=>k181 p17 hu
   let p33:=fun hu=>k382 p28 hu
   let p34:=nn (fun hu=>k70 p32 hu p33)
   let p35:=fun hu=>k244 hu p34
   k18 p31 p35 a6
  have k433:c 54 = 1 → c 9 ≠ 2 → c 56 ≠ 2 → c 15 ≠ 2 → c 11 ≠ 2 → c 8 ≠ 2 → c 29 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k329 hu a0
   let p1:=nn (fun hu=>k20 hu p0 a1)
   let p2:=fun hu=>k253 p1 hu
   let p3:=nn (fun hu=>k63 p2 hu a6)
   let p4:=fun hu=>k272 p3 hu
   let p5:=fun hu=>k173 p3 hu
   let p6:=nn (fun hu=>k99 hu p5 a2)
   let p7:=fun hu=>k256 hu p6
   let p8:=fun hu=>k143 hu a0
   let p9:=nn (fun hu=>k26 hu p8 a4)
   let p10:=fun hu=>k225 p9 hu
   let p11:=fun hu=>k115 hu a7
   let p12:=nn (fun hu=>k59 p10 hu p11)
   let p13:=fun hu=>k111 hu p12
   let p14:=nn (fun hu=>k35 hu p13 a3)
   let p15:=fun hu=>k363 p14 hu
   let p16:=fun hu=>k260 hu p6
   let p17:=fun hu=>k320 p14 hu
   let p18:=fun hu=>k411 hu a7
   let p19:=nn (fun hu=>k40 p17 hu p18)
   let p20:=fun hu=>k318 hu p19
   let p21:=nn (fun hu=>k2 p16 p20 hu)
   let p22:=fun hu=>k354 p21 hu
   let p23:=nn (fun hu=>k41 p15 hu p22)
   let p24:=fun hu=>k133 hu p23
   let p25:=nn (fun hu=>k31 p7 p24 hu)
   let p26:=fun hu=>k327 p25 hu
   let p27:=nn (fun hu=>k73 hu p4 p26)
   let p28:=fun hu=>k357 hu p27
   let p29:=fun hu=>k181 p14 hu
   let p30:=fun hu=>k382 p25 hu
   let p31:=nn (fun hu=>k70 p29 hu p30)
   let p32:=fun hu=>k244 hu p31
   k18 p28 p32 a5
  have k434:c 24 = 0 → c 56 ≠ 2 → c 15 ≠ 2 → c 20 ≠ 2 → c 11 ≠ 2 → c 8 ≠ 2 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k412 hu a0
   let p1:=fun hu=>k201 a0 hu
   let p2:=fun hu=>k432 hu p1 a1 a2 a3 a4 a5 a6 a7
   let p3:=nn (fun hu=>k10 p0 p2 hu)
   let p4:=fun hu=>k215 p3 hu
   let p5:=fun hu=>k212 hu a6
   let p6:=fun hu=>k433 hu p4 a1 a2 a4 a5 p5 a7
   let p7:=fun hu=>k165 hu a6
   let p8:=nn (fun hu=>k95 hu p6 p7)
   let p9:=fun hu=>k142 hu p8
   let p10:=nn (fun hu=>k26 p9 hu a4)
   let p11:=fun hu=>k226 p10 hu
   let p12:=fun hu=>k115 hu a7
   let p13:=nn (fun hu=>k59 hu p11 p12)
   let p14:=fun hu=>k110 hu p13
   let p15:=nn (fun hu=>k35 p14 hu a2)
   let p16:=fun hu=>k182 p15 hu
   let p17:=fun hu=>k364 p15 hu
   let p18:=fun hu=>k321 p15 hu
   let p19:=fun hu=>k411 hu a7
   let p20:=nn (fun hu=>k40 hu p18 p19)
   let p21:=fun hu=>k317 hu p20
   let p22:=nn (fun hu=>k431 p8 hu p1 a3)
   let p23:=fun hu=>k254 p22 hu
   let p24:=nn (fun hu=>k63 hu p23 p5)
   let p25:=fun hu=>k172 p24 hu
   let p26:=nn (fun hu=>k99 p25 hu a1)
   let p27:=fun hu=>k261 hu p26
   let p28:=nn (fun hu=>k2 p21 p27 hu)
   let p29:=fun hu=>k354 p28 hu
   let p30:=nn (fun hu=>k41 hu p17 p29)
   let p31:=fun hu=>k132 hu p30
   let p32:=fun hu=>k257 hu p26
   let p33:=nn (fun hu=>k31 p31 p32 hu)
   let p34:=fun hu=>k382 p33 hu
   let p35:=nn (fun hu=>k70 hu p16 p34)
   let p36:=fun hu=>k243 hu p35
   let p37:=fun hu=>k271 p24 hu
   let p38:=fun hu=>k327 p33 hu
   let p39:=nn (fun hu=>k73 p37 hu p38)
   let p40:=fun hu=>k358 hu p39
   k18 p36 p40 a5
  have k435:c 29 = 0 → c 0 ≠ 0 → c 18 ≠ 1 → c 36 ≠ 1 → c 56 ≠ 2 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=nn (fun hu=>k99 p0 hu a4)
   let p2:=fun hu=>k261 hu p1
   let p3:=nn (fun hu=>k2 a1 p2 hu)
   let p4:=fun hu=>k354 p3 hu
   let p5:=nn (fun hu=>k41 hu a2 p4)
   let p6:=fun hu=>k132 hu p5
   let p7:=fun hu=>k257 hu p1
   let p8:=nn (fun hu=>k31 p6 p7 hu)
   let p9:=fun hu=>k382 p8 hu
   let p10:=nn (fun hu=>k70 hu a3 p9)
   let p11:=fun hu=>k243 hu p10
   let p12:=fun hu=>k271 a0 hu
   let p13:=fun hu=>k327 p8 hu
   let p14:=nn (fun hu=>k73 p12 hu p13)
   let p15:=fun hu=>k358 hu p14
   k18 p11 p15 a5
  have k436:c 54 = 0 → c 4 ≠ 1 → c 56 ≠ 2 → c 15 ≠ 2 → c 11 ≠ 2 → c 8 ≠ 2 → c 29 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k142 hu a0
   let p1:=nn (fun hu=>k26 p0 hu a4)
   let p2:=fun hu=>k226 p1 hu
   let p3:=fun hu=>k115 hu a7
   let p4:=nn (fun hu=>k59 hu p2 p3)
   let p5:=fun hu=>k110 hu p4
   let p6:=nn (fun hu=>k35 p5 hu a3)
   let p7:=fun hu=>k321 p6 hu
   let p8:=fun hu=>k411 hu a7
   let p9:=nn (fun hu=>k40 hu p7 p8)
   let p10:=fun hu=>k317 hu p9
   let p11:=fun hu=>k364 p6 hu
   let p12:=fun hu=>k182 p6 hu
   let p13:=fun hu=>k435 hu p10 p11 p12 a2 a5
   let p14:=nn (fun hu=>k63 p13 hu a6)
   let p15:=fun hu=>k173 p14 hu
   let p16:=nn (fun hu=>k99 hu p15 a2)
   let p17:=fun hu=>k392 hu p16
   let p18:=fun hu=>k328 hu a0
   let p19:=fun hu=>k254 hu p14
   let p20:=nn (fun hu=>k20 p18 p19 hu)
   let p21:=fun hu=>k215 hu p20
   k10 p17 a1 p21
  have k437:c 57 = 2 → c 58 = 2 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 hu a1
   let p1:=fun hu=>k165 hu a2
   let p2:=fun hu=>k430 hu a0 p0 p1 a3
   let p3:=fun hu=>k408 hu a0
   let p4:=fun hu=>k287 hu a0
   let p5:=fun hu=>k137 hu a0
   let p6:=fun hu=>k339 hu a1
   let p7:=fun hu=>k434 hu p2 p3 p4 p5 p6 a2 a3
   let p8:=nn (fun hu=>k51 p7 hu p0)
   let p9:=fun hu=>k413 hu p8
   let p10:=fun hu=>k212 hu a2
   let p11:=fun hu=>k436 hu p9 p2 p3 p5 p6 p10 a3
   let p12:=nn (fun hu=>k95 p11 hu p1)
   let p13:=fun hu=>k341 hu p12
   let p14:=nn (fun hu=>k44 hu p13 p4)
   let p15:=fun hu=>k360 p14 hu
   let p16:=fun hu=>k329 hu p12
   let p17:=nn (fun hu=>k433 p12 hu p2 p3 p5 p6 p10 a3)
   let p18:=fun hu=>k215 hu p17
   k427 p8 p15 p16 p18
  have k438:c 25 = 0 → c 16 ≠ 0 → c 20 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k185 hu a0
   let p1:=nn (fun hu=>k15 p0 hu a3)
   let p2:=fun hu=>k205 p1 hu
   let p3:=fun hu=>k360 hu a0
   let p4:=nn (fun hu=>k44 p3 a2 hu)
   let p5:=fun hu=>k313 hu p4
   k38 a1 p2 p5
  have k439:c 15 = 0 → c 39 ≠ 1 → c 0 ≠ 0 → c 14 ≠ 0 → c 8 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k363 a0 hu
   let p1:=fun hu=>k320 a0 hu
   let p2:=nn (fun hu=>k40 p1 hu a5)
   let p3:=fun hu=>k318 hu p2
   let p4:=nn (fun hu=>k2 a2 p3 hu)
   let p5:=fun hu=>k354 p4 hu
   let p6:=nn (fun hu=>k41 p0 hu p5)
   let p7:=fun hu=>k133 hu p6
   let p8:=nn (fun hu=>k31 a3 p7 hu)
   let p9:=fun hu=>k327 p8 hu
   let p10:=nn (fun hu=>k73 hu a1 p9)
   let p11:=fun hu=>k357 hu p10
   let p12:=fun hu=>k181 a0 hu
   let p13:=fun hu=>k382 p8 hu
   let p14:=nn (fun hu=>k70 p12 hu p13)
   let p15:=fun hu=>k244 hu p14
   k18 p11 p15 a4
  have k440:c 24 = 0 → c 15 ≠ 2 → c 4 ≠ 2 → c 20 ≠ 1 → c 56 ≠ 2 → c 57 ≠ 2 → c 8 ≠ 2 → c 7 ≠ 2 → c 29 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k412 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a2)
   let p2:=fun hu=>k393 p1 hu
   let p3:=nn (fun hu=>k99 hu p2 a4)
   let p4:=fun hu=>k172 hu p3
   let p5:=nn (fun hu=>k63 p4 hu a8)
   let p6:=fun hu=>k272 p5 hu
   let p7:=fun hu=>k260 hu p3
   let p8:=fun hu=>k256 hu p3
   let p9:=fun hu=>k439 hu p6 p7 p8 a6 a9
   let p10:=nn (fun hu=>k35 p9 hu a1)
   let p11:=fun hu=>k248 p10 hu
   let p12:=fun hu=>k407 p10 hu
   let p13:=nn (fun hu=>k102 hu p12 a5)
   let p14:=fun hu=>k285 hu p13
   let p15:=nn (fun hu=>k44 p14 a3 hu)
   let p16:=fun hu=>k313 hu p15
   let p17:=nn (fun hu=>k38 hu p11 p16)
   let p18:=fun hu=>k204 hu p17
   let p19:=fun hu=>k201 a0 hu
   let p20:=fun hu=>k362 p15 hu
   let p21:=nn (fun hu=>k55 p19 hu p20)
   let p22:=fun hu=>k186 hu p21
   k15 p18 p22 a7
  have k441:c 15 ≠ 2 → c 4 ≠ 2 → c 54 = 1 → c 56 ≠ 2 → c 57 ≠ 2 → c 8 ≠ 2 → c 24 ≠ 2 → c 7 ≠ 2 → c 29 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k341 hu a2
   let p1:=fun hu=>k440 hu a0 a1 p0 a3 a4 a5 a7 a8 a9
   let p2:=nn (fun hu=>k51 p1 hu a6)
   let p3:=fun hu=>k413 hu p2
   let p4:=nn (fun hu=>k10 hu p3 a1)
   let p5:=fun hu=>k392 p4 hu
   let p6:=nn (fun hu=>k99 p5 hu a3)
   let p7:=fun hu=>k173 hu p6
   let p8:=nn (fun hu=>k63 hu p7 a8)
   let p9:=fun hu=>k329 hu a2
   let p10:=nn (fun hu=>k427 p2 hu p9 a1)
   let p11:=nn (fun hu=>k438 p10 hu p0 a7)
   let p12:=fun hu=>k247 hu p11
   let p13:=nn (fun hu=>k35 p12 hu a0)
   let p14:=fun hu=>k321 p13 hu
   let p15:=nn (fun hu=>k40 hu p14 a9)
   let p16:=fun hu=>k317 hu p15
   let p17:=fun hu=>k364 p13 hu
   let p18:=fun hu=>k182 p13 hu
   k435 p8 p16 p17 p18 a3 a5
  have k442:c 56 = 1 → c 49 ≠ 2 → c 36 ≠ 2 → c 4 ≠ 2 → c 9 ≠ 1 → c 58 = 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k393 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a3)
   let p2:=fun hu=>k412 p1 hu
   let p3:=fun hu=>k301 hu a5
   let p4:=nn (fun hu=>k51 p2 hu p3)
   let p5:=nn (fun hu=>k427 p4 hu a4 a3)
   let p6:=fun hu=>k185 hu p5
   let p7:=fun hu=>k224 hu a5
   let p8:=nn (fun hu=>k15 p6 hu p7)
   let p9:=fun hu=>k177 p8 hu
   let p10:=nn (fun hu=>k89 hu p9 a1)
   let p11:=fun hu=>k314 hu p10
   let p12:=fun hu=>k339 hu a5
   let p13:=nn (fun hu=>k18 p11 hu p12)
   let p14:=fun hu=>k244 p13 hu
   let p15:=nn (fun hu=>k70 hu p14 a2)
   let p16:=fun hu=>k380 hu p15
   let p17:=fun hu=>k257 hu a0
   let p18:=fun hu=>k173 hu a0
   let p19:=nn (fun hu=>k63 hu p18 a6)
   let p20:=fun hu=>k271 p19 hu
   let p21:=fun hu=>k358 p13 hu
   let p22:=nn (fun hu=>k73 p20 p21 hu)
   let p23:=fun hu=>k327 hu p22
   k31 p16 p17 p23
  have k443:c 7 = 1 → c 25 ≠ 0 → c 16 ≠ 2 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k38 hu p0 a2)
   let p2:=fun hu=>k311 p1 hu
   let p3:=fun hu=>k186 a0 hu
   let p4:=nn (fun hu=>k55 a1 p3 hu)
   let p5:=fun hu=>k362 hu p4
   k44 p2 a3 p5
  have k444:c 4 ≠ 2 → c 54 = 1 → c 56 ≠ 2 → c 57 ≠ 2 → c 58 = 2 → c 29 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k339 hu a4
   let p1:=fun hu=>k301 hu a4
   let p2:=fun hu=>k224 hu a4
   let p3:=nn (fun hu=>k441 hu a0 a1 a2 a3 p0 p1 p2 a5 a6)
   let p4:=fun hu=>k279 p3 hu
   let p5:=fun hu=>k183 p3 hu
   let p6:=fun hu=>k329 hu a1
   let p7:=fun hu=>k442 hu p4 p5 a0 p6 a4 a5
   let p8:=nn (fun hu=>k99 hu p7 a2)
   let p9:=fun hu=>k256 hu p8
   let p10:=fun hu=>k392 hu p8
   let p11:=nn (fun hu=>k10 p10 hu a0)
   let p12:=fun hu=>k413 p11 hu
   let p13:=nn (fun hu=>k51 hu p12 p1)
   let p14:=fun hu=>k201 p13 hu
   let p15:=fun hu=>k249 p3 hu
   let p16:=fun hu=>k341 hu a1
   let p17:=fun hu=>k443 hu p14 p15 p16
   let p18:=nn (fun hu=>k15 hu p17 p2)
   let p19:=fun hu=>k176 p18 hu
   let p20:=nn (fun hu=>k89 p19 hu p4)
   let p21:=fun hu=>k315 hu p20
   let p22:=nn (fun hu=>k18 hu p21 p0)
   let p23:=fun hu=>k243 p22 hu
   let p24:=nn (fun hu=>k70 p23 hu p5)
   let p25:=fun hu=>k381 hu p24
   let p26:=fun hu=>k357 p22 hu
   let p27:=fun hu=>k172 hu p8
   let p28:=nn (fun hu=>k63 p27 hu a5)
   let p29:=fun hu=>k272 p28 hu
   let p30:=nn (fun hu=>k73 p26 p29 hu)
   let p31:=fun hu=>k327 hu p30
   k31 p9 p25 p31
  have k445:c 15 = 2 → c 14 ≠ 0 → c 39 ≠ 1 → c 25 ≠ 0 → c 20 ≠ 1 → c 58 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k249 a0 hu
   let p1:=fun hu=>k443 hu a3 p0 a4
   let p2:=fun hu=>k224 hu a5
   let p3:=nn (fun hu=>k15 hu p1 p2)
   let p4:=fun hu=>k176 p3 hu
   let p5:=fun hu=>k279 a0 hu
   let p6:=nn (fun hu=>k89 p4 hu p5)
   let p7:=fun hu=>k315 hu p6
   let p8:=fun hu=>k339 hu a5
   let p9:=nn (fun hu=>k18 hu p7 p8)
   let p10:=fun hu=>k243 p9 hu
   let p11:=fun hu=>k183 a0 hu
   let p12:=nn (fun hu=>k70 p10 hu p11)
   let p13:=fun hu=>k381 hu p12
   let p14:=fun hu=>k357 p9 hu
   let p15:=nn (fun hu=>k73 p14 a2 hu)
   let p16:=fun hu=>k327 hu p15
   k31 a1 p13 p16
  have k446:c 54 = 1 → c 56 ≠ 2 → c 57 ≠ 2 → c 58 = 2 → c 29 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k329 hu a0
   let p1:=nn (fun hu=>k444 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k215 p1 hu
   let p3:=nn (fun hu=>k20 hu p0 p2)
   let p4:=fun hu=>k219 p3 hu
   let p5:=fun hu=>k253 p3 hu
   let p6:=nn (fun hu=>k63 p5 hu a4)
   let p7:=fun hu=>k272 p6 hu
   let p8:=fun hu=>k173 p6 hu
   let p9:=nn (fun hu=>k99 hu p8 a1)
   let p10:=fun hu=>k260 hu p9
   let p11:=fun hu=>k256 hu p9
   let p12:=fun hu=>k339 hu a3
   let p13:=fun hu=>k439 hu p7 p10 p11 p12 a5
   let p14:=fun hu=>k341 hu a0
   let p15:=fun hu=>k445 hu p11 p7 p4 p14 a3
   let p16:=nn (fun hu=>k35 p13 hu p15)
   let p17:=fun hu=>k407 p16 hu
   let p18:=nn (fun hu=>k102 hu p17 a2)
   let p19:=fun hu=>k285 hu p18
   let p20:=nn (fun hu=>k44 p19 p14 hu)
   let p21:=fun hu=>k313 hu p20
   let p22:=fun hu=>k443 hu p4 p21 p14
   let p23:=fun hu=>k224 hu a3
   let p24:=nn (fun hu=>k15 hu p22 p23)
   let p25:=fun hu=>k248 p16 hu
   let p26:=nn (fun hu=>k38 hu p25 p21)
   k204 p24 p26
  have k447:c 20 ≠ 1 → c 15 ≠ 2 → c 25 ≠ 0 → c 20 ≠ 0 → c 9 ≠ 0 → c 56 ≠ 2 → c 57 ≠ 2 → c 8 ≠ 2 → c 24 ≠ 2 → c 7 ≠ 2 → c 29 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k44 a3 a0 hu)
   let p1:=fun hu=>k362 p0 hu
   let p2:=nn (fun hu=>k55 a2 hu p1)
   let p3:=fun hu=>k202 hu p2
   let p4:=nn (fun hu=>k51 hu p3 a8)
   let p5:=fun hu=>k220 hu p2
   let p6:=nn (fun hu=>k20 a4 p5 hu)
   let p7:=fun hu=>k215 hu p6
   k440 p4 a1 p7 a0 a5 a6 a7 a9 a10 a11
  have k448:c 15 ≠ 2 → c 25 ≠ 0 → c 54 = 0 → c 56 ≠ 2 → c 57 ≠ 2 → c 8 ≠ 2 → c 24 ≠ 2 → c 7 ≠ 2 → c 29 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k340 hu a2
   let p1:=fun hu=>k328 hu a2
   let p2:=nn (fun hu=>k447 hu a0 a1 p0 p1 a3 a4 a5 a6 a7 a8 a9)
   let p3:=fun hu=>k47 p2 hu
   let p4:=nn (fun hu=>k431 a2 hu a1 p3)
   let p5:=fun hu=>k254 p4 hu
   let p6:=nn (fun hu=>k63 hu p5 a8)
   let p7:=fun hu=>k286 p2 hu
   let p8:=nn (fun hu=>k102 hu p7 a4)
   let p9:=fun hu=>k406 hu p8
   let p10:=nn (fun hu=>k35 p9 hu a0)
   let p11:=fun hu=>k364 p10 hu
   let p12:=fun hu=>k182 p10 hu
   let p13:=nn (fun hu=>k435 p6 hu p11 p12 a3 a5)
   let p14:=fun hu=>k321 p10 hu
   let p15:=nn (fun hu=>k40 hu p14 a9)
   k317 p13 p15
  have k449:c 20 = 1 → c 49 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 25 ≠ 0 → c 54 = 0 → c 56 ≠ 2 → c 58 = 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k312 hu a0
   let p1:=nn (fun hu=>k38 hu p0 a2)
   let p2:=fun hu=>k204 hu p1
   let p3:=fun hu=>k224 hu a7
   let p4:=nn (fun hu=>k15 p2 hu p3)
   let p5:=fun hu=>k177 p4 hu
   let p6:=nn (fun hu=>k89 hu p5 a1)
   let p7:=fun hu=>k314 hu p6
   let p8:=fun hu=>k339 hu a7
   let p9:=nn (fun hu=>k18 p7 hu p8)
   let p10:=fun hu=>k244 p9 hu
   let p11:=nn (fun hu=>k70 hu p10 a3)
   let p12:=fun hu=>k380 hu p11
   let p13:=fun hu=>k47 a0 hu
   let p14:=nn (fun hu=>k431 a5 hu a4 p13)
   let p15:=fun hu=>k254 p14 hu
   let p16:=nn (fun hu=>k63 hu p15 a8)
   let p17:=fun hu=>k172 p16 hu
   let p18:=nn (fun hu=>k99 p17 hu a6)
   let p19:=fun hu=>k257 hu p18
   let p20:=fun hu=>k271 p16 hu
   let p21:=fun hu=>k358 p9 hu
   let p22:=nn (fun hu=>k73 p20 p21 hu)
   let p23:=fun hu=>k327 hu p22
   k31 p12 p19 p23
  have k450:c 25 ≠ 0 → c 54 = 0 → c 56 ≠ 2 → c 57 ≠ 2 → c 58 = 2 → c 29 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k339 hu a4
   let p1:=fun hu=>k301 hu a4
   let p2:=fun hu=>k224 hu a4
   let p3:=nn (fun hu=>k448 hu a0 a1 a2 a3 p0 p1 p2 a5 a6)
   let p4:=fun hu=>k279 p3 hu
   let p5:=fun hu=>k183 p3 hu
   let p6:=fun hu=>k328 hu a1
   let p7:=fun hu=>k340 hu a1
   let p8:=fun hu=>k249 p3 hu
   let p9:=fun hu=>k449 hu p4 p8 p5 a0 a1 a2 a4 a5
   let p10:=nn (fun hu=>k44 p7 p9 hu)
   let p11:=fun hu=>k362 p10 hu
   let p12:=nn (fun hu=>k55 a0 hu p11)
   let p13:=fun hu=>k220 hu p12
   let p14:=nn (fun hu=>k20 p6 p13 hu)
   let p15:=fun hu=>k215 hu p14
   let p16:=fun hu=>k442 hu p4 p5 p15 p13 a4 a5
   let p17:=nn (fun hu=>k99 hu p16 a2)
   let p18:=fun hu=>k172 hu p17
   let p19:=nn (fun hu=>k63 p18 hu a5)
   let p20:=fun hu=>k256 hu p17
   let p21:=nn (fun hu=>k445 p3 p20 hu a0 p9 a4)
   k272 p19 p21
  have k451:c 9 ≠ 1 → c 15 = 2 → c 4 ≠ 1 → c 9 ≠ 0 → c 56 ≠ 2 → c 58 = 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k20 a3 a0 hu)
   let p1:=fun hu=>k215 hu p0
   let p2:=nn (fun hu=>k10 hu a2 p1)
   let p3:=fun hu=>k279 a1 hu
   let p4:=fun hu=>k183 a1 hu
   let p5:=fun hu=>k442 hu p3 p4 p1 a0 a5 a6
   let p6:=nn (fun hu=>k99 hu p5 a4)
   k392 p2 p6
  have k452:c 15 = 2 → c 4 ≠ 1 → c 49 ≠ 1 → c 9 ≠ 0 → c 56 ≠ 2 → c 58 = 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k279 a0 hu
   let p1:=nn (fun hu=>k89 hu a2 p0)
   let p2:=fun hu=>k314 hu p1
   let p3:=fun hu=>k339 hu a5
   let p4:=nn (fun hu=>k18 p2 hu p3)
   let p5:=fun hu=>k244 p4 hu
   let p6:=fun hu=>k183 a0 hu
   let p7:=nn (fun hu=>k70 hu p5 p6)
   let p8:=fun hu=>k380 hu p7
   let p9:=nn (fun hu=>k451 hu a0 a1 a3 a4 a5 a6)
   let p10:=fun hu=>k254 p9 hu
   let p11:=nn (fun hu=>k63 hu p10 a6)
   let p12:=fun hu=>k172 p11 hu
   let p13:=nn (fun hu=>k99 p12 hu a4)
   let p14:=fun hu=>k257 hu p13
   let p15:=fun hu=>k271 p11 hu
   let p16:=fun hu=>k358 p4 hu
   let p17:=nn (fun hu=>k73 p15 p16 hu)
   let p18:=fun hu=>k327 hu p17
   k31 p8 p14 p18
  have k453:c 15 = 1 → c 29 = 0 → c 56 ≠ 2 → c 8 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k364 a0 hu
   let p1:=fun hu=>k182 a0 hu
   let p2:=nn (fun hu=>k435 a1 hu p0 p1 a2 a3)
   let p3:=fun hu=>k321 a0 hu
   let p4:=nn (fun hu=>k40 hu p3 a4)
   k317 p2 p4
  have k454:c 15 = 0 → c 25 = 0 → c 57 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 a0 hu
   let p1:=nn (fun hu=>k438 a1 p0 hu a3)
   let p2:=fun hu=>k406 a0 hu
   let p3:=nn (fun hu=>k102 p2 hu a2)
   k286 p1 p3
  have k455:c 56 ≠ 2 → c 57 ≠ 2 → c 58 = 2 → c 60 = 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k212 hu a3
   let p1:=fun hu=>k446 hu a0 a1 a2 p0 a4
   let p2:=fun hu=>k165 hu a3
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=nn (fun hu=>k450 hu p3 a0 a1 a2 p0 a4)
   let p5:=fun hu=>k224 hu a2
   let p6:=fun hu=>k454 hu p4 a1 p5
   let p7:=fun hu=>k201 hu p4
   let p8:=fun hu=>k301 hu a2
   let p9:=nn (fun hu=>k51 p7 hu p8)
   let p10:=fun hu=>k413 hu p9
   let p11:=fun hu=>k185 hu p4
   let p12:=nn (fun hu=>k15 p11 hu p5)
   let p13:=fun hu=>k177 p12 hu
   let p14:=fun hu=>k328 hu p3
   let p15:=fun hu=>k452 hu p10 p13 p14 a0 a2 p0
   let p16:=nn (fun hu=>k35 p6 hu p15)
   let p17:=fun hu=>k339 hu a2
   let p18:=fun hu=>k453 p16 hu a0 p17 a4
   let p19:=nn (fun hu=>k63 p18 hu p0)
   let p20:=fun hu=>k173 p19 hu
   let p21:=nn (fun hu=>k99 hu p20 a0)
   let p22:=fun hu=>k392 hu p21
   let p23:=fun hu=>k254 hu p19
   let p24:=nn (fun hu=>k20 p14 p23 hu)
   let p25:=fun hu=>k215 hu p24
   k10 p22 p10 p25
  have k456:c 12 = 0 → c 37 ≠ 2 → c 38 ≠ 1 → c 41 ≠ 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=nn (fun hu=>k80 p0 hu a3)
   let p2:=fun hu=>k404 hu p1
   let p3:=fun hu=>k268 a0 hu
   let p4:=nn (fun hu=>k72 p3 a2 hu)
   let p5:=fun hu=>k218 hu p4
   let p6:=nn (fun hu=>k7 hu p2 p5)
   let p7:=fun hu=>k119 p6 hu
   let p8:=nn (fun hu=>k71 p7 hu a1)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k375 p6 hu
   let p11:=fun hu=>k425 hu
   let p12:=fun hu=>k336 hu p4
   let p13:=nn (fun hu=>k58 p11 hu p12)
   let p14:=fun hu=>k306 p13 hu
   let p15:=nn (fun hu=>k69 p10 p14 hu)
   let p16:=fun hu=>k310 hu p15
   let p17:=nn (fun hu=>k12 hu p9 p16)
   let p18:=fun hu=>k147 p17 hu
   let p19:=fun hu=>k424 hu
   let p20:=fun hu=>k387 hu p15
   let p21:=nn (fun hu=>k66 p19 hu p20)
   let p22:=fun hu=>k355 hu p21
   k48 p18 p22 a4
  have k457:c 47 = 0 → c 10 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k294 hu a0
   let p1:=nn (fun hu=>k82 p0 hu a2)
   let p2:=fun hu=>k117 hu p1
   let p3:=fun hu=>k233 hu a0
   let p4:=fun hu=>k423 hu
   let p5:=nn (fun hu=>k68 p3 p4 hu)
   let p6:=fun hu=>k267 hu p5
   k24 a1 p2 p6
  have k458:c 38 ≠ 1 → c 12 = 0 → c 41 ≠ 2 → c 59 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k418 hu
   let p1:=fun hu=>k152 hu a3
   let p2:=nn (fun hu=>k456 a1 hu a0 a2 p1)
   let p3:=fun hu=>k236 hu p2
   let p4:=nn (fun hu=>k67 hu p0 p3)
   let p5:=fun hu=>k297 hu p4
   let p6:=fun hu=>k125 hu a3
   let p7:=nn (fun hu=>k14 p5 hu p6)
   let p8:=fun hu=>k389 hu p7
   let p9:=fun hu=>k190 hu p2
   let p10:=nn (fun hu=>k12 hu p8 p9)
   let p11:=fun hu=>k147 p10 hu
   let p12:=fun hu=>k424 hu
   let p13:=fun hu=>k291 a1 hu
   let p14:=nn (fun hu=>k80 p13 hu a2)
   let p15:=fun hu=>k404 hu p14
   let p16:=fun hu=>k121 hu p2
   let p17:=nn (fun hu=>k7 hu p15 p16)
   let p18:=fun hu=>k375 p17 hu
   let p19:=fun hu=>k425 hu
   let p20:=fun hu=>k268 a1 hu
   let p21:=nn (fun hu=>k72 p20 a0 hu)
   let p22:=fun hu=>k336 hu p21
   let p23:=nn (fun hu=>k58 p19 hu p22)
   let p24:=fun hu=>k306 p23 hu
   let p25:=nn (fun hu=>k69 p18 p24 hu)
   let p26:=fun hu=>k387 hu p25
   let p27:=nn (fun hu=>k66 p12 hu p26)
   let p28:=fun hu=>k355 hu p27
   k48 p11 p28 p1
  have k459:c 38 = 1 → c 52 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k367 a0 hu
   let p1:=nn (fun hu=>k93 hu p0 a1)
   let p2:=fun hu=>k122 hu p1
   let p3:=fun hu=>k417 hu
   let p4:=fun hu=>k425 hu
   let p5:=fun hu=>k335 hu a0
   let p6:=nn (fun hu=>k58 p4 p5 hu)
   let p7:=fun hu=>k283 p6 hu
   k85 p2 p3 p7
  have k460:c 10 = 0 → c 55 ≠ 0 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k280 a0 hu
   let p1:=nn (fun hu=>k86 p0 hu a2)
   let p2:=fun hu=>k343 p1 hu
   let p3:=fun hu=>k302 a0 hu
   let p4:=fun hu=>k415 hu
   let p5:=nn (fun hu=>k49 p3 p4 hu)
   let p6:=fun hu=>k194 p5 hu
   k98 a1 p2 p6
  have k461:c 10 ≠ 0 → c 47 = 0 → c 50 ≠ 1 → c 23 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k457 a1 a0 hu)
   let p1:=fun hu=>k118 hu p0
   let p2:=nn (fun hu=>k24 a0 hu p1)
   let p3:=fun hu=>k281 p2 hu
   let p4:=nn (fun hu=>k86 hu p3 a4)
   let p5:=fun hu=>k240 hu p4
   let p6:=fun hu=>k347 p0 hu
   let p7:=nn (fun hu=>k91 hu a2 p6)
   let p8:=fun hu=>k207 hu p7
   let p9:=nn (fun hu=>k50 p8 hu a3)
   let p10:=fun hu=>k199 hu p9
   let p11:=fun hu=>k230 hu p0
   k30 p5 p10 p11
  have k462:c 55 = 0 → c 21 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k424 hu
   let p1:=fun hu=>k169 hu a0
   let p2:=nn (fun hu=>k48 p1 hu a1)
   let p3:=fun hu=>k355 p2 hu
   let p4:=fun hu=>k157 hu a0
   let p5:=fun hu=>k416 hu
   let p6:=nn (fun hu=>k81 p4 p5 hu)
   let p7:=fun hu=>k246 hu p6
   k66 p0 p3 p7
  have k463:c 37 = 2 → c 5 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k418 hu
   let p1:=fun hu=>k236 hu a0
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k297 hu p2
   let p4:=fun hu=>k190 hu a0
   let p5:=nn (fun hu=>k12 a1 hu p4)
   let p6:=fun hu=>k389 p5 hu
   k14 p3 p6 a2
  have k464:c 35 = 2 → c 5 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k310 hu a0
   let p1:=nn (fun hu=>k12 hu a1 p0)
   let p2:=fun hu=>k147 p1 hu
   let p3:=fun hu=>k424 hu
   let p4:=fun hu=>k387 hu a0
   let p5:=nn (fun hu=>k66 p3 hu p4)
   let p6:=fun hu=>k355 hu p5
   k48 p2 p6 a2
  have k465:c 12 = 1 → c 47 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=nn (fun hu=>k80 hu p0 a2)
   let p2:=fun hu=>k397 p1 hu
   let p3:=fun hu=>k422 hu
   let p4:=fun hu=>k370 a0 hu
   let p5:=nn (fun hu=>k87 a1 p4 hu)
   let p6:=fun hu=>k155 p5 hu
   k94 p2 p3 p6
  have k466:c 50 = 0 → c 43 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k152 hu a2
   let p1:=fun hu=>k462 hu p0
   let p2:=fun hu=>k128 hu a2
   let p3:=fun hu=>k460 hu p1 p2
   let p4:=fun hu=>k345 hu a0
   let p5:=nn (fun hu=>k82 p4 a1 hu)
   let p6:=fun hu=>k118 hu p5
   let p7:=nn (fun hu=>k24 p3 hu p6)
   let p8:=fun hu=>k281 p7 hu
   let p9:=nn (fun hu=>k86 hu p8 p2)
   let p10:=fun hu=>k240 hu p9
   let p11:=fun hu=>k230 hu p5
   let p12:=nn (fun hu=>k30 p10 hu p11)
   let p13:=fun hu=>k196 hu p12
   let p14:=fun hu=>k265 hu a2
   let p15:=nn (fun hu=>k9 hu p13 p14)
   let p16:=fun hu=>k395 p15 hu
   let p17:=fun hu=>k421 hu
   let p18:=fun hu=>k207 hu a0
   let p19:=fun hu=>k199 p12 hu
   let p20:=nn (fun hu=>k50 p18 p19 hu)
   let p21:=fun hu=>k379 p20 hu
   k88 p16 p17 p21
  have k467:c 13 = 0 → c 43 ≠ 1 → c 59 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k152 hu a2
   let p1:=fun hu=>k462 hu p0
   let p2:=fun hu=>k128 hu a2
   let p3:=fun hu=>k460 hu p1 p2
   let p4:=fun hu=>k240 a0 hu
   let p5:=nn (fun hu=>k86 p4 hu p2)
   let p6:=fun hu=>k281 hu p5
   let p7:=fun hu=>k228 a0 hu
   let p8:=nn (fun hu=>k82 p7 a1 hu)
   let p9:=fun hu=>k118 hu p8
   k24 p3 p6 p9
  have k468:c 58 = 2 → c 15 ≠ 2 → c 50 = 1 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k275 hu a2
   let p1:=fun hu=>k437 hu a0 a3 a4
   let p2:=fun hu=>k411 hu a4
   let p3:=nn (fun hu=>k455 hu p1 a0 a3 p2)
   let p4:=fun hu=>k262 hu p3
   let p5:=nn (fun hu=>k2 hu p0 p4)
   let p6:=fun hu=>k317 p5 hu
   let p7:=nn (fun hu=>k40 p6 hu p2)
   let p8:=fun hu=>k321 hu p7
   let p9:=nn (fun hu=>k35 hu p8 a1)
   let p10:=fun hu=>k406 p9 hu
   let p11:=nn (fun hu=>k102 p10 hu p1)
   let p12:=fun hu=>k286 hu p11
   let p13:=fun hu=>k224 hu a0
   let p14:=fun hu=>k454 p9 hu p1 p13
   let p15:=fun hu=>k167 hu a2
   let p16:=fun hu=>k394 hu p3
   let p17:=nn (fun hu=>k10 hu p15 p16)
   let p18:=fun hu=>k412 p17 hu
   let p19:=fun hu=>k301 hu a0
   let p20:=nn (fun hu=>k51 p18 hu p19)
   let p21:=fun hu=>k202 p20 hu
   let p22:=nn (fun hu=>k55 p14 p21 hu)
   let p23:=fun hu=>k362 hu p22
   let p24:=nn (fun hu=>k44 hu p12 p23)
   let p25:=fun hu=>k340 p24 hu
   let p26:=nn (fun hu=>k427 p20 p14 hu p16)
   let p27:=fun hu=>k329 p26 hu
   let p28:=fun hu=>k165 hu a3
   k95 p25 p27 p28
  have k469:c 28 = 1 → c 7 ≠ 1 → c 49 ≠ 0 → c 36 ≠ 0 → c 14 ≠ 2 → c 58 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=fun hu=>k130 a0 hu
   let p2:=nn (fun hu=>k104 hu p1 a5)
   let p3:=fun hu=>k337 hu p2
   let p4:=fun hu=>k222 hu p2
   let p5:=nn (fun hu=>k15 p4 a1 hu)
   let p6:=fun hu=>k178 p5 hu
   let p7:=nn (fun hu=>k89 a2 hu p6)
   let p8:=fun hu=>k315 hu p7
   let p9:=nn (fun hu=>k18 p3 p8 hu)
   let p10:=fun hu=>k359 p9 hu
   let p11:=nn (fun hu=>k73 hu p0 p10)
   let p12:=fun hu=>k325 hu p11
   let p13:=fun hu=>k245 p9 hu
   let p14:=nn (fun hu=>k70 a3 hu p13)
   let p15:=fun hu=>k381 hu p14
   k31 p12 p15 a4
  have k470:c 28 = 0 → c 24 ≠ 0 → c 58 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k104 p0 hu a2)
   let p2:=fun hu=>k300 hu p1
   let p3:=fun hu=>k250 hu a0
   let p4:=nn (fun hu=>k4 p3 a3 hu)
   let p5:=fun hu=>k239 p4 hu
   k51 a1 p2 p5
  have k471:c 25 = 0 → c 7 ≠ 2 → c 11 ≠ 1 → c 15 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k454 a3 a0 hu a1)
   let p1:=fun hu=>k137 hu p0
   let p2:=nn (fun hu=>k26 hu a2 p1)
   let p3:=fun hu=>k247 a3 hu
   let p4:=nn (fun hu=>k438 a0 p3 hu a1)
   let p5:=fun hu=>k341 p4 hu
   let p6:=nn (fun hu=>k95 hu p5 a4)
   k142 p2 p6
  have k472:c 56 = 2 → c 15 ≠ 2 → c 50 = 1 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k275 hu a2
   let p1:=fun hu=>k262 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k317 p2 hu
   let p4:=fun hu=>k411 hu a4
   let p5:=nn (fun hu=>k40 p3 hu p4)
   let p6:=fun hu=>k321 hu p5
   let p7:=nn (fun hu=>k35 hu p6 a1)
   let p8:=fun hu=>k406 p7 hu
   let p9:=fun hu=>k167 hu a2
   let p10:=fun hu=>k394 hu a0
   let p11:=nn (fun hu=>k10 hu p9 p10)
   let p12:=fun hu=>k412 p11 hu
   let p13:=fun hu=>k468 hu a1 a2 a3 a4
   let p14:=fun hu=>k179 hu a2
   let p15:=fun hu=>k470 hu p12 p13 p14
   let p16:=fun hu=>k385 hu a3
   let p17:=nn (fun hu=>k60 p15 hu p16)
   let p18:=fun hu=>k277 p7 hu
   let p19:=fun hu=>k181 p7 hu
   let p20:=fun hu=>k258 hu a0
   let p21:=nn (fun hu=>k469 p17 hu p18 p19 p20 p13)
   let p22:=fun hu=>k17 p21 hu
   let p23:=fun hu=>k110 p7 hu
   let p24:=fun hu=>k115 hu a4
   let p25:=nn (fun hu=>k59 p23 hu p24)
   let p26:=fun hu=>k226 hu p25
   let p27:=fun hu=>k165 hu a3
   let p28:=fun hu=>k471 hu p22 p26 p7 p27
   let p29:=fun hu=>k186 p21 hu
   let p30:=nn (fun hu=>k55 p28 p29 hu)
   let p31:=fun hu=>k203 hu p30
   let p32:=fun hu=>k430 a0 hu p31 p27 a4
   let p33:=nn (fun hu=>k102 p8 hu p32)
   let p34:=fun hu=>k286 hu p33
   let p35:=fun hu=>k247 p7 hu
   let p36:=fun hu=>k205 p21 hu
   let p37:=nn (fun hu=>k38 p35 p36 hu)
   let p38:=fun hu=>k313 p37 hu
   let p39:=nn (fun hu=>k44 hu p34 p38)
   let p40:=fun hu=>k213 p11 hu
   let p41:=fun hu=>k221 hu p30
   let p42:=nn (fun hu=>k20 p40 hu p41)
   let p43:=fun hu=>k329 p42 hu
   let p44:=nn (fun hu=>k95 hu p43 p27)
   k340 p39 p44
  have k473:c 54 = 0 → c 24 ≠ 2 → c 8 ≠ 2 → c 25 ≠ 0 → c 7 ≠ 2 → c 56 ≠ 2 → c 15 ≠ 2 → c 4 ≠ 1 → c 29 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k436 a0 a7 a5 a6 hu a2 a8 a9)
   let p1:=fun hu=>k411 hu a9
   let p2:=nn (fun hu=>k448 a6 a3 a0 a5 hu a2 a1 a4 a8 p1)
   k137 p0 p2
  have k474:c 7 = 1 → c 7 ≠ 2 → c 15 = 0 → c 56 ≠ 2 → c 58 ≠ 2 → c 15 ≠ 2 → c 4 ≠ 1 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k104 hu p0 a4)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k385 hu a7
   let p4:=nn (fun hu=>k60 p2 hu p3)
   let p5:=fun hu=>k289 p4 hu
   let p6:=fun hu=>k110 a2 hu
   let p7:=fun hu=>k115 hu a8
   let p8:=nn (fun hu=>k59 p6 hu p7)
   let p9:=fun hu=>k226 hu p8
   let p10:=fun hu=>k165 hu a7
   let p11:=fun hu=>k471 hu a1 p9 a2 p10
   let p12:=fun hu=>k186 a0 hu
   let p13:=nn (fun hu=>k55 p11 p12 hu)
   let p14:=fun hu=>k203 hu p13
   let p15:=fun hu=>k277 a2 hu
   let p16:=fun hu=>k177 a0 hu
   let p17:=nn (fun hu=>k89 p15 p16 hu)
   let p18:=fun hu=>k316 hu p17
   let p19:=fun hu=>k212 hu a7
   let p20:=fun hu=>k473 hu p14 p18 p11 a1 a3 a5 a6 p19 a8
   let p21:=nn (fun hu=>k95 p20 hu p10)
   let p22:=fun hu=>k329 hu p21
   let p23:=fun hu=>k221 hu p13
   let p24:=nn (fun hu=>k20 hu p22 p23)
   let p25:=fun hu=>k253 p24 hu
   let p26:=nn (fun hu=>k63 p25 hu p19)
   let p27:=fun hu=>k173 p26 hu
   let p28:=nn (fun hu=>k99 hu p27 a3)
   let p29:=fun hu=>k260 hu p28
   let p30:=fun hu=>k256 hu p28
   let p31:=fun hu=>k411 hu a8
   k439 a2 p5 p29 p30 p18 p31
  have k475:c 29 = 1 → c 39 ≠ 0 → c 15 = 0 → c 56 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=fun hu=>k173 a0 hu
   let p2:=nn (fun hu=>k99 hu p1 a3)
   let p3:=fun hu=>k260 hu p2
   let p4:=fun hu=>k256 hu p2
   let p5:=nn (fun hu=>k73 a1 p0 hu)
   let p6:=fun hu=>k359 hu p5
   k439 a2 p0 p3 p4 p6 a4
  have k476:c 7 ≠ 2 → c 15 = 0 → c 15 ≠ 2 → c 50 = 1 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k406 a1 hu
   let p1:=fun hu=>k472 hu a2 a3 a4 a5
   let p2:=fun hu=>k468 hu a2 a3 a4 a5
   let p3:=fun hu=>k167 hu a3
   let p4:=fun hu=>k474 hu a0 a1 p1 p2 a2 p3 a4 a5
   let p5:=nn (fun hu=>k15 hu p4 a0)
   let p6:=fun hu=>k222 p5 hu
   let p7:=nn (fun hu=>k104 p6 hu p2)
   let p8:=fun hu=>k130 hu p7
   let p9:=fun hu=>k385 hu a4
   let p10:=nn (fun hu=>k60 hu p8 p9)
   let p11:=fun hu=>k288 p10 hu
   let p12:=fun hu=>k411 hu a5
   let p13:=fun hu=>k475 hu p11 a1 p1 p12
   let p14:=fun hu=>k212 hu a4
   let p15:=nn (fun hu=>k63 hu p13 p14)
   let p16:=fun hu=>k253 hu p15
   let p17:=fun hu=>k179 hu a3
   let p18:=nn (fun hu=>k470 p10 hu p2 p17)
   let p19:=fun hu=>k412 hu p18
   let p20:=nn (fun hu=>k10 p19 p3 hu)
   let p21:=fun hu=>k215 p20 hu
   let p22:=nn (fun hu=>k20 p16 hu p21)
   let p23:=fun hu=>k329 p22 hu
   let p24:=fun hu=>k165 hu a4
   let p25:=nn (fun hu=>k95 hu p23 p24)
   let p26:=fun hu=>k340 hu p25
   let p27:=fun hu=>k185 p5 hu
   let p28:=fun hu=>k220 p22 hu
   let p29:=nn (fun hu=>k55 p27 p28 hu)
   let p30:=fun hu=>k362 hu p29
   let p31:=nn (fun hu=>k44 p26 hu p30)
   let p32:=fun hu=>k286 p31 hu
   let p33:=fun hu=>k142 hu p25
   let p34:=fun hu=>k110 a1 hu
   let p35:=fun hu=>k115 hu a5
   let p36:=nn (fun hu=>k59 p34 hu p35)
   let p37:=fun hu=>k226 hu p36
   let p38:=nn (fun hu=>k26 p33 p37 hu)
   let p39:=fun hu=>k137 p38 hu
   k102 p0 p32 p39
  have k477:c 24 = 0 → c 9 ≠ 0 → c 25 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 a0 hu
   let p1:=nn (fun hu=>k55 p0 hu a2)
   let p2:=fun hu=>k220 hu p1
   let p3:=fun hu=>k412 hu a0
   let p4:=nn (fun hu=>k10 p3 a3 hu)
   let p5:=fun hu=>k215 p4 hu
   k20 a1 p2 p5
  have k478:c 29 = 0 → c 25 ≠ 2 → c 7 ≠ 1 → c 49 ≠ 0 → c 36 ≠ 0 → c 58 ≠ 2 → c 50 = 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k253 hu a0
   let p1:=fun hu=>k167 hu a6
   let p2:=fun hu=>k477 hu p0 a1 p1
   let p3:=fun hu=>k179 hu a6
   let p4:=fun hu=>k470 hu p2 a5 p3
   let p5:=nn (fun hu=>k60 p4 hu a7)
   let p6:=nn (fun hu=>k469 p5 a2 a3 a4 hu a5)
   let p7:=fun hu=>k271 a0 hu
   let p8:=fun hu=>k289 p5 hu
   let p9:=nn (fun hu=>k73 p7 p8 hu)
   k327 p6 p9
  have k479:c 15 = 0 → c 15 ≠ 2 → c 50 = 1 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k476 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k187 p0 hu
   let p2:=fun hu=>k17 hu p0
   let p3:=fun hu=>k277 a0 hu
   let p4:=fun hu=>k181 a0 hu
   let p5:=fun hu=>k468 hu a1 a2 a3 a4
   let p6:=fun hu=>k385 hu a3
   let p7:=fun hu=>k478 hu p1 p2 p3 p4 p5 a2 p6
   let p8:=fun hu=>k212 hu a3
   let p9:=nn (fun hu=>k63 p7 hu p8)
   let p10:=fun hu=>k472 hu a1 a2 a3 a4
   let p11:=fun hu=>k411 hu a4
   let p12:=nn (fun hu=>k475 p9 hu a0 p10 p11)
   let p13:=fun hu=>k288 hu p12
   let p14:=nn (fun hu=>k60 p13 hu p6)
   let p15:=fun hu=>k130 p14 hu
   let p16:=nn (fun hu=>k104 hu p15 p5)
   let p17:=fun hu=>k299 hu p16
   let p18:=fun hu=>k173 p9 hu
   let p19:=nn (fun hu=>k99 hu p18 p10)
   let p20:=fun hu=>k392 hu p19
   let p21:=fun hu=>k167 hu a2
   let p22:=nn (fun hu=>k10 p20 p21 hu)
   let p23:=fun hu=>k414 p22 hu
   let p24:=nn (fun hu=>k51 p17 hu p23)
   let p25:=fun hu=>k254 hu p9
   let p26:=fun hu=>k215 p22 hu
   let p27:=nn (fun hu=>k20 hu p25 p26)
   let p28:=fun hu=>k219 p27 hu
   let p29:=nn (fun hu=>k55 p28 hu p1)
   k202 p24 p29
  have k480:c 29 = 1 → c 11 ≠ 0 → c 57 ≠ 1 → c 49 ≠ 1 → c 16 ≠ 1 → c 56 ≠ 2 → c 58 ≠ 2 → c 4 ≠ 1 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k254 hu a0
   let p1:=fun hu=>k173 a0 hu
   let p2:=nn (fun hu=>k99 hu p1 a5)
   let p3:=fun hu=>k392 hu p2
   let p4:=nn (fun hu=>k10 p3 a7 hu)
   let p5:=fun hu=>k215 p4 hu
   let p6:=nn (fun hu=>k20 hu p0 p5)
   let p7:=fun hu=>k219 p6 hu
   let p8:=fun hu=>k328 p6 hu
   let p9:=fun hu=>k165 hu a8
   let p10:=nn (fun hu=>k95 p8 hu p9)
   let p11:=fun hu=>k143 hu p10
   let p12:=nn (fun hu=>k26 a1 p11 hu)
   let p13:=fun hu=>k137 p12 hu
   let p14:=nn (fun hu=>k102 hu a2 p13)
   let p15:=fun hu=>k285 hu p14
   let p16:=fun hu=>k341 hu p10
   let p17:=nn (fun hu=>k44 p15 p16 hu)
   let p18:=fun hu=>k362 p17 hu
   let p19:=nn (fun hu=>k55 p7 hu p18)
   let p20:=fun hu=>k202 hu p19
   let p21:=fun hu=>k414 p4 hu
   let p22:=nn (fun hu=>k51 hu p20 p21)
   let p23:=fun hu=>k299 p22 hu
   let p24:=nn (fun hu=>k104 p23 hu a6)
   let p25:=fun hu=>k130 hu p24
   let p26:=fun hu=>k385 hu a8
   let p27:=nn (fun hu=>k60 hu p25 p26)
   let p28:=fun hu=>k288 p27 hu
   let p29:=fun hu=>k272 a0 hu
   let p30:=fun hu=>k313 hu p17
   let p31:=nn (fun hu=>k38 hu a4 p30)
   let p32:=fun hu=>k204 hu p31
   let p33:=fun hu=>k443 hu p7 p30 p16
   let p34:=nn (fun hu=>k15 p32 p33 hu)
   let p35:=fun hu=>k178 p34 hu
   let p36:=nn (fun hu=>k89 hu a3 p35)
   let p37:=fun hu=>k314 hu p36
   let p38:=fun hu=>k338 hu p24
   let p39:=nn (fun hu=>k18 p37 p38 hu)
   let p40:=fun hu=>k359 p39 hu
   k73 p28 p29 p40
  have k481:c 15 ≠ 2 → c 50 = 1 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k479 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k35 p0 hu a0)
   let p2:=fun hu=>k278 p1 hu
   let p3:=fun hu=>k111 p1 hu
   let p4:=fun hu=>k115 hu a3
   let p5:=nn (fun hu=>k59 hu p3 p4)
   let p6:=fun hu=>k225 hu p5
   let p7:=fun hu=>k407 p1 hu
   let p8:=fun hu=>k248 p1 hu
   let p9:=fun hu=>k472 hu a0 a1 a2 a3
   let p10:=fun hu=>k468 hu a0 a1 a2 a3
   let p11:=fun hu=>k167 hu a1
   let p12:=fun hu=>k480 hu p6 p7 p2 p8 p9 p10 p11 a2
   let p13:=fun hu=>k212 hu a2
   let p14:=nn (fun hu=>k63 hu p12 p13)
   let p15:=fun hu=>k321 p1 hu
   let p16:=fun hu=>k411 hu a3
   let p17:=nn (fun hu=>k40 hu p15 p16)
   let p18:=fun hu=>k317 hu p17
   let p19:=fun hu=>k364 p1 hu
   let p20:=fun hu=>k182 p1 hu
   let p21:=nn (fun hu=>k435 p14 p18 p19 p20 p9 hu)
   let p22:=fun hu=>k316 p21 hu
   let p23:=nn (fun hu=>k89 hu p2 p22)
   let p24:=fun hu=>k176 hu p23
   let p25:=fun hu=>k271 p14 hu
   let p26:=fun hu=>k359 p21 hu
   let p27:=nn (fun hu=>k73 p25 hu p26)
   let p28:=fun hu=>k289 hu p27
   let p29:=fun hu=>k385 hu a2
   let p30:=nn (fun hu=>k60 hu p28 p29)
   let p31:=fun hu=>k129 p30 hu
   let p32:=nn (fun hu=>k104 p31 hu p10)
   let p33:=fun hu=>k223 hu p32
   let p34:=fun hu=>k179 hu a1
   let p35:=nn (fun hu=>k470 p30 hu p10 p34)
   let p36:=fun hu=>k253 hu p14
   let p37:=nn (fun hu=>k477 p35 p36 hu p11)
   let p38:=fun hu=>k187 hu p37
   k15 p24 p33 p38
  have k482:c 25 = 2 → c 7 ≠ 2 → c 58 ≠ 0 → c 9 ≠ 0 → c 18 ≠ 2 → c 49 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 0 ≠ 1 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k20 a3 hu p0)
   let p2:=fun hu=>k329 p1 hu
   let p3:=fun hu=>k165 hu a9
   let p4:=nn (fun hu=>k95 hu p2 p3)
   let p5:=fun hu=>k340 hu p4
   let p6:=fun hu=>k362 hu a0
   let p7:=nn (fun hu=>k44 p5 hu p6)
   let p8:=fun hu=>k312 hu p7
   let p9:=nn (fun hu=>k38 hu p8 a6)
   let p10:=fun hu=>k204 hu p9
   let p11:=nn (fun hu=>k15 p10 hu a1)
   let p12:=fun hu=>k177 p11 hu
   let p13:=nn (fun hu=>k89 hu p12 a5)
   let p14:=fun hu=>k314 hu p13
   let p15:=fun hu=>k223 p11 hu
   let p16:=nn (fun hu=>k104 a2 p15 hu)
   let p17:=fun hu=>k339 hu p16
   let p18:=nn (fun hu=>k18 p14 hu p17)
   let p19:=fun hu=>k244 p18 hu
   let p20:=nn (fun hu=>k70 hu p19 a7)
   let p21:=fun hu=>k380 hu p20
   let p22:=fun hu=>k57 hu a0
   let p23:=fun hu=>k212 hu a9
   let p24:=nn (fun hu=>k449 p7 a5 a6 a7 p22 p4 hu p16 p23)
   let p25:=fun hu=>k258 hu p24
   let p26:=nn (fun hu=>k31 p21 hu p25)
   let p27:=fun hu=>k262 hu p24
   let p28:=nn (fun hu=>k2 hu a8 p27)
   let p29:=fun hu=>k352 p28 hu
   let p30:=nn (fun hu=>k41 p29 hu a4)
   k133 p26 p30
  have k483:c 7 ≠ 2 → c 28 = 0 → c 9 ≠ 0 → c 57 ≠ 2 → c 18 ≠ 2 → c 49 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 0 ≠ 1 → c 1 ≠ 1 → c 4 ≠ 1 → c 60 = 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k129 a1 hu
   let p1:=fun hu=>k482 hu a0 p0 a2 a4 a5 a6 a7 a8 a11
   let p2:=fun hu=>k477 hu a2 p1 a10
   let p3:=nn (fun hu=>k470 a1 p2 hu a9)
   let p4:=nn (fun hu=>k455 hu a3 p3 a11 a12)
   let p5:=fun hu=>k262 hu p4
   let p6:=nn (fun hu=>k2 hu a8 p5)
   let p7:=fun hu=>k352 p6 hu
   let p8:=nn (fun hu=>k41 p7 hu a4)
   let p9:=fun hu=>k133 hu p8
   let p10:=fun hu=>k258 hu p4
   let p11:=nn (fun hu=>k31 hu p9 p10)
   let p12:=fun hu=>k250 hu a1
   let p13:=nn (fun hu=>k4 p12 a9 hu)
   let p14:=fun hu=>k239 p13 hu
   let p15:=nn (fun hu=>k51 p2 hu p14)
   let p16:=fun hu=>k202 p15 hu
   let p17:=nn (fun hu=>k55 hu p16 p1)
   let p18:=fun hu=>k185 hu p17
   let p19:=nn (fun hu=>k15 p18 hu a0)
   let p20:=fun hu=>k177 p19 hu
   let p21:=nn (fun hu=>k89 hu p20 a5)
   let p22:=fun hu=>k314 hu p21
   let p23:=fun hu=>k339 hu p3
   let p24:=nn (fun hu=>k18 p22 hu p23)
   let p25:=fun hu=>k244 p24 hu
   let p26:=nn (fun hu=>k70 hu p25 a7)
   k380 p11 p26
  have k484:c 28 = 0 → c 9 ≠ 0 → c 17 ≠ 2 → c 57 ≠ 2 → c 18 ≠ 2 → c 49 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 0 ≠ 1 → c 1 ≠ 1 → c 4 ≠ 1 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k483 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a2)
   let p1:=fun hu=>k224 p0 hu
   let p2:=nn (fun hu=>k470 a0 hu p1 a9)
   let p3:=fun hu=>k187 p0 hu
   k477 p2 a1 p3 a10
  have k485:c 14 = 1 → c 56 ≠ 0 → c 18 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=nn (fun hu=>k41 hu p0 a2)
   let p2:=fun hu=>k352 hu p1
   let p3:=fun hu=>k257 a0 hu
   let p4:=nn (fun hu=>k99 a1 p3 hu)
   let p5:=fun hu=>k262 hu p4
   k2 p2 a3 p5
  have k486:c 29 = 0 → c 57 ≠ 2 → c 18 ≠ 2 → c 49 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 0 ≠ 1 → c 1 ≠ 1 → c 4 ≠ 1 → c 60 = 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k253 hu a0
   let p1:=fun hu=>k172 a0 hu
   let p2:=fun hu=>k485 hu p1 a2 a6
   let p3:=fun hu=>k271 a0 hu
   let p4:=fun hu=>k484 hu p0 a10 a1 a2 a3 a4 a5 a6 a7 a8 a9
   let p5:=fun hu=>k385 hu a9
   let p6:=nn (fun hu=>k60 p4 hu p5)
   let p7:=fun hu=>k289 p6 hu
   let p8:=nn (fun hu=>k73 p3 p7 hu)
   let p9:=fun hu=>k327 hu p8
   let p10:=nn (fun hu=>k31 hu p2 p9)
   let p11:=fun hu=>k380 p10 hu
   let p12:=nn (fun hu=>k70 p11 hu a5)
   let p13:=fun hu=>k244 hu p12
   let p14:=fun hu=>k359 hu p8
   let p15:=nn (fun hu=>k18 hu p13 p14)
   let p16:=fun hu=>k337 p15 hu
   let p17:=fun hu=>k130 p6 hu
   let p18:=nn (fun hu=>k104 p16 p17 hu)
   let p19:=fun hu=>k224 hu p18
   let p20:=fun hu=>k482 hu p19 p16 p0 a2 a3 a4 a5 a6 a9
   let p21:=fun hu=>k477 hu p0 p20 a8
   let p22:=fun hu=>k301 hu p18
   let p23:=nn (fun hu=>k51 p21 hu p22)
   let p24:=fun hu=>k314 p15 hu
   let p25:=nn (fun hu=>k89 p24 hu a3)
   let p26:=fun hu=>k177 hu p25
   let p27:=nn (fun hu=>k15 hu p26 p19)
   let p28:=fun hu=>k185 p27 hu
   let p29:=nn (fun hu=>k55 p28 hu p20)
   k202 p23 p29
  have k487:c 14 = 0 → c 14 ≠ 2 → c 57 ≠ 2 → c 18 ≠ 2 → c 49 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 0 ≠ 1 → c 1 ≠ 1 → c 4 ≠ 1 → c 60 = 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k256 a0 hu
   let p1:=fun hu=>k486 hu a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
   let p2:=fun hu=>k212 hu a10
   let p3:=nn (fun hu=>k63 p1 hu p2)
   let p4:=fun hu=>k173 p3 hu
   let p5:=nn (fun hu=>k99 p0 p4 hu)
   let p6:=fun hu=>k394 hu p5
   let p7:=nn (fun hu=>k10 hu a9 p6)
   let p8:=fun hu=>k412 p7 hu
   let p9:=fun hu=>k213 p7 hu
   let p10:=fun hu=>k484 hu p9 a11 a2 a3 a4 a5 a6 a7 a8 a9 a10
   let p11:=fun hu=>k385 hu a10
   let p12:=nn (fun hu=>k60 p10 hu p11)
   let p13:=fun hu=>k380 a0 hu
   let p14:=nn (fun hu=>k70 p13 hu a6)
   let p15:=fun hu=>k244 hu p14
   let p16:=fun hu=>k325 a0 hu
   let p17:=fun hu=>k272 p3 hu
   let p18:=nn (fun hu=>k73 p16 p17 hu)
   let p19:=fun hu=>k359 hu p18
   let p20:=nn (fun hu=>k18 hu p15 p19)
   let p21:=fun hu=>k314 p20 hu
   let p22:=nn (fun hu=>k89 p21 hu a4)
   let p23:=fun hu=>k177 hu p22
   let p24:=nn (fun hu=>k469 p12 p23 p21 p13 a1 hu)
   let p25:=fun hu=>k301 hu p24
   let p26:=nn (fun hu=>k51 p8 hu p25)
   let p27:=fun hu=>k224 hu p24
   let p28:=nn (fun hu=>k15 hu p23 p27)
   let p29:=fun hu=>k185 p28 hu
   let p30:=fun hu=>k254 hu p3
   k427 p26 p29 p30 p6
  have k488:c 58 = 0 → c 7 ≠ 1 → c 25 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu a0
   let p1:=nn (fun hu=>k51 p0 hu a3)
   let p2:=fun hu=>k202 p1 hu
   let p3:=fun hu=>k222 hu a0
   let p4:=nn (fun hu=>k15 p3 a1 hu)
   let p5:=fun hu=>k187 p4 hu
   k55 a2 p2 p5
  have k489:c 14 = 1 → c 39 ≠ 1 → c 9 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 0 ≠ 1 → c 4 ≠ 1 → c 60 = 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k485 a0 hu a4 a7)
   let p1:=fun hu=>k392 hu p0
   let p2:=nn (fun hu=>k10 p1 a8 hu)
   let p3:=fun hu=>k215 p2 hu
   let p4:=nn (fun hu=>k20 hu a2 p3)
   let p5:=fun hu=>k219 p4 hu
   let p6:=fun hu=>k328 p4 hu
   let p7:=fun hu=>k165 hu a9
   let p8:=nn (fun hu=>k95 p6 hu p7)
   let p9:=fun hu=>k341 hu p8
   let p10:=fun hu=>k443 hu p5 a5 p9
   let p11:=fun hu=>k414 p2 hu
   let p12:=fun hu=>k488 hu p10 p5 p11
   let p13:=fun hu=>k101 p0 hu
   let p14:=fun hu=>k455 p13 a3 hu a9 a10
   let p15:=nn (fun hu=>k104 p12 hu p14)
   let p16:=fun hu=>k130 hu p15
   let p17:=fun hu=>k385 hu a9
   let p18:=nn (fun hu=>k60 hu p16 p17)
   let p19:=fun hu=>k288 p18 hu
   let p20:=fun hu=>k381 a0 hu
   let p21:=nn (fun hu=>k70 hu p20 a6)
   let p22:=fun hu=>k243 hu p21
   let p23:=fun hu=>k338 hu p15
   let p24:=nn (fun hu=>k18 p22 p23 hu)
   let p25:=fun hu=>k359 p24 hu
   k73 p19 a1 p25
  have k490:c 9 = 0 → c 58 ≠ 2 → c 14 ≠ 1 → c 39 ≠ 1 → c 56 ≠ 1 → c 16 ≠ 2 → c 4 ≠ 1 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k219 a0 hu
   let p1:=fun hu=>k328 a0 hu
   let p2:=fun hu=>k165 hu a7
   let p3:=nn (fun hu=>k95 p1 hu p2)
   let p4:=fun hu=>k341 hu p3
   let p5:=fun hu=>k443 hu p0 a5 p4
   let p6:=fun hu=>k213 hu a0
   let p7:=nn (fun hu=>k10 p6 a6 hu)
   let p8:=fun hu=>k414 p7 hu
   let p9:=fun hu=>k488 hu p5 p0 p8
   let p10:=nn (fun hu=>k104 p9 hu a1)
   let p11:=fun hu=>k130 hu p10
   let p12:=fun hu=>k385 hu a7
   let p13:=nn (fun hu=>k60 hu p11 p12)
   let p14:=fun hu=>k288 p13 hu
   let p15:=fun hu=>k394 p7 hu
   let p16:=nn (fun hu=>k99 hu a4 p15)
   let p17:=fun hu=>k256 hu p16
   let p18:=nn (fun hu=>k31 p17 a2 hu)
   let p19:=fun hu=>k327 p18 hu
   k73 p14 a3 p19
  have k491:c 14 ≠ 2 → c 57 ≠ 2 → c 18 ≠ 2 → c 49 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 0 ≠ 1 → c 1 ≠ 1 → c 4 ≠ 1 → c 60 = 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k487 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
   let p1:=nn (fun hu=>k31 p0 hu a0)
   let p2:=fun hu=>k486 hu a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
   let p3:=fun hu=>k212 hu a9
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k272 p4 hu
   let p6:=fun hu=>k254 hu p4
   k489 p1 p5 p6 a1 a2 a4 a5 a6 a8 a9 a10
  have k492:c 50 = 1 → c 60 = 2 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k481 hu a0 a1 a2)
   let p1:=fun hu=>k408 p0 hu
   let p2:=fun hu=>k365 p0 hu
   let p3:=fun hu=>k279 p0 hu
   let p4:=fun hu=>k249 p0 hu
   let p5:=fun hu=>k183 p0 hu
   let p6:=fun hu=>k275 hu a0
   let p7:=fun hu=>k179 hu a0
   let p8:=fun hu=>k167 hu a0
   let p9:=fun hu=>k411 hu a2
   let p10:=fun hu=>k486 hu p1 p2 p3 p4 p5 p6 p7 p8 a1 p9
   let p11:=fun hu=>k212 hu a1
   let p12:=nn (fun hu=>k63 p10 hu p11)
   let p13:=fun hu=>k173 p12 hu
   let p14:=nn (fun hu=>k491 hu p1 p2 p3 p4 p5 p6 p7 p8 a1 p9)
   let p15:=fun hu=>k258 p14 hu
   let p16:=nn (fun hu=>k99 hu p13 p15)
   let p17:=fun hu=>k392 hu p16
   let p18:=fun hu=>k455 p15 p1 hu a1 p9
   let p19:=fun hu=>k34 hu p14
   let p20:=fun hu=>k272 p12 hu
   let p21:=fun hu=>k490 hu p18 p19 p20 p13 p4 p8 a1
   let p22:=fun hu=>k254 hu p12
   let p23:=nn (fun hu=>k20 p21 p22 hu)
   let p24:=fun hu=>k215 hu p23
   k10 p17 p8 p24
  have k493:c 29 = 1 → c 4 ≠ 1 → c 58 ≠ 2 → c 56 ≠ 2 → c 14 ≠ 1 → c 16 ≠ 2 → c 60 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k99 hu p0 a3)
   let p2:=fun hu=>k392 hu p1
   let p3:=fun hu=>k272 a0 hu
   let p4:=fun hu=>k490 hu a2 a4 p3 p0 a5 a1 a6
   let p5:=fun hu=>k254 hu a0
   let p6:=nn (fun hu=>k20 p4 p5 hu)
   let p7:=fun hu=>k215 hu p6
   k10 p2 a1 p7
  have k494:c 50 = 2 → c 41 ≠ 2 → c 12 ≠ 0 → c 59 = 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k374 hu a0
   let p1:=nn (fun hu=>k29 a2 hu p0)
   let p2:=fun hu=>k152 hu a3
   let p3:=fun hu=>k462 hu p2
   let p4:=fun hu=>k128 hu a3
   let p5:=fun hu=>k460 hu p3 p4
   let p6:=fun hu=>k209 hu a0
   let p7:=fun hu=>k461 p5 hu a4 p6 p4
   k465 p1 p7 a1
  have k495:c 38 = 0 → c 2 ≠ 1 → c 59 = 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k268 hu a0
   let p1:=fun hu=>k152 hu a2
   let p2:=fun hu=>k462 hu p1
   let p3:=fun hu=>k128 hu a2
   let p4:=fun hu=>k460 hu p2 p3
   let p5:=fun hu=>k216 hu a0
   let p6:=nn (fun hu=>k7 p5 a1 hu)
   let p7:=fun hu=>k405 p6 hu
   let p8:=fun hu=>k494 hu p7 p0 a2 a3
   let p9:=nn (fun hu=>k91 hu a3 p8)
   let p10:=nn (fun hu=>k466 p9 hu a2)
   let p11:=fun hu=>k83 p10 hu
   let p12:=fun hu=>k457 hu p4 p11
   let p13:=fun hu=>k465 hu p12 p7
   let p14:=nn (fun hu=>k29 p0 p13 hu)
   let p15:=fun hu=>k295 p10 hu
   let p16:=nn (fun hu=>k87 p12 p15 hu)
   k371 p14 p16
  have k496:c 37 = 1 → c 59 = 2 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 hu a0
   let p1:=fun hu=>k495 hu p0 a1 a2
   let p2:=nn (fun hu=>k72 p1 a3 hu)
   let p3:=fun hu=>k218 hu p2
   let p4:=nn (fun hu=>k7 hu p0 p3)
   let p5:=fun hu=>k375 p4 hu
   let p6:=fun hu=>k425 hu
   let p7:=fun hu=>k336 hu p2
   let p8:=nn (fun hu=>k58 p6 hu p7)
   let p9:=fun hu=>k306 p8 hu
   let p10:=fun hu=>k189 hu a0
   let p11:=fun hu=>k152 hu a1
   let p12:=fun hu=>k464 hu p10 p11
   k69 p5 p9 p12
  have k497:c 41 ≠ 2 → c 59 = 2 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k458 a3 hu a0 a1
   let p1:=fun hu=>k152 hu a1
   let p2:=fun hu=>k462 hu p1
   let p3:=fun hu=>k128 hu a1
   let p4:=fun hu=>k460 hu p2 p3
   let p5:=fun hu=>k494 hu a0 p0 a1 a2
   let p6:=nn (fun hu=>k91 hu a2 p5)
   let p7:=nn (fun hu=>k466 p6 hu a1)
   let p8:=fun hu=>k83 p7 hu
   let p9:=fun hu=>k457 hu p4 p8
   let p10:=fun hu=>k465 hu p9 a0
   let p11:=nn (fun hu=>k29 p0 p10 hu)
   let p12:=fun hu=>k295 p7 hu
   let p13:=nn (fun hu=>k87 p9 p12 hu)
   k371 p11 p13
  have k498:c 59 = 2 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k425 hu
   let p1:=fun hu=>k420 hu
   let p2:=nn (fun hu=>k497 hu a0 a1 a2)
   let p3:=fun hu=>k141 p2 hu
   let p4:=nn (fun hu=>k92 hu p1 p3)
   let p5:=fun hu=>k231 hu p4
   let p6:=fun hu=>k496 hu a0 a1 a2
   let p7:=nn (fun hu=>k71 p5 p6 hu)
   let p8:=fun hu=>k125 hu a0
   let p9:=nn (fun hu=>k463 p7 hu p8)
   let p10:=fun hu=>k308 p9 hu
   let p11:=fun hu=>k13 p9 hu
   let p12:=fun hu=>k152 hu a0
   let p13:=fun hu=>k464 hu p11 p12
   let p14:=nn (fun hu=>k69 p10 hu p13)
   let p15:=fun hu=>k306 hu p14
   let p16:=nn (fun hu=>k58 p0 p15 hu)
   let p17:=fun hu=>k376 hu p14
   let p18:=fun hu=>k495 hu p17 a0 a1
   let p19:=nn (fun hu=>k72 p18 a2 hu)
   k336 p16 p19
  have k499:c 10 = 2 → c 46 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k415 hu
   let p1:=fun hu=>k303 a0 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k193 p2 hu
   let p4:=fun hu=>k282 a0 hu
   let p5:=nn (fun hu=>k86 a1 hu p4)
   let p6:=fun hu=>k343 p5 hu
   k98 p3 p6 a2
  have k500:c 50 = 0 → c 43 ≠ 1 → c 41 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k422 hu
   let p1:=fun hu=>k398 a2 hu
   let p2:=nn (fun hu=>k94 hu p0 p1)
   let p3:=fun hu=>k154 hu p2
   let p4:=fun hu=>k372 hu a0
   let p5:=fun hu=>k293 hu a2
   let p6:=nn (fun hu=>k29 p4 hu p5)
   let p7:=fun hu=>k370 p6 hu
   let p8:=fun hu=>k345 hu a0
   let p9:=nn (fun hu=>k82 p8 a1 hu)
   let p10:=fun hu=>k296 p9 hu
   k87 p3 p7 p10
  have k501:c 10 = 1 → c 59 = 0 → c 41 = 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k117 a0 hu
   let p1:=fun hu=>k500 hu p0 a2
   let p2:=nn (fun hu=>k91 p1 a3 hu)
   let p3:=fun hu=>k347 hu p2
   let p4:=nn (fun hu=>k82 hu p0 p3)
   let p5:=fun hu=>k228 hu p4
   let p6:=fun hu=>k126 hu a1
   let p7:=fun hu=>k281 a0 hu
   let p8:=nn (fun hu=>k86 p6 p7 hu)
   let p9:=fun hu=>k242 hu p8
   let p10:=nn (fun hu=>k30 p5 hu p9)
   let p11:=fun hu=>k199 p10 hu
   let p12:=fun hu=>k209 hu p2
   let p13:=nn (fun hu=>k50 hu p11 p12)
   let p14:=fun hu=>k378 p13 hu
   let p15:=fun hu=>k421 hu
   let p16:=fun hu=>k263 hu a1
   let p17:=fun hu=>k196 hu p10
   let p18:=nn (fun hu=>k9 p16 p17 hu)
   let p19:=fun hu=>k396 p18 hu
   k88 p14 p15 p19
  have k502:c 10 = 0 → c 41 = 2 → c 50 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=fun hu=>k422 hu
   let p2:=fun hu=>k398 a1 hu
   let p3:=nn (fun hu=>k94 hu p1 p2)
   let p4:=fun hu=>k154 hu p3
   let p5:=fun hu=>k266 a0 hu
   let p6:=fun hu=>k423 hu
   let p7:=nn (fun hu=>k68 p5 p6 hu)
   let p8:=fun hu=>k234 p7 hu
   let p9:=nn (fun hu=>k87 p4 hu p8)
   let p10:=fun hu=>k295 hu p9
   let p11:=nn (fun hu=>k82 p0 p10 hu)
   let p12:=fun hu=>k500 hu p10 a1
   let p13:=nn (fun hu=>k91 p12 a2 hu)
   k347 p11 p13
  have k503:c 46 = 0 → c 6 ≠ 0 → c 41 = 2 → c 59 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k419 hu
   let p2:=fun hu=>k126 a0 hu
   let p3:=nn (fun hu=>k105 p2 hu a3)
   let p4:=fun hu=>k124 hu p3
   let p5:=nn (fun hu=>k14 a1 p4 hu)
   let p6:=fun hu=>k159 p5 hu
   let p7:=nn (fun hu=>k43 hu p1 p6)
   let p8:=fun hu=>k304 hu p7
   let p9:=fun hu=>k264 hu p3
   let p10:=nn (fun hu=>k9 p8 p9 hu)
   let p11:=fun hu=>k396 p10 hu
   let p12:=nn (fun hu=>k88 hu p0 p11)
   let p13:=fun hu=>k378 hu p12
   let p14:=fun hu=>k240 hu a0
   let p15:=fun hu=>k197 p10 hu
   let p16:=nn (fun hu=>k30 p14 hu p15)
   let p17:=fun hu=>k199 p16 hu
   let p18:=nn (fun hu=>k50 p13 p17 hu)
   let p19:=fun hu=>k229 p16 hu
   let p20:=fun hu=>k500 hu p19 a2
   let p21:=nn (fun hu=>k91 p20 a4 hu)
   k209 p18 p21
  have k504:c 10 = 1 → c 6 ≠ 0 → c 41 = 2 → c 59 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k117 a0 hu
   let p1:=fun hu=>k500 hu p0 a2
   let p2:=nn (fun hu=>k91 p1 a4 hu)
   let p3:=fun hu=>k347 hu p2
   let p4:=nn (fun hu=>k82 hu p0 p3)
   let p5:=fun hu=>k228 hu p4
   let p6:=fun hu=>k503 hu a1 a2 a3 a4
   let p7:=fun hu=>k281 a0 hu
   let p8:=nn (fun hu=>k86 p6 p7 hu)
   let p9:=fun hu=>k242 hu p8
   let p10:=nn (fun hu=>k30 p5 hu p9)
   let p11:=fun hu=>k199 p10 hu
   let p12:=fun hu=>k209 hu p2
   let p13:=nn (fun hu=>k50 hu p11 p12)
   let p14:=fun hu=>k378 p13 hu
   let p15:=fun hu=>k421 hu
   let p16:=fun hu=>k419 hu
   let p17:=fun hu=>k501 a0 hu a2 a4
   let p18:=nn (fun hu=>k105 p17 hu a3)
   let p19:=fun hu=>k124 hu p18
   let p20:=nn (fun hu=>k14 a1 p19 hu)
   let p21:=fun hu=>k159 p20 hu
   let p22:=nn (fun hu=>k43 hu p16 p21)
   let p23:=fun hu=>k304 hu p22
   let p24:=fun hu=>k264 hu p18
   let p25:=nn (fun hu=>k9 p23 p24 hu)
   let p26:=fun hu=>k396 p25 hu
   k88 p14 p15 p26
  have k505:c 37 = 2 → c 35 ≠ 1 → c 41 = 2 → c 59 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k418 hu
   let p1:=fun hu=>k236 hu a0
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k297 hu p2
   let p4:=fun hu=>k503 hu p3 a2 a3 a4
   let p5:=fun hu=>k502 hu a2 a4
   let p6:=fun hu=>k504 hu p3 a2 a3 a4
   let p7:=nn (fun hu=>k24 p5 p6 hu)
   let p8:=fun hu=>k282 p7 hu
   let p9:=nn (fun hu=>k86 p4 hu p8)
   let p10:=fun hu=>k127 p9 hu
   let p11:=nn (fun hu=>k105 hu p10 a3)
   let p12:=fun hu=>k150 hu p11
   let p13:=nn (fun hu=>k499 p7 p4 hu)
   let p14:=fun hu=>k171 hu p13
   let p15:=nn (fun hu=>k48 p12 hu p14)
   let p16:=fun hu=>k148 hu p15
   let p17:=fun hu=>k190 hu a0
   let p18:=nn (fun hu=>k12 hu p16 p17)
   let p19:=fun hu=>k464 hu p16 p14
   let p20:=nn (fun hu=>k69 hu a1 p19)
   k308 p18 p20
  have k506:c 35 ≠ 1 → c 41 = 2 → c 59 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k502 hu a1 a3
   let p1:=fun hu=>k420 hu
   let p2:=fun hu=>k141 a1 hu
   let p3:=nn (fun hu=>k92 hu p1 p2)
   let p4:=fun hu=>k231 hu p3
   let p5:=fun hu=>k505 hu a0 a1 a2 a3
   let p6:=nn (fun hu=>k71 p4 hu p5)
   let p7:=fun hu=>k189 hu p6
   let p8:=fun hu=>k120 hu p6
   let p9:=fun hu=>k405 hu a1
   let p10:=nn (fun hu=>k7 hu p8 p9)
   let p11:=fun hu=>k375 p10 hu
   let p12:=nn (fun hu=>k69 p11 a0 hu)
   let p13:=fun hu=>k310 hu p12
   let p14:=nn (fun hu=>k12 hu p7 p13)
   let p15:=fun hu=>k388 p14 hu
   let p16:=fun hu=>k504 hu p15 a1 a2 a3
   let p17:=nn (fun hu=>k24 p0 p16 hu)
   let p18:=fun hu=>k503 hu p15 a1 a2 a3
   let p19:=nn (fun hu=>k464 p12 p7 hu)
   let p20:=fun hu=>k171 p19 hu
   k499 p17 p18 p20
  have k507:c 41 = 2 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k498 hu a1 a2
   let p1:=nn (fun hu=>k506 hu a0 p0 a1)
   let p2:=fun hu=>k376 hu p1
   let p3:=fun hu=>k405 hu a0
   let p4:=nn (fun hu=>k7 hu p2 p3)
   let p5:=fun hu=>k216 p4 hu
   let p6:=fun hu=>k425 hu
   let p7:=fun hu=>k306 hu p1
   let p8:=nn (fun hu=>k58 p6 p7 hu)
   let p9:=fun hu=>k336 p8 hu
   k72 p5 a2 p9
  have k508:c 21 = 0 → c 6 ≠ 0 → c 5 ≠ 1 → c 59 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k105 p0 hu a3)
   let p2:=fun hu=>k124 hu p1
   let p3:=fun hu=>k147 hu a0
   let p4:=nn (fun hu=>k12 p3 a2 hu)
   let p5:=fun hu=>k390 p4 hu
   k14 a1 p2 p5
  have k509:c 46 ≠ 2 → c 46 ≠ 0 → c 10 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k460 hu a3 a0
   let p1:=nn (fun hu=>k86 a1 hu a0)
   let p2:=fun hu=>k281 hu p1
   k24 p0 p2 a2
  have k510:c 46 = 2 → c 12 ≠ 0 → c 21 ≠ 2 → c 5 ≠ 1 → c 41 ≠ 2 → c 59 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k462 hu a2
   let p1:=fun hu=>k344 a0 hu
   let p2:=nn (fun hu=>k98 p0 hu p1)
   let p3:=fun hu=>k170 hu p2
   let p4:=nn (fun hu=>k48 hu p3 a2)
   let p5:=fun hu=>k150 p4 hu
   let p6:=nn (fun hu=>k105 p5 hu a5)
   let p7:=fun hu=>k264 hu p6
   let p8:=nn (fun hu=>k508 p4 hu a3 a5)
   let p9:=fun hu=>k158 p8 hu
   let p10:=fun hu=>k419 hu
   let p11:=nn (fun hu=>k43 p9 p10 hu)
   let p12:=fun hu=>k305 hu p11
   let p13:=nn (fun hu=>k9 hu p7 p12)
   let p14:=fun hu=>k195 p13 hu
   let p15:=fun hu=>k242 hu a0
   let p16:=nn (fun hu=>k30 p14 hu p15)
   let p17:=fun hu=>k199 p16 hu
   let p18:=fun hu=>k395 p13 hu
   let p19:=fun hu=>k421 hu
   let p20:=nn (fun hu=>k88 p18 p19 hu)
   let p21:=fun hu=>k379 hu p20
   let p22:=nn (fun hu=>k50 hu p17 p21)
   let p23:=fun hu=>k207 p22 hu
   let p24:=nn (fun hu=>k91 p23 a6 hu)
   let p25:=fun hu=>k374 hu p24
   let p26:=nn (fun hu=>k29 a1 hu p25)
   let p27:=fun hu=>k229 p16 hu
   let p28:=fun hu=>k347 hu p24
   let p29:=nn (fun hu=>k82 hu p27 p28)
   let p30:=fun hu=>k294 p29 hu
   k465 p26 p30 a4
  have k511:c 10 ≠ 2 → c 12 ≠ 0 → c 21 ≠ 2 → c 5 ≠ 1 → c 41 ≠ 2 → c 59 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k510 hu a1 a2 a3 a4 a5 a6
   let p1:=fun hu=>k462 hu a2
   let p2:=nn (fun hu=>k509 p0 hu a0 p1)
   let p3:=fun hu=>k240 hu p2
   let p4:=fun hu=>k460 hu p1 p0
   let p5:=fun hu=>k126 p2 hu
   let p6:=nn (fun hu=>k105 p5 hu a5)
   let p7:=fun hu=>k264 hu p6
   let p8:=fun hu=>k151 hu p6
   let p9:=nn (fun hu=>k48 hu p8 a2)
   let p10:=nn (fun hu=>k508 p9 hu a3 a5)
   let p11:=fun hu=>k158 p10 hu
   let p12:=fun hu=>k419 hu
   let p13:=nn (fun hu=>k43 p11 p12 hu)
   let p14:=fun hu=>k305 hu p13
   let p15:=nn (fun hu=>k9 hu p7 p14)
   let p16:=fun hu=>k395 p15 hu
   let p17:=fun hu=>k421 hu
   let p18:=nn (fun hu=>k88 p16 p17 hu)
   let p19:=fun hu=>k379 hu p18
   let p20:=fun hu=>k461 p4 hu a6 p19 p0
   let p21:=fun hu=>k465 hu p20 a4
   let p22:=nn (fun hu=>k29 a1 p21 hu)
   let p23:=fun hu=>k374 p22 hu
   let p24:=nn (fun hu=>k91 hu a6 p23)
   let p25:=fun hu=>k207 hu p24
   let p26:=nn (fun hu=>k50 p25 hu p19)
   let p27:=fun hu=>k199 hu p26
   let p28:=fun hu=>k345 hu p24
   let p29:=nn (fun hu=>k24 p4 hu a0)
   let p30:=fun hu=>k117 p29 hu
   let p31:=nn (fun hu=>k82 p28 p30 hu)
   let p32:=fun hu=>k230 hu p31
   k30 p3 p27 p32
  have k512:c 35 = 1 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k425 hu
   let p1:=fun hu=>k306 hu a0
   let p2:=nn (fun hu=>k58 p0 p1 hu)
   let p3:=fun hu=>k336 p2 hu
   let p4:=nn (fun hu=>k72 hu a2 p3)
   let p5:=fun hu=>k268 hu p4
   let p6:=fun hu=>k424 hu
   let p7:=fun hu=>k386 hu a0
   let p8:=nn (fun hu=>k66 p6 p7 hu)
   let p9:=fun hu=>k356 hu p8
   let p10:=fun hu=>k309 hu a0
   let p11:=fun hu=>k507 hu a1 a2
   let p12:=fun hu=>k498 hu a1 a2
   let p13:=nn (fun hu=>k511 hu p5 p9 p10 p11 p12 a1)
   let p14:=fun hu=>k25 hu p13
   let p15:=fun hu=>k118 p13 hu
   let p16:=fun hu=>k457 hu p14 p15
   let p17:=fun hu=>k465 hu p16 p11
   let p18:=nn (fun hu=>k29 p5 p17 hu)
   let p19:=fun hu=>k374 p18 hu
   let p20:=nn (fun hu=>k91 hu a1 p19)
   let p21:=fun hu=>k345 hu p20
   let p22:=fun hu=>k371 p18 hu
   let p23:=nn (fun hu=>k87 p16 hu p22)
   let p24:=fun hu=>k295 hu p23
   k82 p21 p24 p15
  have k513:c 12 = 2 → c 10 = 2 → c 50 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k374 a0 hu
   let p1:=nn (fun hu=>k91 hu a2 p0)
   let p2:=fun hu=>k345 hu p1
   let p3:=fun hu=>k25 hu a1
   let p4:=fun hu=>k118 a1 hu
   let p5:=fun hu=>k457 hu p3 p4
   let p6:=fun hu=>k371 a0 hu
   let p7:=nn (fun hu=>k87 p5 hu p6)
   let p8:=fun hu=>k295 hu p7
   k82 p2 p8 p4
  have k514:c 10 = 2 → c 21 ≠ 2 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k419 hu
   let p2:=fun hu=>k25 hu a0
   let p3:=fun hu=>k118 a0 hu
   let p4:=fun hu=>k457 hu p2 p3
   let p5:=fun hu=>k507 hu a2 a3
   let p6:=fun hu=>k465 hu p4 p5
   let p7:=fun hu=>k513 hu a0 a2
   let p8:=nn (fun hu=>k29 hu p6 p7)
   let p9:=nn (fun hu=>k456 p8 hu a3 p5 a1)
   let p10:=fun hu=>k291 p8 hu
   let p11:=nn (fun hu=>k80 p10 hu p5)
   let p12:=fun hu=>k404 hu p11
   let p13:=fun hu=>k121 hu p9
   let p14:=nn (fun hu=>k7 hu p12 p13)
   let p15:=fun hu=>k375 p14 hu
   let p16:=fun hu=>k512 hu a2 a3
   let p17:=nn (fun hu=>k69 p15 p16 hu)
   let p18:=nn (fun hu=>k464 p17 hu a1)
   let p19:=fun hu=>k13 hu p18
   let p20:=nn (fun hu=>k463 p9 p19 hu)
   let p21:=fun hu=>k159 p20 hu
   let p22:=nn (fun hu=>k43 hu p1 p21)
   let p23:=fun hu=>k304 hu p22
   let p24:=fun hu=>k148 p18 hu
   let p25:=nn (fun hu=>k48 hu p24 a1)
   let p26:=fun hu=>k150 p25 hu
   let p27:=fun hu=>k498 hu a2 a3
   let p28:=nn (fun hu=>k105 p26 hu p27)
   let p29:=fun hu=>k264 hu p28
   let p30:=nn (fun hu=>k9 p23 p29 hu)
   let p31:=fun hu=>k396 p30 hu
   let p32:=nn (fun hu=>k88 hu p0 p31)
   let p33:=fun hu=>k378 hu p32
   let p34:=fun hu=>k127 hu p28
   let p35:=fun hu=>k282 a0 hu
   let p36:=nn (fun hu=>k86 hu p34 p35)
   let p37:=fun hu=>k240 hu p36
   let p38:=fun hu=>k197 p30 hu
   let p39:=nn (fun hu=>k30 p37 hu p38)
   let p40:=fun hu=>k199 p39 hu
   let p41:=fun hu=>k372 p8 hu
   let p42:=nn (fun hu=>k91 p41 a2 hu)
   let p43:=fun hu=>k209 hu p42
   k50 p33 p40 p43
  have k515:c 47 ≠ 0 → c 50 = 2 → c 21 ≠ 2 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k419 hu
   let p2:=fun hu=>k507 hu a3 a4
   let p3:=fun hu=>k465 hu a0 p2
   let p4:=fun hu=>k374 hu a1
   let p5:=nn (fun hu=>k29 hu p3 p4)
   let p6:=nn (fun hu=>k456 p5 hu a4 p2 a2)
   let p7:=fun hu=>k291 p5 hu
   let p8:=nn (fun hu=>k80 p7 hu p2)
   let p9:=fun hu=>k404 hu p8
   let p10:=fun hu=>k121 hu p6
   let p11:=nn (fun hu=>k7 hu p9 p10)
   let p12:=fun hu=>k375 p11 hu
   let p13:=fun hu=>k512 hu a3 a4
   let p14:=nn (fun hu=>k69 p12 p13 hu)
   let p15:=nn (fun hu=>k464 p14 hu a2)
   let p16:=fun hu=>k13 hu p15
   let p17:=nn (fun hu=>k463 p6 p16 hu)
   let p18:=fun hu=>k159 p17 hu
   let p19:=nn (fun hu=>k43 hu p1 p18)
   let p20:=fun hu=>k304 hu p19
   let p21:=fun hu=>k148 p15 hu
   let p22:=nn (fun hu=>k48 hu p21 a2)
   let p23:=fun hu=>k150 p22 hu
   let p24:=fun hu=>k498 hu a3 a4
   let p25:=nn (fun hu=>k105 p23 hu p24)
   let p26:=fun hu=>k264 hu p25
   let p27:=nn (fun hu=>k9 p20 p26 hu)
   let p28:=fun hu=>k396 p27 hu
   let p29:=nn (fun hu=>k88 hu p0 p28)
   let p30:=fun hu=>k378 hu p29
   let p31:=fun hu=>k209 hu a1
   let p32:=nn (fun hu=>k50 p30 hu p31)
   let p33:=fun hu=>k199 hu p32
   let p34:=fun hu=>k197 p27 hu
   let p35:=nn (fun hu=>k30 hu p33 p34)
   let p36:=fun hu=>k228 p35 hu
   let p37:=fun hu=>k347 hu a1
   let p38:=nn (fun hu=>k82 p36 hu p37)
   let p39:=fun hu=>k117 hu p38
   let p40:=fun hu=>k514 hu a2 a3 a4
   let p41:=nn (fun hu=>k24 hu p39 p40)
   let p42:=fun hu=>k266 p41 hu
   let p43:=fun hu=>k423 hu
   let p44:=fun hu=>k295 p38 hu
   let p45:=nn (fun hu=>k87 a0 p44 hu)
   let p46:=fun hu=>k234 hu p45
   k68 p42 p43 p46
  have k516:c 50 = 2 → c 21 ≠ 2 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k419 hu
   let p1:=nn (fun hu=>k515 hu a0 a1 a2 a3)
   let p2:=fun hu=>k294 hu p1
   let p3:=fun hu=>k347 hu a0
   let p4:=nn (fun hu=>k82 p2 hu p3)
   let p5:=fun hu=>k229 hu p4
   let p6:=nn (fun hu=>k457 p1 hu p3)
   let p7:=fun hu=>k462 hu a1
   let p8:=nn (fun hu=>k460 p6 p7 hu)
   let p9:=fun hu=>k242 hu p8
   let p10:=nn (fun hu=>k30 hu p5 p9)
   let p11:=fun hu=>k195 hu p10
   let p12:=fun hu=>k369 hu p1
   let p13:=fun hu=>k507 hu a2 a3
   let p14:=fun hu=>k498 hu a2 a3
   let p15:=nn (fun hu=>k510 p8 p12 a1 hu p13 p14 a2)
   let p16:=fun hu=>k148 p15 hu
   let p17:=nn (fun hu=>k48 hu p16 a1)
   let p18:=fun hu=>k150 p17 hu
   let p19:=nn (fun hu=>k105 p18 hu p14)
   let p20:=fun hu=>k264 hu p19
   let p21:=nn (fun hu=>k9 p11 p20 hu)
   let p22:=fun hu=>k305 p21 hu
   let p23:=nn (fun hu=>k43 hu p0 p22)
   let p24:=fun hu=>k158 hu p23
   let p25:=fun hu=>k389 p15 hu
   let p26:=fun hu=>k189 p15 hu
   let p27:=fun hu=>k374 hu a0
   let p28:=nn (fun hu=>k29 p12 hu p27)
   let p29:=fun hu=>k292 p28 hu
   let p30:=nn (fun hu=>k80 hu p29 p13)
   let p31:=fun hu=>k140 p30 hu
   let p32:=fun hu=>k420 hu
   let p33:=nn (fun hu=>k92 p31 p32 hu)
   let p34:=fun hu=>k232 hu p33
   let p35:=nn (fun hu=>k71 hu p26 p34)
   let p36:=fun hu=>k235 hu p35
   let p37:=fun hu=>k418 hu
   let p38:=nn (fun hu=>k67 p36 p37 hu)
   let p39:=fun hu=>k298 hu p38
   k14 p24 p25 p39
  have k517:c 37 = 2 → c 12 ≠ 0 → c 41 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k420 hu
   let p1:=fun hu=>k232 a0 hu
   let p2:=nn (fun hu=>k92 hu p0 p1)
   let p3:=fun hu=>k140 hu p2
   let p4:=nn (fun hu=>k80 p3 hu a2)
   let p5:=fun hu=>k404 hu p4
   let p6:=fun hu=>k121 hu a0
   let p7:=nn (fun hu=>k7 hu p5 p6)
   let p8:=fun hu=>k216 p7 hu
   let p9:=fun hu=>k292 hu p4
   let p10:=nn (fun hu=>k29 a1 p9 hu)
   let p11:=fun hu=>k270 p10 hu
   k72 p8 a3 p11
  have k518:c 21 ≠ 2 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k462 hu a0
   let p1:=fun hu=>k514 hu a0 a1 a2
   let p2:=fun hu=>k516 hu a0 a1 a2
   let p3:=nn (fun hu=>k91 hu a1 p2)
   let p4:=fun hu=>k372 hu p3
   let p5:=fun hu=>k507 hu a1 a2
   let p6:=fun hu=>k498 hu a1 a2
   let p7:=nn (fun hu=>k511 p1 p4 a0 hu p5 p6 a1)
   let p8:=fun hu=>k148 p7 hu
   let p9:=nn (fun hu=>k48 hu p8 a0)
   let p10:=fun hu=>k150 p9 hu
   let p11:=nn (fun hu=>k105 p10 hu p6)
   let p12:=fun hu=>k264 hu p11
   let p13:=fun hu=>k389 p7 hu
   let p14:=fun hu=>k189 p7 hu
   let p15:=fun hu=>k517 hu p4 p5 a2
   let p16:=nn (fun hu=>k71 hu p14 p15)
   let p17:=fun hu=>k235 hu p16
   let p18:=fun hu=>k418 hu
   let p19:=nn (fun hu=>k67 p17 p18 hu)
   let p20:=fun hu=>k298 hu p19
   let p21:=nn (fun hu=>k14 hu p13 p20)
   let p22:=fun hu=>k158 p21 hu
   let p23:=fun hu=>k419 hu
   let p24:=nn (fun hu=>k43 p22 p23 hu)
   let p25:=fun hu=>k305 hu p24
   let p26:=nn (fun hu=>k9 hu p12 p25)
   let p27:=fun hu=>k195 p26 hu
   let p28:=fun hu=>k207 hu p3
   let p29:=fun hu=>k395 p26 hu
   let p30:=fun hu=>k421 hu
   let p31:=nn (fun hu=>k88 p29 p30 hu)
   let p32:=fun hu=>k379 hu p31
   let p33:=nn (fun hu=>k50 p28 hu p32)
   let p34:=fun hu=>k199 hu p33
   let p35:=nn (fun hu=>k30 p27 p34 hu)
   let p36:=fun hu=>k242 p35 hu
   let p37:=fun hu=>k460 hu p0 p36
   let p38:=nn (fun hu=>k24 p37 hu p1)
   let p39:=fun hu=>k345 hu p3
   let p40:=fun hu=>k230 p35 hu
   let p41:=nn (fun hu=>k82 p39 hu p40)
   k117 p38 p41
  have k519:c 50 = 0 → c 23 ≠ 2 → c 13 ≠ 0 → c 46 ≠ 1 → c 12 ≠ 0 → c 41 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k207 hu a0
   let p1:=nn (fun hu=>k50 p0 hu a1)
   let p2:=fun hu=>k199 hu p1
   let p3:=nn (fun hu=>k30 a2 p2 hu)
   let p4:=fun hu=>k242 p3 hu
   let p5:=nn (fun hu=>k86 hu a3 p4)
   let p6:=fun hu=>k280 hu p5
   let p7:=fun hu=>k230 p3 hu
   let p8:=fun hu=>k457 hu p6 p7
   let p9:=fun hu=>k465 hu p8 a5
   let p10:=nn (fun hu=>k29 a4 p9 hu)
   let p11:=fun hu=>k345 hu a0
   let p12:=nn (fun hu=>k82 p11 hu p7)
   let p13:=fun hu=>k295 p12 hu
   let p14:=nn (fun hu=>k87 p8 p13 hu)
   k371 p10 p14
  have k520:c 23 ≠ 2 → c 13 ≠ 0 → c 50 ≠ 1 → c 46 ≠ 1 → c 12 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k519 hu a0 a1 a3 a4 a5 a2
   let p1:=nn (fun hu=>k91 p0 a2 hu)
   let p2:=fun hu=>k374 hu p1
   let p3:=nn (fun hu=>k29 a4 hu p2)
   let p4:=nn (fun hu=>k465 p3 hu a5)
   let p5:=fun hu=>k294 hu p4
   let p6:=fun hu=>k347 hu p1
   let p7:=nn (fun hu=>k82 p5 hu p6)
   let p8:=fun hu=>k229 hu p7
   let p9:=nn (fun hu=>k30 a1 p8 hu)
   let p10:=nn (fun hu=>k457 p4 hu p6)
   let p11:=fun hu=>k280 p10 hu
   let p12:=nn (fun hu=>k86 p11 a3 hu)
   k242 p9 p12
  have k521:c 6 = 0 → c 12 ≠ 0 → c 41 ≠ 2 → c 59 ≠ 2 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=nn (fun hu=>k105 p0 hu a3)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k158 a0 hu
   let p4:=fun hu=>k419 hu
   let p5:=nn (fun hu=>k43 p3 p4 hu)
   let p6:=fun hu=>k305 hu p5
   let p7:=nn (fun hu=>k9 hu p2 p6)
   let p8:=fun hu=>k195 p7 hu
   let p9:=fun hu=>k127 hu p1
   let p10:=nn (fun hu=>k520 hu p8 a4 p9 a1 a2)
   let p11:=fun hu=>k395 p7 hu
   let p12:=fun hu=>k421 hu
   let p13:=nn (fun hu=>k88 p11 p12 hu)
   k379 p10 p13
  have k522:c 2 = 0 → c 12 ≠ 0 → c 41 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k403 a0 hu
   let p1:=nn (fun hu=>k80 p0 hu a2)
   let p2:=fun hu=>k292 hu p1
   let p3:=fun hu=>k216 a0 hu
   let p4:=nn (fun hu=>k72 p3 a3 hu)
   let p5:=fun hu=>k270 hu p4
   k29 a1 p2 p5
  have k523:c 5 = 1 → c 6 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k71 hu p0 a2)
   let p2:=fun hu=>k235 hu p1
   let p3:=fun hu=>k418 hu
   let p4:=fun hu=>k389 a0 hu
   let p5:=nn (fun hu=>k14 a1 p4 hu)
   let p6:=fun hu=>k298 p5 hu
   k67 p2 p3 p6
  have k524:c 12 ≠ 0 → c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k507 hu a1 a2
   let p1:=fun hu=>k522 hu a0 p0 a2
   let p2:=fun hu=>k498 hu a1 a2
   let p3:=fun hu=>k521 hu a0 p0 p2 a1
   let p4:=fun hu=>k517 hu a0 p0 a2
   let p5:=fun hu=>k523 hu p3 p4
   let p6:=nn (fun hu=>k518 hu a1 a2)
   let p7:=fun hu=>k149 hu p6
   let p8:=nn (fun hu=>k12 hu p5 p7)
   let p9:=fun hu=>k188 p8 hu
   let p10:=nn (fun hu=>k71 p9 hu p4)
   let p11:=fun hu=>k120 hu p10
   let p12:=fun hu=>k308 p8 hu
   let p13:=fun hu=>k512 hu a1 a2
   let p14:=nn (fun hu=>k69 p12 p13 hu)
   let p15:=fun hu=>k377 hu p14
   k7 p1 p11 p15
  have k525:c 10 = 0 → c 43 ≠ 2 → c 47 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=nn (fun hu=>k82 p0 hu a1)
   let p2:=fun hu=>k295 p1 hu
   let p3:=fun hu=>k266 a0 hu
   let p4:=fun hu=>k423 hu
   let p5:=nn (fun hu=>k68 p3 p4 hu)
   let p6:=fun hu=>k234 p5 hu
   k87 a2 p2 p6
  have k526:c 3 = 2 → c 13 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k396 a0 hu
   let p2:=nn (fun hu=>k88 hu p0 p1)
   let p3:=fun hu=>k378 hu p2
   let p4:=fun hu=>k197 a0 hu
   let p5:=nn (fun hu=>k30 a1 hu p4)
   let p6:=fun hu=>k199 p5 hu
   k50 p3 p6 a2
  have k527:c 13 ≠ 0 → c 3 ≠ 0 → c 10 ≠ 0 → c 23 ≠ 2 → c 55 ≠ 2 → c 59 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k526 hu a0 a3
   let p1:=nn (fun hu=>k9 a1 hu p0)
   let p2:=fun hu=>k264 p1 hu
   let p3:=nn (fun hu=>k105 hu p2 a5)
   let p4:=fun hu=>k126 hu p3
   let p5:=fun hu=>k499 hu p4 a4
   let p6:=nn (fun hu=>k24 a2 hu p5)
   let p7:=fun hu=>k196 p1 hu
   let p8:=nn (fun hu=>k30 a0 p7 hu)
   let p9:=fun hu=>k242 p8 hu
   let p10:=nn (fun hu=>k86 p4 hu p9)
   k281 p6 p10
  have k528:c 13 = 0 → c 10 ≠ 0 → c 43 ≠ 2 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=fun hu=>k499 hu p0 a3
   let p2:=nn (fun hu=>k24 a1 hu p1)
   let p3:=fun hu=>k228 a0 hu
   let p4:=nn (fun hu=>k82 p3 hu a2)
   k117 p2 p4
  have k529:c 50 ≠ 1 → c 38 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k524 hu a0 a1)
   let p1:=fun hu=>k372 p0 hu
   let p2:=nn (fun hu=>k91 p1 a0 hu)
   let p3:=fun hu=>k347 hu p2
   let p4:=fun hu=>k369 p0 hu
   let p5:=fun hu=>k525 hu p3 p4
   let p6:=nn (fun hu=>k518 hu a0 a1)
   let p7:=fun hu=>k171 p6 hu
   let p8:=fun hu=>k528 hu p5 p3 p7
   let p9:=fun hu=>k209 hu p2
   let p10:=fun hu=>k498 hu a0 a1
   let p11:=nn (fun hu=>k527 p8 hu p5 p9 p7 p10)
   let p12:=fun hu=>k263 p11 hu
   let p13:=nn (fun hu=>k105 p12 hu p10)
   let p14:=fun hu=>k124 hu p13
   let p15:=fun hu=>k304 p11 hu
   let p16:=fun hu=>k419 hu
   let p17:=nn (fun hu=>k43 p15 p16 hu)
   let p18:=fun hu=>k159 hu p17
   let p19:=nn (fun hu=>k14 hu p14 p18)
   let p20:=fun hu=>k388 hu p19
   let p21:=fun hu=>k149 hu p6
   let p22:=nn (fun hu=>k12 p20 hu p21)
   let p23:=fun hu=>k291 p0 hu
   let p24:=fun hu=>k507 hu a0 a1
   let p25:=nn (fun hu=>k80 p23 hu p24)
   let p26:=fun hu=>k404 hu p25
   let p27:=fun hu=>k268 p0 hu
   let p28:=nn (fun hu=>k72 p27 a1 hu)
   let p29:=fun hu=>k218 hu p28
   let p30:=nn (fun hu=>k7 hu p26 p29)
   let p31:=fun hu=>k119 p30 hu
   let p32:=fun hu=>k463 hu p20 p18
   let p33:=nn (fun hu=>k71 p31 hu p32)
   k189 p22 p33
  have k530:c 12 = 0 → c 37 = 0 → c 38 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k119 hu a1
   let p1:=fun hu=>k268 a0 hu
   let p2:=nn (fun hu=>k72 p1 a2 hu)
   let p3:=fun hu=>k218 hu p2
   let p4:=nn (fun hu=>k7 p0 hu p3)
   let p5:=fun hu=>k291 a0 hu
   let p6:=fun hu=>k231 a1 hu
   let p7:=fun hu=>k420 hu
   let p8:=nn (fun hu=>k92 p6 p7 hu)
   let p9:=fun hu=>k141 hu p8
   let p10:=nn (fun hu=>k80 p5 hu p9)
   k404 p4 p10
  have k531:c 49 ≠ 1 → c 58 = 2 → c 14 ≠ 1 → c 15 = 2 → c 29 ≠ 2 → c 9 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k452 a3 a6 a0 a5 hu a1 a4)
   let p1:=fun hu=>k258 hu p0
   let p2:=nn (fun hu=>k31 hu a2 p1)
   let p3:=fun hu=>k380 p2 hu
   let p4:=fun hu=>k279 a3 hu
   let p5:=nn (fun hu=>k89 hu a0 p4)
   let p6:=fun hu=>k314 hu p5
   let p7:=fun hu=>k339 hu a1
   let p8:=nn (fun hu=>k18 p6 hu p7)
   let p9:=fun hu=>k244 p8 hu
   let p10:=fun hu=>k183 a3 hu
   k70 p3 p9 p10
  have k532:c 20 = 0 → c 57 ≠ 2 → c 11 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 a0 hu
   let p1:=nn (fun hu=>k102 p0 hu a1)
   let p2:=fun hu=>k136 hu p1
   let p3:=fun hu=>k340 a0 hu
   let p4:=nn (fun hu=>k95 p3 a3 hu)
   let p5:=fun hu=>k144 hu p4
   k26 a2 p2 p5
  have k533:c 25 ≠ 2 → c 7 ≠ 2 → c 14 ≠ 1 → c 15 = 2 → c 28 = 0 → c 24 ≠ 2 → c 29 ≠ 2 → c 9 ≠ 0 → c 50 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k167 hu a8
   let p1:=fun hu=>k477 hu a7 a0 p0
   let p2:=nn (fun hu=>k51 p1 hu a5)
   let p3:=fun hu=>k202 p2 hu
   let p4:=nn (fun hu=>k55 hu p3 a0)
   let p5:=fun hu=>k185 hu p4
   let p6:=fun hu=>k179 hu a8
   let p7:=nn (fun hu=>k470 a4 p1 hu p6)
   let p8:=nn (fun hu=>k531 hu p7 a2 a3 a6 a7 p0)
   let p9:=fun hu=>k177 hu p8
   k15 p5 p9 a1
  have k534:c 7 = 1 → c 14 ≠ 1 → c 15 = 2 → c 58 ≠ 0 → c 29 ≠ 2 → c 9 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=fun hu=>k177 a0 hu
   let p2:=fun hu=>k531 p1 hu a1 a2 a4 a5 a6
   k104 a3 p0 p2
  have k535:c 25 = 2 → c 7 ≠ 1 → c 20 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 hu a0
   let p1:=nn (fun hu=>k15 hu a1 p0)
   let p2:=fun hu=>k204 p1 hu
   let p3:=fun hu=>k362 hu a0
   let p4:=nn (fun hu=>k44 a2 hu p3)
   let p5:=fun hu=>k312 hu p4
   k38 p2 p5 a3
  have k536:c 15 = 2 → c 28 = 0 → c 24 ≠ 2 → c 11 ≠ 0 → c 54 ≠ 1 → c 56 ≠ 0 → c 29 ≠ 2 → c 9 ≠ 0 → c 16 ≠ 2 → c 50 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k365 a0 hu
   let p1:=fun hu=>k275 hu a9
   let p2:=fun hu=>k485 hu a5 p0 p1
   let p3:=fun hu=>k129 a1 hu
   let p4:=fun hu=>k167 hu a9
   let p5:=fun hu=>k534 hu p2 a0 p3 a6 a7 p4
   let p6:=fun hu=>k408 a0 hu
   let p7:=fun hu=>k532 hu p6 a3 a4
   let p8:=fun hu=>k535 hu p5 p7 a8
   let p9:=fun hu=>k477 hu a7 p8 p4
   let p10:=nn (fun hu=>k533 p8 hu p2 a0 a1 a2 a6 a7 a9)
   let p11:=fun hu=>k224 p10 hu
   let p12:=fun hu=>k179 hu a9
   k470 a1 p9 p11 p12
  have k537:c 7 = 2 → c 28 = 0 → c 9 ≠ 0 → c 50 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=fun hu=>k179 hu a3
   let p2:=nn (fun hu=>k470 a1 hu p0 p1)
   let p3:=fun hu=>k187 a0 hu
   let p4:=fun hu=>k167 hu a3
   k477 p2 a2 p3 p4
  have k538:c 7 ≠ 1 → c 29 = 0 → c 9 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 a1 hu
   let p1:=fun hu=>k146 hu a4
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a4
   let p5:=nn (fun hu=>k106 p0 hu p4)
   let p6:=fun hu=>k161 hu p5
   let p7:=fun hu=>k351 hu a4
   let p8:=nn (fun hu=>k77 hu p6 p7)
   let p9:=fun hu=>k332 hu p8
   let p10:=fun hu=>k384 hu p5
   let p11:=fun hu=>k399 hu p8
   let p12:=fun hu=>k179 hu p3
   let p13:=nn (fun hu=>k4 p11 p12 hu)
   let p14:=fun hu=>k252 p13 hu
   let p15:=nn (fun hu=>k60 hu p10 p14)
   let p16:=fun hu=>k537 hu p15 a2 p3
   let p17:=nn (fun hu=>k15 hu a0 p16)
   let p18:=fun hu=>k204 p17 hu
   let p19:=nn (fun hu=>k38 p18 hu a3)
   let p20:=fun hu=>k248 hu p19
   let p21:=fun hu=>k239 p13 hu
   let p22:=fun hu=>k164 hu p5
   let p23:=fun hu=>k172 a1 hu
   let p24:=fun hu=>k65 a1 hu
   let p25:=fun hu=>k536 hu p15 p21 p9 p22 p23 p24 a2 a3 p3
   let p26:=nn (fun hu=>k35 hu p20 p25)
   let p27:=fun hu=>k110 p26 hu
   let p28:=fun hu=>k115 hu a4
   let p29:=nn (fun hu=>k59 p27 hu p28)
   let p30:=fun hu=>k226 hu p29
   let p31:=nn (fun hu=>k26 p9 p30 hu)
   let p32:=fun hu=>k137 p31 hu
   let p33:=fun hu=>k532 hu p32 p9 p22
   let p34:=fun hu=>k535 hu a0 p33 a3
   let p35:=fun hu=>k167 hu p3
   let p36:=fun hu=>k477 hu a2 p34 p35
   let p37:=fun hu=>k185 p17 hu
   let p38:=nn (fun hu=>k55 p37 hu p34)
   let p39:=fun hu=>k202 hu p38
   k51 p36 p39 p21
  have k539:c 29 = 0 → c 9 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k538 hu a0 a1 a2 a3)
   let p1:=fun hu=>k205 p0 hu
   let p2:=nn (fun hu=>k38 hu p1 a2)
   let p3:=fun hu=>k247 hu p2
   let p4:=fun hu=>k210 a0 hu
   let p5:=fun hu=>k146 hu a3
   let p6:=fun hu=>k459 hu p5
   let p7:=nn (fun hu=>k529 hu p6)
   let p8:=fun hu=>k492 p7 hu a3
   let p9:=nn (fun hu=>k106 p4 hu p8)
   let p10:=fun hu=>k384 hu p9
   let p11:=fun hu=>k161 hu p9
   let p12:=fun hu=>k351 hu a3
   let p13:=nn (fun hu=>k77 hu p11 p12)
   let p14:=fun hu=>k399 hu p13
   let p15:=fun hu=>k179 hu p7
   let p16:=nn (fun hu=>k4 p14 p15 hu)
   let p17:=fun hu=>k252 p16 hu
   let p18:=nn (fun hu=>k60 hu p10 p17)
   let p19:=fun hu=>k239 p16 hu
   let p20:=fun hu=>k332 hu p13
   let p21:=fun hu=>k164 hu p9
   let p22:=fun hu=>k172 a0 hu
   let p23:=fun hu=>k65 a0 hu
   let p24:=fun hu=>k536 hu p18 p19 p20 p21 p22 p23 a1 a2 p7
   let p25:=nn (fun hu=>k35 p3 hu p24)
   let p26:=fun hu=>k321 p25 hu
   let p27:=fun hu=>k411 hu a3
   let p28:=nn (fun hu=>k40 hu p26 p27)
   let p29:=fun hu=>k317 hu p28
   let p30:=fun hu=>k275 hu p7
   let p31:=fun hu=>k129 p18 hu
   let p32:=fun hu=>k223 p0 hu
   let p33:=nn (fun hu=>k104 p31 p32 hu)
   let p34:=fun hu=>k339 hu p33
   let p35:=nn (fun hu=>k453 p25 a0 hu p34 p27)
   let p36:=fun hu=>k262 hu p35
   k2 p29 p30 p36
  have k540:c 28 = 0 → c 14 ≠ 0 → c 36 ≠ 1 → c 58 ≠ 1 → c 29 ≠ 0 → c 60 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k288 a0 hu
   let p1:=fun hu=>k383 a0 hu
   let p2:=nn (fun hu=>k106 p1 hu a5)
   let p3:=fun hu=>k211 hu p2
   let p4:=nn (fun hu=>k63 a4 p3 hu)
   let p5:=fun hu=>k273 p4 hu
   let p6:=nn (fun hu=>k73 p0 hu p5)
   let p7:=fun hu=>k358 hu p6
   let p8:=fun hu=>k129 a0 hu
   let p9:=nn (fun hu=>k104 p8 a3 hu)
   let p10:=fun hu=>k339 hu p9
   let p11:=nn (fun hu=>k18 hu p7 p10)
   let p12:=fun hu=>k243 p11 hu
   let p13:=fun hu=>k326 hu p6
   let p14:=nn (fun hu=>k31 a1 p13 hu)
   let p15:=fun hu=>k382 p14 hu
   k70 p12 a2 p15
  have k541:c 60 = 0 → c 54 ≠ 1 → c 11 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k77 p0 hu a3)
   let p2:=fun hu=>k333 hu p1
   let p3:=fun hu=>k163 hu a0
   let p4:=nn (fun hu=>k95 p3 a1 hu)
   let p5:=fun hu=>k144 hu p4
   k26 a2 p2 p5
  have k542:c 60 = 1 → c 28 ≠ 0 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k351 hu a2
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k399 hu p2
   let p4:=fun hu=>k146 hu a2
   let p5:=fun hu=>k459 hu p4
   let p6:=nn (fun hu=>k529 hu p5)
   let p7:=fun hu=>k179 hu p6
   let p8:=fun hu=>k384 hu a0
   let p9:=nn (fun hu=>k60 a1 p8 hu)
   let p10:=fun hu=>k252 hu p9
   k4 p3 p7 p10
  have k543:c 7 = 1 → c 15 ≠ 2 → c 9 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k146 hu a4
   let p1:=fun hu=>k459 hu p0
   let p2:=nn (fun hu=>k529 hu p1)
   let p3:=fun hu=>k167 hu p2
   let p4:=fun hu=>k205 a0 hu
   let p5:=nn (fun hu=>k38 hu p4 a3)
   let p6:=fun hu=>k247 hu p5
   let p7:=nn (fun hu=>k35 p6 hu a1)
   let p8:=fun hu=>k364 p7 hu
   let p9:=fun hu=>k321 p7 hu
   let p10:=fun hu=>k411 hu a4
   let p11:=nn (fun hu=>k40 hu p9 p10)
   let p12:=fun hu=>k317 hu p11
   let p13:=fun hu=>k275 hu p2
   let p14:=nn (fun hu=>k2 p12 p13 hu)
   let p15:=fun hu=>k354 p14 hu
   let p16:=nn (fun hu=>k41 hu p8 p15)
   let p17:=fun hu=>k132 hu p16
   let p18:=fun hu=>k182 p7 hu
   let p19:=fun hu=>k223 a0 hu
   let p20:=fun hu=>k539 hu a2 a3 a4
   let p21:=fun hu=>k492 p2 hu a4
   let p22:=fun hu=>k540 hu p17 p18 p19 p20 p21
   let p23:=fun hu=>k542 hu p22 a4
   let p24:=nn (fun hu=>k106 hu p23 p21)
   let p25:=fun hu=>k111 p7 hu
   let p26:=fun hu=>k115 hu a4
   let p27:=nn (fun hu=>k59 hu p25 p26)
   let p28:=fun hu=>k225 hu p27
   let p29:=fun hu=>k351 hu a4
   let p30:=nn (fun hu=>k541 p24 hu p28 p29)
   let p31:=fun hu=>k329 hu p30
   let p32:=nn (fun hu=>k20 a2 p31 hu)
   let p33:=fun hu=>k215 hu p32
   let p34:=nn (fun hu=>k10 hu p3 p33)
   let p35:=fun hu=>k392 p34 hu
   let p36:=fun hu=>k255 p32 hu
   let p37:=nn (fun hu=>k63 p20 hu p36)
   let p38:=fun hu=>k173 p37 hu
   let p39:=fun hu=>k262 p14 hu
   k99 p35 p38 p39
  have k544:c 58 = 0 → c 8 ≠ 2 → c 49 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k337 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a1)
   let p2:=fun hu=>k315 p1 hu
   let p3:=fun hu=>k222 hu a0
   let p4:=nn (fun hu=>k15 p3 a3 hu)
   let p5:=fun hu=>k178 p4 hu
   k89 a2 p2 p5
  have k545:c 54 = 1 → c 36 ≠ 1 → c 58 ≠ 1 → c 11 ≠ 1 → c 7 ≠ 1 → c 15 ≠ 2 → c 29 ≠ 0 → c 9 ≠ 0 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k329 hu a0
   let p1:=nn (fun hu=>k20 a7 p0 hu)
   let p2:=fun hu=>k221 p1 hu
   let p3:=fun hu=>k146 hu a8
   let p4:=fun hu=>k459 hu p3
   let p5:=nn (fun hu=>k529 hu p4)
   let p6:=fun hu=>k167 hu p5
   let p7:=fun hu=>k477 hu a7 p2 p6
   let p8:=fun hu=>k275 hu p5
   let p9:=fun hu=>k215 hu p1
   let p10:=nn (fun hu=>k10 hu p6 p9)
   let p11:=fun hu=>k392 p10 hu
   let p12:=fun hu=>k255 p1 hu
   let p13:=nn (fun hu=>k63 a6 hu p12)
   let p14:=fun hu=>k173 p13 hu
   let p15:=nn (fun hu=>k99 p11 p14 hu)
   let p16:=fun hu=>k262 hu p15
   let p17:=nn (fun hu=>k2 hu p8 p16)
   let p18:=fun hu=>k317 p17 hu
   let p19:=fun hu=>k411 hu a8
   let p20:=nn (fun hu=>k40 p18 hu p19)
   let p21:=fun hu=>k321 hu p20
   let p22:=nn (fun hu=>k35 hu p21 a5)
   let p23:=fun hu=>k181 p22 hu
   let p24:=nn (fun hu=>k70 p23 a1 hu)
   let p25:=fun hu=>k245 hu p24
   let p26:=fun hu=>k277 p22 hu
   let p27:=fun hu=>k544 hu p25 p26 a4
   let p28:=nn (fun hu=>k104 p27 a2 hu)
   let p29:=fun hu=>k301 hu p28
   let p30:=nn (fun hu=>k51 p7 hu p29)
   let p31:=fun hu=>k247 p22 hu
   let p32:=fun hu=>k341 hu a0
   let p33:=fun hu=>k224 hu p28
   let p34:=fun hu=>k438 hu p31 p32 p33
   let p35:=nn (fun hu=>k55 p34 hu p2)
   k202 p30 p35
  have k546:c 36 ≠ 1 → c 14 ≠ 0 → c 58 ≠ 1 → c 60 = 0 → c 7 ≠ 1 → c 15 ≠ 2 → c 29 ≠ 0 → c 9 ≠ 0 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k160 hu a3
   let p1:=fun hu=>k351 hu a8
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k333 hu p2
   let p4:=fun hu=>k545 hu a0 a2 p3 a4 a5 a6 a7 a8
   let p5:=nn (fun hu=>k541 a3 p4 hu p1)
   let p6:=fun hu=>k225 p5 hu
   let p7:=fun hu=>k115 hu a8
   let p8:=nn (fun hu=>k59 p6 hu p7)
   let p9:=fun hu=>k111 hu p8
   let p10:=nn (fun hu=>k35 hu p9 a5)
   let p11:=fun hu=>k181 p10 hu
   let p12:=nn (fun hu=>k70 p11 a0 hu)
   let p13:=fun hu=>k382 hu p12
   let p14:=nn (fun hu=>k31 a1 hu p13)
   let p15:=fun hu=>k326 p14 hu
   let p16:=fun hu=>k245 hu p12
   let p17:=fun hu=>k411 hu a8
   let p18:=nn (fun hu=>k439 p10 p15 hu a1 p16 p17)
   let p19:=fun hu=>k257 p14 hu
   let p20:=fun hu=>k163 hu a3
   let p21:=nn (fun hu=>k95 p20 p4 hu)
   let p22:=fun hu=>k330 hu p21
   let p23:=nn (fun hu=>k20 a7 hu p22)
   let p24:=fun hu=>k254 p23 hu
   let p25:=nn (fun hu=>k63 a6 p24 hu)
   let p26:=fun hu=>k174 p25 hu
   let p27:=nn (fun hu=>k99 hu p19 p26)
   k260 p18 p27
  have k547:c 8 ≠ 2 → c 39 ≠ 2 → c 49 ≠ 0 → c 8 ≠ 1 → c 58 ≠ 1 → c 28 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k18 hu a3 a0)
   let p1:=fun hu=>k357 p0 hu
   let p2:=nn (fun hu=>k73 p1 hu a1)
   let p3:=fun hu=>k289 hu p2
   let p4:=fun hu=>k337 p0 hu
   let p5:=nn (fun hu=>k104 p4 a4 hu)
   let p6:=fun hu=>k131 hu p5
   k60 a5 p3 p6
  have k548:c 9 = 1 → c 25 ≠ 2 → c 20 ≠ 1 → c 54 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a1)
   let p2:=fun hu=>k360 hu p1
   let p3:=fun hu=>k329 a0 hu
   let p4:=nn (fun hu=>k95 a3 p3 hu)
   let p5:=fun hu=>k342 hu p4
   k44 p2 a2 p5
  have k549:c 14 ≠ 0 → c 58 ≠ 1 → c 60 = 0 → c 15 ≠ 2 → c 9 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k146 hu a6
   let p1:=fun hu=>k459 hu p0
   let p2:=nn (fun hu=>k529 hu p1)
   let p3:=fun hu=>k167 hu p2
   let p4:=fun hu=>k543 hu a3 a4 a5 a6
   let p5:=fun hu=>k210 hu a2
   let p6:=nn (fun hu=>k546 hu a0 a1 a2 p4 a3 p5 a4 a6)
   let p7:=fun hu=>k381 hu p6
   let p8:=nn (fun hu=>k31 a0 p7 hu)
   let p9:=fun hu=>k327 p8 hu
   let p10:=fun hu=>k182 hu p6
   let p11:=nn (fun hu=>k35 hu p10 a3)
   let p12:=fun hu=>k277 p11 hu
   let p13:=fun hu=>k244 hu p6
   let p14:=fun hu=>k383 hu a2
   let p15:=nn (fun hu=>k547 hu p9 p12 p13 a1 p14 p4)
   let p16:=fun hu=>k339 p15 hu
   let p17:=nn (fun hu=>k104 hu a1 p16)
   let p18:=fun hu=>k222 hu p17
   let p19:=nn (fun hu=>k15 p18 p4 hu)
   let p20:=fun hu=>k187 p19 hu
   let p21:=fun hu=>k247 p11 hu
   let p22:=nn (fun hu=>k38 p21 hu a5)
   let p23:=fun hu=>k312 p22 hu
   let p24:=fun hu=>k163 hu a2
   let p25:=fun hu=>k548 hu p20 p23 p24
   let p26:=nn (fun hu=>k20 a4 p25 hu)
   let p27:=fun hu=>k215 hu p26
   let p28:=nn (fun hu=>k10 hu p3 p27)
   let p29:=fun hu=>k392 p28 hu
   let p30:=fun hu=>k255 p26 hu
   let p31:=nn (fun hu=>k63 p5 hu p30)
   let p32:=fun hu=>k173 p31 hu
   let p33:=fun hu=>k258 p8 hu
   k99 p29 p32 p33
  have k550:c 9 ≠ 1 → c 36 ≠ 0 → c 39 ≠ 0 → c 14 ≠ 2 → c 58 ≠ 1 → c 60 = 0 → c 7 ≠ 1 → c 15 ≠ 2 → c 29 ≠ 0 → c 9 ≠ 0 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k20 a9 a0 hu)
   let p1:=fun hu=>k221 p0 hu
   let p2:=fun hu=>k146 hu a10
   let p3:=fun hu=>k459 hu p2
   let p4:=nn (fun hu=>k529 hu p3)
   let p5:=fun hu=>k167 hu p4
   let p6:=fun hu=>k477 hu a9 p1 p5
   let p7:=fun hu=>k383 hu a5
   let p8:=fun hu=>k255 p0 hu
   let p9:=nn (fun hu=>k63 a8 hu p8)
   let p10:=fun hu=>k272 p9 hu
   let p11:=nn (fun hu=>k73 a2 p10 hu)
   let p12:=fun hu=>k290 hu p11
   let p13:=nn (fun hu=>k60 p7 hu p12)
   let p14:=fun hu=>k163 hu a5
   let p15:=fun hu=>k330 p0 hu
   let p16:=nn (fun hu=>k95 p14 hu p15)
   let p17:=fun hu=>k143 hu p16
   let p18:=nn (fun hu=>k545 p16 hu a4 p17 a6 a7 a8 a9 a10)
   let p19:=fun hu=>k182 hu p18
   let p20:=nn (fun hu=>k35 hu p19 a7)
   let p21:=fun hu=>k277 p20 hu
   let p22:=nn (fun hu=>k469 p13 a6 p21 a1 a3 hu)
   let p23:=fun hu=>k301 hu p22
   let p24:=nn (fun hu=>k51 p6 hu p23)
   let p25:=fun hu=>k247 p20 hu
   let p26:=fun hu=>k341 hu p16
   let p27:=fun hu=>k224 hu p22
   let p28:=fun hu=>k438 hu p25 p26 p27
   let p29:=nn (fun hu=>k55 p28 hu p1)
   k202 p24 p29
  have k551:c 58 ≠ 1 → c 60 = 0 → c 15 ≠ 2 → c 9 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k383 hu a1
   let p1:=nn (fun hu=>k549 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k325 p1 hu
   let p3:=fun hu=>k210 hu a1
   let p4:=fun hu=>k380 p1 hu
   let p5:=fun hu=>k33 p1 hu
   let p6:=fun hu=>k543 hu a2 a3 a4 a5
   let p7:=nn (fun hu=>k550 hu p4 p2 p5 a0 a1 p6 a2 p3 a3 a5)
   let p8:=fun hu=>k254 p7 hu
   let p9:=nn (fun hu=>k63 p3 p8 hu)
   let p10:=fun hu=>k273 p9 hu
   let p11:=nn (fun hu=>k73 p2 hu p10)
   let p12:=fun hu=>k289 hu p11
   let p13:=nn (fun hu=>k60 p0 p12 hu)
   let p14:=fun hu=>k131 p13 hu
   let p15:=nn (fun hu=>k104 hu a0 p14)
   let p16:=fun hu=>k222 hu p15
   let p17:=nn (fun hu=>k15 p16 p6 hu)
   let p18:=fun hu=>k329 p7 hu
   let p19:=fun hu=>k351 hu a5
   let p20:=nn (fun hu=>k541 a1 p18 hu p19)
   let p21:=fun hu=>k225 p20 hu
   let p22:=fun hu=>k115 hu a5
   let p23:=nn (fun hu=>k59 p21 hu p22)
   let p24:=fun hu=>k111 hu p23
   let p25:=nn (fun hu=>k35 hu p24 a2)
   let p26:=fun hu=>k247 p25 hu
   let p27:=nn (fun hu=>k38 p26 hu a4)
   let p28:=fun hu=>k312 p27 hu
   let p29:=fun hu=>k163 hu a1
   let p30:=nn (fun hu=>k548 p7 hu p28 p29)
   k187 p17 p30
  have k552:c 9 = 1 → c 25 ≠ 2 → c 60 = 0 → c 15 ≠ 2 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k163 hu a2
   let p1:=nn (fun hu=>k548 a0 a1 hu p0)
   let p2:=fun hu=>k312 hu p1
   let p3:=nn (fun hu=>k38 hu p2 a4)
   let p4:=fun hu=>k247 hu p3
   let p5:=fun hu=>k329 a0 hu
   let p6:=fun hu=>k351 hu a5
   let p7:=nn (fun hu=>k541 a2 p5 hu p6)
   let p8:=fun hu=>k225 p7 hu
   let p9:=fun hu=>k115 hu a5
   let p10:=nn (fun hu=>k59 p8 hu p9)
   let p11:=fun hu=>k111 hu p10
   k35 p4 p11 a3
  have k553:c 60 = 0 → c 15 ≠ 2 → c 9 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 hu a0
   let p1:=fun hu=>k146 hu a4
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k179 hu p3
   let p5:=fun hu=>k383 hu a0
   let p6:=nn (fun hu=>k551 hu a0 a1 a2 a3 a4)
   let p7:=fun hu=>k130 hu p6
   let p8:=nn (fun hu=>k60 p5 p7 hu)
   let p9:=fun hu=>k252 hu p8
   let p10:=nn (fun hu=>k4 hu p4 p9)
   let p11:=fun hu=>k237 p10 hu
   let p12:=fun hu=>k300 hu p6
   let p13:=nn (fun hu=>k51 p11 p12 hu)
   let p14:=fun hu=>k203 p13 hu
   let p15:=fun hu=>k552 hu p14 a0 a1 a3 a4
   let p16:=nn (fun hu=>k20 a2 p15 hu)
   let p17:=fun hu=>k255 p16 hu
   let p18:=nn (fun hu=>k63 p0 hu p17)
   let p19:=fun hu=>k272 p18 hu
   let p20:=fun hu=>k290 p8 hu
   let p21:=nn (fun hu=>k73 hu p19 p20)
   let p22:=fun hu=>k325 hu p21
   let p23:=fun hu=>k167 hu p3
   let p24:=fun hu=>k414 hu p13
   let p25:=nn (fun hu=>k10 hu p23 p24)
   let p26:=fun hu=>k392 p25 hu
   let p27:=fun hu=>k173 p18 hu
   let p28:=nn (fun hu=>k99 p26 p27 hu)
   let p29:=fun hu=>k258 hu p28
   let p30:=nn (fun hu=>k31 p22 hu p29)
   let p31:=fun hu=>k381 p30 hu
   let p32:=fun hu=>k357 hu p21
   let p33:=fun hu=>k338 hu p6
   let p34:=nn (fun hu=>k18 p32 p33 hu)
   let p35:=fun hu=>k245 p34 hu
   let p36:=nn (fun hu=>k70 hu p31 p35)
   let p37:=fun hu=>k181 hu p36
   let p38:=fun hu=>k275 hu p3
   let p39:=fun hu=>k262 hu p28
   let p40:=nn (fun hu=>k2 hu p38 p39)
   let p41:=fun hu=>k317 p40 hu
   let p42:=fun hu=>k411 hu a4
   let p43:=nn (fun hu=>k40 p41 hu p42)
   let p44:=fun hu=>k321 hu p43
   k35 p37 p44 a1
  have k554:c 15 ≠ 2 → c 9 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k553 hu a0 a1 a2 a3
   let p1:=fun hu=>k146 hu a3
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a3
   let p5:=nn (fun hu=>k106 p0 hu p4)
   let p6:=fun hu=>k161 hu p5
   let p7:=fun hu=>k351 hu a3
   let p8:=nn (fun hu=>k77 hu p6 p7)
   let p9:=fun hu=>k332 hu p8
   let p10:=fun hu=>k543 hu a0 a1 a2 a3
   let p11:=nn (fun hu=>k542 p5 hu a3)
   let p12:=fun hu=>k537 hu p11 a1 p3
   let p13:=nn (fun hu=>k15 hu p10 p12)
   let p14:=fun hu=>k204 p13 hu
   let p15:=nn (fun hu=>k38 p14 hu a2)
   let p16:=fun hu=>k248 hu p15
   let p17:=nn (fun hu=>k35 hu p16 a0)
   let p18:=fun hu=>k110 p17 hu
   let p19:=fun hu=>k115 hu a3
   let p20:=nn (fun hu=>k59 p18 hu p19)
   let p21:=fun hu=>k226 hu p20
   let p22:=fun hu=>k185 p13 hu
   let p23:=fun hu=>k539 hu a1 a2 a3
   let p24:=fun hu=>k211 hu p5
   let p25:=nn (fun hu=>k63 p23 p24 hu)
   let p26:=fun hu=>k255 hu p25
   let p27:=nn (fun hu=>k20 a1 hu p26)
   let p28:=fun hu=>k220 p27 hu
   let p29:=nn (fun hu=>k55 p22 p28 hu)
   let p30:=nn (fun hu=>k535 p29 p10 hu a2)
   let p31:=fun hu=>k164 hu p5
   let p32:=nn (fun hu=>k532 p30 hu p9 p31)
   let p33:=fun hu=>k137 hu p32
   k26 p9 p21 p33
  have k555:c 7 = 1 → c 8 ≠ 1 → c 58 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k89 hu p0 a3)
   let p2:=fun hu=>k314 hu p1
   let p3:=fun hu=>k223 a0 hu
   let p4:=nn (fun hu=>k104 a2 p3 hu)
   let p5:=fun hu=>k339 hu p4
   k18 p2 a1 p5
  have k556:c 60 = 1 → c 9 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k542 a0 hu a3)
   let p1:=fun hu=>k288 p0 hu
   let p2:=fun hu=>k539 hu a1 a2 a3
   let p3:=fun hu=>k211 hu a0
   let p4:=nn (fun hu=>k63 p2 p3 hu)
   let p5:=fun hu=>k273 p4 hu
   let p6:=nn (fun hu=>k73 p1 hu p5)
   let p7:=fun hu=>k358 hu p6
   let p8:=fun hu=>k129 p0 hu
   let p9:=nn (fun hu=>k554 hu a1 a2 a3)
   let p10:=fun hu=>k279 p9 hu
   let p11:=fun hu=>k555 hu p7 p8 p10
   let p12:=fun hu=>k146 hu a3
   let p13:=fun hu=>k459 hu p12
   let p14:=nn (fun hu=>k529 hu p13)
   let p15:=fun hu=>k537 hu p0 a1 p14
   let p16:=nn (fun hu=>k15 hu p11 p15)
   let p17:=fun hu=>k185 p16 hu
   let p18:=fun hu=>k255 hu p4
   let p19:=nn (fun hu=>k20 a1 hu p18)
   let p20:=fun hu=>k220 p19 hu
   let p21:=fun hu=>k408 p9 hu
   let p22:=fun hu=>k161 hu a0
   let p23:=fun hu=>k351 hu a3
   let p24:=nn (fun hu=>k77 hu p22 p23)
   let p25:=fun hu=>k332 hu p24
   let p26:=fun hu=>k164 hu a0
   let p27:=fun hu=>k532 hu p21 p25 p26
   let p28:=fun hu=>k535 hu p11 p27 a2
   k55 p17 p20 p28
  have k557:c 9 = 1 → c 25 ≠ 2 → c 60 = 0 → c 57 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 a0 hu
   let p1:=nn (fun hu=>k541 a2 p0 hu a4)
   let p2:=fun hu=>k135 p1 hu
   let p3:=fun hu=>k163 hu a2
   let p4:=nn (fun hu=>k548 a0 a1 hu p3)
   let p5:=fun hu=>k286 p4 hu
   k102 p2 p5 a3
  have k558:c 7 ≠ 1 → c 49 ≠ 0 → c 28 = 1 → c 36 ≠ 0 → c 14 ≠ 2 → c 4 ≠ 2 → c 9 ≠ 1 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k469 a2 a0 a1 a3 a4 hu)
   let p1:=fun hu=>k301 hu p0
   let p2:=nn (fun hu=>k51 a7 hu p1)
   let p3:=fun hu=>k224 hu p0
   let p4:=nn (fun hu=>k15 hu a0 p3)
   let p5:=fun hu=>k185 p4 hu
   k427 p2 p5 a6 a5
  have k559:c 25 ≠ 2 → c 60 = 0 → c 15 = 2 → c 29 ≠ 0 → c 9 ≠ 0 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k146 hu a5
   let p1:=fun hu=>k459 hu p0
   let p2:=nn (fun hu=>k529 hu p1)
   let p3:=fun hu=>k167 hu p2
   let p4:=fun hu=>k408 a2 hu
   let p5:=fun hu=>k351 hu a5
   let p6:=fun hu=>k557 hu a0 a1 p4 p5
   let p7:=nn (fun hu=>k20 a4 p6 hu)
   let p8:=fun hu=>k215 hu p7
   let p9:=nn (fun hu=>k10 hu p3 p8)
   let p10:=fun hu=>k392 p9 hu
   let p11:=fun hu=>k365 a2 hu
   let p12:=fun hu=>k275 hu p2
   let p13:=fun hu=>k485 hu p10 p11 p12
   let p14:=fun hu=>k255 p7 hu
   let p15:=nn (fun hu=>k63 a3 hu p14)
   let p16:=fun hu=>k173 p15 hu
   let p17:=nn (fun hu=>k99 p10 p16 hu)
   let p18:=fun hu=>k258 hu p17
   let p19:=nn (fun hu=>k31 hu p13 p18)
   let p20:=fun hu=>k380 p19 hu
   let p21:=fun hu=>k183 a2 hu
   let p22:=nn (fun hu=>k70 p20 hu p21)
   let p23:=fun hu=>k244 hu p22
   let p24:=fun hu=>k325 p19 hu
   let p25:=fun hu=>k272 p15 hu
   let p26:=nn (fun hu=>k73 p24 p25 hu)
   let p27:=fun hu=>k359 hu p26
   let p28:=nn (fun hu=>k18 hu p23 p27)
   let p29:=fun hu=>k337 p28 hu
   let p30:=fun hu=>k534 hu p13 a2 p29 p14 a4 p3
   let p31:=fun hu=>k314 p28 hu
   let p32:=fun hu=>k383 hu a1
   let p33:=fun hu=>k290 hu p26
   let p34:=nn (fun hu=>k60 p32 hu p33)
   let p35:=fun hu=>k477 hu a4 a0 p3
   k558 p30 p31 p34 p20 p18 p8 p6 p35
  have k560:c 58 = 1 → c 24 ≠ 2 → c 28 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 hu a0
   let p1:=nn (fun hu=>k51 hu p0 a1)
   let p2:=fun hu=>k237 hu p1
   let p3:=fun hu=>k130 hu a0
   let p4:=nn (fun hu=>k60 a2 p3 hu)
   let p5:=fun hu=>k252 hu p4
   k4 p2 a3 p5
  have k561:c 9 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k556 hu a0 a1 a2
   let p1:=fun hu=>k146 hu a2
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a2
   let p5:=nn (fun hu=>k106 hu p0 p4)
   let p6:=nn (fun hu=>k554 hu a0 a1 a2)
   let p7:=fun hu=>k539 hu a0 a1 a2
   let p8:=nn (fun hu=>k559 hu p5 p6 p7 a0 a2)
   let p9:=fun hu=>k57 hu p8
   let p10:=fun hu=>k221 hu p8
   let p11:=nn (fun hu=>k20 a0 hu p10)
   let p12:=fun hu=>k329 p11 hu
   let p13:=fun hu=>k351 hu a2
   let p14:=nn (fun hu=>k541 p5 p12 hu p13)
   let p15:=fun hu=>k135 p14 hu
   let p16:=fun hu=>k408 p6 hu
   let p17:=nn (fun hu=>k102 p15 hu p16)
   let p18:=fun hu=>k286 hu p17
   let p19:=fun hu=>k443 hu p9 a1 p18
   let p20:=fun hu=>k203 hu p8
   let p21:=fun hu=>k488 hu p19 p9 p20
   let p22:=fun hu=>k383 hu p5
   let p23:=fun hu=>k179 hu p3
   let p24:=fun hu=>k560 hu p20 p22 p23
   let p25:=nn (fun hu=>k104 p21 p24 hu)
   let p26:=fun hu=>k339 hu p25
   let p27:=fun hu=>k254 p11 hu
   let p28:=nn (fun hu=>k63 p7 p27 hu)
   let p29:=fun hu=>k273 p28 hu
   let p30:=fun hu=>k187 hu p8
   let p31:=nn (fun hu=>k15 hu p19 p30)
   let p32:=fun hu=>k176 p31 hu
   let p33:=nn (fun hu=>k547 p26 p29 p32 hu p24 p22 p19)
   let p34:=fun hu=>k279 p6 hu
   let p35:=nn (fun hu=>k89 p32 hu p34)
   k315 p33 p35
  have k562:c 8 ≠ 1 → c 15 ≠ 1 → c 58 = 2 → c 49 ≠ 0 → c 20 ≠ 1 → c 7 ≠ 1 → c 58 ≠ 1 → c 28 ≠ 0 → c 56 ≠ 2 → c 29 ≠ 0 → c 25 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k339 hu a2
   let p1:=nn (fun hu=>k547 p0 hu a3 a0 a6 a7 a5)
   let p2:=fun hu=>k273 hu p1
   let p3:=nn (fun hu=>k63 a9 hu p2)
   let p4:=fun hu=>k75 hu p1
   let p5:=fun hu=>k475 p3 p4 hu a8 a11
   let p6:=nn (fun hu=>k35 p5 a1 hu)
   let p7:=fun hu=>k173 p3 hu
   let p8:=nn (fun hu=>k99 hu p7 a8)
   let p9:=fun hu=>k256 hu p8
   let p10:=fun hu=>k76 hu p1
   k445 p6 p9 p10 a10 a4 a2
  have k563:c 39 = 2 → c 15 = 0 → c 56 ≠ 2 → c 29 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k75 hu a0
   let p1:=fun hu=>k475 hu p0 a1 a2 a4
   let p2:=fun hu=>k273 hu a0
   k63 a3 p1 p2
  have k564:c 7 ≠ 1 → c 58 ≠ 1 → c 28 ≠ 0 → c 25 = 2 → c 24 ≠ 2 → c 56 ≠ 2 → c 29 ≠ 0 → c 25 ≠ 0 → c 16 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k187 hu a3
   let p1:=nn (fun hu=>k15 hu a0 p0)
   let p2:=fun hu=>k204 p1 hu
   let p3:=nn (fun hu=>k38 p2 hu a8)
   let p4:=fun hu=>k248 hu p3
   let p5:=fun hu=>k176 p1 hu
   let p6:=fun hu=>k488 hu a0 a7 a4
   let p7:=nn (fun hu=>k104 p6 a1 hu)
   let p8:=nn (fun hu=>k535 a3 a0 hu a8)
   let p9:=fun hu=>k45 p8 hu
   let p10:=nn (fun hu=>k562 hu p4 p7 p5 p9 a0 a1 a2 a5 a6 a7 a9)
   let p11:=fun hu=>k315 p10 hu
   let p12:=nn (fun hu=>k89 p5 p11 hu)
   let p13:=fun hu=>k279 hu p12
   let p14:=nn (fun hu=>k35 hu p4 p13)
   let p15:=fun hu=>k131 hu p7
   let p16:=nn (fun hu=>k60 a2 hu p15)
   let p17:=fun hu=>k289 p16 hu
   let p18:=fun hu=>k563 hu p14 a5 a6 a9
   let p19:=nn (fun hu=>k73 hu p17 p18)
   let p20:=fun hu=>k325 hu p19
   let p21:=fun hu=>k339 hu p7
   let p22:=nn (fun hu=>k439 p14 p17 hu p20 p21 a9)
   let p23:=fun hu=>k260 p22 hu
   let p24:=fun hu=>k181 p14 hu
   let p25:=fun hu=>k244 p10 hu
   let p26:=nn (fun hu=>k70 p24 p25 hu)
   let p27:=fun hu=>k382 hu p26
   let p28:=nn (fun hu=>k31 p20 hu p27)
   let p29:=fun hu=>k257 p28 hu
   k99 p23 p29 a5
  have k565:c 60 = 0 → c 25 = 2 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 hu a1
   let p1:=fun hu=>k383 hu a0
   let p2:=fun hu=>k146 hu a3
   let p3:=fun hu=>k459 hu p2
   let p4:=nn (fun hu=>k529 hu p3)
   let p5:=fun hu=>k179 hu p4
   let p6:=fun hu=>k560 hu p0 p1 p5
   let p7:=nn (fun hu=>k561 hu a2 a3)
   let p8:=fun hu=>k213 hu p7
   let p9:=fun hu=>k167 hu p4
   let p10:=nn (fun hu=>k10 p8 p9 hu)
   let p11:=fun hu=>k394 p10 hu
   let p12:=fun hu=>k210 hu a0
   let p13:=fun hu=>k57 hu a1
   let p14:=fun hu=>k411 hu a3
   let p15:=nn (fun hu=>k564 hu p6 p1 a1 p0 p11 p12 p13 a2 p14)
   let p16:=fun hu=>k205 p15 hu
   let p17:=nn (fun hu=>k38 hu p16 a2)
   let p18:=fun hu=>k247 hu p17
   let p19:=nn (fun hu=>k443 p15 p13 a2 hu)
   let p20:=fun hu=>k341 p19 hu
   let p21:=fun hu=>k351 hu a3
   let p22:=nn (fun hu=>k541 a0 p20 hu p21)
   let p23:=fun hu=>k225 p22 hu
   let p24:=fun hu=>k115 hu a3
   let p25:=nn (fun hu=>k59 p23 hu p24)
   let p26:=fun hu=>k111 hu p25
   let p27:=fun hu=>k135 p22 hu
   let p28:=fun hu=>k286 p19 hu
   let p29:=nn (fun hu=>k102 p27 p28 hu)
   let p30:=fun hu=>k408 hu p29
   k35 p18 p26 p30
  have k566:c 15 = 1 → c 25 = 2 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k565 hu a1 a2 a3
   let p1:=fun hu=>k146 hu a3
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a3
   let p5:=nn (fun hu=>k106 p0 hu p4)
   let p6:=nn (fun hu=>k542 p5 hu a3)
   let p7:=fun hu=>k364 a0 hu
   let p8:=fun hu=>k321 a0 hu
   let p9:=fun hu=>k411 hu a3
   let p10:=nn (fun hu=>k40 hu p8 p9)
   let p11:=fun hu=>k317 hu p10
   let p12:=fun hu=>k275 hu p3
   let p13:=nn (fun hu=>k2 p11 p12 hu)
   let p14:=fun hu=>k354 p13 hu
   let p15:=nn (fun hu=>k41 hu p7 p14)
   let p16:=fun hu=>k132 hu p15
   let p17:=fun hu=>k182 a0 hu
   let p18:=fun hu=>k248 a0 hu
   let p19:=nn (fun hu=>k38 hu p18 a2)
   let p20:=fun hu=>k311 p19 hu
   let p21:=nn (fun hu=>k535 a1 hu p20 a2)
   let p22:=fun hu=>k223 p21 hu
   let p23:=nn (fun hu=>k561 hu a2 a3)
   let p24:=fun hu=>k253 p23 hu
   k540 p6 p16 p17 p22 p24 p4
  have k567:c 25 = 2 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k565 hu a0 a1 a2
   let p1:=fun hu=>k146 hu a2
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a2
   let p5:=nn (fun hu=>k106 p0 hu p4)
   let p6:=fun hu=>k161 hu p5
   let p7:=fun hu=>k351 hu a2
   let p8:=nn (fun hu=>k77 hu p6 p7)
   let p9:=fun hu=>k332 hu p8
   let p10:=nn (fun hu=>k561 hu a1 a2)
   let p11:=fun hu=>k328 p10 hu
   let p12:=fun hu=>k164 hu p5
   let p13:=nn (fun hu=>k95 p11 p12 hu)
   let p14:=fun hu=>k144 hu p13
   let p15:=nn (fun hu=>k26 p9 hu p14)
   let p16:=fun hu=>k226 p15 hu
   let p17:=fun hu=>k115 hu a2
   let p18:=nn (fun hu=>k59 hu p16 p17)
   let p19:=fun hu=>k110 hu p18
   let p20:=fun hu=>k566 hu a0 a1 a2
   let p21:=nn (fun hu=>k35 p19 p20 hu)
   let p22:=fun hu=>k408 p21 hu
   let p23:=fun hu=>k532 hu p22 p9 p12
   let p24:=nn (fun hu=>k535 a0 hu p23 a1)
   let p25:=nn (fun hu=>k542 p5 hu a2)
   let p26:=fun hu=>k288 p25 hu
   let p27:=fun hu=>k253 p10 hu
   let p28:=fun hu=>k211 hu p5
   let p29:=nn (fun hu=>k63 p27 p28 hu)
   let p30:=fun hu=>k273 p29 hu
   let p31:=nn (fun hu=>k73 p26 hu p30)
   let p32:=fun hu=>k358 hu p31
   let p33:=fun hu=>k129 p25 hu
   let p34:=fun hu=>k279 p21 hu
   k555 p24 p32 p33 p34
  have k568:c 60 = 1 → c 57 ≠ 2 → c 20 ≠ 1 → c 54 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k161 hu a0
   let p1:=nn (fun hu=>k77 hu p0 a4)
   let p2:=fun hu=>k332 hu p1
   let p3:=fun hu=>k164 hu a0
   let p4:=fun hu=>k532 hu a1 p2 p3
   let p5:=nn (fun hu=>k95 a3 p3 hu)
   let p6:=fun hu=>k342 hu p5
   k44 p4 a2 p6
  have k569:c 15 = 2 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k37 hu a0
   let p1:=nn (fun hu=>k561 hu a1 a2)
   let p2:=fun hu=>k219 p1 hu
   let p3:=fun hu=>k567 hu a1 a2
   let p4:=nn (fun hu=>k55 p2 hu p3)
   let p5:=fun hu=>k186 hu p4
   let p6:=fun hu=>k213 hu p1
   let p7:=fun hu=>k146 hu a2
   let p8:=fun hu=>k459 hu p7
   let p9:=nn (fun hu=>k529 hu p8)
   let p10:=fun hu=>k167 hu p9
   let p11:=nn (fun hu=>k10 p6 p10 hu)
   let p12:=fun hu=>k414 p11 hu
   let p13:=fun hu=>k488 hu p5 p2 p12
   let p14:=fun hu=>k408 a0 hu
   let p15:=fun hu=>k361 hu p4
   let p16:=fun hu=>k328 p1 hu
   let p17:=fun hu=>k351 hu a2
   let p18:=fun hu=>k568 hu p14 p15 p16 p17
   let p19:=fun hu=>k492 p9 hu a2
   let p20:=nn (fun hu=>k106 hu p18 p19)
   let p21:=fun hu=>k383 hu p20
   let p22:=fun hu=>k179 hu p9
   let p23:=fun hu=>k560 hu p12 p21 p22
   let p24:=nn (fun hu=>k104 p13 p23 hu)
   let p25:=fun hu=>k224 hu p24
   let p26:=nn (fun hu=>k15 hu p5 p25)
   let p27:=fun hu=>k176 p26 hu
   let p28:=fun hu=>k394 p11 hu
   let p29:=fun hu=>k253 p1 hu
   let p30:=fun hu=>k322 a0 hu
   let p31:=nn (fun hu=>k562 hu p0 p24 p27 p15 p5 p23 p21 p28 p29 p2 p30)
   let p32:=fun hu=>k279 a0 hu
   let p33:=nn (fun hu=>k89 p27 hu p32)
   k315 p31 p33
  have k570:c 28 ≠ 0 → c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k561 hu a1 a2)
   let p1:=fun hu=>k219 p0 hu
   let p2:=fun hu=>k567 hu a1 a2
   let p3:=nn (fun hu=>k55 p1 hu p2)
   let p4:=fun hu=>k186 hu p3
   let p5:=fun hu=>k213 hu p0
   let p6:=fun hu=>k146 hu a2
   let p7:=fun hu=>k459 hu p6
   let p8:=nn (fun hu=>k529 hu p7)
   let p9:=fun hu=>k167 hu p8
   let p10:=nn (fun hu=>k10 p5 p9 hu)
   let p11:=fun hu=>k414 p10 hu
   let p12:=fun hu=>k488 hu p4 p1 p11
   let p13:=fun hu=>k179 hu p8
   let p14:=fun hu=>k560 hu p11 a0 p13
   let p15:=nn (fun hu=>k104 p12 p14 hu)
   let p16:=fun hu=>k224 hu p15
   let p17:=nn (fun hu=>k15 hu p4 p16)
   let p18:=fun hu=>k204 p17 hu
   let p19:=nn (fun hu=>k38 p18 hu a1)
   let p20:=fun hu=>k248 hu p19
   let p21:=fun hu=>k569 hu a1 a2
   let p22:=nn (fun hu=>k35 hu p20 p21)
   let p23:=fun hu=>k131 hu p15
   let p24:=nn (fun hu=>k60 a0 hu p23)
   let p25:=fun hu=>k289 p24 hu
   let p26:=fun hu=>k394 p10 hu
   let p27:=fun hu=>k253 p0 hu
   let p28:=fun hu=>k411 hu a2
   let p29:=fun hu=>k563 hu p22 p26 p27 p28
   let p30:=nn (fun hu=>k73 hu p25 p29)
   let p31:=fun hu=>k325 hu p30
   let p32:=fun hu=>k339 hu p15
   let p33:=nn (fun hu=>k439 p22 p25 hu p31 p32 p28)
   let p34:=fun hu=>k260 p33 hu
   let p35:=fun hu=>k181 p22 hu
   let p36:=fun hu=>k176 p17 hu
   let p37:=fun hu=>k361 hu p3
   let p38:=nn (fun hu=>k562 hu p20 p15 p36 p37 p4 p14 a0 p26 p27 p1 p28)
   let p39:=fun hu=>k244 p38 hu
   let p40:=nn (fun hu=>k70 p35 p39 hu)
   let p41:=fun hu=>k382 hu p40
   let p42:=nn (fun hu=>k31 p31 hu p41)
   let p43:=fun hu=>k257 p42 hu
   k99 p34 p43 p26
  have k571:c 16 ≠ 2 → c 61 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k570 hu a0 a1)
   let p1:=fun hu=>k383 p0 hu
   let p2:=fun hu=>k146 hu a1
   let p3:=fun hu=>k459 hu p2
   let p4:=nn (fun hu=>k529 hu p3)
   let p5:=fun hu=>k492 p4 hu a1
   let p6:=nn (fun hu=>k106 p1 hu p5)
   let p7:=fun hu=>k161 hu p6
   let p8:=fun hu=>k351 hu a1
   let p9:=nn (fun hu=>k77 hu p7 p8)
   let p10:=fun hu=>k332 hu p9
   let p11:=nn (fun hu=>k561 hu a0 a1)
   let p12:=fun hu=>k219 p11 hu
   let p13:=fun hu=>k567 hu a0 a1
   let p14:=nn (fun hu=>k55 p12 hu p13)
   let p15:=fun hu=>k361 hu p14
   let p16:=fun hu=>k328 p11 hu
   let p17:=nn (fun hu=>k568 p6 hu p15 p16 p8)
   let p18:=fun hu=>k137 hu p17
   let p19:=nn (fun hu=>k26 p10 hu p18)
   let p20:=fun hu=>k226 p19 hu
   let p21:=fun hu=>k115 hu a1
   let p22:=nn (fun hu=>k59 hu p20 p21)
   let p23:=fun hu=>k110 hu p22
   let p24:=fun hu=>k287 hu p17
   let p25:=nn (fun hu=>k44 hu p15 p24)
   let p26:=fun hu=>k311 hu p25
   let p27:=nn (fun hu=>k38 p26 hu a0)
   let p28:=fun hu=>k248 hu p27
   let p29:=fun hu=>k569 hu a0 a1
   k35 p23 p28 p29
  have k572:c 29 ≠ 0 → c 15 = 1 → c 60 = 1 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 a1 hu
   let p1:=fun hu=>k364 a1 hu
   let p2:=fun hu=>k321 a1 hu
   let p3:=fun hu=>k411 hu a3
   let p4:=nn (fun hu=>k40 hu p2 p3)
   let p5:=fun hu=>k317 hu p4
   let p6:=fun hu=>k146 hu a3
   let p7:=fun hu=>k459 hu p6
   let p8:=nn (fun hu=>k529 hu p7)
   let p9:=fun hu=>k275 hu p8
   let p10:=nn (fun hu=>k2 p5 p9 hu)
   let p11:=fun hu=>k354 p10 hu
   let p12:=nn (fun hu=>k41 hu p1 p11)
   let p13:=fun hu=>k132 hu p12
   let p14:=nn (fun hu=>k542 a2 hu a3)
   let p15:=fun hu=>k288 p14 hu
   let p16:=fun hu=>k211 hu a2
   let p17:=nn (fun hu=>k63 a0 p16 hu)
   let p18:=fun hu=>k273 p17 hu
   let p19:=nn (fun hu=>k73 p15 hu p18)
   let p20:=fun hu=>k326 hu p19
   let p21:=nn (fun hu=>k31 p13 p20 hu)
   let p22:=fun hu=>k382 p21 hu
   let p23:=nn (fun hu=>k70 hu p0 p22)
   let p24:=fun hu=>k243 hu p23
   let p25:=fun hu=>k358 hu p19
   let p26:=nn (fun hu=>k18 p24 p25 hu)
   let p27:=fun hu=>k108 a2 hu
   let p28:=nn (fun hu=>k540 p14 p13 p0 hu a0 p27)
   let p29:=fun hu=>k223 hu p28
   let p30:=nn (fun hu=>k571 hu a3)
   let p31:=fun hu=>k206 hu p30
   let p32:=nn (fun hu=>k15 hu p29 p31)
   let p33:=fun hu=>k176 p32 hu
   let p34:=fun hu=>k278 a1 hu
   let p35:=nn (fun hu=>k89 p33 p34 hu)
   k316 p26 p35
  have k573:c 15 = 1 → c 60 = 1 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k572 hu a0 a1 a2)
   let p1:=fun hu=>k321 a0 hu
   let p2:=fun hu=>k411 hu a2
   let p3:=nn (fun hu=>k40 hu p1 p2)
   let p4:=fun hu=>k317 hu p3
   let p5:=fun hu=>k364 a0 hu
   let p6:=fun hu=>k182 a0 hu
   let p7:=fun hu=>k146 hu a2
   let p8:=fun hu=>k459 hu p7
   let p9:=nn (fun hu=>k529 hu p8)
   let p10:=fun hu=>k275 hu p9
   let p11:=nn (fun hu=>k2 p4 p10 hu)
   let p12:=fun hu=>k262 p11 hu
   let p13:=nn (fun hu=>k435 p0 p4 p5 p6 p12 hu)
   let p14:=fun hu=>k19 hu p13
   let p15:=nn (fun hu=>k542 a1 hu a2)
   let p16:=fun hu=>k129 p15 hu
   let p17:=fun hu=>k316 p13 hu
   let p18:=fun hu=>k555 hu p14 p16 p17
   let p19:=nn (fun hu=>k571 hu a2)
   let p20:=fun hu=>k206 hu p19
   let p21:=nn (fun hu=>k15 hu p18 p20)
   let p22:=fun hu=>k278 a0 hu
   let p23:=nn (fun hu=>k89 hu p22 p17)
   k176 p21 p23
  have k574:c 60 = 1 → c 61 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k351 hu a1
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k332 hu p2
   let p4:=fun hu=>k573 hu a0 a1
   let p5:=nn (fun hu=>k571 hu a1)
   let p6:=fun hu=>k249 hu p5
   let p7:=nn (fun hu=>k35 hu p4 p6)
   let p8:=fun hu=>k110 p7 hu
   let p9:=fun hu=>k115 hu a1
   let p10:=nn (fun hu=>k59 p8 hu p9)
   let p11:=fun hu=>k226 hu p10
   let p12:=nn (fun hu=>k26 p3 p11 hu)
   let p13:=fun hu=>k137 p12 hu
   let p14:=fun hu=>k164 hu a0
   let p15:=fun hu=>k532 hu p13 p3 p14
   let p16:=fun hu=>k313 p5 hu
   let p17:=nn (fun hu=>k44 p15 hu p16)
   let p18:=fun hu=>k406 p7 hu
   let p19:=nn (fun hu=>k102 p18 hu p13)
   k286 p17 p19
  have k575:c 8 = 2 → c 58 ≠ 0 → c 9 ≠ 1 → c 36 ≠ 0 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k574 hu a4
   let p1:=fun hu=>k146 hu a4
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a4
   let p5:=nn (fun hu=>k106 hu p0 p4)
   let p6:=fun hu=>k210 hu p5
   let p7:=fun hu=>k167 hu p3
   let p8:=fun hu=>k339 a0 hu
   let p9:=nn (fun hu=>k104 a1 hu p8)
   let p10:=fun hu=>k383 hu p5
   let p11:=fun hu=>k179 hu p3
   let p12:=nn (fun hu=>k560 p9 hu p10 p11)
   let p13:=fun hu=>k414 hu p12
   let p14:=nn (fun hu=>k10 hu p7 p13)
   let p15:=fun hu=>k213 p14 hu
   let p16:=nn (fun hu=>k20 p15 a2 hu)
   let p17:=fun hu=>k255 p16 hu
   let p18:=nn (fun hu=>k63 p6 hu p17)
   let p19:=fun hu=>k272 p18 hu
   let p20:=fun hu=>k359 a0 hu
   let p21:=nn (fun hu=>k73 hu p19 p20)
   let p22:=fun hu=>k325 hu p21
   let p23:=fun hu=>k245 a0 hu
   let p24:=nn (fun hu=>k70 a3 hu p23)
   let p25:=fun hu=>k381 hu p24
   let p26:=fun hu=>k392 p14 hu
   let p27:=fun hu=>k173 p18 hu
   let p28:=nn (fun hu=>k99 p26 p27 hu)
   let p29:=fun hu=>k258 hu p28
   k31 p22 p25 p29
  have k576:c 56 = 2 → c 39 ≠ 0 → c 7 ≠ 1 → c 9 ≠ 1 → c 15 = 0 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k574 hu a5
   let p1:=fun hu=>k146 hu a5
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a5
   let p5:=nn (fun hu=>k106 hu p0 p4)
   let p6:=fun hu=>k210 hu p5
   let p7:=fun hu=>k174 hu a0
   let p8:=nn (fun hu=>k63 p6 hu p7)
   let p9:=fun hu=>k272 p8 hu
   let p10:=fun hu=>k383 hu p5
   let p11:=fun hu=>k277 a4 hu
   let p12:=fun hu=>k181 a4 hu
   let p13:=fun hu=>k258 hu a0
   let p14:=fun hu=>k394 hu a0
   let p15:=fun hu=>k167 hu p3
   let p16:=nn (fun hu=>k10 hu p15 p14)
   let p17:=fun hu=>k412 p16 hu
   let p18:=fun hu=>k558 a2 p11 hu p12 p13 p14 a3 p17
   let p19:=nn (fun hu=>k60 p10 p18 hu)
   let p20:=fun hu=>k290 p19 hu
   k73 a1 p9 p20
  have k577:c 8 ≠ 1 → c 7 ≠ 1 → c 9 ≠ 1 → c 15 = 0 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k574 hu a4
   let p1:=fun hu=>k146 hu a4
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a4
   let p5:=nn (fun hu=>k106 hu p0 p4)
   let p6:=fun hu=>k210 hu p5
   let p7:=nn (fun hu=>k571 hu a4)
   let p8:=fun hu=>k206 hu p7
   let p9:=nn (fun hu=>k15 hu a1 p8)
   let p10:=fun hu=>k222 p9 hu
   let p11:=fun hu=>k181 a3 hu
   let p12:=fun hu=>k575 hu p10 a2 p11 a4
   let p13:=nn (fun hu=>k18 hu a0 p12)
   let p14:=fun hu=>k357 p13 hu
   let p15:=fun hu=>k576 hu p14 a1 a2 a3 a4
   let p16:=fun hu=>k411 hu a4
   let p17:=fun hu=>k475 hu p14 a3 p15 p16
   let p18:=nn (fun hu=>k63 p6 p17 hu)
   let p19:=fun hu=>k255 hu p18
   let p20:=nn (fun hu=>k20 hu a2 p19)
   let p21:=fun hu=>k213 hu p20
   let p22:=fun hu=>k167 hu p3
   let p23:=fun hu=>k563 hu a3 p15 p6 p16
   let p24:=fun hu=>k277 a3 hu
   let p25:=fun hu=>k383 hu p5
   let p26:=nn (fun hu=>k547 p12 p23 p24 a0 hu p25 a1)
   let p27:=fun hu=>k179 hu p3
   let p28:=nn (fun hu=>k560 p26 hu p25 p27)
   let p29:=fun hu=>k414 hu p28
   k10 p21 p22 p29
  have k578:c 7 ≠ 1 → c 54 = 1 → c 15 = 0 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a1
   let p1:=nn (fun hu=>k577 hu a0 p0 a2 a3)
   let p2:=fun hu=>k358 p1 hu
   let p3:=fun hu=>k244 p1 hu
   let p4:=fun hu=>k338 p1 hu
   let p5:=fun hu=>k143 hu a1
   let p6:=fun hu=>k36 a2 hu
   let p7:=fun hu=>k164 a1 hu
   let p8:=fun hu=>k146 hu a3
   let p9:=fun hu=>k459 hu p8
   let p10:=nn (fun hu=>k529 hu p9)
   let p11:=fun hu=>k492 p10 hu a3
   let p12:=nn (fun hu=>k106 hu p7 p11)
   let p13:=fun hu=>k210 hu p12
   let p14:=nn (fun hu=>k545 a1 p3 p4 p5 a0 p6 p13 hu a3)
   let p15:=fun hu=>k213 hu p14
   let p16:=fun hu=>k167 hu p10
   let p17:=nn (fun hu=>k10 p15 p16 hu)
   let p18:=fun hu=>k394 p17 hu
   let p19:=fun hu=>k411 hu a3
   let p20:=fun hu=>k563 hu a2 p18 p13 p19
   let p21:=nn (fun hu=>k73 hu p2 p20)
   let p22:=fun hu=>k325 hu p21
   let p23:=fun hu=>k19 p1 hu
   let p24:=nn (fun hu=>k439 a2 p2 hu p22 p23 p19)
   let p25:=fun hu=>k260 p24 hu
   let p26:=fun hu=>k181 a2 hu
   let p27:=nn (fun hu=>k70 p26 p3 hu)
   let p28:=fun hu=>k382 hu p27
   let p29:=nn (fun hu=>k31 p22 hu p28)
   let p30:=fun hu=>k257 p29 hu
   k99 p25 p30 p18
  have k579:c 39 = 0 → c 56 ≠ 2 → c 8 ≠ 2 → c 15 = 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k325 hu a0
   let p1:=fun hu=>k74 a0 hu
   let p2:=nn (fun hu=>k439 a3 p1 hu p0 a2 a4)
   let p3:=fun hu=>k260 p2 hu
   let p4:=nn (fun hu=>k99 p3 hu a1)
   let p5:=fun hu=>k257 hu p4
   let p6:=fun hu=>k181 a3 hu
   let p7:=fun hu=>k357 hu a0
   let p8:=nn (fun hu=>k18 p7 hu a2)
   let p9:=fun hu=>k244 p8 hu
   let p10:=nn (fun hu=>k70 p6 p9 hu)
   let p11:=fun hu=>k382 hu p10
   k31 p0 p5 p11
  have k580:c 54 = 1 → c 25 ≠ 0 → c 15 = 0 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a0
   let p1:=nn (fun hu=>k578 hu a0 a2 a3)
   let p2:=fun hu=>k186 p1 hu
   let p3:=nn (fun hu=>k55 a1 p2 hu)
   let p4:=fun hu=>k221 hu p3
   let p5:=nn (fun hu=>k20 hu p0 p4)
   let p6:=fun hu=>k213 hu p5
   let p7:=fun hu=>k146 hu a3
   let p8:=fun hu=>k459 hu p7
   let p9:=nn (fun hu=>k529 hu p8)
   let p10:=fun hu=>k167 hu p9
   let p11:=nn (fun hu=>k10 p6 p10 hu)
   let p12:=fun hu=>k394 p11 hu
   let p13:=fun hu=>k277 a2 hu
   let p14:=fun hu=>k177 p1 hu
   let p15:=nn (fun hu=>k89 p13 p14 hu)
   let p16:=fun hu=>k316 hu p15
   let p17:=fun hu=>k411 hu a3
   let p18:=fun hu=>k579 hu p12 p16 a2 p17
   let p19:=fun hu=>k164 a0 hu
   let p20:=fun hu=>k492 p9 hu a3
   let p21:=nn (fun hu=>k106 hu p19 p20)
   let p22:=fun hu=>k210 hu p21
   let p23:=fun hu=>k563 hu a2 p12 p22 p17
   let p24:=nn (fun hu=>k73 p18 hu p23)
   let p25:=fun hu=>k358 hu p24
   let p26:=nn (fun hu=>k18 hu p25 p16)
   let p27:=fun hu=>k337 p26 hu
   let p28:=fun hu=>k223 p1 hu
   let p29:=fun hu=>k383 hu p21
   let p30:=fun hu=>k289 hu p24
   let p31:=nn (fun hu=>k60 p29 p30 hu)
   let p32:=fun hu=>k131 p31 hu
   k104 p27 p28 p32
  have k581:c 24 ≠ 2 → c 39 = 1 → c 25 ≠ 0 → c 49 ≠ 0 → c 61 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k574 hu a4
   let p1:=fun hu=>k146 hu a4
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a4
   let p5:=nn (fun hu=>k106 hu p0 p4)
   let p6:=fun hu=>k383 hu p5
   let p7:=fun hu=>k179 hu p3
   let p8:=fun hu=>k560 hu a0 p6 p7
   let p9:=fun hu=>k289 hu a1
   let p10:=nn (fun hu=>k60 p6 p9 hu)
   let p11:=fun hu=>k131 p10 hu
   let p12:=nn (fun hu=>k104 hu p8 p11)
   let p13:=nn (fun hu=>k488 p12 hu a2 a0)
   let p14:=fun hu=>k177 p13 hu
   let p15:=fun hu=>k337 hu p12
   let p16:=fun hu=>k358 hu a1
   let p17:=nn (fun hu=>k18 p15 p16 hu)
   let p18:=fun hu=>k316 p17 hu
   k89 a3 p14 p18
  have k582:c 8 = 2 → c 20 ≠ 1 → c 15 = 0 → c 61 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k277 a2 hu
   let p1:=fun hu=>k316 a0 hu
   let p2:=nn (fun hu=>k89 p0 hu p1)
   let p3:=fun hu=>k177 hu p2
   let p4:=nn (fun hu=>k571 hu a3)
   let p5:=fun hu=>k206 hu p4
   let p6:=nn (fun hu=>k15 hu p3 p5)
   let p7:=fun hu=>k222 p6 hu
   let p8:=fun hu=>k339 a0 hu
   let p9:=nn (fun hu=>k104 p7 hu p8)
   let p10:=fun hu=>k19 hu a0
   let p11:=nn (fun hu=>k577 p10 p3 hu a2 a3)
   let p12:=fun hu=>k574 hu a3
   let p13:=fun hu=>k146 hu a3
   let p14:=fun hu=>k459 hu p13
   let p15:=nn (fun hu=>k529 hu p14)
   let p16:=fun hu=>k492 p15 hu a3
   let p17:=nn (fun hu=>k106 hu p12 p16)
   let p18:=fun hu=>k163 hu p17
   let p19:=nn (fun hu=>k548 p11 hu a1 p18)
   let p20:=fun hu=>k203 hu p19
   let p21:=fun hu=>k383 hu p17
   let p22:=fun hu=>k179 hu p15
   k560 p9 p20 p21 p22
  have k583:c 56 = 2 → c 9 ≠ 2 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k146 hu a2
   let p1:=fun hu=>k459 hu p0
   let p2:=nn (fun hu=>k529 hu p1)
   let p3:=fun hu=>k167 hu p2
   let p4:=fun hu=>k394 hu a0
   let p5:=nn (fun hu=>k10 hu p3 p4)
   let p6:=fun hu=>k213 p5 hu
   let p7:=nn (fun hu=>k20 p6 hu a1)
   let p8:=fun hu=>k574 hu a2
   let p9:=fun hu=>k492 p2 hu a2
   let p10:=nn (fun hu=>k106 hu p8 p9)
   let p11:=fun hu=>k210 hu p10
   let p12:=fun hu=>k174 hu a0
   let p13:=nn (fun hu=>k63 p11 hu p12)
   k254 p7 p13
  have k584:c 20 ≠ 1 → c 15 = 0 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k574 hu a2
   let p1:=fun hu=>k146 hu a2
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a2
   let p5:=nn (fun hu=>k106 hu p0 p4)
   let p6:=fun hu=>k163 hu p5
   let p7:=fun hu=>k247 a1 hu
   let p8:=nn (fun hu=>k571 hu a2)
   let p9:=fun hu=>k206 hu p8
   let p10:=fun hu=>k438 hu p7 a0 p9
   let p11:=fun hu=>k580 hu p10 a1 a2
   let p12:=nn (fun hu=>k95 p6 p11 hu)
   let p13:=fun hu=>k330 hu p12
   let p14:=fun hu=>k583 hu p13 a2
   let p15:=fun hu=>k582 hu a0 a1 a2
   let p16:=fun hu=>k411 hu a2
   let p17:=fun hu=>k579 hu p14 p15 a1 p16
   let p18:=fun hu=>k210 hu p5
   let p19:=fun hu=>k563 hu a1 p14 p18 p16
   let p20:=nn (fun hu=>k73 p17 hu p19)
   let p21:=fun hu=>k358 hu p20
   let p22:=fun hu=>k277 a1 hu
   let p23:=nn (fun hu=>k581 hu p20 p10 p22 a2)
   let p24:=fun hu=>k203 p23 hu
   let p25:=fun hu=>k548 hu p24 a0 p6
   let p26:=nn (fun hu=>k577 p21 hu p25 a1 a2)
   let p27:=nn (fun hu=>k55 p10 hu p24)
   k186 p26 p27
  have k585:c 7 = 1 → c 58 ≠ 2 → c 8 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k104 hu p0 a1)
   let p2:=fun hu=>k337 hu p1
   let p3:=fun hu=>k177 a0 hu
   let p4:=nn (fun hu=>k89 a3 p3 hu)
   let p5:=fun hu=>k316 hu p4
   k18 p2 a2 p5
  have k586:c 39 = 1 → c 15 = 0 → c 61 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k574 hu a2
   let p1:=fun hu=>k146 hu a2
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a2
   let p5:=nn (fun hu=>k106 hu p0 p4)
   let p6:=fun hu=>k383 hu p5
   let p7:=fun hu=>k289 hu a0
   let p8:=nn (fun hu=>k60 p6 p7 hu)
   let p9:=fun hu=>k131 p8 hu
   let p10:=fun hu=>k358 hu a0
   let p11:=fun hu=>k277 a1 hu
   let p12:=fun hu=>k585 hu p9 p10 p11
   let p13:=nn (fun hu=>k571 hu a2)
   let p14:=fun hu=>k206 hu p13
   let p15:=nn (fun hu=>k15 hu p12 p14)
   let p16:=fun hu=>k185 p15 hu
   let p17:=nn (fun hu=>k581 hu a0 p16 p11 a2)
   let p18:=nn (fun hu=>k584 hu a1 a2)
   let p19:=fun hu=>k361 p18 hu
   let p20:=nn (fun hu=>k55 p16 p19 hu)
   k203 p17 p20
  have k587:c 15 = 0 → c 61 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k586 hu a0 a1
   let p1:=fun hu=>k574 hu a1
   let p2:=fun hu=>k146 hu a1
   let p3:=fun hu=>k459 hu p2
   let p4:=nn (fun hu=>k529 hu p3)
   let p5:=fun hu=>k492 p4 hu a1
   let p6:=nn (fun hu=>k106 hu p1 p5)
   let p7:=fun hu=>k163 hu p6
   let p8:=nn (fun hu=>k584 hu a0 a1)
   let p9:=fun hu=>k341 p8 hu
   let p10:=nn (fun hu=>k95 p7 p9 hu)
   let p11:=fun hu=>k330 hu p10
   let p12:=fun hu=>k583 hu p11 a1
   let p13:=fun hu=>k210 hu p6
   let p14:=fun hu=>k411 hu a1
   let p15:=fun hu=>k563 hu a0 p12 p13 p14
   let p16:=nn (fun hu=>k73 hu p0 p15)
   let p17:=nn (fun hu=>k579 p16 p12 hu a0 p14)
   let p18:=fun hu=>k339 p17 hu
   let p19:=fun hu=>k19 hu p17
   let p20:=fun hu=>k277 a0 hu
   let p21:=fun hu=>k585 hu p18 p19 p20
   let p22:=nn (fun hu=>k571 hu a1)
   let p23:=fun hu=>k206 hu p22
   let p24:=nn (fun hu=>k15 hu p21 p23)
   let p25:=fun hu=>k222 p24 hu
   let p26:=nn (fun hu=>k104 p25 hu p18)
   let p27:=fun hu=>k185 p24 hu
   let p28:=fun hu=>k361 p8 hu
   let p29:=nn (fun hu=>k55 p27 p28 hu)
   let p30:=fun hu=>k203 hu p29
   let p31:=fun hu=>k383 hu p6
   let p32:=fun hu=>k179 hu p4
   k560 p26 p30 p31 p32
  have k588:c 61 = 2 → False :=fun a0=>
   let p0:=fun hu=>k574 hu a0
   let p1:=fun hu=>k146 hu a0
   let p2:=fun hu=>k459 hu p1
   let p3:=nn (fun hu=>k529 hu p2)
   let p4:=fun hu=>k492 p3 hu a0
   let p5:=nn (fun hu=>k106 hu p0 p4)
   let p6:=fun hu=>k587 hu a0
   let p7:=nn (fun hu=>k571 hu a0)
   let p8:=fun hu=>k249 hu p7
   let p9:=nn (fun hu=>k35 p6 hu p8)
   let p10:=fun hu=>k111 p9 hu
   let p11:=fun hu=>k115 hu a0
   let p12:=nn (fun hu=>k59 hu p10 p11)
   let p13:=fun hu=>k225 hu p12
   let p14:=fun hu=>k351 hu a0
   let p15:=nn (fun hu=>k541 p5 hu p13 p14)
   let p16:=fun hu=>k341 hu p15
   let p17:=fun hu=>k313 p7 hu
   let p18:=nn (fun hu=>k44 hu p16 p17)
   let p19:=fun hu=>k407 p9 hu
   let p20:=fun hu=>k160 hu p5
   let p21:=nn (fun hu=>k77 p20 hu p14)
   let p22:=fun hu=>k333 hu p21
   let p23:=nn (fun hu=>k26 p13 p22 hu)
   let p24:=fun hu=>k137 p23 hu
   let p25:=nn (fun hu=>k102 hu p19 p24)
   k285 p18 p25
  have k589:c 21 = 2 → c 5 ≠ 0 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k149 hu a0
   let p1:=nn (fun hu=>k12 a1 hu p0)
   let p2:=fun hu=>k309 p1 hu
   let p3:=fun hu=>k152 a0 hu
   let p4:=fun hu=>k506 p2 hu p3 a4
   let p5:=fun hu=>k521 hu a3 p4 p3 a4
   k523 p1 p5 a2
  have k590:c 59 ≠ 2 → c 21 ≠ 2 → c 37 ≠ 2 → c 12 ≠ 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k518 a1 a4 hu)
   let p1:=fun hu=>k269 hu p0
   let p2:=nn (fun hu=>k29 a3 p1 hu)
   let p3:=fun hu=>k513 p2 hu a4
   let p4:=fun hu=>k293 p2 hu
   let p5:=fun hu=>k521 hu a3 p4 a0 a4
   let p6:=fun hu=>k523 hu p5 a2
   k511 p3 a3 a1 p6 p4 a0 a4
  have k591:c 21 ≠ 2 → c 37 ≠ 2 → c 50 = 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k462 hu a0
   let p1:=fun hu=>k372 hu a2
   let p2:=nn (fun hu=>k590 hu a0 a1 p1 a3)
   let p3:=fun hu=>k128 hu p2
   let p4:=fun hu=>k460 hu p0 p3
   let p5:=nn (fun hu=>k466 a2 hu p2)
   let p6:=fun hu=>k117 hu p5
   let p7:=nn (fun hu=>k518 a0 a3 hu)
   let p8:=fun hu=>k269 hu p7
   let p9:=nn (fun hu=>k29 p1 p8 hu)
   let p10:=fun hu=>k513 p9 hu a3
   k24 p4 p6 p10
  have k592:c 37 ≠ 2 → c 50 = 0 → c 50 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k591 hu a0 a1 a2)
   let p1:=fun hu=>k372 hu a1
   let p2:=nn (fun hu=>k589 p0 hu a0 p1 a2)
   let p3:=fun hu=>k308 p2 hu
   let p4:=fun hu=>k424 hu
   let p5:=fun hu=>k356 p0 hu
   let p6:=nn (fun hu=>k66 p4 hu p5)
   let p7:=fun hu=>k386 p6 hu
   let p8:=fun hu=>k425 hu
   let p9:=nn (fun hu=>k524 p1 a2 hu)
   let p10:=fun hu=>k335 hu p9
   let p11:=nn (fun hu=>k58 p8 p10 hu)
   let p12:=fun hu=>k307 p11 hu
   k69 p3 p7 p12
  have k593:c 50 = 0 → c 50 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k424 hu
   let p1:=fun hu=>k372 hu a0
   let p2:=nn (fun hu=>k524 p1 a1 hu)
   let p3:=fun hu=>k217 hu p2
   let p4:=nn (fun hu=>k592 hu a0 a1)
   let p5:=fun hu=>k121 hu p4
   let p6:=nn (fun hu=>k7 hu p3 p5)
   let p7:=fun hu=>k375 p6 hu
   let p8:=fun hu=>k425 hu
   let p9:=fun hu=>k335 hu p2
   let p10:=nn (fun hu=>k58 p8 p9 hu)
   let p11:=fun hu=>k307 p10 hu
   let p12:=nn (fun hu=>k69 p7 hu p11)
   let p13:=fun hu=>k386 hu p12
   let p14:=nn (fun hu=>k66 p0 p13 hu)
   let p15:=fun hu=>k356 hu p14
   let p16:=fun hu=>k462 hu p15
   let p17:=fun hu=>k269 hu p2
   let p18:=nn (fun hu=>k29 p1 p17 hu)
   let p19:=fun hu=>k513 p18 hu a1
   let p20:=fun hu=>k309 hu p12
   let p21:=fun hu=>k293 p18 hu
   let p22:=nn (fun hu=>k511 p19 p1 p15 p20 p21 hu a1)
   let p23:=fun hu=>k128 hu p22
   let p24:=fun hu=>k460 hu p16 p23
   let p25:=nn (fun hu=>k24 p24 hu p19)
   let p26:=nn (fun hu=>k466 a0 hu p22)
   k117 p25 p26
  have k594:c 11 ≠ 0 → c 20 = 0 → c 40 ≠ 1 → c 57 ≠ 2 → c 60 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k532 a1 a3 a0 hu)
   let p1:=fun hu=>k164 p0 hu
   let p2:=nn (fun hu=>k106 hu p1 a4)
   let p3:=fun hu=>k160 hu p2
   let p4:=fun hu=>k285 a1 hu
   let p5:=nn (fun hu=>k102 p4 hu a3)
   let p6:=fun hu=>k136 hu p5
   let p7:=nn (fun hu=>k26 a0 p6 hu)
   let p8:=fun hu=>k334 p7 hu
   k77 p3 a2 p8
  have k595:c 0 ≠ 1 → c 56 ≠ 1 → c 0 ≠ 2 → c 18 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k2 hu a0 a2)
   let p1:=fun hu=>k260 p0 hu
   let p2:=fun hu=>k485 hu p1 a3 a0
   let p3:=nn (fun hu=>k31 a4 p2 hu)
   let p4:=nn (fun hu=>k99 p1 a1 hu)
   k258 p3 p4
  have k596:c 60 = 0 → c 54 ≠ 2 → c 11 ≠ 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 hu a0
   let p1:=nn (fun hu=>k95 p0 hu a1)
   let p2:=fun hu=>k143 hu p1
   let p3:=fun hu=>k160 hu a0
   let p4:=nn (fun hu=>k77 p3 a3 hu)
   let p5:=fun hu=>k334 hu p4
   k26 a2 p2 p5
  have k597:c 24 ≠ 2 → c 20 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 27 ≠ 2 → c 14 ≠ 0 → c 28 ≠ 0 → c 29 ≠ 0 → c 58 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k300 hu a9
   let p1:=nn (fun hu=>k51 hu p0 a0)
   let p2:=fun hu=>k412 hu p1
   let p3:=nn (fun hu=>k560 a9 a0 a7 hu)
   let p4:=fun hu=>k179 p3 hu
   let p5:=fun hu=>k593 hu p4
   let p6:=nn (fun hu=>k91 p5 p4 hu)
   let p7:=fun hu=>k168 hu p6
   let p8:=nn (fun hu=>k10 p2 hu p7)
   let p9:=fun hu=>k393 p8 hu
   let p10:=fun hu=>k276 hu p6
   let p11:=nn (fun hu=>k595 hu p9 p10 a3 a6)
   let p12:=fun hu=>k318 p11 hu
   let p13:=nn (fun hu=>k40 hu p12 a4)
   let p14:=fun hu=>k409 p13 hu
   let p15:=fun hu=>k588 hu
   let p16:=nn (fun hu=>k109 p14 hu p15)
   let p17:=fun hu=>k114 hu p16
   let p18:=nn (fun hu=>k59 hu p17 a5)
   let p19:=fun hu=>k225 hu p18
   let p20:=fun hu=>k400 p3 hu
   let p21:=fun hu=>k130 hu a9
   let p22:=nn (fun hu=>k60 a7 p21 hu)
   let p23:=fun hu=>k385 p22 hu
   let p24:=fun hu=>k594 p19 hu p20 a2 p23
   let p25:=nn (fun hu=>k44 p24 a1 hu)
   let p26:=fun hu=>k342 p25 hu
   let p27:=fun hu=>k596 hu p26 p19 p20
   let p28:=nn (fun hu=>k106 p27 hu p23)
   let p29:=fun hu=>k164 hu p28
   let p30:=nn (fun hu=>k95 hu p29 p26)
   let p31:=fun hu=>k328 hu p30
   let p32:=fun hu=>k214 p8 hu
   let p33:=fun hu=>k211 hu p28
   let p34:=nn (fun hu=>k63 a8 p33 hu)
   let p35:=fun hu=>k255 hu p34
   k20 p31 p32 p35
  have k598:c 9 = 0 → c 54 ≠ 1 → c 1 = 1 → c 4 ≠ 2 → c 20 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 27 ≠ 2 → c 60 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k328 a0 hu
   let p1:=nn (fun hu=>k95 p0 a1 hu)
   let p2:=fun hu=>k342 hu p1
   let p3:=nn (fun hu=>k44 hu a4 p2)
   let p4:=nn (fun hu=>k532 p3 a5 hu a1)
   let p5:=fun hu=>k225 p4 hu
   let p6:=nn (fun hu=>k59 p5 hu a8)
   let p7:=fun hu=>k213 hu a0
   let p8:=nn (fun hu=>k10 p7 hu a3)
   let p9:=fun hu=>k393 p8 hu
   let p10:=fun hu=>k179 a2 hu
   let p11:=fun hu=>k593 hu p10
   let p12:=nn (fun hu=>k91 p11 p10 hu)
   let p13:=fun hu=>k276 hu p12
   let p14:=nn (fun hu=>k595 hu p9 p13 a6 a10)
   let p15:=fun hu=>k318 p14 hu
   let p16:=nn (fun hu=>k40 hu p15 a7)
   let p17:=fun hu=>k409 p16 hu
   let p18:=fun hu=>k588 hu
   let p19:=nn (fun hu=>k109 p17 hu p18)
   k114 p6 p19
  have k599:c 54 ≠ 1 → c 1 = 1 → c 9 ≠ 1 → c 4 ≠ 2 → c 20 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 27 ≠ 2 → c 60 ≠ 2 → c 14 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k598 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10
   let p1:=nn (fun hu=>k20 p0 a2 hu)
   let p2:=fun hu=>k330 p1 hu
   let p3:=nn (fun hu=>k95 hu a0 p2)
   let p4:=fun hu=>k163 p3 hu
   let p5:=fun hu=>k255 p1 hu
   let p6:=nn (fun hu=>k63 a11 hu p5)
   let p7:=fun hu=>k211 p6 hu
   k106 p4 p7 a9
  have k600:c 56 = 1 → c 9 ≠ 1 → c 4 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k393 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a2)
   let p2:=fun hu=>k213 p1 hu
   let p3:=fun hu=>k173 hu a0
   let p4:=nn (fun hu=>k63 a3 p3 hu)
   let p5:=fun hu=>k255 hu p4
   k20 p2 a1 p5
  have k601:c 9 = 0 → c 56 ≠ 1 → c 4 ≠ 2 → c 20 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 27 ≠ 2 → c 60 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k328 a0 hu
   let p1:=fun hu=>k213 hu a0
   let p2:=nn (fun hu=>k10 p1 hu a2)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k593 hu p3
   let p5:=nn (fun hu=>k91 p4 p3 hu)
   let p6:=fun hu=>k276 hu p5
   let p7:=nn (fun hu=>k595 hu a1 p6 a5 a9)
   let p8:=fun hu=>k318 p7 hu
   let p9:=nn (fun hu=>k40 hu p8 a6)
   let p10:=fun hu=>k409 p9 hu
   let p11:=fun hu=>k588 hu
   let p12:=nn (fun hu=>k109 p10 hu p11)
   let p13:=fun hu=>k114 hu p12
   let p14:=nn (fun hu=>k59 hu p13 a7)
   let p15:=fun hu=>k225 hu p14
   let p16:=fun hu=>k350 hu p12
   let p17:=fun hu=>k594 p15 hu p16 a4 a8
   let p18:=nn (fun hu=>k44 p17 a3 hu)
   let p19:=fun hu=>k342 p18 hu
   let p20:=nn (fun hu=>k95 p0 hu p19)
   let p21:=fun hu=>k596 hu p19 p15 p16
   let p22:=nn (fun hu=>k106 p21 hu a8)
   k164 p20 p22
  have k602:c 61 = 1 → c 60 = 0 → c 54 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k350 hu a0
   let p1:=nn (fun hu=>k596 a1 a2 hu p0)
   let p2:=fun hu=>k114 hu a0
   let p3:=nn (fun hu=>k59 hu p2 a3)
   k225 p1 p3
  have k603:c 39 = 0 → c 58 = 1 → c 7 = 0 → c 8 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k185 a2 hu
   let p1:=fun hu=>k204 a2 hu
   let p2:=fun hu=>k357 hu a0
   let p3:=nn (fun hu=>k18 p2 a3 hu)
   let p4:=fun hu=>k316 p3 hu
   let p5:=nn (fun hu=>k89 a4 hu p4)
   let p6:=fun hu=>k278 hu p5
   let p7:=nn (fun hu=>k35 a5 p6 hu)
   let p8:=fun hu=>k249 p7 hu
   let p9:=nn (fun hu=>k38 p1 hu p8)
   let p10:=fun hu=>k312 p9 hu
   let p11:=fun hu=>k408 p7 hu
   let p12:=fun hu=>k365 p7 hu
   let p13:=fun hu=>k322 p7 hu
   let p14:=fun hu=>k112 p7 hu
   let p15:=fun hu=>k325 hu a0
   let p16:=fun hu=>k288 hu a0
   let p17:=fun hu=>k271 hu a0
   let p18:=nn (fun hu=>k597 hu p10 p11 p12 p13 p14 p15 p16 p17 a1)
   let p19:=fun hu=>k203 p18 hu
   let p20:=nn (fun hu=>k55 p0 hu p19)
   let p21:=fun hu=>k220 hu p20
   let p22:=fun hu=>k414 hu p18
   let p23:=fun hu=>k600 hu p21 p22 p17
   let p24:=fun hu=>k130 hu a1
   let p25:=nn (fun hu=>k60 p16 p24 hu)
   let p26:=fun hu=>k385 p25 hu
   let p27:=fun hu=>k601 hu p23 p22 p10 p11 p12 p13 p14 p26 p15
   let p28:=nn (fun hu=>k20 p27 p21 hu)
   let p29:=fun hu=>k255 p28 hu
   let p30:=nn (fun hu=>k63 p17 hu p29)
   let p31:=fun hu=>k211 p30 hu
   let p32:=nn (fun hu=>k106 hu p31 p26)
   let p33:=fun hu=>k330 p28 hu
   let p34:=fun hu=>k602 hu p32 p33 p14
   let p35:=fun hu=>k588 hu
   let p36:=nn (fun hu=>k109 hu p34 p35)
   let p37:=fun hu=>k409 hu p36
   let p38:=nn (fun hu=>k40 p37 hu p13)
   let p39:=fun hu=>k318 hu p38
   let p40:=nn (fun hu=>k595 p39 p23 hu p12 p15)
   let p41:=fun hu=>k262 p40 hu
   let p42:=nn (fun hu=>k99 hu p23 p41)
   let p43:=fun hu=>k392 hu p42
   let p44:=nn (fun hu=>k10 p43 hu p22)
   let p45:=fun hu=>k167 p44 hu
   let p46:=fun hu=>k593 hu p45
   let p47:=fun hu=>k276 p40 hu
   k91 p46 p45 p47
  have k604:c 60 = 1 → c 9 = 2 → c 36 ≠ 0 → c 14 ≠ 2 → c 28 ≠ 2 → c 29 ≠ 2 → c 58 ≠ 2 → c 7 = 0 → c 7 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k164 hu a0
   let p1:=fun hu=>k330 a1 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k142 hu p2
   let p4:=fun hu=>k204 a7 hu
   let p5:=fun hu=>k23 hu a1
   let p6:=fun hu=>k185 a7 hu
   let p7:=nn (fun hu=>k431 p2 p5 p6 hu)
   let p8:=fun hu=>k313 hu p7
   let p9:=nn (fun hu=>k38 p4 hu p8)
   let p10:=fun hu=>k248 hu p9
   let p11:=nn (fun hu=>k35 a10 p10 hu)
   let p12:=fun hu=>k183 p11 hu
   let p13:=nn (fun hu=>k70 a2 hu p12)
   let p14:=fun hu=>k381 hu p13
   let p15:=nn (fun hu=>k31 hu p14 a3)
   let p16:=fun hu=>k132 p15 hu
   let p17:=fun hu=>k365 p11 hu
   let p18:=nn (fun hu=>k41 p16 hu p17)
   let p19:=fun hu=>k353 hu p18
   let p20:=fun hu=>k211 hu a0
   let p21:=nn (fun hu=>k63 hu p20 a5)
   let p22:=fun hu=>k221 a1 hu
   let p23:=fun hu=>k478 p21 p22 a8 a9 a2 a6 hu a4
   let p24:=fun hu=>k593 hu p23
   let p25:=nn (fun hu=>k91 p24 p23 hu)
   let p26:=fun hu=>k276 hu p25
   let p27:=nn (fun hu=>k2 hu p19 p26)
   let p28:=fun hu=>k317 p27 hu
   let p29:=fun hu=>k322 p11 hu
   let p30:=nn (fun hu=>k40 p28 hu p29)
   let p31:=fun hu=>k410 p30 hu
   let p32:=fun hu=>k574 a0 hu
   let p33:=nn (fun hu=>k109 hu p31 p32)
   let p34:=fun hu=>k113 hu p33
   let p35:=fun hu=>k112 p11 hu
   let p36:=nn (fun hu=>k59 p34 hu p35)
   let p37:=fun hu=>k226 hu p36
   let p38:=fun hu=>k349 hu p33
   let p39:=fun hu=>k161 hu a0
   let p40:=nn (fun hu=>k77 p38 p39 hu)
   let p41:=fun hu=>k334 hu p40
   k26 p3 p37 p41
  have k605:c 1 ≠ 1 → c 0 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 49 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 60 = 2 → c 1 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k491 a10 a2 a3 a5 a6 a7 a1 a0 hu a8 a4)
   let p1:=fun hu=>k167 p0 hu
   let p2:=fun hu=>k593 hu p1
   let p3:=nn (fun hu=>k4 a9 a0 hu)
   let p4:=fun hu=>k180 p3 hu
   k91 p2 p1 p4
  have k606:c 15 = 2 → c 60 = 2 → c 36 ≠ 0 → c 1 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=nn (fun hu=>k70 a2 hu p0)
   let p2:=fun hu=>k381 hu p1
   let p3:=nn (fun hu=>k31 hu p2 a4)
   let p4:=fun hu=>k132 p3 hu
   let p5:=fun hu=>k365 a0 hu
   let p6:=nn (fun hu=>k41 p4 hu p5)
   let p7:=fun hu=>k353 hu p6
   let p8:=fun hu=>k408 a0 hu
   let p9:=fun hu=>k322 a0 hu
   let p10:=fun hu=>k279 a0 hu
   let p11:=fun hu=>k249 a0 hu
   let p12:=nn (fun hu=>k605 hu p7 p8 p5 p9 p10 p11 p0 a1 a3 a4)
   let p13:=fun hu=>k179 p12 hu
   let p14:=fun hu=>k593 hu p13
   let p15:=nn (fun hu=>k91 p14 p13 hu)
   let p16:=fun hu=>k276 hu p15
   let p17:=nn (fun hu=>k2 hu p7 p16)
   let p18:=fun hu=>k317 p17 hu
   let p19:=fun hu=>k400 p12 hu
   let p20:=fun hu=>k162 hu a1
   let p21:=nn (fun hu=>k77 hu p19 p20)
   let p22:=fun hu=>k349 p21 hu
   let p23:=fun hu=>k571 p11 hu
   let p24:=nn (fun hu=>k109 p22 hu p23)
   let p25:=fun hu=>k410 hu p24
   k40 p18 p25 p9
  have k607:c 9 = 2 → c 36 ≠ 0 → c 14 ≠ 2 → c 28 ≠ 2 → c 29 ≠ 2 → c 58 ≠ 2 → c 7 = 0 → c 7 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k469 hu a7 a8 a1 a2 a5
   let p1:=nn (fun hu=>k60 hu p0 a3)
   let p2:=fun hu=>k23 hu a0
   let p3:=fun hu=>k185 a6 hu
   let p4:=fun hu=>k204 a6 hu
   let p5:=fun hu=>k383 p1 hu
   let p6:=fun hu=>k604 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
   let p7:=nn (fun hu=>k106 p5 p6 hu)
   let p8:=fun hu=>k250 hu p1
   let p9:=fun hu=>k606 hu p7 a1 p8 a2
   let p10:=nn (fun hu=>k35 a9 hu p9)
   let p11:=fun hu=>k248 p10 hu
   let p12:=nn (fun hu=>k38 p4 p11 hu)
   let p13:=fun hu=>k313 p12 hu
   let p14:=fun hu=>k431 hu p2 p3 p13
   let p15:=fun hu=>k330 a0 hu
   let p16:=nn (fun hu=>k95 p14 hu p15)
   let p17:=fun hu=>k143 hu p16
   let p18:=fun hu=>k221 a0 hu
   let p19:=nn (fun hu=>k55 p3 hu p18)
   let p20:=fun hu=>k361 hu p19
   let p21:=nn (fun hu=>k44 hu p20 p13)
   let p22:=fun hu=>k285 p21 hu
   let p23:=fun hu=>k407 p10 hu
   let p24:=nn (fun hu=>k102 p22 p23 hu)
   let p25:=fun hu=>k137 hu p24
   let p26:=nn (fun hu=>k26 hu p17 p25)
   let p27:=fun hu=>k332 p26 hu
   let p28:=fun hu=>k162 hu p7
   let p29:=nn (fun hu=>k77 p27 hu p28)
   let p30:=fun hu=>k400 hu p29
   let p31:=nn (fun hu=>k470 p1 hu a5 p30)
   let p32:=fun hu=>k22 hu a0
   let p33:=nn (fun hu=>k477 p31 p32 p18 hu)
   let p34:=fun hu=>k167 p33 hu
   let p35:=fun hu=>k593 hu p34
   let p36:=nn (fun hu=>k4 p8 p30 hu)
   let p37:=fun hu=>k180 p36 hu
   k91 p35 p34 p37
  have k608:c 50 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k91 hu a0 a1)
   k593 p0 a0
  have k609:c 40 = 1 → c 56 ≠ 2 → c 0 ≠ 1 → c 17 ≠ 1 → c 27 ≠ 1 → c 54 ≠ 2 → c 9 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k333 hu a0
   let p1:=fun hu=>k350 a0 hu
   let p2:=fun hu=>k588 hu
   let p3:=nn (fun hu=>k109 hu p1 p2)
   let p4:=fun hu=>k113 hu p3
   let p5:=nn (fun hu=>k59 p4 a4 hu)
   let p6:=fun hu=>k227 hu p5
   let p7:=nn (fun hu=>k26 hu p0 p6)
   let p8:=fun hu=>k142 p7 hu
   let p9:=nn (fun hu=>k95 p8 hu a5)
   let p10:=fun hu=>k329 hu p9
   let p11:=nn (fun hu=>k20 hu p10 a6)
   let p12:=fun hu=>k409 hu p3
   let p13:=nn (fun hu=>k40 p12 a3 hu)
   let p14:=fun hu=>k319 hu p13
   let p15:=nn (fun hu=>k2 hu a2 p14)
   let p16:=fun hu=>k260 p15 hu
   let p17:=nn (fun hu=>k99 p16 hu a1)
   let p18:=fun hu=>k173 hu p17
   let p19:=nn (fun hu=>k63 hu p18 a7)
   k253 p11 p19
  have k610:c 59 = 2 → c 23 = 2 → c 43 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k379 a1 hu
   let p2:=nn (fun hu=>k88 hu p0 p1)
   let p3:=fun hu=>k395 hu p2
   let p4:=fun hu=>k467 hu a2 a0
   let p5:=fun hu=>k200 hu a1
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k196 hu p6
   let p8:=fun hu=>k265 hu a0
   k9 p3 p7 p8
  have k611:c 35 = 1 → c 5 ≠ 2 → c 21 ≠ 2 → c 38 ≠ 0 → c 50 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k309 hu a0
   let p1:=nn (fun hu=>k12 hu p0 a1)
   let p2:=fun hu=>k147 p1 hu
   let p3:=nn (fun hu=>k48 p2 hu a2)
   let p4:=fun hu=>k151 p3 hu
   let p5:=fun hu=>k426 hu
   let p6:=fun hu=>k425 hu
   let p7:=fun hu=>k306 hu a0
   let p8:=nn (fun hu=>k58 p6 p7 hu)
   let p9:=fun hu=>k336 p8 hu
   let p10:=nn (fun hu=>k72 a3 hu p9)
   let p11:=nn (fun hu=>k459 p10 hu)
   let p12:=fun hu=>k324 hu p11
   let p13:=nn (fun hu=>k84 hu p5 p12)
   let p14:=fun hu=>k191 hu p13
   let p15:=fun hu=>k208 hu a4
   let p16:=nn (fun hu=>k50 p14 p15 hu)
   let p17:=fun hu=>k346 hu a4
   let p18:=fun hu=>k610 hu p16 p17
   let p19:=nn (fun hu=>k105 hu p4 p18)
   let p20:=fun hu=>k126 hu p19
   let p21:=fun hu=>k462 hu a2
   let p22:=fun hu=>k170 p3 hu
   let p23:=nn (fun hu=>k98 p21 p22 hu)
   let p24:=fun hu=>k344 hu p23
   let p25:=nn (fun hu=>k86 p20 hu p24)
   let p26:=fun hu=>k241 hu p25
   let p27:=fun hu=>k200 hu p16
   let p28:=nn (fun hu=>k30 hu p26 p27)
   let p29:=nn (fun hu=>k509 p24 p20 hu p21)
   let p30:=fun hu=>k118 p29 hu
   let p31:=nn (fun hu=>k82 hu p17 p30)
   k228 p28 p31
  have k612:c 38 = 1 → c 35 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k7 hu p0 a2)
   let p2:=fun hu=>k375 p1 hu
   let p3:=fun hu=>k425 hu
   let p4:=fun hu=>k335 hu a0
   let p5:=nn (fun hu=>k58 p3 p4 hu)
   let p6:=fun hu=>k307 p5 hu
   k69 p2 a1 p6
  have k613:c 5 ≠ 0 → c 59 ≠ 2 → c 3 ≠ 2 → c 37 = 2 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k419 hu
   let p1:=nn (fun hu=>k463 a3 a0 hu)
   let p2:=fun hu=>k159 p1 hu
   let p3:=nn (fun hu=>k43 hu p0 p2)
   let p4:=fun hu=>k304 hu p3
   let p5:=nn (fun hu=>k9 p4 hu a2)
   let p6:=fun hu=>k190 hu a3
   let p7:=nn (fun hu=>k12 a0 hu p6)
   let p8:=fun hu=>k148 p7 hu
   let p9:=nn (fun hu=>k48 hu p8 a4)
   let p10:=fun hu=>k150 p9 hu
   let p11:=nn (fun hu=>k105 p10 hu a1)
   k264 p5 p11
  have k614:c 5 = 0 → c 35 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k308 a0 hu
   let p1:=fun hu=>k13 a0 hu
   let p2:=fun hu=>k464 hu p1 a2
   k69 p0 a1 p2
  have k615:c 37 = 2 → c 21 ≠ 2 → c 38 ≠ 0 → c 52 ≠ 1 → c 50 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k190 hu a0
   let p1:=fun hu=>k611 hu p0 a1 a2 a4
   let p2:=fun hu=>k614 hu p1 a1
   let p3:=nn (fun hu=>k463 a0 p2 hu)
   let p4:=fun hu=>k125 p3 hu
   let p5:=nn (fun hu=>k613 p2 p4 hu a0 a1)
   let p6:=fun hu=>k121 hu a0
   let p7:=fun hu=>k612 hu p1 p6
   let p8:=nn (fun hu=>k72 a2 p7 hu)
   let p9:=fun hu=>k368 p8 hu
   let p10:=nn (fun hu=>k93 hu a3 p9)
   let p11:=fun hu=>k323 hu p10
   let p12:=fun hu=>k426 hu
   let p13:=nn (fun hu=>k84 p11 p12 hu)
   let p14:=fun hu=>k192 hu p13
   let p15:=nn (fun hu=>k526 p5 hu p14)
   let p16:=fun hu=>k208 hu a4
   let p17:=nn (fun hu=>k50 hu p16 p14)
   k198 p15 p17
  have k616:c 5 = 1 → c 37 ≠ 2 → c 12 = 0 → c 50 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k426 hu
   let p2:=fun hu=>k189 a0 hu
   let p3:=nn (fun hu=>k71 hu p2 a1)
   let p4:=nn (fun hu=>k530 a2 p3 hu)
   let p5:=nn (fun hu=>k459 p4 hu)
   let p6:=fun hu=>k324 hu p5
   let p7:=nn (fun hu=>k84 hu p1 p6)
   let p8:=fun hu=>k191 hu p7
   let p9:=fun hu=>k208 hu a3
   let p10:=nn (fun hu=>k50 p8 p9 hu)
   let p11:=fun hu=>k379 p10 hu
   let p12:=nn (fun hu=>k88 hu p0 p11)
   let p13:=fun hu=>k395 hu p12
   let p14:=nn (fun hu=>k523 a0 hu a1)
   let p15:=fun hu=>k123 p14 hu
   let p16:=fun hu=>k346 hu a3
   let p17:=fun hu=>k610 hu p10 p16
   let p18:=nn (fun hu=>k105 p15 hu p17)
   let p19:=fun hu=>k264 hu p18
   let p20:=fun hu=>k158 p14 hu
   let p21:=fun hu=>k419 hu
   let p22:=nn (fun hu=>k43 p20 p21 hu)
   let p23:=fun hu=>k305 hu p22
   k9 p13 p19 p23
  have k617:c 5 ≠ 2 → c 5 ≠ 1 → c 21 ≠ 2 → c 38 ≠ 0 → c 50 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k12 hu a1 a0)
   let p1:=fun hu=>k611 hu a0 a2 a3 a4
   k614 p0 p1 a2
  have k618:c 23 = 2 → c 3 ≠ 2 → c 59 ≠ 2 → c 21 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k379 a0 hu
   let p2:=nn (fun hu=>k88 hu p0 p1)
   let p3:=fun hu=>k395 hu p2
   let p4:=nn (fun hu=>k9 p3 hu a1)
   let p5:=fun hu=>k264 p4 hu
   let p6:=nn (fun hu=>k105 hu p5 a2)
   let p7:=fun hu=>k126 hu p6
   let p8:=fun hu=>k196 p4 hu
   let p9:=fun hu=>k200 hu a0
   let p10:=nn (fun hu=>k30 hu p8 p9)
   let p11:=fun hu=>k228 p10 hu
   let p12:=nn (fun hu=>k82 p11 a4 hu)
   let p13:=fun hu=>k118 hu p12
   let p14:=fun hu=>k462 hu a3
   let p15:=nn (fun hu=>k509 hu p7 p13 p14)
   let p16:=fun hu=>k150 hu p6
   let p17:=nn (fun hu=>k48 p16 hu a3)
   let p18:=fun hu=>k170 p17 hu
   let p19:=nn (fun hu=>k98 p14 p18 hu)
   k344 p15 p19
  have k619:c 38 ≠ 1 → c 2 ≠ 0 → c 37 ≠ 2 → c 12 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k530 a3 hu a0
   let p1:=nn (fun hu=>k71 p0 hu a2)
   let p2:=fun hu=>k120 hu p1
   let p3:=fun hu=>k268 a3 hu
   let p4:=nn (fun hu=>k72 p3 a0 hu)
   let p5:=fun hu=>k218 hu p4
   k7 a1 p2 p5
  have k620:c 59 ≠ 2 → c 23 = 2 → c 6 ≠ 2 → c 5 ≠ 1 → c 21 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k419 hu
   let p1:=nn (fun hu=>k618 a1 hu a0 a4 a5)
   let p2:=fun hu=>k305 p1 hu
   let p3:=nn (fun hu=>k43 hu p0 p2)
   let p4:=fun hu=>k158 hu p3
   let p5:=nn (fun hu=>k14 p4 hu a2)
   let p6:=fun hu=>k124 p5 hu
   let p7:=nn (fun hu=>k105 hu p6 a0)
   let p8:=fun hu=>k126 hu p7
   let p9:=fun hu=>k462 hu a4
   let p10:=fun hu=>k508 hu p4 a3 a0
   let p11:=nn (fun hu=>k48 p10 hu a4)
   let p12:=fun hu=>k170 p11 hu
   let p13:=nn (fun hu=>k98 p9 p12 hu)
   let p14:=fun hu=>k344 hu p13
   let p15:=nn (fun hu=>k86 p8 hu p14)
   let p16:=fun hu=>k241 hu p15
   let p17:=fun hu=>k200 hu a1
   let p18:=nn (fun hu=>k30 hu p16 p17)
   let p19:=nn (fun hu=>k509 p14 p8 hu p9)
   let p20:=fun hu=>k118 p19 hu
   let p21:=nn (fun hu=>k82 hu a5 p20)
   k228 p18 p21
  have k621:c 23 = 2 → c 6 ≠ 2 → c 43 ≠ 1 → c 5 ≠ 1 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k610 hu a0 a2
   k620 p0 a0 a1 a3 a4 a2
  have k622:c 21 ≠ 2 → c 12 = 0 → c 52 ≠ 1 → c 50 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k425 hu
   let p1:=fun hu=>k268 a1 hu
   let p2:=fun hu=>k208 hu a3
   let p3:=fun hu=>k615 hu a0 p1 a2 a3
   let p4:=fun hu=>k616 hu p3 a1 a3
   let p5:=nn (fun hu=>k617 hu p4 a0 p1 a3)
   let p6:=fun hu=>k390 p5 hu
   let p7:=fun hu=>k346 hu a3
   let p8:=fun hu=>k621 hu p6 p7 p4 a0
   let p9:=nn (fun hu=>k50 hu p2 p8)
   let p10:=fun hu=>k191 p9 hu
   let p11:=fun hu=>k426 hu
   let p12:=nn (fun hu=>k84 p10 p11 hu)
   let p13:=fun hu=>k324 p12 hu
   let p14:=fun hu=>k459 hu p13
   let p15:=nn (fun hu=>k72 p1 p14 hu)
   let p16:=fun hu=>k336 hu p15
   let p17:=nn (fun hu=>k58 p0 hu p16)
   let p18:=nn (fun hu=>k619 p14 hu p3 a1)
   let p19:=fun hu=>k375 p18 hu
   let p20:=fun hu=>k310 p5 hu
   let p21:=nn (fun hu=>k69 p19 hu p20)
   k306 p17 p21
  have k623:c 3 ≠ 0 → c 13 ≠ 0 → c 23 ≠ 2 → c 55 ≠ 2 → c 59 ≠ 2 → c 47 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k526 hu a1 a2
   let p1:=nn (fun hu=>k9 a0 hu p0)
   let p2:=fun hu=>k196 p1 hu
   let p3:=nn (fun hu=>k30 a1 p2 hu)
   let p4:=nn (fun hu=>k527 a1 a0 hu a2 a3 a4)
   let p5:=nn (fun hu=>k525 p4 hu a5)
   k230 p3 p5
  have k624:c 5 = 0 → c 35 ≠ 1 → c 55 ≠ 2 → c 59 ≠ 2 → c 47 ≠ 0 → c 38 ≠ 0 → c 52 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k388 a0 hu
   let p1:=fun hu=>k308 a0 hu
   let p2:=nn (fun hu=>k69 p1 a1 hu)
   let p3:=fun hu=>k377 hu p2
   let p4:=fun hu=>k612 hu a1 p3
   let p5:=nn (fun hu=>k72 a5 p4 hu)
   let p6:=fun hu=>k368 p5 hu
   let p7:=nn (fun hu=>k93 hu a6 p6)
   let p8:=fun hu=>k323 hu p7
   let p9:=fun hu=>k426 hu
   let p10:=nn (fun hu=>k84 p8 p9 hu)
   let p11:=fun hu=>k192 hu p10
   let p12:=nn (fun hu=>k50 hu a7 p11)
   let p13:=fun hu=>k198 hu p12
   let p14:=nn (fun hu=>k623 hu p13 p11 a2 a3 a4)
   let p15:=fun hu=>k263 p14 hu
   let p16:=nn (fun hu=>k105 p15 hu a3)
   let p17:=fun hu=>k124 hu p16
   let p18:=fun hu=>k304 p14 hu
   let p19:=fun hu=>k419 hu
   let p20:=nn (fun hu=>k43 p18 p19 hu)
   let p21:=fun hu=>k159 hu p20
   k14 p0 p17 p21
  have k625:c 12 = 0 → c 52 ≠ 1 → c 50 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k419 hu
   let p1:=fun hu=>k424 hu
   let p2:=nn (fun hu=>k622 hu a0 a1 a2)
   let p3:=fun hu=>k356 p2 hu
   let p4:=nn (fun hu=>k66 p1 hu p3)
   let p5:=fun hu=>k386 p4 hu
   let p6:=fun hu=>k171 p2 hu
   let p7:=fun hu=>k152 p2 hu
   let p8:=fun hu=>k369 a0 hu
   let p9:=fun hu=>k268 a0 hu
   let p10:=fun hu=>k208 hu a2
   let p11:=fun hu=>k624 hu p5 p6 p7 p8 p9 a1 p10
   let p12:=fun hu=>k149 hu p2
   let p13:=nn (fun hu=>k12 p11 hu p12)
   let p14:=nn (fun hu=>k616 p13 hu a0 a2)
   let p15:=nn (fun hu=>k463 p14 p11 hu)
   let p16:=fun hu=>k159 p15 hu
   let p17:=nn (fun hu=>k43 hu p0 p16)
   let p18:=fun hu=>k304 hu p17
   let p19:=fun hu=>k121 hu p14
   let p20:=fun hu=>k612 hu p5 p19
   let p21:=nn (fun hu=>k72 p9 p20 hu)
   let p22:=fun hu=>k368 p21 hu
   let p23:=nn (fun hu=>k93 hu a1 p22)
   let p24:=fun hu=>k323 hu p23
   let p25:=fun hu=>k426 hu
   let p26:=nn (fun hu=>k84 p24 p25 hu)
   let p27:=fun hu=>k192 hu p26
   let p28:=nn (fun hu=>k623 p18 hu p27 p6 p7 p8)
   let p29:=nn (fun hu=>k50 hu p10 p27)
   k198 p28 p29
  have k626:c 52 ≠ 2 → c 38 ≠ 2 → c 52 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k93 hu a2 a0)
   let p1:=fun hu=>k366 hu p0
   let p2:=fun hu=>k459 hu a0
   k72 p1 p2 a1
  have k627:c 5 = 0 → c 37 ≠ 2 → c 2 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k188 a0 hu
   let p1:=nn (fun hu=>k71 p0 hu a1)
   let p2:=fun hu=>k120 hu p1
   let p3:=fun hu=>k308 a0 hu
   let p4:=nn (fun hu=>k69 p3 a3 hu)
   let p5:=fun hu=>k377 hu p4
   k7 a2 p2 p5
  have k628:c 6 = 0 → c 59 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=nn (fun hu=>k105 p0 hu a1)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k158 a0 hu
   let p4:=fun hu=>k419 hu
   let p5:=nn (fun hu=>k43 p3 p4 hu)
   let p6:=fun hu=>k305 hu p5
   k9 a2 p2 p6
  have k629:c 37 = 2 → c 35 ≠ 1 → c 41 ≠ 2 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k517 a0 a3 a2 hu)
   let p1:=fun hu=>k121 hu a0
   k612 p0 a1 p1
  have k630:c 21 = 2 → c 3 ≠ 0 → c 41 ≠ 2 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=fun hu=>k628 hu p0 a1
   let p2:=fun hu=>k424 hu
   let p3:=fun hu=>k356 a0 hu
   let p4:=nn (fun hu=>k66 p2 hu p3)
   let p5:=fun hu=>k386 p4 hu
   let p6:=fun hu=>k629 hu p5 a2 a3
   let p7:=fun hu=>k523 hu p1 p6
   let p8:=fun hu=>k149 hu a0
   let p9:=nn (fun hu=>k12 hu p7 p8)
   let p10:=nn (fun hu=>k627 p9 p6 hu p5)
   let p11:=nn (fun hu=>k522 p10 a3 a2 hu)
   let p12:=fun hu=>k8 p10 hu
   k612 p11 p5 p12
  have k631:c 21 = 1 → c 55 ≠ 0 → c 59 ≠ 2 → c 13 ≠ 2 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=nn (fun hu=>k105 hu p0 a2)
   let p2:=fun hu=>k126 hu p1
   let p3:=fun hu=>k170 a0 hu
   let p4:=nn (fun hu=>k98 a1 p3 hu)
   let p5:=fun hu=>k344 hu p4
   let p6:=nn (fun hu=>k86 p2 hu p5)
   let p7:=fun hu=>k241 hu p6
   let p8:=nn (fun hu=>k30 hu p7 a3)
   let p9:=nn (fun hu=>k509 p5 p2 hu a1)
   let p10:=fun hu=>k118 p9 hu
   let p11:=nn (fun hu=>k82 hu a4 p10)
   k228 p8 p11
  have k632:c 50 = 1 → c 17 ≠ 1 → c 27 ≠ 1 → c 54 ≠ 2 → c 40 ≠ 2 → c 9 ≠ 2 → c 28 = 0 → c 29 ≠ 2 → c 58 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k426 hu
   let p2:=fun hu=>k179 hu a0
   let p3:=nn (fun hu=>k470 a6 hu a8 p2)
   let p4:=fun hu=>k412 hu p3
   let p5:=fun hu=>k167 hu a0
   let p6:=nn (fun hu=>k10 p4 p5 hu)
   let p7:=fun hu=>k394 p6 hu
   let p8:=fun hu=>k275 hu a0
   let p9:=fun hu=>k609 hu p7 p8 a1 a2 a3 a5 a7
   let p10:=nn (fun hu=>k77 hu p9 a4)
   let p11:=fun hu=>k349 p10 hu
   let p12:=fun hu=>k588 hu
   let p13:=nn (fun hu=>k109 p11 hu p12)
   let p14:=fun hu=>k145 hu p13
   let p15:=fun hu=>k625 hu p14 a0
   let p16:=fun hu=>k373 hu a0
   let p17:=nn (fun hu=>k29 p15 p16 hu)
   let p18:=fun hu=>k270 p17 hu
   let p19:=nn (fun hu=>k626 hu p18 p14)
   let p20:=fun hu=>k324 hu p19
   let p21:=nn (fun hu=>k84 hu p1 p20)
   let p22:=fun hu=>k191 hu p21
   let p23:=fun hu=>k208 hu a0
   let p24:=nn (fun hu=>k50 p22 p23 hu)
   let p25:=fun hu=>k379 p24 hu
   let p26:=nn (fun hu=>k88 hu p0 p25)
   let p27:=fun hu=>k395 hu p26
   let p28:=fun hu=>k293 p17 hu
   let p29:=fun hu=>k630 hu p27 p28 p15
   let p30:=fun hu=>k462 hu p29
   let p31:=fun hu=>k346 hu a0
   let p32:=fun hu=>k610 hu p24 p31
   let p33:=fun hu=>k200 hu p24
   let p34:=fun hu=>k631 hu p30 p32 p33 p31
   let p35:=nn (fun hu=>k48 hu p34 p29)
   let p36:=fun hu=>k628 hu p32 p27
   let p37:=nn (fun hu=>k508 p35 p36 hu p32)
   let p38:=nn (fun hu=>k523 p37 p36 hu)
   let p39:=nn (fun hu=>k629 p38 hu p28 p15)
   k309 p37 p39
  have k633:c 4 = 0 → c 50 ≠ 1 → c 9 ≠ 2 → c 1 ≠ 0 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=nn (fun hu=>k20 p0 hu a2)
   let p2:=fun hu=>k220 p1 hu
   let p3:=nn (fun hu=>k429 a0 a1 a3 hu)
   let p4:=fun hu=>k203 p3 hu
   k55 a4 p2 p4
  have k634:c 60 = 2 → c 9 ≠ 2 → c 36 ≠ 0 → c 28 = 0 → c 14 ≠ 2 → c 29 ≠ 2 → c 58 ≠ 2 → c 7 = 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k250 hu a3
   let p1:=fun hu=>k606 hu a0 a2 p0 a4
   let p2:=nn (fun hu=>k35 a8 hu p1)
   let p3:=fun hu=>k321 p2 hu
   let p4:=fun hu=>k111 p2 hu
   let p5:=fun hu=>k165 hu a0
   let p6:=fun hu=>k162 hu a0
   let p7:=fun hu=>k632 hu p3 p4 p5 p6 a1 a3 a5 a6
   let p8:=fun hu=>k185 a7 hu
   let p9:=fun hu=>k633 hu p7 a1 p0 p8
   let p10:=nn (fun hu=>k608 p7 hu)
   let p11:=fun hu=>k168 hu p10
   let p12:=nn (fun hu=>k10 p9 hu p11)
   let p13:=fun hu=>k214 p12 hu
   let p14:=fun hu=>k204 a7 hu
   let p15:=fun hu=>k248 p2 hu
   let p16:=nn (fun hu=>k38 p14 p15 hu)
   let p17:=fun hu=>k313 p16 hu
   let p18:=fun hu=>k431 hu p13 p8 p17
   let p19:=nn (fun hu=>k95 p18 hu p5)
   let p20:=fun hu=>k341 hu p19
   let p21:=nn (fun hu=>k44 hu p20 p17)
   let p22:=fun hu=>k285 p21 hu
   let p23:=fun hu=>k407 p2 hu
   let p24:=fun hu=>k180 hu p10
   let p25:=nn (fun hu=>k4 p0 hu p24)
   let p26:=fun hu=>k400 p25 hu
   let p27:=nn (fun hu=>k77 hu p26 p6)
   let p28:=fun hu=>k332 hu p27
   let p29:=fun hu=>k143 hu p19
   let p30:=nn (fun hu=>k26 p28 p29 hu)
   let p31:=fun hu=>k137 p30 hu
   k102 p22 p23 p31
  have k635:c 58 ≠ 2 → c 7 = 0 → c 7 ≠ 1 → c 8 ≠ 1 → c 39 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k426 hu
   let p2:=fun hu=>k222 a1 hu
   let p3:=nn (fun hu=>k104 p2 hu a0)
   let p4:=fun hu=>k130 hu p3
   let p5:=fun hu=>k603 hu p3 a1 a3 a5 a6
   let p6:=nn (fun hu=>k73 p5 a4 hu)
   let p7:=fun hu=>k290 hu p6
   let p8:=nn (fun hu=>k60 hu p4 p7)
   let p9:=fun hu=>k383 p8 hu
   let p10:=fun hu=>k359 hu p6
   let p11:=nn (fun hu=>k18 hu a3 p10)
   let p12:=fun hu=>k243 p11 hu
   let p13:=fun hu=>k327 hu p6
   let p14:=fun hu=>k273 hu p6
   let p15:=fun hu=>k607 hu p12 p13 p7 p14 a0 a1 a2 a5 a6
   let p16:=fun hu=>k634 hu p15 p12 p8 p13 p14 a0 a1 a6
   let p17:=nn (fun hu=>k106 p9 hu p16)
   let p18:=fun hu=>k161 hu p17
   let p19:=fun hu=>k250 hu p8
   let p20:=fun hu=>k300 hu p3
   let p21:=fun hu=>k185 a1 hu
   let p22:=fun hu=>k211 hu p17
   let p23:=nn (fun hu=>k63 hu p22 p14)
   let p24:=fun hu=>k253 hu p23
   let p25:=nn (fun hu=>k20 p24 hu p15)
   let p26:=fun hu=>k220 p25 hu
   let p27:=nn (fun hu=>k55 p21 p26 hu)
   let p28:=fun hu=>k203 hu p27
   let p29:=nn (fun hu=>k51 hu p20 p28)
   let p30:=fun hu=>k412 hu p29
   let p31:=fun hu=>k214 hu p25
   let p32:=nn (fun hu=>k10 p30 p31 hu)
   let p33:=fun hu=>k168 p32 hu
   let p34:=nn (fun hu=>k608 hu p33)
   let p35:=fun hu=>k179 hu p34
   let p36:=nn (fun hu=>k4 p19 p35 hu)
   let p37:=fun hu=>k401 p36 hu
   let p38:=nn (fun hu=>k77 hu p18 p37)
   let p39:=fun hu=>k349 p38 hu
   let p40:=fun hu=>k588 hu
   let p41:=nn (fun hu=>k109 p39 hu p40)
   let p42:=fun hu=>k145 hu p41
   let p43:=fun hu=>k625 hu p42 p34
   let p44:=fun hu=>k373 hu p34
   let p45:=nn (fun hu=>k29 p43 p44 hu)
   let p46:=fun hu=>k270 p45 hu
   let p47:=nn (fun hu=>k626 hu p46 p42)
   let p48:=fun hu=>k324 hu p47
   let p49:=nn (fun hu=>k84 hu p1 p48)
   let p50:=fun hu=>k191 hu p49
   let p51:=fun hu=>k208 hu p34
   let p52:=nn (fun hu=>k50 p50 p51 hu)
   let p53:=fun hu=>k379 p52 hu
   let p54:=nn (fun hu=>k88 hu p0 p53)
   let p55:=fun hu=>k395 hu p54
   let p56:=fun hu=>k293 p45 hu
   let p57:=fun hu=>k630 hu p55 p56 p43
   let p58:=fun hu=>k462 hu p57
   let p59:=fun hu=>k346 hu p34
   let p60:=fun hu=>k610 hu p52 p59
   let p61:=fun hu=>k200 hu p52
   let p62:=fun hu=>k631 hu p58 p60 p61 p59
   let p63:=nn (fun hu=>k48 hu p62 p57)
   let p64:=fun hu=>k628 hu p60 p55
   let p65:=nn (fun hu=>k508 p63 p64 hu p60)
   let p66:=nn (fun hu=>k523 p65 p64 hu)
   let p67:=nn (fun hu=>k629 p66 hu p56 p43)
   k309 p65 p67
  have k636:c 52 ≠ 1 → c 50 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k421 hu
   let p1:=fun hu=>k426 hu
   let p2:=fun hu=>k625 hu a0 a1
   let p3:=fun hu=>k373 hu a1
   let p4:=nn (fun hu=>k29 p2 p3 hu)
   let p5:=fun hu=>k270 p4 hu
   let p6:=nn (fun hu=>k626 hu p5 a0)
   let p7:=fun hu=>k324 hu p6
   let p8:=nn (fun hu=>k84 hu p1 p7)
   let p9:=fun hu=>k191 hu p8
   let p10:=fun hu=>k208 hu a1
   let p11:=nn (fun hu=>k50 p9 p10 hu)
   let p12:=fun hu=>k379 p11 hu
   let p13:=nn (fun hu=>k88 hu p0 p12)
   let p14:=fun hu=>k395 hu p13
   let p15:=fun hu=>k293 p4 hu
   let p16:=fun hu=>k630 hu p14 p15 p2
   let p17:=fun hu=>k462 hu p16
   let p18:=fun hu=>k346 hu a1
   let p19:=fun hu=>k610 hu p11 p18
   let p20:=fun hu=>k200 hu p11
   let p21:=fun hu=>k631 hu p17 p19 p20 p18
   let p22:=nn (fun hu=>k48 hu p21 p16)
   let p23:=fun hu=>k628 hu p19 p14
   let p24:=nn (fun hu=>k508 p22 p23 hu p19)
   let p25:=nn (fun hu=>k523 p24 p23 hu)
   let p26:=nn (fun hu=>k629 p25 hu p15 p2)
   k309 p24 p26
  have k637:c 28 = 0 → c 56 ≠ 2 → c 9 ≠ 2 → c 50 = 1 → c 14 ≠ 2 → c 29 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k636 hu a3)
   let p1:=fun hu=>k145 p0 hu
   let p2:=fun hu=>k588 hu
   let p3:=nn (fun hu=>k109 hu p1 p2)
   let p4:=fun hu=>k349 hu p3
   let p5:=fun hu=>k250 hu a0
   let p6:=fun hu=>k179 hu a3
   let p7:=nn (fun hu=>k4 p5 p6 hu)
   let p8:=fun hu=>k401 p7 hu
   let p9:=nn (fun hu=>k77 p4 hu p8)
   let p10:=fun hu=>k275 hu a3
   let p11:=fun hu=>k383 a0 hu
   let p12:=fun hu=>k161 p9 hu
   let p13:=nn (fun hu=>k106 p11 p12 hu)
   let p14:=fun hu=>k606 hu p13 a6 p5 a4
   let p15:=nn (fun hu=>k35 a7 hu p14)
   let p16:=fun hu=>k321 p15 hu
   let p17:=fun hu=>k111 p15 hu
   let p18:=fun hu=>k165 hu p13
   k609 p9 a1 p10 p16 p17 p18 a2 a5
  have k638:c 56 = 0 → c 50 = 1 → c 14 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k31 p0 hu a2)
   let p2:=fun hu=>k381 p1 hu
   let p3:=nn (fun hu=>k70 a3 p2 hu)
   let p4:=fun hu=>k183 hu p3
   let p5:=nn (fun hu=>k35 a4 hu p4)
   let p6:=nn (fun hu=>k636 hu a1)
   let p7:=fun hu=>k145 p6 hu
   let p8:=fun hu=>k588 hu
   let p9:=nn (fun hu=>k109 hu p7 p8)
   let p10:=fun hu=>k409 hu p9
   let p11:=fun hu=>k260 hu a0
   let p12:=fun hu=>k275 hu a1
   let p13:=nn (fun hu=>k2 p11 p12 hu)
   let p14:=fun hu=>k319 p13 hu
   let p15:=nn (fun hu=>k40 p10 hu p14)
   k321 p5 p15
  have k639:c 56 ≠ 2 → c 9 ≠ 2 → c 50 = 1 → c 14 ≠ 2 → c 29 ≠ 2 → c 36 ≠ 0 → c 28 ≠ 2 → c 25 ≠ 0 → c 7 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k638 hu a2 a3 a5 a9
   let p1:=nn (fun hu=>k99 p0 hu a0)
   let p2:=fun hu=>k173 hu p1
   let p3:=nn (fun hu=>k63 hu p2 a4)
   let p4:=fun hu=>k253 hu p3
   let p5:=nn (fun hu=>k20 p4 hu a1)
   let p6:=fun hu=>k220 p5 hu
   let p7:=nn (fun hu=>k55 a7 p6 hu)
   let p8:=fun hu=>k329 p5 hu
   let p9:=fun hu=>k210 p3 hu
   let p10:=fun hu=>k637 hu a0 a1 a2 a3 a4 a5 a9
   let p11:=nn (fun hu=>k60 p10 hu a6)
   let p12:=fun hu=>k384 p11 hu
   let p13:=nn (fun hu=>k106 p9 p12 hu)
   let p14:=fun hu=>k165 hu p13
   let p15:=nn (fun hu=>k95 hu p8 p14)
   let p16:=fun hu=>k340 hu p15
   let p17:=nn (fun hu=>k535 p7 a8 p16 hu)
   let p18:=fun hu=>k249 hu p17
   let p19:=nn (fun hu=>k35 a9 hu p18)
   let p20:=nn (fun hu=>k636 hu a2)
   let p21:=fun hu=>k145 p20 hu
   let p22:=fun hu=>k588 hu
   let p23:=nn (fun hu=>k109 hu p21 p22)
   let p24:=fun hu=>k113 hu p23
   let p25:=fun hu=>k142 hu p15
   let p26:=fun hu=>k349 hu p23
   let p27:=fun hu=>k162 hu p13
   let p28:=nn (fun hu=>k77 p26 hu p27)
   let p29:=fun hu=>k333 hu p28
   let p30:=nn (fun hu=>k26 p25 p29 hu)
   let p31:=fun hu=>k227 p30 hu
   let p32:=nn (fun hu=>k59 p24 hu p31)
   k111 p19 p32
  have k640:c 40 = 1 → c 11 ≠ 2 → c 60 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k333 hu a0
   let p1:=nn (fun hu=>k26 hu p0 a1)
   let p2:=fun hu=>k142 p1 hu
   let p3:=fun hu=>k161 a0 hu
   let p4:=nn (fun hu=>k106 a2 p3 hu)
   let p5:=fun hu=>k165 hu p4
   k95 p2 a3 p5
  have k641:c 40 = 2 → c 60 ≠ 0 → c 1 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k401 hu a0
   let p1:=nn (fun hu=>k4 hu a2 p0)
   let p2:=fun hu=>k250 p1 hu
   let p3:=fun hu=>k162 a0 hu
   let p4:=nn (fun hu=>k106 a1 hu p3)
   let p5:=fun hu=>k384 hu p4
   k60 p2 p5 a3
  have k642:c 9 = 1 → c 50 = 1 → c 29 ≠ 2 → c 28 ≠ 2 → c 25 ≠ 0 → c 7 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k636 hu a1)
   let p1:=fun hu=>k145 p0 hu
   let p2:=fun hu=>k588 hu
   let p3:=nn (fun hu=>k109 hu p1 p2)
   let p4:=fun hu=>k113 hu p3
   let p5:=fun hu=>k349 hu p3
   let p6:=fun hu=>k254 a0 hu
   let p7:=nn (fun hu=>k63 hu p6 a2)
   let p8:=fun hu=>k210 p7 hu
   let p9:=fun hu=>k179 hu a1
   let p10:=fun hu=>k641 hu p8 p9 a3
   let p11:=nn (fun hu=>k77 p5 hu p10)
   let p12:=fun hu=>k329 a0 hu
   let p13:=nn (fun hu=>k640 p11 hu p8 p12)
   let p14:=fun hu=>k227 p13 hu
   let p15:=nn (fun hu=>k59 p4 hu p14)
   let p16:=fun hu=>k111 hu p15
   let p17:=fun hu=>k220 a0 hu
   let p18:=nn (fun hu=>k55 a4 p17 hu)
   let p19:=fun hu=>k137 p13 hu
   let p20:=fun hu=>k28 hu p13
   let p21:=fun hu=>k532 hu p19 p20 p12
   let p22:=nn (fun hu=>k535 p18 a5 p21 hu)
   let p23:=fun hu=>k249 hu p22
   k35 a6 p16 p23
  have k643:c 9 ≠ 0 → c 9 ≠ 1 → c 4 ≠ 1 → c 24 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k20 a0 a1 hu)
   let p1:=fun hu=>k221 p0 hu
   let p2:=fun hu=>k477 hu a0 p1 a2
   let p3:=fun hu=>k215 hu p0
   let p4:=fun hu=>k427 hu a4 a1 p3
   k51 p2 p4 a3
  have k644:c 50 = 1 → c 14 ≠ 2 → c 29 ≠ 2 → c 36 ≠ 0 → c 24 ≠ 2 → c 28 ≠ 2 → c 25 ≠ 0 → c 7 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k642 hu a0 a2 a5 a6 a7 a8
   let p1:=fun hu=>k167 hu a0
   let p2:=nn (fun hu=>k643 hu p0 p1 a4 a6)
   let p3:=fun hu=>k213 hu p2
   let p4:=nn (fun hu=>k10 p3 p1 hu)
   let p5:=fun hu=>k22 p2 hu
   let p6:=nn (fun hu=>k639 hu p5 a0 a1 a2 a3 a5 a6 a7 a8)
   k394 p4 p6
  have k645:c 9 = 0 → c 60 ≠ 0 → c 40 ≠ 1 → c 1 ≠ 0 → c 14 ≠ 2 → c 29 ≠ 2 → c 36 ≠ 0 → c 16 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k328 a0 hu
   let p1:=fun hu=>k253 a0 hu
   let p2:=nn (fun hu=>k63 p1 hu a5)
   let p3:=fun hu=>k211 p2 hu
   let p4:=nn (fun hu=>k106 a1 p3 hu)
   let p5:=fun hu=>k165 hu p4
   let p6:=nn (fun hu=>k95 p0 hu p5)
   let p7:=fun hu=>k341 hu p6
   let p8:=fun hu=>k606 hu p4 a6 a3 a4
   let p9:=nn (fun hu=>k35 a8 hu p8)
   let p10:=fun hu=>k248 p9 hu
   let p11:=nn (fun hu=>k38 a7 p10 hu)
   let p12:=fun hu=>k313 p11 hu
   let p13:=nn (fun hu=>k44 hu p7 p12)
   let p14:=fun hu=>k407 p9 hu
   let p15:=fun hu=>k162 hu p4
   let p16:=nn (fun hu=>k77 hu a2 p15)
   let p17:=fun hu=>k332 hu p16
   let p18:=fun hu=>k143 hu p6
   let p19:=nn (fun hu=>k26 p17 p18 hu)
   let p20:=fun hu=>k137 p19 hu
   let p21:=nn (fun hu=>k102 hu p14 p20)
   k285 p13 p21
  have k646:c 60 = 2 → c 20 ≠ 1 → c 54 ≠ 2 → c 40 ≠ 1 → c 1 ≠ 0 → c 9 ≠ 1 → c 14 ≠ 2 → c 36 ≠ 0 → c 16 ≠ 0 → c 25 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k162 hu a0
   let p1:=nn (fun hu=>k77 hu a3 p0)
   let p2:=fun hu=>k332 hu p1
   let p3:=fun hu=>k606 hu a0 a7 a4 a6
   let p4:=nn (fun hu=>k35 a10 hu p3)
   let p5:=fun hu=>k248 p4 hu
   let p6:=nn (fun hu=>k38 a8 p5 hu)
   let p7:=fun hu=>k313 p6 hu
   let p8:=fun hu=>k431 hu a5 a9 p7
   let p9:=nn (fun hu=>k95 p8 hu a2)
   let p10:=fun hu=>k143 hu p9
   let p11:=nn (fun hu=>k26 p2 p10 hu)
   let p12:=nn (fun hu=>k44 hu a1 p7)
   let p13:=fun hu=>k285 p12 hu
   let p14:=fun hu=>k407 p4 hu
   let p15:=nn (fun hu=>k102 p13 p14 hu)
   k137 p11 p15
  have k647:c 9 ≠ 1 → c 0 ≠ 2 → c 1 ≠ 2 → c 4 ≠ 2 → c 14 ≠ 2 → c 29 ≠ 2 → c 36 ≠ 0 → c 58 = 2 → c 16 ≠ 0 → c 25 ≠ 0 → c 39 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k427 hu a9 a0 a3
   let p1:=fun hu=>k301 hu a7
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k237 hu p2
   let p4:=nn (fun hu=>k4 p3 hu a2)
   let p5:=fun hu=>k251 p4 hu
   let p6:=fun hu=>k131 hu a7
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k383 p7 hu
   let p9:=fun hu=>k400 p4 hu
   let p10:=fun hu=>k645 hu p8 p9 p3 a4 a5 a6 a8 a11
   let p11:=nn (fun hu=>k20 p10 a0 hu)
   let p12:=fun hu=>k221 p11 hu
   let p13:=nn (fun hu=>k55 a9 hu p12)
   let p14:=fun hu=>k361 hu p13
   let p15:=fun hu=>k330 p11 hu
   let p16:=fun hu=>k646 hu p14 p15 p9 p3 a0 a4 a6 a8 a9 a11
   let p17:=nn (fun hu=>k106 p8 hu p16)
   let p18:=fun hu=>k164 hu p17
   let p19:=nn (fun hu=>k95 hu p18 p15)
   let p20:=fun hu=>k142 hu p19
   let p21:=nn (fun hu=>k431 p19 a0 a9 hu)
   let p22:=fun hu=>k313 hu p21
   let p23:=nn (fun hu=>k38 a8 hu p22)
   let p24:=fun hu=>k248 hu p23
   let p25:=nn (fun hu=>k35 a11 p24 hu)
   let p26:=nn (fun hu=>k445 p25 hu a10 a9 p14 a7)
   let p27:=fun hu=>k132 p26 hu
   let p28:=fun hu=>k365 p25 hu
   let p29:=nn (fun hu=>k41 p27 hu p28)
   let p30:=fun hu=>k353 hu p29
   let p31:=nn (fun hu=>k2 hu p30 a1)
   let p32:=fun hu=>k317 p31 hu
   let p33:=fun hu=>k322 p25 hu
   let p34:=nn (fun hu=>k40 p32 hu p33)
   let p35:=fun hu=>k410 p34 hu
   let p36:=fun hu=>k588 hu
   let p37:=nn (fun hu=>k109 hu p35 p36)
   let p38:=fun hu=>k113 hu p37
   let p39:=fun hu=>k112 p25 hu
   let p40:=nn (fun hu=>k59 p38 hu p39)
   let p41:=fun hu=>k226 hu p40
   let p42:=fun hu=>k349 hu p37
   let p43:=nn (fun hu=>k77 p42 p9 hu)
   let p44:=fun hu=>k334 hu p43
   k26 p20 p41 p44
  have k648:c 7 = 0 → c 7 ≠ 1 → c 8 ≠ 1 → c 39 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k635 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k339 hu p0
   let p2:=nn (fun hu=>k18 hu a2 p1)
   let p3:=fun hu=>k357 p2 hu
   let p4:=nn (fun hu=>k73 p3 a3 hu)
   let p5:=fun hu=>k327 hu p4
   let p6:=fun hu=>k273 hu p4
   let p7:=fun hu=>k243 p2 hu
   let p8:=fun hu=>k301 hu p0
   let p9:=fun hu=>k131 hu p0
   let p10:=fun hu=>k185 a0 hu
   let p11:=fun hu=>k644 hu p5 p6 p7 p8 p9 p10 a1 a5
   let p12:=nn (fun hu=>k608 p11 hu)
   let p13:=fun hu=>k276 hu p12
   let p14:=fun hu=>k180 hu p12
   let p15:=fun hu=>k168 hu p12
   let p16:=fun hu=>k204 a0 hu
   let p17:=nn (fun hu=>k647 hu p13 p14 p15 p5 p6 p7 p0 p16 p10 a3 a5)
   let p18:=fun hu=>k214 hu p17
   let p19:=nn (fun hu=>k10 hu p18 p15)
   let p20:=nn (fun hu=>k429 p19 p11 hu p8)
   let p21:=fun hu=>k399 p20 hu
   let p22:=fun hu=>k254 p17 hu
   let p23:=nn (fun hu=>k63 hu p22 p6)
   let p24:=fun hu=>k210 p23 hu
   let p25:=fun hu=>k5 p20 hu
   let p26:=fun hu=>k641 hu p24 p25 p9
   let p27:=nn (fun hu=>k77 p21 hu p26)
   let p28:=fun hu=>k350 p27 hu
   let p29:=fun hu=>k588 hu
   let p30:=nn (fun hu=>k109 hu p28 p29)
   let p31:=fun hu=>k113 hu p30
   let p32:=fun hu=>k329 p17 hu
   let p33:=nn (fun hu=>k640 p27 hu p24 p32)
   let p34:=fun hu=>k227 p33 hu
   let p35:=nn (fun hu=>k59 p31 hu p34)
   let p36:=fun hu=>k111 hu p35
   let p37:=fun hu=>k220 p17 hu
   let p38:=nn (fun hu=>k55 p10 p37 hu)
   let p39:=fun hu=>k137 p33 hu
   let p40:=fun hu=>k28 hu p33
   let p41:=fun hu=>k532 hu p39 p40 p32
   let p42:=nn (fun hu=>k535 p38 a1 p41 hu)
   let p43:=fun hu=>k249 hu p42
   k35 a5 p36 p43
  have k649:c 11 = 0 → c 9 = 1 → c 57 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=nn (fun hu=>k548 a1 a3 hu p0)
   let p2:=fun hu=>k135 a0 hu
   let p3:=nn (fun hu=>k102 p2 hu a2)
   k286 p1 p3
  have k650:c 61 = 1 → c 9 = 1 → c 15 = 2 → c 8 ≠ 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k410 hu a0
   let p1:=fun hu=>k322 a2 hu
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k317 hu p2
   let p4:=fun hu=>k145 hu a0
   let p5:=fun hu=>k636 p4 hu
   let p6:=nn (fun hu=>k608 p5 hu)
   let p7:=fun hu=>k276 hu p6
   let p8:=nn (fun hu=>k2 p3 hu p7)
   let p9:=fun hu=>k353 p8 hu
   let p10:=fun hu=>k365 a2 hu
   let p11:=nn (fun hu=>k41 hu p9 p10)
   let p12:=fun hu=>k132 hu p11
   let p13:=fun hu=>k214 hu a1
   let p14:=fun hu=>k168 hu p6
   let p15:=nn (fun hu=>k10 hu p13 p14)
   let p16:=fun hu=>k392 p15 hu
   let p17:=fun hu=>k261 p8 hu
   let p18:=nn (fun hu=>k99 p16 p17 hu)
   let p19:=fun hu=>k258 hu p18
   let p20:=nn (fun hu=>k31 p12 hu p19)
   let p21:=fun hu=>k381 p20 hu
   let p22:=fun hu=>k183 a2 hu
   let p23:=nn (fun hu=>k70 hu p21 p22)
   let p24:=fun hu=>k243 hu p23
   let p25:=fun hu=>k254 a1 hu
   let p26:=fun hu=>k174 hu p18
   let p27:=nn (fun hu=>k63 hu p25 p26)
   let p28:=fun hu=>k271 p27 hu
   let p29:=nn (fun hu=>k73 p28 a4 hu)
   let p30:=fun hu=>k359 hu p29
   k18 p24 a3 p30
  have k651:c 9 = 1 → c 15 = 2 → c 16 ≠ 2 → c 25 ≠ 2 → c 49 ≠ 2 → c 8 ≠ 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k408 a1 hu
   let p1:=fun hu=>k365 a1 hu
   let p2:=fun hu=>k183 a1 hu
   let p3:=fun hu=>k650 hu a0 a1 a5 a6
   let p4:=fun hu=>k571 a2 hu
   let p5:=nn (fun hu=>k109 hu p3 p4)
   let p6:=fun hu=>k409 hu p5
   let p7:=fun hu=>k322 a1 hu
   let p8:=nn (fun hu=>k40 p6 hu p7)
   let p9:=fun hu=>k318 hu p8
   let p10:=fun hu=>k349 hu p5
   let p11:=fun hu=>k649 hu a0 p0 a3
   let p12:=fun hu=>k113 hu p5
   let p13:=fun hu=>k112 a1 hu
   let p14:=nn (fun hu=>k59 p12 hu p13)
   let p15:=fun hu=>k226 hu p14
   let p16:=nn (fun hu=>k26 p11 p15 hu)
   let p17:=fun hu=>k334 p16 hu
   let p18:=nn (fun hu=>k77 p10 hu p17)
   let p19:=fun hu=>k400 hu p18
   let p20:=fun hu=>k214 hu a0
   let p21:=fun hu=>k329 a0 hu
   let p22:=fun hu=>k541 hu p21 p11 p17
   let p23:=fun hu=>k161 p18 hu
   let p24:=nn (fun hu=>k106 p22 p23 hu)
   let p25:=fun hu=>k486 hu p0 p1 a4 a2 p2 p9 p19 p20 p24 p7
   let p26:=fun hu=>k254 a0 hu
   let p27:=fun hu=>k212 hu p24
   k63 p25 p26 p27
  have k652:c 60 = 2 → c 1 ≠ 1 → c 4 ≠ 1 → c 29 = 1 → c 0 ≠ 1 → c 9 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 36 ≠ 2 → c 58 ≠ 2 → c 16 ≠ 2 → c 49 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=nn (fun hu=>k491 hu a6 a7 a12 a11 a9 a4 a1 a2 a0 a8)
   let p1:=fun hu=>k489 hu a13 a5 a6 a7 a11 a9 a4 a2 a0 a8
   let p2:=nn (fun hu=>k493 a3 a2 a10 hu p1 a11 a0)
   k258 p0 p2
  have k653:c 4 = 2 → c 28 ≠ 0 → c 1 ≠ 1 → c 9 ≠ 1 → c 58 ≠ 2 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k414 a0 hu
   let p1:=fun hu=>k560 hu p0 a1 a2
   let p2:=nn (fun hu=>k104 hu p1 a4)
   let p3:=fun hu=>k215 a0 hu
   let p4:=nn (fun hu=>k20 hu a3 p3)
   let p5:=fun hu=>k219 p4 hu
   k488 p2 a5 p5 p0
  have k654:c 1 ≠ 1 → c 4 ≠ 1 → c 29 = 1 → c 0 ≠ 1 → c 9 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 36 ≠ 2 → c 58 ≠ 2 → c 16 ≠ 2 → c 49 ≠ 2 → c 7 ≠ 1 → c 39 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
   let p0:=fun hu=>k211 a2 hu
   let p1:=fun hu=>k652 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a13
   let p2:=nn (fun hu=>k106 hu p0 p1)
   let p3:=fun hu=>k383 hu p2
   let p4:=fun hu=>k173 a2 hu
   let p5:=fun hu=>k653 hu p3 a0 a4 a9 a12
   let p6:=nn (fun hu=>k10 hu a1 p5)
   let p7:=fun hu=>k392 p6 hu
   let p8:=nn (fun hu=>k99 p7 p4 hu)
   let p9:=fun hu=>k262 hu p8
   let p10:=nn (fun hu=>k595 a3 p4 p9 a6 hu)
   let p11:=fun hu=>k380 p10 hu
   let p12:=fun hu=>k258 hu p8
   let p13:=fun hu=>k469 hu a12 a14 p11 p12 a9
   let p14:=nn (fun hu=>k60 p3 p13 hu)
   let p15:=fun hu=>k325 p10 hu
   let p16:=nn (fun hu=>k73 p15 a13 hu)
   k290 p14 p16
  have k655:c 1 = 1 → c 29 = 1 → c 0 ≠ 1 → c 40 ≠ 0 → c 18 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k211 a1 hu
   let p1:=fun hu=>k400 a0 hu
   let p2:=nn (fun hu=>k77 a3 p1 hu)
   let p3:=fun hu=>k162 p2 hu
   let p4:=nn (fun hu=>k106 hu p0 p3)
   let p5:=fun hu=>k383 hu p4
   let p6:=fun hu=>k251 a0 hu
   let p7:=nn (fun hu=>k60 p5 p6 hu)
   let p8:=fun hu=>k173 a1 hu
   let p9:=fun hu=>k179 a0 hu
   let p10:=nn (fun hu=>k608 p9 hu)
   let p11:=fun hu=>k276 hu p10
   let p12:=nn (fun hu=>k595 a2 p8 p11 a4 hu)
   let p13:=fun hu=>k325 p12 hu
   let p14:=nn (fun hu=>k73 p13 a5 hu)
   k290 p7 p14
  have k656:c 29 = 1 → c 61 = 0 → c 9 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 36 ≠ 2 → c 58 ≠ 2 → c 16 ≠ 2 → c 49 ≠ 2 → c 7 ≠ 1 → c 39 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k409 hu a1
   let p1:=nn (fun hu=>k40 p0 hu a5)
   let p2:=fun hu=>k318 hu p1
   let p3:=fun hu=>k349 hu a1
   let p4:=fun hu=>k655 hu a0 p2 p3 a4 a11
   let p5:=nn (fun hu=>k654 p4 hu a0 p2 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
   let p6:=fun hu=>k167 p5 hu
   let p7:=nn (fun hu=>k608 p6 hu)
   let p8:=fun hu=>k180 hu p7
   let p9:=nn (fun hu=>k4 hu p4 p8)
   let p10:=fun hu=>k250 p9 hu
   let p11:=fun hu=>k173 a0 hu
   let p12:=fun hu=>k276 hu p7
   let p13:=nn (fun hu=>k595 p2 p11 p12 a4 hu)
   let p14:=fun hu=>k380 p13 hu
   let p15:=fun hu=>k33 p13 hu
   let p16:=fun hu=>k469 hu a10 a12 p14 p15 a7
   let p17:=nn (fun hu=>k60 p10 p16 hu)
   let p18:=fun hu=>k325 p13 hu
   let p19:=nn (fun hu=>k73 p18 a11 hu)
   k290 p17 p19
  have k657:c 61 = 0 → c 29 ≠ 2 → c 9 ≠ 1 → c 15 = 2 → c 58 ≠ 2 → c 16 ≠ 2 → c 25 ≠ 2 → c 49 ≠ 2 → c 7 ≠ 1 → c 39 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k408 a3 hu
   let p1:=fun hu=>k365 a3 hu
   let p2:=fun hu=>k322 a3 hu
   let p3:=fun hu=>k183 a3 hu
   let p4:=fun hu=>k656 hu a0 a2 p0 p1 p2 p3 a4 a5 a7 a8 a9 a10
   let p5:=nn (fun hu=>k63 hu p4 a1)
   let p6:=fun hu=>k210 p5 hu
   let p7:=nn (fun hu=>k89 a10 hu a7)
   let p8:=fun hu=>k315 hu p7
   let p9:=fun hu=>k271 p5 hu
   let p10:=nn (fun hu=>k73 p9 a9 hu)
   let p11:=fun hu=>k359 hu p10
   let p12:=nn (fun hu=>k18 hu p8 p11)
   let p13:=fun hu=>k243 p12 hu
   let p14:=fun hu=>k544 hu p11 a10 a8
   let p15:=nn (fun hu=>k104 p14 hu a4)
   let p16:=fun hu=>k130 hu p15
   let p17:=fun hu=>k290 hu p10
   let p18:=nn (fun hu=>k60 hu p16 p17)
   let p19:=fun hu=>k250 hu p18
   let p20:=fun hu=>k327 hu p10
   let p21:=fun hu=>k606 a3 hu p13 p19 p20
   let p22:=nn (fun hu=>k106 p6 hu p21)
   let p23:=fun hu=>k164 hu p22
   let p24:=fun hu=>k253 hu p5
   let p25:=nn (fun hu=>k20 p24 a2 hu)
   let p26:=fun hu=>k330 p25 hu
   let p27:=nn (fun hu=>k95 hu p23 p26)
   let p28:=fun hu=>k142 hu p27
   let p29:=fun hu=>k113 hu a0
   let p30:=fun hu=>k112 a3 hu
   let p31:=nn (fun hu=>k59 p29 hu p30)
   let p32:=fun hu=>k226 hu p31
   let p33:=fun hu=>k349 hu a0
   let p34:=fun hu=>k161 hu p22
   let p35:=nn (fun hu=>k77 p33 p34 hu)
   let p36:=fun hu=>k334 hu p35
   k26 p28 p32 p36
  have k658:c 39 = 2 → c 14 ≠ 0 → c 36 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu a0
   let p1:=nn (fun hu=>k18 hu a3 p0)
   let p2:=fun hu=>k243 p1 hu
   let p3:=fun hu=>k327 hu a0
   let p4:=nn (fun hu=>k31 a1 hu p3)
   let p5:=fun hu=>k381 p4 hu
   k70 p2 p5 a2
  have k659:c 1 = 1 → c 60 ≠ 1 → c 28 ≠ 0 → c 29 ≠ 0 → c 61 = 1 → c 9 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 27 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k60 a2 p0 hu)
   let p2:=fun hu=>k385 p1 hu
   let p3:=nn (fun hu=>k106 hu a1 p2)
   let p4:=fun hu=>k114 hu a4
   let p5:=nn (fun hu=>k59 hu p4 a9)
   let p6:=fun hu=>k225 hu p5
   let p7:=fun hu=>k350 hu a4
   let p8:=nn (fun hu=>k596 p3 hu p6 p7)
   let p9:=fun hu=>k330 hu p8
   let p10:=nn (fun hu=>k20 hu a5 p9)
   let p11:=fun hu=>k219 p10 hu
   let p12:=fun hu=>k97 hu p8
   let p13:=fun hu=>k179 a0 hu
   let p14:=nn (fun hu=>k608 p13 hu)
   let p15:=fun hu=>k168 hu p14
   let p16:=fun hu=>k410 hu a4
   let p17:=nn (fun hu=>k40 hu p16 a8)
   let p18:=fun hu=>k317 hu p17
   let p19:=fun hu=>k276 hu p14
   let p20:=nn (fun hu=>k2 p18 hu p19)
   let p21:=fun hu=>k353 p20 hu
   let p22:=nn (fun hu=>k41 hu p21 a7)
   let p23:=fun hu=>k132 hu p22
   let p24:=nn (fun hu=>k599 p12 a0 a5 p15 hu a6 a7 a8 a9 p2 p23 a3)
   let p25:=fun hu=>k361 p24 hu
   k55 p11 p25 a10
  have k660:c 29 ≠ 2 → c 15 = 2 → c 58 ≠ 2 → c 16 ≠ 2 → c 25 ≠ 2 → c 49 ≠ 2 → c 7 ≠ 1 → c 8 ≠ 1 → c 39 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k651 hu a1 a3 a4 a5 a7 a8
   let p1:=fun hu=>k657 hu a0 p0 a1 a2 a3 a4 a5 a6 a8 a9
   let p2:=fun hu=>k571 a3 hu
   let p3:=nn (fun hu=>k109 p1 hu p2)
   let p4:=fun hu=>k410 hu p3
   let p5:=fun hu=>k322 a1 hu
   let p6:=nn (fun hu=>k40 hu p4 p5)
   let p7:=fun hu=>k317 hu p6
   let p8:=fun hu=>k145 hu p3
   let p9:=fun hu=>k636 p8 hu
   let p10:=nn (fun hu=>k608 p9 hu)
   let p11:=fun hu=>k276 hu p10
   let p12:=nn (fun hu=>k2 p7 hu p11)
   let p13:=fun hu=>k353 p12 hu
   let p14:=fun hu=>k365 a1 hu
   let p15:=nn (fun hu=>k41 hu p13 p14)
   let p16:=fun hu=>k132 hu p15
   let p17:=fun hu=>k183 a1 hu
   let p18:=fun hu=>k658 hu p16 p17 a7
   let p19:=nn (fun hu=>k73 hu a8 p18)
   let p20:=fun hu=>k271 hu p19
   let p21:=nn (fun hu=>k63 p20 hu a0)
   let p22:=fun hu=>k211 p21 hu
   let p23:=fun hu=>k288 hu p19
   let p24:=fun hu=>k408 a1 hu
   let p25:=fun hu=>k112 a1 hu
   let p26:=fun hu=>k659 hu p22 p23 p20 p3 p0 p24 p14 p5 p25 a4
   let p27:=fun hu=>k180 hu p10
   let p28:=nn (fun hu=>k4 hu p26 p27)
   let p29:=fun hu=>k399 p28 hu
   let p30:=fun hu=>k350 hu p3
   let p31:=nn (fun hu=>k77 p29 p30 hu)
   let p32:=fun hu=>k162 p31 hu
   let p33:=nn (fun hu=>k106 hu p22 p32)
   let p34:=fun hu=>k114 hu p3
   let p35:=nn (fun hu=>k59 hu p34 p25)
   let p36:=fun hu=>k225 hu p35
   let p37:=nn (fun hu=>k596 p33 hu p36 p30)
   let p38:=fun hu=>k330 hu p37
   let p39:=nn (fun hu=>k20 hu p0 p38)
   let p40:=fun hu=>k219 p39 hu
   let p41:=fun hu=>k594 p36 hu p30 p24 p32
   let p42:=fun hu=>k342 hu p37
   let p43:=nn (fun hu=>k44 p41 hu p42)
   let p44:=fun hu=>k361 p43 hu
   k55 p40 p44 a4
  have k661:c 4 ≠ 2 → c 20 ≠ 1 → c 14 ≠ 0 → c 9 = 0 → c 60 ≠ 2 → c 29 ≠ 0 → c 9 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k600 hu a6 a0 a5
   k601 a3 p0 a0 a1 a7 a8 a9 a10 a4 a2
  have k662:c 7 ≠ 1 → c 8 ≠ 1 → c 15 ≠ 0 → c 39 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k648 hu a0 a1 a3 a4 a2
   let p1:=nn (fun hu=>k15 p0 a0 hu)
   let p2:=fun hu=>k178 p1 hu
   let p3:=nn (fun hu=>k89 a4 hu p2)
   let p4:=fun hu=>k278 hu p3
   let p5:=nn (fun hu=>k35 a2 p4 hu)
   let p6:=fun hu=>k206 p1 hu
   let p7:=fun hu=>k187 p1 hu
   let p8:=fun hu=>k651 hu p5 p6 p7 p2 a1 a3
   let p9:=fun hu=>k224 p1 hu
   let p10:=nn (fun hu=>k660 hu p5 p9 p6 p7 p2 a0 a1 a3 a4)
   let p11:=fun hu=>k255 hu p10
   let p12:=nn (fun hu=>k20 hu p8 p11)
   let p13:=fun hu=>k219 p12 hu
   let p14:=nn (fun hu=>k55 p13 hu p7)
   let p15:=fun hu=>k361 hu p14
   let p16:=fun hu=>k273 p10 hu
   let p17:=nn (fun hu=>k73 hu a3 p16)
   let p18:=fun hu=>k325 hu p17
   let p19:=fun hu=>k212 p10 hu
   let p20:=fun hu=>k65 hu p10
   let p21:=fun hu=>k408 p5 hu
   let p22:=fun hu=>k365 p5 hu
   let p23:=fun hu=>k322 p5 hu
   let p24:=fun hu=>k112 p5 hu
   let p25:=nn (fun hu=>k661 hu p15 p18 p12 p19 p20 p8 p21 p22 p23 p24)
   let p26:=fun hu=>k414 p25 hu
   let p27:=fun hu=>k488 hu a0 p13 p26
   let p28:=fun hu=>k288 hu p17
   let p29:=fun hu=>k597 p26 p15 p21 p22 p23 p24 p18 p28 p20 hu
   k104 p27 p29 p9
  have k663:c 28 = 0 → c 20 ≠ 0 → c 1 ≠ 1 → c 57 ≠ 1 → c 27 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k250 hu a0
   let p1:=nn (fun hu=>k4 p0 a2 hu)
   let p2:=fun hu=>k180 p1 hu
   let p3:=nn (fun hu=>k608 hu p2)
   let p4:=nn (fun hu=>k636 hu p3)
   let p5:=fun hu=>k145 p4 hu
   let p6:=fun hu=>k588 hu
   let p7:=nn (fun hu=>k109 hu p5 p6)
   let p8:=fun hu=>k349 hu p7
   let p9:=fun hu=>k383 a0 hu
   let p10:=fun hu=>k641 hu p9 a2 a5
   let p11:=nn (fun hu=>k77 p8 hu p10)
   let p12:=fun hu=>k113 hu p7
   let p13:=nn (fun hu=>k59 p12 a4 hu)
   let p14:=fun hu=>k227 hu p13
   let p15:=nn (fun hu=>k640 p11 p14 p9 hu)
   let p16:=fun hu=>k341 hu p15
   let p17:=nn (fun hu=>k44 a1 p16 hu)
   let p18:=fun hu=>k333 hu p11
   let p19:=nn (fun hu=>k26 hu p18 p14)
   let p20:=fun hu=>k135 p19 hu
   let p21:=nn (fun hu=>k102 p20 a3 hu)
   k287 p17 p21
  have k664:c 61 = 0 → c 11 ≠ 0 → c 54 ≠ 2 → c 1 ≠ 1 → c 27 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k349 hu a0
   let p1:=fun hu=>k113 hu a0
   let p2:=nn (fun hu=>k59 p1 a4 hu)
   let p3:=fun hu=>k227 hu p2
   let p4:=nn (fun hu=>k26 a1 hu p3)
   let p5:=fun hu=>k333 p4 hu
   let p6:=fun hu=>k596 hu a2 a1 p5
   let p7:=fun hu=>k641 hu p6 a3 a5
   k77 p0 p5 p7
  have k665:c 4 = 2 → c 56 ≠ 1 → c 14 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k608 hu p0)
   let p2:=fun hu=>k638 hu p1 a2 a3 a4
   let p3:=fun hu=>k394 a0 hu
   k99 p2 a1 p3
  have k666:c 50 = 1 → c 1 ≠ 1 → c 9 ≠ 1 → c 4 ≠ 2 → c 57 ≠ 1 → c 27 ≠ 1 → c 24 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a3)
   let p2:=fun hu=>k213 p1 hu
   let p3:=nn (fun hu=>k643 p2 a2 p0 a6 hu)
   let p4:=fun hu=>k360 hu p3
   let p5:=nn (fun hu=>k636 hu a0)
   let p6:=fun hu=>k145 p5 hu
   let p7:=fun hu=>k588 hu
   let p8:=nn (fun hu=>k109 hu p6 p7)
   let p9:=nn (fun hu=>k20 p2 a2 hu)
   let p10:=fun hu=>k330 p9 hu
   let p11:=nn (fun hu=>k664 p8 hu p10 a1 a5 a7)
   let p12:=fun hu=>k142 p11 hu
   let p13:=nn (fun hu=>k95 p12 hu p10)
   let p14:=fun hu=>k341 hu p13
   let p15:=fun hu=>k135 p11 hu
   let p16:=nn (fun hu=>k102 p15 a4 hu)
   let p17:=fun hu=>k287 hu p16
   k44 p4 p14 p17
  have k667:c 11 = 0 → c 54 ≠ 2 → c 20 ≠ 0 → c 57 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=nn (fun hu=>k95 p0 hu a1)
   let p2:=fun hu=>k341 hu p1
   let p3:=fun hu=>k135 a0 hu
   let p4:=nn (fun hu=>k102 p3 a3 hu)
   let p5:=fun hu=>k287 hu p4
   k44 a2 p2 p5
  have k668:c 1 ≠ 1 → c 9 ≠ 1 → c 28 ≠ 2 → c 4 ≠ 2 → c 57 ≠ 1 → c 27 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k666 hu a0 a1 a3 a4 a5 a6 a2
   let p1:=nn (fun hu=>k608 p0 hu)
   let p2:=fun hu=>k180 hu p1
   let p3:=nn (fun hu=>k4 hu a0 p2)
   let p4:=fun hu=>k399 p3 hu
   let p5:=fun hu=>k237 p3 hu
   let p6:=nn (fun hu=>k51 p5 hu a6)
   let p7:=fun hu=>k413 hu p6
   let p8:=nn (fun hu=>k10 hu p7 a3)
   let p9:=fun hu=>k213 p8 hu
   let p10:=nn (fun hu=>k20 p9 a1 hu)
   let p11:=fun hu=>k330 p10 hu
   let p12:=nn (fun hu=>k427 p6 hu a1 a3)
   let p13:=fun hu=>k360 hu p12
   let p14:=fun hu=>k667 hu p11 p13 a4
   let p15:=fun hu=>k664 hu p14 p11 a0 a5 a2
   let p16:=fun hu=>k588 hu
   let p17:=nn (fun hu=>k109 p15 hu p16)
   let p18:=fun hu=>k350 hu p17
   let p19:=fun hu=>k596 hu p11 p14 p18
   let p20:=fun hu=>k641 hu p19 a0 a2
   k77 p4 p18 p20
  have k669:c 61 = 1 → c 40 ≠ 2 → c 4 = 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k145 hu a0
   let p1:=fun hu=>k636 p0 hu
   let p2:=fun hu=>k350 hu a0
   let p3:=nn (fun hu=>k77 hu p2 a1)
   let p4:=fun hu=>k399 hu p3
   k429 a2 p1 p4 a3
  have k670:c 4 ≠ 2 → c 1 ≠ 1 → c 29 ≠ 2 → c 57 ≠ 1 → c 27 ≠ 1 → c 24 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k668 a1 hu a6 a0 a3 a4 a5)
   let p1:=fun hu=>k254 p0 hu
   let p2:=nn (fun hu=>k63 hu p1 a2)
   let p3:=fun hu=>k210 p2 hu
   let p4:=fun hu=>k641 hu p3 a1 a6
   let p5:=fun hu=>k214 hu p0
   let p6:=nn (fun hu=>k10 hu p5 a0)
   let p7:=fun hu=>k669 hu p4 p6 a5
   let p8:=fun hu=>k588 hu
   let p9:=nn (fun hu=>k109 hu p7 p8)
   let p10:=fun hu=>k349 hu p9
   let p11:=nn (fun hu=>k77 p10 hu p4)
   let p12:=fun hu=>k113 hu p9
   let p13:=nn (fun hu=>k59 p12 a4 hu)
   let p14:=fun hu=>k227 hu p13
   let p15:=fun hu=>k329 p0 hu
   k640 p11 p14 p3 p15
  have k671:c 1 ≠ 1 → c 14 ≠ 2 → c 29 ≠ 2 → c 57 ≠ 1 → c 17 ≠ 1 → c 27 ≠ 1 → c 36 ≠ 0 → c 24 ≠ 2 → c 28 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k670 hu a0 a2 a3 a5 a7 a8)
   let p1:=fun hu=>k168 p0 hu
   let p2:=nn (fun hu=>k608 hu p1)
   let p3:=nn (fun hu=>k636 hu p2)
   let p4:=fun hu=>k145 p3 hu
   let p5:=fun hu=>k588 hu
   let p6:=nn (fun hu=>k109 hu p4 p5)
   let p7:=fun hu=>k349 hu p6
   let p8:=nn (fun hu=>k665 p0 hu a1 a6 a9)
   let p9:=fun hu=>k173 hu p8
   let p10:=nn (fun hu=>k63 hu p9 a2)
   let p11:=fun hu=>k210 p10 hu
   let p12:=fun hu=>k641 hu p11 a0 a8
   let p13:=nn (fun hu=>k77 p7 hu p12)
   let p14:=fun hu=>k394 p0 hu
   let p15:=fun hu=>k261 hu p8
   let p16:=fun hu=>k215 p0 hu
   let p17:=fun hu=>k637 hu p14 p16 p2 a1 a2 a6 a9
   let p18:=nn (fun hu=>k60 p17 hu a8)
   let p19:=fun hu=>k384 p18 hu
   let p20:=nn (fun hu=>k106 p11 p19 hu)
   let p21:=fun hu=>k165 hu p20
   k609 p13 p14 p15 a4 a5 p21 p16 a2
  have k672:c 8 ≠ 1 → c 39 ≠ 1 → c 15 ≠ 0 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k662 hu a0 a2 a1 a3)
   let p1:=fun hu=>k177 p0 hu
   let p2:=nn (fun hu=>k89 a3 p1 hu)
   let p3:=fun hu=>k316 hu p2
   let p4:=nn (fun hu=>k18 hu a0 p3)
   let p5:=fun hu=>k357 p4 hu
   let p6:=nn (fun hu=>k73 p5 a1 hu)
   let p7:=fun hu=>k327 hu p6
   let p8:=fun hu=>k273 hu p6
   let p9:=fun hu=>k279 hu p2
   let p10:=nn (fun hu=>k35 a2 hu p9)
   let p11:=fun hu=>k407 p10 hu
   let p12:=fun hu=>k321 p10 hu
   let p13:=fun hu=>k111 p10 hu
   let p14:=fun hu=>k243 p4 hu
   let p15:=nn (fun hu=>k585 p0 hu a0 a3)
   let p16:=fun hu=>k301 hu p15
   let p17:=fun hu=>k131 hu p15
   let p18:=nn (fun hu=>k671 hu p7 p8 p11 p12 p13 p14 p16 p17 a2)
   let p19:=fun hu=>k179 p18 hu
   let p20:=fun hu=>k5 hu p18
   let p21:=fun hu=>k429 hu p19 p20 p16
   let p22:=nn (fun hu=>k608 p19 hu)
   let p23:=fun hu=>k168 hu p22
   let p24:=nn (fun hu=>k10 p21 hu p23)
   let p25:=fun hu=>k214 p24 hu
   let p26:=fun hu=>k238 p18 hu
   let p27:=nn (fun hu=>k51 hu p26 p16)
   let p28:=fun hu=>k201 p27 hu
   let p29:=fun hu=>k186 p0 hu
   let p30:=nn (fun hu=>k55 p28 p29 hu)
   let p31:=fun hu=>k362 hu p30
   let p32:=fun hu=>k431 hu p25 p28 p31
   let p33:=fun hu=>k276 hu p22
   let p34:=fun hu=>k6 p18 hu
   let p35:=nn (fun hu=>k647 p25 p33 p34 p23 p7 p8 p14 p15 hu p28 a1 a2)
   let p36:=fun hu=>k39 p35 hu
   let p37:=nn (fun hu=>k443 p0 p28 p36 hu)
   let p38:=fun hu=>k341 p37 hu
   let p39:=nn (fun hu=>k95 p32 p38 hu)
   let p40:=fun hu=>k251 p18 hu
   let p41:=nn (fun hu=>k60 hu p40 p17)
   let p42:=fun hu=>k383 p41 hu
   let p43:=fun hu=>k221 hu p30
   let p44:=nn (fun hu=>k20 hu p25 p43)
   let p45:=fun hu=>k253 p44 hu
   let p46:=nn (fun hu=>k63 p45 hu p8)
   let p47:=fun hu=>k211 p46 hu
   let p48:=nn (fun hu=>k106 p42 p47 hu)
   k165 p39 p48
  have k673:c 20 = 1 → c 54 ≠ 2 → c 9 ≠ 1 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k47 a0 hu
   let p1:=fun hu=>k431 hu a2 a3 p0
   let p2:=fun hu=>k341 a0 hu
   k95 p1 p2 a1
  have k674:c 16 ≠ 2 → c 20 ≠ 1 → c 25 ≠ 0 → c 16 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k38 hu a3 a0)
   let p1:=fun hu=>k204 hu p0
   let p2:=fun hu=>k443 hu a2 a0 a1
   k15 p1 p2 a4
  have k675:c 60 = 2 → c 9 ≠ 1 → c 25 ≠ 0 → c 40 ≠ 1 → c 57 ≠ 1 → c 16 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k162 hu a0
   let p1:=nn (fun hu=>k77 hu a3 p0)
   let p2:=fun hu=>k332 hu p1
   let p3:=fun hu=>k165 hu a0
   let p4:=fun hu=>k673 hu p3 a1 a2
   let p5:=nn (fun hu=>k674 hu p4 a2 a5 a6)
   let p6:=fun hu=>k313 p5 hu
   let p7:=fun hu=>k431 hu a1 a2 p6
   let p8:=nn (fun hu=>k95 p7 hu p3)
   let p9:=fun hu=>k143 hu p8
   let p10:=nn (fun hu=>k26 p2 p9 hu)
   let p11:=nn (fun hu=>k44 hu p4 p6)
   let p12:=fun hu=>k285 p11 hu
   let p13:=nn (fun hu=>k102 p12 a4 hu)
   k137 p10 p13
  have k676:c 28 = 0 → c 1 = 1 → c 57 ≠ 1 → c 16 ≠ 1 → c 7 ≠ 2 → c 58 ≠ 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k383 a0 hu
   let p1:=fun hu=>k179 a1 hu
   let p2:=fun hu=>k5 hu a1
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k104 p3 a5 hu)
   let p5:=fun hu=>k301 hu p4
   let p6:=fun hu=>k429 hu p1 p2 p5
   let p7:=nn (fun hu=>k608 p1 hu)
   let p8:=fun hu=>k168 hu p7
   let p9:=nn (fun hu=>k10 p6 hu p8)
   let p10:=fun hu=>k214 p9 hu
   let p11:=fun hu=>k238 a1 hu
   let p12:=nn (fun hu=>k51 hu p11 p5)
   let p13:=fun hu=>k201 p12 hu
   let p14:=fun hu=>k400 a1 hu
   let p15:=fun hu=>k675 hu p10 p13 p14 a2 a3 a4
   let p16:=nn (fun hu=>k106 p0 hu p15)
   let p17:=fun hu=>k164 hu p16
   let p18:=fun hu=>k211 hu p16
   let p19:=fun hu=>k288 a0 hu
   let p20:=nn (fun hu=>k73 p19 a6 hu)
   let p21:=fun hu=>k273 hu p20
   let p22:=nn (fun hu=>k63 hu p18 p21)
   let p23:=fun hu=>k253 hu p22
   let p24:=nn (fun hu=>k20 p23 p10 hu)
   let p25:=fun hu=>k330 p24 hu
   let p26:=nn (fun hu=>k95 hu p17 p25)
   let p27:=fun hu=>k673 hu p25 p10 p13
   let p28:=nn (fun hu=>k674 hu p27 p13 a3 a4)
   let p29:=fun hu=>k313 p28 hu
   k431 p26 p10 p13 p29
  have k677:c 56 = 1 → c 14 ≠ 0 → c 0 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k261 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a2)
   let p2:=fun hu=>k352 p1 hu
   let p3:=fun hu=>k257 hu a0
   let p4:=nn (fun hu=>k31 a1 p3 hu)
   let p5:=fun hu=>k134 p4 hu
   k41 p2 a3 p5
  have k678:c 9 = 2 → c 20 ≠ 0 → c 29 ≠ 0 → c 60 ≠ 2 → c 40 ≠ 1 → c 57 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k330 a0 hu
   let p1:=fun hu=>k667 hu p0 a1 a5
   let p2:=fun hu=>k596 hu p0 p1 a4
   let p3:=fun hu=>k255 a0 hu
   let p4:=nn (fun hu=>k63 a2 hu p3)
   let p5:=fun hu=>k211 p4 hu
   k106 p2 p5 a3
  have k679:c 1 = 1 → c 57 ≠ 1 → c 18 ≠ 1 → c 16 ≠ 1 → c 7 ≠ 2 → c 58 ≠ 1 → c 8 ≠ 2 → c 39 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k676 hu a0 a1 a3 a4 a5 a7
   let p1:=fun hu=>k251 a0 hu
   let p2:=nn (fun hu=>k60 p0 p1 hu)
   let p3:=fun hu=>k131 p2 hu
   let p4:=nn (fun hu=>k104 hu a5 p3)
   let p5:=nn (fun hu=>k544 p4 a6 a8 hu)
   let p6:=fun hu=>k186 p5 hu
   let p7:=fun hu=>k299 hu p4
   let p8:=fun hu=>k238 a0 hu
   let p9:=nn (fun hu=>k51 p7 p8 hu)
   let p10:=fun hu=>k203 p9 hu
   let p11:=nn (fun hu=>k55 hu p6 p10)
   let p12:=fun hu=>k219 hu p11
   let p13:=fun hu=>k360 hu p11
   let p14:=fun hu=>k290 p2 hu
   let p15:=nn (fun hu=>k73 hu a7 p14)
   let p16:=fun hu=>k271 hu p15
   let p17:=fun hu=>k385 p2 hu
   let p18:=fun hu=>k400 a0 hu
   let p19:=fun hu=>k678 hu p13 p16 p17 p18 a1
   let p20:=nn (fun hu=>k20 p12 hu p19)
   let p21:=fun hu=>k214 hu p20
   let p22:=fun hu=>k179 a0 hu
   let p23:=nn (fun hu=>k608 p22 hu)
   let p24:=fun hu=>k168 hu p23
   let p25:=nn (fun hu=>k10 hu p21 p24)
   let p26:=fun hu=>k392 p25 hu
   let p27:=fun hu=>k325 hu p15
   let p28:=fun hu=>k276 hu p23
   let p29:=fun hu=>k677 hu p27 p28 a2
   let p30:=fun hu=>k254 p20 hu
   let p31:=nn (fun hu=>k63 p16 p30 hu)
   let p32:=fun hu=>k174 p31 hu
   k99 p26 p29 p32
  have k680:c 50 = 2 → c 56 ≠ 2 → c 4 ≠ 1 → c 14 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k168 hu a0
   let p1:=nn (fun hu=>k10 hu a2 p0)
   let p2:=fun hu=>k276 hu a0
   let p3:=fun hu=>k677 hu a3 p2 a4
   let p4:=nn (fun hu=>k99 hu p3 a1)
   k392 p1 p4
  have k681:c 9 = 1 → c 39 = 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k271 hu a1
   let p1:=fun hu=>k254 a0 hu
   let p2:=nn (fun hu=>k63 p0 p1 hu)
   let p3:=fun hu=>k174 p2 hu
   let p4:=fun hu=>k214 hu a0
   let p5:=fun hu=>k325 hu a1
   let p6:=fun hu=>k364 a2 hu
   let p7:=fun hu=>k680 hu p3 p4 p5 p6
   let p8:=nn (fun hu=>k608 hu p7)
   let p9:=fun hu=>k275 hu p8
   let p10:=nn (fun hu=>k636 hu p8)
   let p11:=fun hu=>k145 p10 hu
   let p12:=fun hu=>k588 hu
   let p13:=nn (fun hu=>k109 hu p11 p12)
   let p14:=fun hu=>k409 hu p13
   let p15:=fun hu=>k321 a2 hu
   let p16:=nn (fun hu=>k40 p14 p15 hu)
   let p17:=fun hu=>k319 hu p16
   let p18:=nn (fun hu=>k2 hu p9 p17)
   let p19:=fun hu=>k677 hu p5 p17 p6
   let p20:=nn (fun hu=>k99 hu p19 p3)
   k260 p18 p20
  have k682:c 50 = 1 → c 56 ≠ 2 → c 14 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k275 hu a0
   let p1:=nn (fun hu=>k636 hu a0)
   let p2:=fun hu=>k145 p1 hu
   let p3:=fun hu=>k588 hu
   let p4:=nn (fun hu=>k109 hu p2 p3)
   let p5:=fun hu=>k409 hu p4
   let p6:=fun hu=>k321 a3 hu
   let p7:=nn (fun hu=>k40 p5 p6 hu)
   let p8:=fun hu=>k319 hu p7
   let p9:=nn (fun hu=>k2 hu p0 p8)
   let p10:=fun hu=>k364 a3 hu
   let p11:=fun hu=>k677 hu a2 p8 p10
   let p12:=nn (fun hu=>k99 hu p11 a1)
   k260 p9 p12
  have k683:c 61 = 0 → c 9 = 2 → c 20 ≠ 0 → c 29 ≠ 0 → c 1 ≠ 1 → c 57 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k330 a1 hu
   let p1:=fun hu=>k667 hu p0 a2 a5
   let p2:=nn (fun hu=>k664 a0 p1 p0 a4 a6 hu)
   let p3:=fun hu=>k385 p2 hu
   let p4:=fun hu=>k113 hu a0
   let p5:=nn (fun hu=>k59 p4 a6 hu)
   let p6:=fun hu=>k227 hu p5
   let p7:=nn (fun hu=>k26 p1 hu p6)
   let p8:=fun hu=>k333 p7 hu
   k678 a1 a2 a3 p3 p8 a5
  have k684:c 25 = 0 → c 40 ≠ 0 → c 9 ≠ 1 → c 29 ≠ 0 → c 1 ≠ 1 → c 57 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k219 hu a0
   let p1:=nn (fun hu=>k20 p0 a2 hu)
   let p2:=fun hu=>k360 hu a0
   let p3:=fun hu=>k683 hu p1 p2 a3 a4 a5 a6
   let p4:=fun hu=>k588 hu
   let p5:=nn (fun hu=>k109 p3 hu p4)
   let p6:=fun hu=>k350 hu p5
   let p7:=nn (fun hu=>k77 a1 p6 hu)
   let p8:=nn (fun hu=>k678 p1 p2 a3 hu p6 a5)
   k162 p7 p8
  have k685:c 50 = 2 → c 9 ≠ 1 → c 29 ≠ 0 → c 1 ≠ 1 → c 57 ≠ 1 → c 27 ≠ 1 → c 58 ≠ 1 → c 8 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k180 hu a0
   let p1:=nn (fun hu=>k4 hu a3 p0)
   let p2:=fun hu=>k237 p1 hu
   let p3:=fun hu=>k399 p1 hu
   let p4:=fun hu=>k684 hu p3 a1 a2 a3 a4 a5
   let p5:=fun hu=>k168 hu a0
   let p6:=fun hu=>k427 hu p4 a1 p5
   let p7:=nn (fun hu=>k51 p2 p6 hu)
   let p8:=fun hu=>k301 p7 hu
   let p9:=nn (fun hu=>k104 hu a6 p8)
   let p10:=fun hu=>k203 p7 hu
   let p11:=nn (fun hu=>k55 p4 hu p10)
   let p12:=fun hu=>k186 hu p11
   k544 p9 a7 a8 p12
  have k686:c 39 = 0 → c 1 ≠ 1 → c 15 = 1 → c 58 ≠ 1 → c 8 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k681 hu a0 a2
   let p1:=fun hu=>k271 hu a0
   let p2:=fun hu=>k407 a2 hu
   let p3:=fun hu=>k111 a2 hu
   let p4:=fun hu=>k685 hu p0 p1 a1 p2 p3 a3 a4 a5
   let p5:=nn (fun hu=>k608 hu p4)
   let p6:=nn (fun hu=>k636 hu p5)
   let p7:=fun hu=>k145 p6 hu
   let p8:=fun hu=>k588 hu
   let p9:=nn (fun hu=>k109 hu p7 p8)
   let p10:=fun hu=>k349 hu p9
   let p11:=fun hu=>k684 hu p10 p0 p1 a1 p2 p3
   let p12:=fun hu=>k167 hu p5
   let p13:=fun hu=>k325 hu a0
   let p14:=nn (fun hu=>k682 p5 hu p13 a2)
   let p15:=fun hu=>k394 hu p14
   let p16:=nn (fun hu=>k10 hu p12 p15)
   let p17:=fun hu=>k213 p16 hu
   let p18:=nn (fun hu=>k20 p17 p0 hu)
   let p19:=fun hu=>k221 p18 hu
   let p20:=nn (fun hu=>k55 p11 hu p19)
   let p21:=fun hu=>k186 hu p20
   let p22:=fun hu=>k544 hu a4 a5 p21
   let p23:=nn (fun hu=>k643 p17 p0 p12 hu p11)
   let p24:=fun hu=>k301 p23 hu
   k104 p22 a3 p24
  have k687:c 24 = 2 → c 25 ≠ 0 → c 8 = 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k338 a2 hu
   let p1:=fun hu=>k301 a0 hu
   let p2:=nn (fun hu=>k104 hu p0 p1)
   let p3:=fun hu=>k19 a2 hu
   let p4:=fun hu=>k203 a0 hu
   let p5:=nn (fun hu=>k55 a1 hu p4)
   let p6:=fun hu=>k186 hu p5
   k544 p2 p3 a3 p6
  have k688:c 24 ≠ 2 → c 9 ≠ 1 → c 14 ≠ 2 → c 28 ≠ 2 → c 29 ≠ 2 → c 1 ≠ 1 → c 15 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k407 a6 hu
   let p1:=fun hu=>k111 a6 hu
   let p2:=nn (fun hu=>k668 a5 a1 a3 hu p0 p1 a0)
   let p3:=fun hu=>k168 p2 hu
   let p4:=nn (fun hu=>k608 hu p3)
   let p5:=fun hu=>k394 p2 hu
   let p6:=fun hu=>k321 a6 hu
   let p7:=nn (fun hu=>k671 a5 a2 a4 p0 p6 p1 hu a0 a3 a7)
   let p8:=fun hu=>k380 hu p7
   k682 p4 p5 p8 a6
  have k689:c 9 ≠ 1 → c 39 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k672 hu a1 a3 a2)
   let p1:=fun hu=>k315 p0 hu
   let p2:=nn (fun hu=>k89 a2 p1 hu)
   let p3:=fun hu=>k279 hu p2
   let p4:=nn (fun hu=>k35 a3 hu p3)
   let p5:=fun hu=>k407 p4 hu
   let p6:=fun hu=>k364 p4 hu
   let p7:=fun hu=>k248 p4 hu
   let p8:=fun hu=>k178 hu p2
   let p9:=fun hu=>k338 p0 hu
   let p10:=fun hu=>k19 p0 hu
   let p11:=fun hu=>k679 hu p5 p6 p7 p8 p9 p10 a1 a2
   let p12:=fun hu=>k686 hu p11 p4 p9 p10 a2
   let p13:=nn (fun hu=>k73 p12 a1 hu)
   let p14:=fun hu=>k327 hu p13
   let p15:=fun hu=>k290 hu p13
   let p16:=fun hu=>k273 hu p13
   let p17:=nn (fun hu=>k688 hu a0 p14 p15 p16 p11 p4 a3)
   let p18:=nn (fun hu=>k687 p17 hu p0 a2)
   let p19:=fun hu=>k219 hu p18
   let p20:=nn (fun hu=>k20 p19 a0 hu)
   let p21:=fun hu=>k330 p20 hu
   let p22:=fun hu=>k360 hu p18
   let p23:=fun hu=>k667 hu p21 p22 p5
   let p24:=fun hu=>k111 p4 hu
   let p25:=fun hu=>k664 hu p23 p21 p11 p24 p15
   let p26:=fun hu=>k239 hu p17
   let p27:=nn (fun hu=>k4 hu p11 p26)
   let p28:=fun hu=>k399 p27 hu
   let p29:=nn (fun hu=>k684 p18 p28 a0 hu p11 p5 p24)
   let p30:=fun hu=>k210 p29 hu
   let p31:=fun hu=>k641 hu p30 p11 p15
   let p32:=nn (fun hu=>k77 p28 hu p31)
   let p33:=fun hu=>k350 p32 hu
   let p34:=fun hu=>k588 hu
   k109 p25 p33 p34
  have k690:c 61 = 1 → c 40 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k350 hu a0
   let p1:=nn (fun hu=>k77 hu p0 a1)
   let p2:=fun hu=>k399 hu p1
   let p3:=nn (fun hu=>k4 p2 a2 hu)
   let p4:=fun hu=>k145 hu a0
   let p5:=fun hu=>k636 p4 hu
   let p6:=nn (fun hu=>k608 p5 hu)
   k180 p3 p6
  have k691:c 39 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k689 hu a0 a1 a2)
   let p1:=fun hu=>k254 p0 hu
   let p2:=nn (fun hu=>k672 hu a0 a2 a1)
   let p3:=fun hu=>k315 p2 hu
   let p4:=nn (fun hu=>k89 a1 p3 hu)
   let p5:=fun hu=>k279 hu p4
   let p6:=nn (fun hu=>k35 a2 hu p5)
   let p7:=fun hu=>k681 p0 hu p6
   let p8:=nn (fun hu=>k73 p7 a0 hu)
   let p9:=fun hu=>k273 hu p8
   let p10:=nn (fun hu=>k63 hu p1 p9)
   let p11:=fun hu=>k210 p10 hu
   let p12:=fun hu=>k407 p6 hu
   let p13:=fun hu=>k364 p6 hu
   let p14:=fun hu=>k248 p6 hu
   let p15:=fun hu=>k178 hu p4
   let p16:=fun hu=>k338 p2 hu
   let p17:=fun hu=>k19 p2 hu
   let p18:=fun hu=>k679 hu p12 p13 p14 p15 p16 p17 a0 a1
   let p19:=fun hu=>k290 hu p8
   let p20:=fun hu=>k641 hu p11 p18 p19
   let p21:=fun hu=>k690 hu p20 p18
   let p22:=fun hu=>k588 hu
   let p23:=nn (fun hu=>k109 hu p21 p22)
   let p24:=fun hu=>k349 hu p23
   let p25:=nn (fun hu=>k77 p24 hu p20)
   let p26:=fun hu=>k113 hu p23
   let p27:=fun hu=>k111 p6 hu
   let p28:=nn (fun hu=>k59 p26 p27 hu)
   let p29:=fun hu=>k227 hu p28
   let p30:=fun hu=>k329 p0 hu
   k640 p25 p29 p11 p30
  have k692:c 54 ≠ 1 → c 9 ≠ 0 → c 56 ≠ 0 → c 28 = 0 → c 28 ≠ 2 → c 1 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k383 a3 hu
   let p1:=fun hu=>k641 hu p0 a5 a4
   let p2:=fun hu=>k690 hu p1 a5
   let p3:=fun hu=>k588 hu
   let p4:=nn (fun hu=>k109 hu p2 p3)
   let p5:=fun hu=>k349 hu p4
   let p6:=nn (fun hu=>k77 p5 hu p1)
   let p7:=nn (fun hu=>k640 p6 hu p0 a0)
   let p8:=fun hu=>k28 hu p7
   let p9:=fun hu=>k144 p7 hu
   let p10:=nn (fun hu=>k664 p4 p8 p9 a5 hu a4)
   let p11:=fun hu=>k111 hu p10
   let p12:=nn (fun hu=>k35 a6 p11 hu)
   let p13:=fun hu=>k322 p12 hu
   let p14:=fun hu=>k137 p7 hu
   let p15:=fun hu=>k365 p12 hu
   let p16:=fun hu=>k279 p12 hu
   let p17:=fun hu=>k249 p12 hu
   let p18:=fun hu=>k183 p12 hu
   let p19:=fun hu=>k250 hu a3
   let p20:=nn (fun hu=>k4 p19 a5 hu)
   let p21:=fun hu=>k180 p20 hu
   let p22:=nn (fun hu=>k608 hu p21)
   let p23:=fun hu=>k275 hu p22
   let p24:=fun hu=>k167 hu p22
   let p25:=fun hu=>k161 p6 hu
   let p26:=nn (fun hu=>k106 p0 p25 hu)
   k484 a3 a1 p13 p14 p15 p16 p17 p18 p23 a5 p24 p26
  have k693:c 28 ≠ 2 → c 57 ≠ 1 → c 1 ≠ 1 → c 39 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k272 hu a3
   let p1:=fun hu=>k289 hu a3
   let p2:=nn (fun hu=>k60 hu p1 a0)
   let p3:=fun hu=>k383 p2 hu
   let p4:=fun hu=>k641 hu p3 a2 a0
   let p5:=fun hu=>k690 hu p4 a2
   let p6:=fun hu=>k588 hu
   let p7:=nn (fun hu=>k109 hu p5 p6)
   let p8:=fun hu=>k349 hu p7
   let p9:=nn (fun hu=>k77 p8 hu p4)
   let p10:=fun hu=>k161 p9 hu
   let p11:=nn (fun hu=>k106 p3 p10 hu)
   let p12:=fun hu=>k212 hu p11
   let p13:=nn (fun hu=>k63 hu p0 p12)
   let p14:=fun hu=>k253 hu p13
   let p15:=fun hu=>k172 p13 hu
   let p16:=nn (fun hu=>k692 hu p14 p15 p2 a0 a2 a4)
   let p17:=fun hu=>k329 hu p16
   let p18:=fun hu=>k250 hu p2
   let p19:=nn (fun hu=>k4 p18 a2 hu)
   let p20:=fun hu=>k180 p19 hu
   let p21:=nn (fun hu=>k608 hu p20)
   let p22:=fun hu=>k167 hu p21
   let p23:=fun hu=>k239 p19 hu
   let p24:=nn (fun hu=>k643 p14 p17 p22 p23 hu)
   let p25:=fun hu=>k57 p24 hu
   let p26:=fun hu=>k537 hu p2 p14 p21
   let p27:=fun hu=>k326 hu a3
   let p28:=fun hu=>k533 p25 p26 p27 hu p2 p23 p12 p14 p21
   let p29:=nn (fun hu=>k35 a4 hu p28)
   let p30:=fun hu=>k360 hu p24
   let p31:=nn (fun hu=>k663 p2 p30 a2 a1 hu a0)
   k111 p29 p31
  have k694:c 9 ≠ 1 → c 29 ≠ 0 → c 17 ≠ 0 → c 28 = 2 → c 1 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k61 hu a3
   let p1:=fun hu=>k131 a3 hu
   let p2:=nn (fun hu=>k689 a0 hu a5 a6)
   let p3:=fun hu=>k358 hu p2
   let p4:=fun hu=>k585 hu p1 p3 a5
   let p5:=fun hu=>k653 hu p0 a4 a0 p1 p4
   let p6:=fun hu=>k600 hu a0 p5 a1
   let p7:=fun hu=>k272 hu p2
   let p8:=nn (fun hu=>k63 a1 p7 hu)
   let p9:=fun hu=>k255 hu p8
   let p10:=nn (fun hu=>k20 hu a0 p9)
   let p11:=fun hu=>k213 hu p10
   let p12:=nn (fun hu=>k10 p11 hu p5)
   let p13:=fun hu=>k167 p12 hu
   let p14:=nn (fun hu=>k608 p13 hu)
   let p15:=fun hu=>k276 hu p14
   let p16:=fun hu=>k174 p8 hu
   let p17:=nn (fun hu=>k99 hu p6 p16)
   let p18:=fun hu=>k256 hu p17
   let p19:=fun hu=>k326 hu p2
   let p20:=nn (fun hu=>k31 p18 p19 hu)
   let p21:=fun hu=>k134 p20 hu
   let p22:=nn (fun hu=>k595 hu p6 p15 p21 p18)
   let p23:=fun hu=>k318 p22 hu
   let p24:=nn (fun hu=>k40 a2 p23 hu)
   let p25:=fun hu=>k322 hu p24
   let p26:=nn (fun hu=>k35 a6 hu p25)
   let p27:=fun hu=>k182 p26 hu
   let p28:=fun hu=>k382 p20 hu
   let p29:=nn (fun hu=>k70 hu p27 p28)
   let p30:=fun hu=>k243 hu p29
   let p31:=fun hu=>k278 p26 hu
   let p32:=nn (fun hu=>k89 a5 p31 hu)
   let p33:=fun hu=>k316 hu p32
   k18 p30 p3 p33
  have k695:c 40 = 1 → c 17 ≠ 0 → c 57 ≠ 1 → c 1 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k691 hu a4 a5)
   let p1:=nn (fun hu=>k693 hu a2 a3 p0 a5)
   let p2:=fun hu=>k131 p1 hu
   let p3:=fun hu=>k358 hu p0
   let p4:=fun hu=>k585 hu p2 p3 a4
   let p5:=fun hu=>k161 a0 hu
   let p6:=fun hu=>k385 p1 hu
   let p7:=nn (fun hu=>k106 hu p5 p6)
   let p8:=fun hu=>k210 hu p7
   let p9:=nn (fun hu=>k694 hu p8 a1 p1 a3 a4 a5)
   let p10:=fun hu=>k329 p9 hu
   let p11:=fun hu=>k79 a0 hu
   let p12:=nn (fun hu=>k541 p7 p10 hu p11)
   let p13:=fun hu=>k135 p12 hu
   let p14:=nn (fun hu=>k102 p13 a2 hu)
   let p15:=fun hu=>k408 hu p14
   let p16:=nn (fun hu=>k35 a5 hu p15)
   let p17:=fun hu=>k278 p16 hu
   let p18:=nn (fun hu=>k89 a4 p17 hu)
   let p19:=fun hu=>k178 hu p18
   let p20:=nn (fun hu=>k15 hu p4 p19)
   let p21:=fun hu=>k185 p20 hu
   let p22:=fun hu=>k220 p9 hu
   let p23:=fun hu=>k316 hu p18
   let p24:=fun hu=>k76 p0 hu
   let p25:=fun hu=>k61 hu p1
   let p26:=nn (fun hu=>k547 p23 p24 a4 p3 hu p25 p4)
   let p27:=nn (fun hu=>k560 p26 hu p25 a3)
   let p28:=fun hu=>k203 p27 hu
   k55 p21 p22 p28
  have k696:c 49 = 2 → c 25 ≠ 1 → c 28 = 2 → c 1 ≠ 1 → c 8 ≠ 1 → c 39 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k316 hu a0
   let p1:=fun hu=>k61 hu a2
   let p2:=fun hu=>k131 a2 hu
   let p3:=fun hu=>k585 hu p2 a4 a6
   let p4:=nn (fun hu=>k547 p0 a5 a6 a4 hu p1 p3)
   let p5:=nn (fun hu=>k560 p4 hu p1 a3)
   let p6:=fun hu=>k178 hu a0
   let p7:=nn (fun hu=>k15 hu p3 p6)
   let p8:=fun hu=>k185 p7 hu
   let p9:=nn (fun hu=>k55 p8 a1 hu)
   k203 p5 p9
  have k697:c 15 = 2 → c 11 ≠ 2 → c 27 ≠ 0 → c 57 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k408 a0 hu
   let p1:=nn (fun hu=>k102 hu a3 p0)
   let p2:=fun hu=>k135 hu p1
   let p3:=fun hu=>k112 a0 hu
   let p4:=nn (fun hu=>k59 a2 hu p3)
   let p5:=fun hu=>k226 hu p4
   k26 p2 p5 a1
  have k698:c 61 = 0 → c 57 ≠ 1 → c 1 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k349 hu a0
   let p1:=fun hu=>k409 hu a0
   let p2:=fun hu=>k695 hu p1 a1 a2 a3 a4
   let p3:=nn (fun hu=>k77 p0 p2 hu)
   let p4:=fun hu=>k334 hu p3
   let p5:=fun hu=>k113 hu a0
   let p6:=fun hu=>k697 hu p4 p5 a1
   let p7:=nn (fun hu=>k35 a4 hu p6)
   let p8:=fun hu=>k278 p7 hu
   let p9:=nn (fun hu=>k89 a3 p8 hu)
   let p10:=nn (fun hu=>k691 hu a3 a4)
   let p11:=nn (fun hu=>k693 hu a1 a2 p10 a4)
   let p12:=fun hu=>k358 hu p10
   let p13:=fun hu=>k76 p10 hu
   let p14:=nn (fun hu=>k696 p9 hu p11 a2 p12 p13 a3)
   let p15:=fun hu=>k220 hu p14
   let p16:=fun hu=>k56 hu p14
   let p17:=fun hu=>k361 hu p14
   let p18:=fun hu=>k248 p7 hu
   let p19:=fun hu=>k178 hu p9
   let p20:=nn (fun hu=>k674 hu p17 p16 p18 p19)
   let p21:=fun hu=>k313 p20 hu
   let p22:=fun hu=>k431 hu p15 p16 p21
   let p23:=nn (fun hu=>k694 p15 hu p1 p11 a2 a3 a4)
   let p24:=fun hu=>k210 p23 hu
   let p25:=fun hu=>k162 p3 hu
   let p26:=nn (fun hu=>k106 p24 hu p25)
   let p27:=fun hu=>k164 hu p26
   let p28:=fun hu=>k253 hu p23
   let p29:=nn (fun hu=>k20 p28 p15 hu)
   let p30:=fun hu=>k330 p29 hu
   k95 p22 p27 p30
  have k699:c 29 ≠ 0 → c 56 ≠ 0 → c 9 ≠ 1 → c 4 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k600 hu a2 a3 a0
   let p1:=nn (fun hu=>k63 a0 a4 hu)
   let p2:=fun hu=>k174 p1 hu
   k99 a1 p0 p2
  have k700:c 15 = 1 → c 4 ≠ 2 → c 28 = 2 → c 1 ≠ 1 → c 8 ≠ 1 → c 14 ≠ 1 → c 29 ≠ 1 → c 39 ≠ 2 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=nn (fun hu=>k89 a8 p0 hu)
   let p2:=nn (fun hu=>k696 p1 hu a2 a3 a4 a7 a8)
   let p3:=fun hu=>k220 hu p2
   let p4:=fun hu=>k56 hu p2
   let p5:=fun hu=>k361 hu p2
   let p6:=fun hu=>k248 a0 hu
   let p7:=fun hu=>k178 hu p1
   let p8:=nn (fun hu=>k674 hu p5 p4 p6 p7)
   let p9:=fun hu=>k313 p8 hu
   let p10:=fun hu=>k431 hu p3 p4 p9
   let p11:=fun hu=>k316 hu p1
   let p12:=nn (fun hu=>k18 hu a4 p11)
   let p13:=fun hu=>k243 p12 hu
   let p14:=fun hu=>k182 a0 hu
   let p15:=nn (fun hu=>k70 p13 p14 hu)
   let p16:=fun hu=>k382 hu p15
   let p17:=nn (fun hu=>k31 hu a5 p16)
   let p18:=fun hu=>k256 p17 hu
   let p19:=nn (fun hu=>k699 hu p18 p3 a1 a6)
   let p20:=fun hu=>k210 p19 hu
   let p21:=fun hu=>k385 a2 hu
   let p22:=nn (fun hu=>k106 p20 hu p21)
   let p23:=fun hu=>k164 hu p22
   let p24:=fun hu=>k253 hu p19
   let p25:=nn (fun hu=>k20 p24 p3 hu)
   let p26:=fun hu=>k330 p25 hu
   k95 p10 p23 p26
  have k701:c 57 ≠ 1 → c 1 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k698 hu a0 a1 a2 a3
   let p1:=fun hu=>k588 hu
   let p2:=nn (fun hu=>k109 p0 hu p1)
   let p3:=fun hu=>k145 hu p2
   let p4:=fun hu=>k636 p3 hu
   let p5:=nn (fun hu=>k608 p4 hu)
   let p6:=fun hu=>k410 hu p2
   let p7:=fun hu=>k168 hu p5
   let p8:=nn (fun hu=>k691 hu a2 a3)
   let p9:=nn (fun hu=>k693 hu a0 a1 p8 a3)
   let p10:=fun hu=>k358 hu p8
   let p11:=fun hu=>k326 hu p8
   let p12:=fun hu=>k272 hu p8
   let p13:=fun hu=>k76 p8 hu
   let p14:=fun hu=>k700 hu p7 p9 a1 p10 p11 p12 p13 a2
   let p15:=nn (fun hu=>k35 a3 p14 hu)
   let p16:=fun hu=>k322 p15 hu
   let p17:=nn (fun hu=>k40 hu p6 p16)
   let p18:=fun hu=>k317 hu p17
   let p19:=fun hu=>k276 hu p5
   let p20:=nn (fun hu=>k2 p18 hu p19)
   let p21:=fun hu=>k353 p20 hu
   let p22:=fun hu=>k365 p15 hu
   let p23:=nn (fun hu=>k41 hu p21 p22)
   let p24:=fun hu=>k132 hu p23
   let p25:=nn (fun hu=>k31 p24 p11 hu)
   let p26:=fun hu=>k258 p25 hu
   let p27:=nn (fun hu=>k680 p5 p26 hu p24 p21)
   let p28:=fun hu=>k214 p27 hu
   let p29:=fun hu=>k408 p15 hu
   let p30:=nn (fun hu=>k102 hu a0 p29)
   let p31:=fun hu=>k285 hu p30
   let p32:=fun hu=>k261 p20 hu
   let p33:=nn (fun hu=>k99 hu p32 p26)
   let p34:=fun hu=>k172 hu p33
   let p35:=fun hu=>k385 p9 hu
   let p36:=fun hu=>k350 hu p2
   let p37:=fun hu=>k678 hu p31 p34 p35 p36 a0
   let p38:=nn (fun hu=>k20 hu p28 p37)
   let p39:=nn (fun hu=>k690 p2 hu a1)
   let p40:=fun hu=>k78 hu p39
   let p41:=fun hu=>k114 hu p2
   let p42:=fun hu=>k684 hu p40 p28 p34 a1 a0 p41
   let p43:=fun hu=>k131 p9 hu
   let p44:=fun hu=>k585 hu p43 p10 a2
   let p45:=fun hu=>k249 p15 hu
   let p46:=fun hu=>k535 hu p44 p31 p45
   let p47:=nn (fun hu=>k55 p42 hu p46)
   let p48:=fun hu=>k361 hu p47
   let p49:=fun hu=>k112 p15 hu
   k601 p38 p32 p7 p48 p29 p22 p16 p49 p35 p24
  have k702:c 1 = 2 → c 54 ≠ 0 → c 60 ≠ 2 → c 57 = 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k252 a0 hu
   let p1:=nn (fun hu=>k60 hu a4 p0)
   let p2:=fun hu=>k103 a3 hu
   let p3:=fun hu=>k286 hu a3
   let p4:=fun hu=>k401 a0 hu
   let p5:=fun hu=>k568 hu p2 p3 a1 p4
   let p6:=nn (fun hu=>k106 hu p5 a2)
   k383 p1 p6
  have k703:c 29 ≠ 0 → c 24 ≠ 1 → c 9 ≠ 1 → c 18 ≠ 2 → c 17 ≠ 2 → c 27 ≠ 2 → c 57 = 1 → c 1 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k272 hu a8
   let p1:=nn (fun hu=>k63 a0 p0 hu)
   let p2:=fun hu=>k255 hu p1
   let p3:=nn (fun hu=>k20 hu a2 p2)
   let p4:=fun hu=>k328 p3 hu
   let p5:=fun hu=>k212 p1 hu
   let p6:=fun hu=>k289 hu a8
   let p7:=fun hu=>k702 hu p4 p5 a6 p6
   let p8:=nn (fun hu=>k4 hu a7 p7)
   let p9:=fun hu=>k237 p8 hu
   let p10:=nn (fun hu=>k51 p9 a1 hu)
   let p11:=fun hu=>k414 hu p10
   let p12:=fun hu=>k600 hu a2 p11 a0
   let p13:=fun hu=>k286 hu a6
   let p14:=fun hu=>k103 a6 hu
   let p15:=nn (fun hu=>k601 p3 p12 p11 p13 p14 a3 a4 a5 p5 hu)
   let p16:=nn (fun hu=>k699 a0 hu a2 p11 p0)
   k256 p15 p16
  have k704:c 60 = 1 → c 54 ≠ 2 → c 11 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k164 hu a0
   let p2:=nn (fun hu=>k95 hu p1 a1)
   let p3:=fun hu=>k142 hu p2
   let p4:=nn (fun hu=>k26 p3 a2 hu)
   let p5:=fun hu=>k334 p4 hu
   let p6:=nn (fun hu=>k77 hu p0 p5)
   let p7:=fun hu=>k690 hu p5 a3
   let p8:=fun hu=>k574 a0 hu
   let p9:=nn (fun hu=>k109 hu p7 p8)
   k349 p6 p9
  have k705:c 61 ≠ 0 → c 61 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k109 a0 a1 hu)
   k588 p0
  have k706:c 60 = 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 49 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 57 ≠ 2 → c 1 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k289 hu a8
   let p1:=fun hu=>k385 hu a0
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k272 hu a8
   let p4:=fun hu=>k212 hu a0
   let p5:=nn (fun hu=>k63 hu p3 p4)
   let p6:=fun hu=>k253 hu p5
   let p7:=fun hu=>k162 hu a0
   let p8:=fun hu=>k690 hu p7 a7
   let p9:=nn (fun hu=>k705 hu p8)
   let p10:=fun hu=>k409 hu p9
   let p11:=nn (fun hu=>k40 p10 hu a2)
   let p12:=fun hu=>k318 hu p11
   let p13:=nn (fun hu=>k484 p2 p6 a2 a6 a1 a3 a4 a5 p12 a7 hu a0)
   let p14:=fun hu=>k250 hu p2
   let p15:=nn (fun hu=>k4 p14 a7 hu)
   let p16:=fun hu=>k180 p15 hu
   let p17:=nn (fun hu=>k608 hu p16)
   k167 p13 p17
  have k707:c 54 = 0 → c 60 ≠ 2 → c 11 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=fun hu=>k96 a0 hu
   let p2:=fun hu=>k704 hu p1 a2 a3
   k106 p0 p2 a1
  have k708:c 9 = 0 → c 4 ≠ 2 → c 9 ≠ 1 → c 18 ≠ 2 → c 17 ≠ 2 → c 27 ≠ 2 → c 57 = 1 → c 1 ≠ 1 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k253 a0 hu
   let p1:=fun hu=>k219 a0 hu
   let p2:=fun hu=>k427 hu p1 a2 a1
   k703 p0 p2 a2 a3 a4 a5 a6 a7 a8
  have k709:c 9 = 2 → c 60 ≠ 2 → c 11 ≠ 1 → c 1 ≠ 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k255 a0 hu
   let p1:=nn (fun hu=>k63 hu a4 p0)
   let p2:=fun hu=>k330 a0 hu
   let p3:=fun hu=>k704 hu p2 a2 a3
   let p4:=nn (fun hu=>k106 hu p3 a1)
   k210 p1 p4
  have k710:c 25 = 2 → c 58 ≠ 2 → c 28 ≠ 0 → c 7 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k57 hu a0
   let p1:=fun hu=>k203 hu a0
   let p2:=fun hu=>k488 hu a3 p0 p1
   let p3:=fun hu=>k560 hu p1 a2 a4
   k104 p2 p3 a1
  have k711:c 1 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k701 hu a0 a1 a2)
   let p1:=fun hu=>k407 hu p0
   let p2:=nn (fun hu=>k35 a2 p1 hu)
   let p3:=fun hu=>k365 p2 hu
   let p4:=fun hu=>k322 p2 hu
   let p5:=fun hu=>k279 p2 hu
   let p6:=fun hu=>k249 p2 hu
   let p7:=fun hu=>k183 p2 hu
   let p8:=fun hu=>k103 p0 hu
   let p9:=nn (fun hu=>k691 hu a1 a2)
   let p10:=fun hu=>k706 hu p3 p4 p5 p6 p7 p8 a0 p9
   let p11:=fun hu=>k136 hu p0
   let p12:=fun hu=>k707 hu p10 p11 a0
   let p13:=fun hu=>k289 hu p9
   let p14:=fun hu=>k702 hu p12 p10 p0 p13
   let p15:=nn (fun hu=>k4 hu a0 p14)
   let p16:=fun hu=>k250 p15 hu
   let p17:=nn (fun hu=>k60 p16 p13 hu)
   let p18:=fun hu=>k131 p17 hu
   let p19:=nn (fun hu=>k89 a1 hu p5)
   let p20:=fun hu=>k177 hu p19
   let p21:=fun hu=>k710 hu p18 p16 p20 a0
   let p22:=fun hu=>k286 hu p0
   let p23:=fun hu=>k548 hu p21 p22 p12
   let p24:=fun hu=>k653 hu p16 a0 p23 p18 p20
   let p25:=fun hu=>k112 p2 hu
   let p26:=fun hu=>k708 hu p24 p23 p3 p4 p25 p0 a0 p9
   let p27:=fun hu=>k272 hu p9
   let p28:=fun hu=>k709 hu p10 p11 a0 p27
   k20 p26 p23 p28
  have k712:c 9 = 0 → c 15 = 2 → c 20 ≠ 1 → c 60 ≠ 2 → c 9 ≠ 1 → c 4 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k253 a0 hu
   let p1:=fun hu=>k600 hu a4 a5 p0
   let p2:=fun hu=>k408 a1 hu
   let p3:=fun hu=>k365 a1 hu
   let p4:=fun hu=>k322 a1 hu
   let p5:=fun hu=>k112 a1 hu
   let p6:=nn (fun hu=>k601 a0 p1 a5 a2 p2 p3 p4 p5 a3 hu)
   let p7:=nn (fun hu=>k699 p0 hu a4 a5 a6)
   k256 p6 p7
  have k713:c 9 = 2 → c 54 ≠ 0 → c 60 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 a0 hu
   let p1:=nn (fun hu=>k63 hu a3 p0)
   let p2:=fun hu=>k210 p1 hu
   let p3:=fun hu=>k330 a0 hu
   let p4:=nn (fun hu=>k95 a1 hu p3)
   let p5:=fun hu=>k164 p4 hu
   k106 p2 p5 a2
  have k714:c 15 = 1 → c 36 ≠ 2 → c 8 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=nn (fun hu=>k70 hu p0 a1)
   let p2:=fun hu=>k243 hu p1
   let p3:=fun hu=>k278 a0 hu
   let p4:=nn (fun hu=>k89 a3 p3 hu)
   let p5:=fun hu=>k316 hu p4
   k18 p2 a2 p5
  have k715:c 9 = 0 → c 28 = 2 → c 9 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k219 a0 hu
   let p1:=nn (fun hu=>k711 hu a3 a4)
   let p2:=fun hu=>k179 p1 hu
   let p3:=nn (fun hu=>k608 p2 hu)
   let p4:=fun hu=>k168 hu p3
   let p5:=fun hu=>k253 a0 hu
   let p6:=fun hu=>k600 hu a2 p4 p5
   let p7:=nn (fun hu=>k689 a2 hu a3 a4)
   let p8:=fun hu=>k272 hu p7
   let p9:=nn (fun hu=>k699 p5 hu a2 p4 p8)
   let p10:=fun hu=>k256 hu p9
   let p11:=fun hu=>k326 hu p7
   let p12:=nn (fun hu=>k31 p10 p11 hu)
   let p13:=fun hu=>k382 p12 hu
   let p14:=fun hu=>k358 hu p7
   let p15:=fun hu=>k714 hu p13 p14 a3
   let p16:=nn (fun hu=>k35 a4 p15 hu)
   let p17:=fun hu=>k408 p16 hu
   let p18:=fun hu=>k134 p12 hu
   let p19:=fun hu=>k322 p16 hu
   let p20:=fun hu=>k112 p16 hu
   let p21:=fun hu=>k385 a1 hu
   let p22:=nn (fun hu=>k601 a0 p6 p4 hu p17 p18 p19 p20 p21 p10)
   let p23:=fun hu=>k361 p22 hu
   let p24:=fun hu=>k131 a1 hu
   let p25:=fun hu=>k585 hu p24 p14 a3
   let p26:=fun hu=>k45 hu p22
   let p27:=fun hu=>k249 p16 hu
   let p28:=fun hu=>k535 hu p25 p26 p27
   k55 p0 p23 p28
  have k716:c 61 = 0 → c 27 ≠ 2 → c 11 ≠ 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k113 hu a0
   let p1:=nn (fun hu=>k59 p0 hu a1)
   let p2:=fun hu=>k226 hu p1
   let p3:=fun hu=>k349 hu a0
   let p4:=nn (fun hu=>k77 p3 a3 hu)
   let p5:=fun hu=>k334 hu p4
   k26 a2 p2 p5
  have k717:c 15 = 2 → c 56 ≠ 0 → c 11 ≠ 0 → c 0 ≠ 2 → c 40 ≠ 1 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k112 a0 hu
   let p1:=fun hu=>k716 hu p0 a2 a4
   let p2:=nn (fun hu=>k705 p1 hu)
   let p3:=fun hu=>k410 hu p2
   let p4:=fun hu=>k322 a0 hu
   let p5:=nn (fun hu=>k40 hu p3 p4)
   let p6:=fun hu=>k317 hu p5
   let p7:=nn (fun hu=>k2 p6 hu a3)
   let p8:=fun hu=>k353 p7 hu
   let p9:=fun hu=>k365 a0 hu
   let p10:=nn (fun hu=>k41 hu p8 p9)
   let p11:=fun hu=>k132 hu p10
   let p12:=fun hu=>k261 p7 hu
   let p13:=nn (fun hu=>k99 a1 p12 hu)
   let p14:=fun hu=>k258 hu p13
   k31 p11 a5 p14
  have k718:c 28 = 2 → c 9 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k715 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k20 p0 a1 hu)
   let p2:=fun hu=>k330 p1 hu
   let p3:=fun hu=>k131 a0 hu
   let p4:=nn (fun hu=>k689 a1 hu a2 a3)
   let p5:=fun hu=>k358 hu p4
   let p6:=fun hu=>k585 hu p3 p5 a2
   let p7:=fun hu=>k272 hu p4
   let p8:=fun hu=>k255 p1 hu
   let p9:=nn (fun hu=>k63 hu p7 p8)
   let p10:=fun hu=>k172 p9 hu
   let p11:=fun hu=>k385 a0 hu
   let p12:=nn (fun hu=>k713 p1 hu p11 p7)
   let p13:=fun hu=>k142 hu p12
   let p14:=nn (fun hu=>k711 hu a2 a3)
   let p15:=fun hu=>k179 p14 hu
   let p16:=nn (fun hu=>k608 p15 hu)
   let p17:=fun hu=>k276 hu p16
   let p18:=fun hu=>k400 p14 hu
   let p19:=fun hu=>k326 hu p4
   let p20:=fun hu=>k717 hu p10 p13 p17 p18 p19
   let p21:=nn (fun hu=>k35 a3 hu p20)
   let p22:=fun hu=>k278 p21 hu
   let p23:=nn (fun hu=>k89 a2 p22 hu)
   let p24:=fun hu=>k178 hu p23
   let p25:=nn (fun hu=>k15 hu p6 p24)
   let p26:=fun hu=>k185 p25 hu
   let p27:=fun hu=>k673 hu p2 a1 p26
   let p28:=fun hu=>k248 p21 hu
   let p29:=nn (fun hu=>k674 hu p27 p26 p28 p24)
   let p30:=nn (fun hu=>k431 p12 a1 p26 hu)
   k313 p29 p30
  have k719:c 7 = 0 → c 54 = 0 → c 16 ≠ 1 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 a1 hu
   let p1:=fun hu=>k185 a0 hu
   let p2:=fun hu=>k673 hu p0 a3 p1
   let p3:=fun hu=>k16 a0 hu
   let p4:=nn (fun hu=>k674 hu p2 p1 a2 p3)
   let p5:=nn (fun hu=>k431 a1 a3 p1 hu)
   k313 p4 p5
  have k720:c 7 = 1 → c 25 ≠ 2 → c 24 ≠ 1 → c 8 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a1)
   let p2:=fun hu=>k201 hu p1
   let p3:=nn (fun hu=>k585 a0 hu a3 a4)
   let p4:=fun hu=>k301 hu p3
   k51 p2 a2 p4
  have k721:c 15 = 1 → c 9 ≠ 1 → c 4 ≠ 2 → c 40 ≠ 1 → c 24 ≠ 1 → c 8 ≠ 1 → c 14 ≠ 1 → c 29 ≠ 1 → c 49 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k714 a0 hu a5 a8)
   let p1:=fun hu=>k382 hu p0
   let p2:=nn (fun hu=>k31 hu a6 p1)
   let p3:=fun hu=>k256 p2 hu
   let p4:=nn (fun hu=>k699 hu p3 a1 a2 a7)
   let p5:=fun hu=>k253 hu p4
   let p6:=nn (fun hu=>k20 p5 a1 hu)
   let p7:=fun hu=>k221 p6 hu
   let p8:=fun hu=>k720 hu p7 a4 a5 a8
   let p9:=fun hu=>k278 a0 hu
   let p10:=nn (fun hu=>k89 a8 p9 hu)
   let p11:=fun hu=>k178 hu p10
   let p12:=nn (fun hu=>k15 hu p8 p11)
   let p13:=fun hu=>k185 p12 hu
   let p14:=fun hu=>k407 a0 hu
   let p15:=fun hu=>k248 a0 hu
   let p16:=fun hu=>k675 hu a1 p13 a3 p14 p15 p11
   let p17:=nn (fun hu=>k713 p6 hu p16 a7)
   k719 p12 p17 p15 a1
  have k722:c 9 = 2 → c 15 = 2 → c 0 ≠ 2 → c 40 ≠ 1 → c 14 ≠ 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k255 a0 hu
   let p1:=nn (fun hu=>k63 hu a5 p0)
   let p2:=fun hu=>k172 p1 hu
   let p3:=nn (fun hu=>k717 a1 p2 hu a2 a3 a4)
   let p4:=fun hu=>k332 p3 hu
   let p5:=nn (fun hu=>k77 p4 a3 hu)
   let p6:=fun hu=>k142 p3 hu
   let p7:=nn (fun hu=>k713 a0 p6 hu a5)
   k162 p5 p7
  have k723:c 9 ≠ 1 → c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k711 hu a1 a2)
   let p1:=fun hu=>k179 p0 hu
   let p2:=nn (fun hu=>k608 p1 hu)
   let p3:=fun hu=>k168 hu p2
   let p4:=fun hu=>k400 p0 hu
   let p5:=fun hu=>k238 p0 hu
   let p6:=nn (fun hu=>k689 a0 hu a1 a2)
   let p7:=fun hu=>k358 hu p6
   let p8:=fun hu=>k326 hu p6
   let p9:=fun hu=>k272 hu p6
   let p10:=fun hu=>k721 hu a0 p3 p4 p5 p7 p8 p9 a1
   let p11:=nn (fun hu=>k35 a2 p10 hu)
   let p12:=fun hu=>k276 hu p2
   let p13:=fun hu=>k722 hu p11 p12 p4 p8 p9
   let p14:=nn (fun hu=>k20 hu a0 p13)
   let p15:=fun hu=>k219 p14 hu
   let p16:=fun hu=>k253 p14 hu
   let p17:=fun hu=>k600 hu a0 p3 p16
   let p18:=fun hu=>k408 p11 hu
   let p19:=fun hu=>k365 p11 hu
   let p20:=fun hu=>k322 p11 hu
   let p21:=fun hu=>k112 p11 hu
   let p22:=nn (fun hu=>k63 p16 p9 hu)
   let p23:=fun hu=>k212 p22 hu
   let p24:=nn (fun hu=>k699 p16 hu a0 p3 p9)
   let p25:=fun hu=>k256 hu p24
   let p26:=nn (fun hu=>k601 p14 p17 p3 hu p18 p19 p20 p21 p23 p25)
   let p27:=fun hu=>k361 p26 hu
   let p28:=fun hu=>k251 p0 hu
   let p29:=fun hu=>k718 hu a0 a1 a2
   let p30:=nn (fun hu=>k60 hu p28 p29)
   let p31:=fun hu=>k129 p30 hu
   let p32:=fun hu=>k279 p11 hu
   let p33:=fun hu=>k555 hu p7 p31 p32
   let p34:=fun hu=>k45 hu p26
   let p35:=fun hu=>k249 p11 hu
   let p36:=fun hu=>k535 hu p33 p34 p35
   k55 p15 p27 p36
  have k724:c 49 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k723 hu a0 a1)
   let p1:=fun hu=>k214 hu p0
   let p2:=nn (fun hu=>k711 hu a0 a1)
   let p3:=fun hu=>k179 p2 hu
   let p4:=nn (fun hu=>k608 p3 hu)
   let p5:=fun hu=>k168 hu p4
   let p6:=nn (fun hu=>k10 hu p1 p5)
   let p7:=fun hu=>k23 p0 hu
   let p8:=fun hu=>k5 hu p2
   let p9:=nn (fun hu=>k633 p6 p3 p7 p8 hu)
   let p10:=fun hu=>k185 hu p9
   let p11:=nn (fun hu=>k429 p6 p3 p8 hu)
   let p12:=fun hu=>k301 p11 hu
   let p13:=nn (fun hu=>k691 hu a0 a1)
   let p14:=fun hu=>k358 hu p13
   let p15:=fun hu=>k585 hu p12 p14 a0
   let p16:=nn (fun hu=>k15 p10 p15 hu)
   let p17:=fun hu=>k178 p16 hu
   let p18:=nn (fun hu=>k89 a0 hu p17)
   let p19:=fun hu=>k278 hu p18
   let p20:=nn (fun hu=>k35 a1 p19 hu)
   let p21:=fun hu=>k392 p6 hu
   let p22:=fun hu=>k408 p20 hu
   let p23:=fun hu=>k57 p9 hu
   let p24:=fun hu=>k649 hu p0 p22 p23
   let p25:=fun hu=>k276 hu p4
   let p26:=fun hu=>k400 p2 hu
   let p27:=fun hu=>k326 hu p13
   k717 p20 p21 p24 p25 p26 p27
  have k725:c 9 = 1 → c 25 ≠ 2 → c 0 ≠ 2 → c 14 ≠ 1 → c 40 ≠ 1 → c 15 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k408 a5 hu
   let p1:=fun hu=>k649 hu a0 p0 a1
   let p2:=nn (fun hu=>k717 a5 hu p1 a2 a4 a3)
   let p3:=fun hu=>k100 p2 hu
   let p4:=fun hu=>k365 a5 hu
   let p5:=fun hu=>k256 hu p2
   let p6:=nn (fun hu=>k595 hu p3 a2 p4 p5)
   let p7:=fun hu=>k275 p6 hu
   let p8:=fun hu=>k392 hu p2
   let p9:=fun hu=>k214 hu a0
   let p10:=nn (fun hu=>k10 p8 p9 hu)
   let p11:=fun hu=>k168 p10 hu
   k608 p7 p11
  have k726:c 4 = 2 → c 24 ≠ 1 → c 40 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k608 hu p0)
   let p2:=nn (fun hu=>k636 hu p1)
   let p3:=fun hu=>k145 p2 hu
   let p4:=nn (fun hu=>k705 hu p3)
   let p5:=fun hu=>k349 hu p4
   let p6:=fun hu=>k414 a0 hu
   let p7:=nn (fun hu=>k51 hu a1 p6)
   let p8:=fun hu=>k237 hu p7
   let p9:=fun hu=>k179 hu p1
   let p10:=nn (fun hu=>k4 p8 p9 hu)
   let p11:=fun hu=>k401 p10 hu
   k77 p5 a2 p11
  have k727:c 60 ≠ 2 → c 4 ≠ 2 → c 20 ≠ 1 → c 9 = 0 → c 9 ≠ 1 → c 15 = 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k253 a3 hu
   let p1:=fun hu=>k600 hu a4 a1 p0
   let p2:=fun hu=>k408 a5 hu
   let p3:=fun hu=>k365 a5 hu
   let p4:=fun hu=>k322 a5 hu
   let p5:=fun hu=>k112 a5 hu
   let p6:=nn (fun hu=>k601 a3 p1 a1 a2 p2 p3 p4 p5 a0 hu)
   let p7:=fun hu=>k380 p6 hu
   let p8:=fun hu=>k183 a5 hu
   let p9:=nn (fun hu=>k70 p7 hu p8)
   let p10:=fun hu=>k244 hu p9
   let p11:=fun hu=>k325 p6 hu
   let p12:=nn (fun hu=>k712 a3 a5 a2 a0 a4 a1 hu)
   let p13:=fun hu=>k272 p12 hu
   let p14:=nn (fun hu=>k73 p11 p13 hu)
   let p15:=fun hu=>k359 hu p14
   k18 a6 p10 p15
  have k728:c 25 ≠ 2 → c 0 ≠ 2 → c 14 ≠ 1 → c 40 ≠ 1 → c 15 = 2 → c 9 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k725 hu a0 a1 a2 a3 a4
   let p1:=nn (fun hu=>k20 hu p0 a5)
   let p2:=fun hu=>k219 p1 hu
   let p3:=nn (fun hu=>k55 p2 hu a0)
   let p4:=fun hu=>k202 hu p3
   let p5:=fun hu=>k726 hu p4 a3
   let p6:=fun hu=>k361 hu p3
   let p7:=nn (fun hu=>k727 hu p5 p6 p1 p0 a4 a6)
   let p8:=fun hu=>k162 hu p7
   let p9:=nn (fun hu=>k77 hu a3 p8)
   let p10:=fun hu=>k399 hu p9
   let p11:=fun hu=>k213 hu p1
   let p12:=nn (fun hu=>k10 p11 hu p5)
   let p13:=fun hu=>k167 p12 hu
   let p14:=nn (fun hu=>k608 p13 hu)
   let p15:=fun hu=>k180 hu p14
   let p16:=nn (fun hu=>k4 p10 hu p15)
   let p17:=fun hu=>k108 hu p7
   let p18:=fun hu=>k253 p1 hu
   let p19:=fun hu=>k349 p9 hu
   let p20:=nn (fun hu=>k705 p19 hu)
   let p21:=fun hu=>k408 a4 hu
   let p22:=fun hu=>k365 a4 hu
   let p23:=fun hu=>k322 a4 hu
   let p24:=fun hu=>k112 a4 hu
   let p25:=nn (fun hu=>k659 p16 p17 hu p18 p20 p0 p21 p22 p23 p24 a0)
   let p26:=fun hu=>k288 p25 hu
   let p27:=fun hu=>k212 hu p7
   let p28:=nn (fun hu=>k63 p18 hu p27)
   let p29:=fun hu=>k272 p28 hu
   let p30:=fun hu=>k332 hu p9
   let p31:=nn (fun hu=>k717 a4 hu p30 a1 a3 a2)
   let p32:=fun hu=>k256 hu p31
   let p33:=nn (fun hu=>k31 p32 a2 hu)
   let p34:=fun hu=>k327 p33 hu
   k73 p26 p29 p34
  have k729:c 0 ≠ 2 → c 14 ≠ 1 → c 40 ≠ 1 → c 15 = 2 → c 9 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k176 hu a5
   let p1:=fun hu=>k314 hu a5
   let p2:=nn (fun hu=>k728 hu a0 a1 a2 a3 a4 p1)
   let p3:=fun hu=>k187 hu p2
   let p4:=nn (fun hu=>k15 p0 hu p3)
   let p5:=fun hu=>k57 hu p2
   let p6:=fun hu=>k249 a3 hu
   let p7:=nn (fun hu=>k443 p4 p5 p6 hu)
   let p8:=fun hu=>k286 p7 hu
   let p9:=fun hu=>k408 a3 hu
   let p10:=nn (fun hu=>k102 hu p8 p9)
   let p11:=fun hu=>k135 hu p10
   let p12:=nn (fun hu=>k717 a3 hu p11 a0 a2 a1)
   let p13:=fun hu=>k256 hu p12
   let p14:=fun hu=>k100 p12 hu
   let p15:=fun hu=>k365 a3 hu
   let p16:=nn (fun hu=>k595 hu p14 a0 p15 p13)
   let p17:=fun hu=>k275 p16 hu
   let p18:=nn (fun hu=>k608 p17 hu)
   let p19:=fun hu=>k101 p12 hu
   let p20:=fun hu=>k353 p16 hu
   let p21:=nn (fun hu=>k680 p18 p19 hu p13 p20)
   let p22:=fun hu=>k413 p21 hu
   let p23:=fun hu=>k203 hu p2
   let p24:=nn (fun hu=>k51 hu p22 p23)
   let p25:=fun hu=>k299 p24 hu
   let p26:=fun hu=>k90 a5 hu
   let p27:=nn (fun hu=>k555 p4 hu p25 p26)
   let p28:=fun hu=>k244 p27 hu
   let p29:=fun hu=>k223 p4 hu
   let p30:=fun hu=>k172 hu p12
   let p31:=fun hu=>k214 p21 hu
   let p32:=fun hu=>k205 p4 hu
   let p33:=fun hu=>k675 hu p31 p5 a2 p8 p32 p3
   let p34:=fun hu=>k540 hu p13 p28 p29 p30 p33
   let p35:=fun hu=>k237 hu p24
   let p36:=fun hu=>k180 hu p18
   let p37:=nn (fun hu=>k4 p35 hu p36)
   let p38:=fun hu=>k251 p37 hu
   let p39:=nn (fun hu=>k104 p25 p29 hu)
   let p40:=fun hu=>k131 hu p39
   k60 p34 p38 p40
  have k730:c 24 ≠ 1 → c 24 ≠ 0 → c 11 = 0 → c 4 ≠ 1 → c 40 ≠ 1 → c 57 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k51 a1 a0 hu)
   let p1:=fun hu=>k414 hu p0
   let p2:=nn (fun hu=>k10 hu a3 p1)
   let p3:=fun hu=>k203 p0 hu
   let p4:=fun hu=>k649 a2 hu a5 p3
   let p5:=nn (fun hu=>k20 hu p4 a6)
   k213 p2 p5
  have k731:c 25 ≠ 2 → c 25 ≠ 1 → c 11 = 0 → c 57 ≠ 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k55 hu a1 a0)
   let p1:=fun hu=>k219 hu p0
   let p2:=fun hu=>k649 a2 hu a3 a0
   k20 p1 p2 a4
  have k732:c 50 = 1 → c 40 ≠ 1 → c 15 = 2 → c 9 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k179 hu a0
   let p1:=nn (fun hu=>k636 hu a0)
   let p2:=fun hu=>k145 p1 hu
   let p3:=nn (fun hu=>k705 hu p2)
   let p4:=fun hu=>k112 a2 hu
   let p5:=nn (fun hu=>k716 p3 p4 hu a1)
   let p6:=fun hu=>k332 p5 hu
   let p7:=nn (fun hu=>k77 p6 a1 hu)
   let p8:=fun hu=>k401 hu p7
   let p9:=nn (fun hu=>k4 hu p0 p8)
   let p10:=fun hu=>k237 p9 hu
   let p11:=fun hu=>k167 hu a0
   let p12:=fun hu=>k408 a2 hu
   let p13:=nn (fun hu=>k730 hu p10 p5 p11 a1 p12 a3)
   let p14:=fun hu=>k202 p13 hu
   let p15:=nn (fun hu=>k731 hu p14 p5 p12 a3)
   let p16:=fun hu=>k57 hu p15
   let p17:=fun hu=>k249 a2 hu
   let p18:=fun hu=>k28 p5 hu
   let p19:=fun hu=>k113 hu p3
   let p20:=nn (fun hu=>k697 a2 p18 p19 hu)
   let p21:=fun hu=>k286 hu p20
   let p22:=fun hu=>k443 hu p16 p17 p21
   let p23:=fun hu=>k187 hu p15
   k15 a4 p22 p23
  have k733:c 24 = 1 → c 11 ≠ 0 → c 61 = 1 → c 39 ≠ 1 → c 18 ≠ 1 → c 14 ≠ 0 → c 50 = 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k413 hu a0
   let p1:=fun hu=>k168 hu a6
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k213 p2 hu
   let p4:=nn (fun hu=>k20 p3 hu a7)
   let p5:=fun hu=>k254 p4 hu
   let p6:=nn (fun hu=>k680 a6 hu p0 a5 a4)
   let p7:=fun hu=>k174 hu p6
   let p8:=nn (fun hu=>k63 hu p5 p7)
   let p9:=fun hu=>k271 p8 hu
   let p10:=fun hu=>k238 hu a0
   let p11:=nn (fun hu=>k690 a2 hu p10)
   let p12:=fun hu=>k334 hu p11
   let p13:=nn (fun hu=>k26 a1 hu p12)
   let p14:=fun hu=>k136 p13 hu
   let p15:=fun hu=>k114 hu a2
   let p16:=fun hu=>k54 a0 hu
   let p17:=nn (fun hu=>k670 p1 p10 p7 p14 p15 p16 hu)
   let p18:=fun hu=>k290 p17 hu
   k73 p9 a3 p18
  have k734:c 4 ≠ 1 → c 61 = 1 → c 39 ≠ 1 → c 18 ≠ 1 → c 14 ≠ 0 → c 50 = 2 → c 15 = 2 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k168 hu a5
   let p1:=nn (fun hu=>k10 hu a0 p0)
   let p2:=fun hu=>k213 p1 hu
   let p3:=nn (fun hu=>k20 p2 hu a7)
   let p4:=fun hu=>k254 p3 hu
   let p5:=nn (fun hu=>k680 a5 hu a0 a4 a3)
   let p6:=fun hu=>k174 hu p5
   let p7:=nn (fun hu=>k63 hu p4 p6)
   let p8:=fun hu=>k210 p7 hu
   let p9:=nn (fun hu=>k650 a1 p3 a6 hu a2)
   let p10:=fun hu=>k338 p9 hu
   let p11:=fun hu=>k412 p1 hu
   let p12:=fun hu=>k114 hu a1
   let p13:=fun hu=>k112 a6 hu
   let p14:=nn (fun hu=>k59 hu p12 p13)
   let p15:=fun hu=>k225 hu p14
   let p16:=fun hu=>k733 hu p15 a1 a2 a3 a4 a5 a7
   let p17:=nn (fun hu=>k51 p11 p16 hu)
   let p18:=fun hu=>k301 p17 hu
   let p19:=nn (fun hu=>k104 hu p10 p18)
   let p20:=fun hu=>k129 hu p19
   let p21:=fun hu=>k271 p7 hu
   let p22:=nn (fun hu=>k73 p21 a2 hu)
   let p23:=fun hu=>k290 hu p22
   let p24:=nn (fun hu=>k60 p20 hu p23)
   let p25:=fun hu=>k251 hu p24
   let p26:=fun hu=>k641 hu p8 p25 p23
   k690 a1 p26 p25
  have k735:c 1 ≠ 1 → c 9 = 0 → c 9 ≠ 1 → c 24 ≠ 1 → c 61 = 1 → c 1 ≠ 2 → c 4 ≠ 2 → c 15 = 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k690 a4 hu a0)
   let p1:=fun hu=>k162 p0 hu
   let p2:=nn (fun hu=>k727 p1 a6 hu a1 a2 a7 a8)
   let p3:=fun hu=>k219 a1 hu
   let p4:=nn (fun hu=>k4 hu a0 a5)
   let p5:=fun hu=>k237 p4 hu
   let p6:=nn (fun hu=>k51 p5 a3 hu)
   let p7:=fun hu=>k203 p6 hu
   let p8:=nn (fun hu=>k55 p3 hu p7)
   k361 p2 p8
  have k736:c 60 ≠ 2 → c 28 ≠ 1 → c 9 = 0 → c 9 ≠ 1 → c 24 ≠ 1 → c 11 ≠ 0 → c 36 ≠ 1 → c 14 ≠ 0 → c 4 ≠ 2 → c 40 ≠ 1 → c 15 = 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k219 a2 hu
   let p1:=fun hu=>k253 a2 hu
   let p2:=fun hu=>k600 hu a3 a8 p1
   let p3:=fun hu=>k408 a10 hu
   let p4:=fun hu=>k365 a10 hu
   let p5:=fun hu=>k322 a10 hu
   let p6:=fun hu=>k112 a10 hu
   let p7:=nn (fun hu=>k601 a2 p2 a8 hu p3 p4 p5 p6 a0 a7)
   let p8:=fun hu=>k361 p7 hu
   let p9:=nn (fun hu=>k55 p0 p8 hu)
   let p10:=fun hu=>k594 a5 hu a9 p3 a0
   let p11:=fun hu=>k249 a10 hu
   let p12:=nn (fun hu=>k535 p9 hu p10 p11)
   let p13:=fun hu=>k223 p12 hu
   let p14:=fun hu=>k540 hu a7 a6 p13 p1 a0
   let p15:=nn (fun hu=>k60 p14 a1 hu)
   let p16:=fun hu=>k203 hu p9
   let p17:=nn (fun hu=>k51 hu a4 p16)
   let p18:=fun hu=>k299 p17 hu
   let p19:=nn (fun hu=>k104 p18 p13 hu)
   k131 p15 p19
  have k737:c 40 ≠ 1 → c 15 = 2 → c 9 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k176 hu a3
   let p1:=fun hu=>k732 hu a0 a1 a2 p0
   let p2:=nn (fun hu=>k608 p1 hu)
   let p3:=fun hu=>k276 hu p2
   let p4:=nn (fun hu=>k729 p3 hu a0 a1 a2 a3)
   let p5:=fun hu=>k257 p4 hu
   let p6:=fun hu=>k365 a1 hu
   let p7:=fun hu=>k32 hu p4
   let p8:=nn (fun hu=>k595 hu p5 p3 p6 p7)
   let p9:=fun hu=>k318 p8 hu
   let p10:=fun hu=>k322 a1 hu
   let p11:=nn (fun hu=>k40 hu p9 p10)
   let p12:=fun hu=>k409 p11 hu
   let p13:=nn (fun hu=>k705 p12 hu)
   let p14:=fun hu=>k326 p4 hu
   let p15:=fun hu=>k133 p4 hu
   let p16:=nn (fun hu=>k734 hu p13 p14 p15 p7 p2 a1 a2)
   let p17:=fun hu=>k214 p16 hu
   let p18:=nn (fun hu=>k20 hu p17 a2)
   let p19:=fun hu=>k413 p16 hu
   let p20:=fun hu=>k180 hu p2
   let p21:=fun hu=>k168 hu p2
   let p22:=fun hu=>k314 hu a3
   let p23:=nn (fun hu=>k735 hu p18 p17 p19 p13 p20 p21 a1 p22)
   let p24:=fun hu=>k251 p23 hu
   let p25:=fun hu=>k114 hu p13
   let p26:=fun hu=>k112 a1 hu
   let p27:=nn (fun hu=>k59 hu p25 p26)
   let p28:=fun hu=>k225 hu p27
   let p29:=fun hu=>k381 p4 hu
   let p30:=nn (fun hu=>k736 hu p24 p18 p17 p19 p28 p29 p7 p21 a0 a1 p22)
   let p31:=fun hu=>k385 hu p30
   let p32:=nn (fun hu=>k60 hu p24 p31)
   let p33:=fun hu=>k288 p32 hu
   let p34:=nn (fun hu=>k73 p33 p14 hu)
   let p35:=fun hu=>k183 a1 hu
   let p36:=fun hu=>k129 p32 hu
   let p37:=fun hu=>k219 p18 hu
   let p38:=fun hu=>k165 hu p30
   let p39:=fun hu=>k673 hu p38 p17 p37
   let p40:=fun hu=>k445 a1 p7 p14 p37 p39 hu
   let p41:=nn (fun hu=>k104 p36 hu p40)
   let p42:=fun hu=>k338 hu p41
   k658 p34 p7 p35 p42
  have k738:c 4 = 1 → c 0 ≠ 1 → c 18 ≠ 2 → c 36 ≠ 2 → c 9 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k393 a0 hu
   let p1:=fun hu=>k167 a0 hu
   let p2:=nn (fun hu=>k608 p1 hu)
   let p3:=fun hu=>k276 hu p2
   let p4:=nn (fun hu=>k595 a1 p0 p3 a2 hu)
   let p5:=fun hu=>k380 p4 hu
   let p6:=nn (fun hu=>k70 p5 hu a3)
   let p7:=fun hu=>k244 hu p6
   let p8:=nn (fun hu=>k18 a5 p7 hu)
   let p9:=fun hu=>k325 p4 hu
   let p10:=fun hu=>k214 a0 hu
   let p11:=nn (fun hu=>k20 hu p10 a4)
   let p12:=fun hu=>k253 p11 hu
   let p13:=fun hu=>k256 p4 hu
   let p14:=fun hu=>k11 a0 hu
   let p15:=nn (fun hu=>k699 p12 p13 p10 p14 hu)
   let p16:=fun hu=>k272 p15 hu
   let p17:=nn (fun hu=>k73 p9 p16 hu)
   k359 p8 p17
  have k739:c 4 = 0 → c 24 ≠ 1 → c 4 ≠ 1 → c 0 ≠ 1 → c 1 ≠ 1 → c 60 ≠ 1 → c 40 ≠ 2 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 9 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=nn (fun hu=>k20 p0 hu a12)
   let p2:=fun hu=>k412 a0 hu
   let p3:=nn (fun hu=>k51 p2 a1 hu)
   let p4:=fun hu=>k203 p3 hu
   let p5:=fun hu=>k557 p1 p4 hu a7 a6
   let p6:=nn (fun hu=>k106 p5 a5 hu)
   let p7:=fun hu=>k486 hu a7 a8 a13 a10 a11 a3 a4 a2 p6 a9
   let p8:=fun hu=>k254 p1 hu
   let p9:=fun hu=>k212 hu p6
   k63 p7 p8 p9
  have k740:c 9 = 1 → c 24 = 0 → c 4 ≠ 1 → c 0 ≠ 1 → c 60 ≠ 1 → c 40 ≠ 2 → c 57 ≠ 2 → c 18 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k21 hu a0
   let p1:=nn (fun hu=>k477 a1 p0 hu a2)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k299 a1 hu
   let p4:=fun hu=>k90 a10 hu
   let p5:=fun hu=>k482 p1 p2 p3 p0 a7 p4 a8 a9 a3 hu
   let p6:=nn (fun hu=>k106 hu a4 p5)
   let p7:=fun hu=>k329 a0 hu
   let p8:=nn (fun hu=>k541 p6 p7 hu a5)
   let p9:=fun hu=>k135 p8 hu
   let p10:=fun hu=>k176 hu a10
   let p11:=nn (fun hu=>k15 p10 hu p2)
   let p12:=fun hu=>k201 a1 hu
   let p13:=nn (fun hu=>k443 p11 p12 a8 hu)
   let p14:=fun hu=>k286 p13 hu
   k102 p9 p14 a6
  have k741:c 20 = 1 → c 9 ≠ 1 → c 25 ≠ 0 → c 27 ≠ 0 → c 15 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=nn (fun hu=>k697 a4 hu a3 p0)
   let p2:=nn (fun hu=>k673 a0 hu a1 a2)
   k144 p1 p2
  have k742:c 24 ≠ 1 → c 15 = 2 → c 9 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k737 hu a1 a2 a3)
   let p1:=fun hu=>k350 p0 hu
   let p2:=nn (fun hu=>k705 hu p1)
   let p3:=fun hu=>k409 hu p2
   let p4:=fun hu=>k322 a1 hu
   let p5:=nn (fun hu=>k40 p3 hu p4)
   let p6:=fun hu=>k318 hu p5
   let p7:=fun hu=>k365 a1 hu
   let p8:=fun hu=>k183 a1 hu
   let p9:=fun hu=>k314 hu a3
   let p10:=fun hu=>k738 hu p6 p7 p8 a2 p9
   let p11:=fun hu=>k400 hu p0
   let p12:=fun hu=>k161 p0 hu
   let p13:=fun hu=>k79 p0 hu
   let p14:=fun hu=>k408 a1 hu
   let p15:=fun hu=>k249 a1 hu
   let p16:=fun hu=>k90 a3 hu
   let p17:=fun hu=>k739 hu a0 p10 p6 p11 p12 p13 p14 p7 p4 p15 p8 a2 p16
   let p18:=nn (fun hu=>k10 p17 p10 hu)
   let p19:=fun hu=>k414 p18 hu
   let p20:=nn (fun hu=>k51 hu a0 p19)
   let p21:=fun hu=>k740 hu p20 p10 p6 p12 p13 p14 p7 p15 p8 a3
   let p22:=fun hu=>k176 hu a3
   let p23:=fun hu=>k201 p20 hu
   let p24:=fun hu=>k113 hu p2
   let p25:=fun hu=>k741 hu p21 p23 p24 a1
   let p26:=fun hu=>k443 hu p23 p15 p25
   let p27:=nn (fun hu=>k15 p22 p26 hu)
   let p28:=fun hu=>k224 p27 hu
   let p29:=nn (fun hu=>k653 p18 hu p11 p21 p28 p26)
   let p30:=fun hu=>k288 p29 hu
   let p31:=fun hu=>k383 p29 hu
   let p32:=nn (fun hu=>k106 p31 p12 hu)
   let p33:=fun hu=>k706 p32 p7 p4 p16 p15 p8 p14 p11 hu
   let p34:=fun hu=>k299 p20 hu
   let p35:=nn (fun hu=>k104 p34 hu p28)
   let p36:=fun hu=>k338 hu p35
   let p37:=nn (fun hu=>k18 p9 p36 hu)
   let p38:=fun hu=>k359 p37 hu
   k73 p30 p33 p38
  have k743:c 9 ≠ 1 → c 25 ≠ 1 → c 27 ≠ 0 → c 15 = 2 → c 9 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k20 hu a0 a4)
   let p1:=fun hu=>k219 p0 hu
   let p2:=fun hu=>k249 a3 hu
   let p3:=fun hu=>k741 hu a0 p1 a2 a3
   let p4:=fun hu=>k443 hu p1 p2 p3
   let p5:=nn (fun hu=>k55 p1 a1 hu)
   let p6:=fun hu=>k187 hu p5
   k15 a5 p4 p6
  have k744:c 60 = 2 → c 29 ≠ 1 → c 4 ≠ 1 → c 0 ≠ 1 → c 1 ≠ 1 → c 57 ≠ 2 → c 18 ≠ 2 → c 17 ≠ 2 → c 16 ≠ 2 → c 36 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k486 hu a5 a6 a10 a8 a9 a3 a4 a2 a0 a7
   let p1:=fun hu=>k212 hu a0
   k63 p0 a1 p1
  have k745:c 15 = 2 → c 9 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k742 hu a0 a1 a2)
   let p1:=fun hu=>k300 p0 hu
   let p2:=nn (fun hu=>k737 hu a0 a1 a2)
   let p3:=fun hu=>k161 p2 hu
   let p4:=fun hu=>k202 p0 hu
   let p5:=fun hu=>k350 p2 hu
   let p6:=nn (fun hu=>k705 hu p5)
   let p7:=fun hu=>k113 hu p6
   let p8:=fun hu=>k176 hu a2
   let p9:=nn (fun hu=>k743 hu p4 p7 a0 a1 p8)
   let p10:=fun hu=>k254 p9 hu
   let p11:=fun hu=>k413 hu p0
   let p12:=fun hu=>k409 hu p6
   let p13:=fun hu=>k322 a0 hu
   let p14:=nn (fun hu=>k40 p12 hu p13)
   let p15:=fun hu=>k318 hu p14
   let p16:=fun hu=>k238 hu p0
   let p17:=fun hu=>k408 a0 hu
   let p18:=fun hu=>k365 a0 hu
   let p19:=fun hu=>k249 a0 hu
   let p20:=fun hu=>k183 a0 hu
   let p21:=fun hu=>k90 a2 hu
   let p22:=fun hu=>k744 hu p10 p11 p15 p16 p17 p18 p13 p19 p20 p21
   let p23:=nn (fun hu=>k106 hu p3 p22)
   let p24:=fun hu=>k383 hu p23
   let p25:=fun hu=>k79 p2 hu
   let p26:=nn (fun hu=>k557 p9 hu p23 p17 p25)
   let p27:=fun hu=>k54 p0 hu
   let p28:=fun hu=>k210 hu p23
   let p29:=nn (fun hu=>k63 p28 p10 hu)
   let p30:=fun hu=>k174 p29 hu
   let p31:=fun hu=>k57 hu p26
   let p32:=nn (fun hu=>k564 hu p1 p24 p26 p27 p30 p28 p31 p19 p13)
   let p33:=fun hu=>k329 p9 hu
   let p34:=nn (fun hu=>k541 p23 p33 hu p25)
   let p35:=fun hu=>k28 p34 hu
   let p36:=nn (fun hu=>k697 a0 p35 p7 hu)
   let p37:=fun hu=>k286 hu p36
   k443 p32 p31 p19 p37
  have k746:c 0 = 2 → c 14 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k276 a0 hu
   let p1:=nn (fun hu=>k608 hu p0)
   let p2:=fun hu=>k262 a0 hu
   k682 p1 p2 a1 a2
  have k747:c 1 ≠ 1 → c 60 = 2 → c 11 ≠ 0 → c 28 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k165 hu a1
   let p1:=fun hu=>k664 hu a2 p0 a0 a4 a3
   let p2:=fun hu=>k162 hu a1
   let p3:=fun hu=>k690 hu p2 a0
   k705 p1 p3
  have k748:c 1 = 1 → c 58 ≠ 1 → c 28 ≠ 2 → c 4 = 0 → c 50 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k60 hu p0 a2)
   let p2:=fun hu=>k129 p1 hu
   let p3:=fun hu=>k5 hu a0
   let p4:=nn (fun hu=>k429 a3 a4 p3 hu)
   let p5:=fun hu=>k301 p4 hu
   k104 p2 a1 p5
  have k749:c 8 = 2 → c 14 ≠ 2 → c 39 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=nn (fun hu=>k70 hu a3 p0)
   let p2:=fun hu=>k380 hu p1
   let p3:=fun hu=>k359 a0 hu
   let p4:=nn (fun hu=>k73 a2 hu p3)
   let p5:=fun hu=>k326 hu p4
   k31 p2 p5 a1
  have k750:c 1 = 1 → c 4 = 0 → c 28 ≠ 2 → c 58 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 a0 hu
   k748 a0 a3 a2 a1 p0
  have k751:c 1 ≠ 1 → c 60 ≠ 0 → c 28 ≠ 2 → c 54 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k641 hu a1 a0 a2
   let p1:=fun hu=>k690 hu p0 a0
   let p2:=nn (fun hu=>k705 hu p1)
   let p3:=fun hu=>k349 hu p2
   let p4:=nn (fun hu=>k77 p3 hu p0)
   let p5:=fun hu=>k113 hu p2
   let p6:=nn (fun hu=>k59 p5 a4 hu)
   let p7:=fun hu=>k227 hu p6
   k640 p4 p7 a1 a3
  have k752:c 8 = 1 → c 39 ≠ 0 → c 54 ≠ 1 → c 29 ≠ 1 → c 4 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k358 a0 hu
   let p1:=nn (fun hu=>k73 a1 p0 hu)
   let p2:=fun hu=>k273 hu p1
   let p3:=nn (fun hu=>k63 hu a3 p2)
   let p4:=fun hu=>k210 p3 hu
   let p5:=fun hu=>k290 hu p1
   let p6:=nn (fun hu=>k751 hu p4 p5 a2 a5)
   let p7:=fun hu=>k338 a0 hu
   let p8:=fun hu=>k750 p6 hu p5 p7
   let p9:=fun hu=>k238 p6 hu
   let p10:=fun hu=>k400 p6 hu
   let p11:=fun hu=>k726 hu p9 p10
   k10 p8 a4 p11
  have k753:c 9 = 1 → c 15 = 1 → c 8 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k681 a0 hu a1
   let p1:=fun hu=>k329 a0 hu
   let p2:=fun hu=>k254 a0 hu
   let p3:=fun hu=>k214 hu a0
   let p4:=fun hu=>k111 a1 hu
   let p5:=fun hu=>k752 hu p0 p1 p2 p3 p4
   let p6:=nn (fun hu=>k18 a2 p5 hu)
   let p7:=fun hu=>k182 a1 hu
   let p8:=nn (fun hu=>k749 p6 hu p0 p7)
   let p9:=fun hu=>k258 p8 hu
   let p10:=fun hu=>k33 hu p8
   let p11:=fun hu=>k682 hu p9 p10 a1
   let p12:=fun hu=>k364 a1 hu
   let p13:=fun hu=>k680 hu p9 p3 p10 p12
   let p14:=nn (fun hu=>k91 hu p11 p13)
   k593 p14 p11
  have k754:c 4 = 2 → c 14 ≠ 0 → c 15 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k608 hu p0)
   let p2:=fun hu=>k394 a0 hu
   k682 p1 p2 a1 a2
  have k755:c 7 = 2 → c 20 ≠ 2 → c 25 ≠ 0 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k206 a0 hu
   let p1:=nn (fun hu=>k38 hu a3 p0)
   let p2:=fun hu=>k311 p1 hu
   let p3:=fun hu=>k187 a0 hu
   let p4:=nn (fun hu=>k55 a2 hu p3)
   let p5:=fun hu=>k361 hu p4
   k44 p2 p5 a1
  have k756:c 8 ≠ 1 → c 7 = 1 → c 25 ≠ 0 → c 15 = 1 → c 49 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k90 a4 hu
   let p1:=nn (fun hu=>k555 a1 a0 hu p0)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k186 a1 hu
   let p4:=nn (fun hu=>k55 a2 p3 hu)
   let p5:=fun hu=>k203 hu p4
   let p6:=nn (fun hu=>k51 p2 hu p5)
   let p7:=fun hu=>k314 hu a4
   let p8:=fun hu=>k753 hu a3 p7
   let p9:=nn (fun hu=>k427 p6 a2 p8 hu)
   let p10:=fun hu=>k182 a3 hu
   let p11:=nn (fun hu=>k18 p7 a0 hu)
   let p12:=fun hu=>k245 p11 hu
   let p13:=nn (fun hu=>k70 hu p10 p12)
   let p14:=fun hu=>k380 hu p13
   k754 p9 p14 a3
  have k757:c 14 ≠ 0 → c 24 ≠ 2 → c 58 ≠ 1 → c 60 ≠ 2 → c 29 ≠ 0 → c 25 ≠ 0 → c 4 ≠ 0 → c 9 ≠ 1 → c 15 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k182 a8 hu
   let p1:=fun hu=>k540 hu a0 p0 a2 a4 a3
   let p2:=fun hu=>k754 hu a0 a8
   let p3:=nn (fun hu=>k10 a6 hu p2)
   let p4:=fun hu=>k413 p3 hu
   let p5:=nn (fun hu=>k51 hu p4 a1)
   let p6:=fun hu=>k237 hu p5
   let p7:=fun hu=>k167 p3 hu
   let p8:=nn (fun hu=>k608 p7 hu)
   let p9:=fun hu=>k180 hu p8
   let p10:=nn (fun hu=>k4 p6 hu p9)
   let p11:=fun hu=>k251 p10 hu
   let p12:=fun hu=>k299 p5 hu
   let p13:=nn (fun hu=>k104 p12 a2 hu)
   let p14:=fun hu=>k131 hu p13
   k60 p1 p11 p14
  have k758:c 54 = 2 → c 9 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k724 hu a2)
   let p1:=fun hu=>k745 hu a1 p0
   let p2:=nn (fun hu=>k35 a2 hu p1)
   let p3:=fun hu=>k314 hu p0
   let p4:=fun hu=>k753 hu p2 p3
   let p5:=nn (fun hu=>k20 hu p4 a1)
   let p6:=fun hu=>k219 p5 hu
   let p7:=fun hu=>k176 hu p0
   let p8:=fun hu=>k342 hu a0
   let p9:=fun hu=>k248 p2 hu
   let p10:=fun hu=>k755 hu p8 p6 p9
   let p11:=nn (fun hu=>k15 p7 hu p10)
   let p12:=fun hu=>k186 p11 hu
   let p13:=nn (fun hu=>k55 p6 p12 hu)
   let p14:=fun hu=>k203 hu p13
   let p15:=fun hu=>k223 p11 hu
   let p16:=fun hu=>k165 a0 hu
   let p17:=fun hu=>k253 p5 hu
   let p18:=fun hu=>k213 hu p5
   let p19:=nn (fun hu=>k757 hu p14 p15 p16 p17 p6 p18 p4 p2)
   let p20:=fun hu=>k33 p19 hu
   let p21:=fun hu=>k325 p19 hu
   let p22:=nn (fun hu=>k756 hu p11 p6 p2 p0)
   let p23:=fun hu=>k358 p22 hu
   let p24:=nn (fun hu=>k73 p21 p23 hu)
   let p25:=fun hu=>k273 hu p24
   let p26:=fun hu=>k407 p2 hu
   let p27:=fun hu=>k321 p2 hu
   let p28:=fun hu=>k111 p2 hu
   let p29:=fun hu=>k380 p19 hu
   let p30:=fun hu=>k290 hu p24
   let p31:=nn (fun hu=>k671 hu p20 p25 p26 p27 p28 p29 p14 p30 a2)
   let p32:=fun hu=>k676 hu p31 p26 p9 p10 p15 p23
   let p33:=nn (fun hu=>k60 p32 hu p30)
   k251 p31 p33
  have k759:c 14 = 0 → c 24 ≠ 2 → c 39 ≠ 1 → c 58 ≠ 1 → c 7 ≠ 2 → c 15 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k33 a0 hu
   let p1:=fun hu=>k325 a0 hu
   let p2:=nn (fun hu=>k73 p1 a2 hu)
   let p3:=fun hu=>k273 hu p2
   let p4:=fun hu=>k407 a5 hu
   let p5:=fun hu=>k321 a5 hu
   let p6:=fun hu=>k111 a5 hu
   let p7:=fun hu=>k380 a0 hu
   let p8:=fun hu=>k290 hu p2
   let p9:=nn (fun hu=>k671 hu p0 p3 p4 p5 p6 p7 a1 p8 a6)
   let p10:=fun hu=>k248 a5 hu
   let p11:=fun hu=>k676 hu p9 p4 p10 a4 a3 a2
   let p12:=nn (fun hu=>k60 p11 hu p8)
   k251 p9 p12
  have k760:c 7 = 1 → c 9 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k724 hu a2)
   let p1:=fun hu=>k745 hu a1 p0
   let p2:=nn (fun hu=>k35 a2 hu p1)
   let p3:=fun hu=>k314 hu p0
   let p4:=fun hu=>k753 hu p2 p3
   let p5:=nn (fun hu=>k20 hu p4 a1)
   let p6:=fun hu=>k219 p5 hu
   let p7:=fun hu=>k186 a0 hu
   let p8:=nn (fun hu=>k55 p6 p7 hu)
   let p9:=fun hu=>k203 hu p8
   let p10:=nn (fun hu=>k756 hu a0 p6 p2 p0)
   let p11:=fun hu=>k358 p10 hu
   let p12:=fun hu=>k223 a0 hu
   let p13:=fun hu=>k17 a0 hu
   let p14:=fun hu=>k759 hu p9 p11 p12 p13 p2 a2
   let p15:=fun hu=>k253 p5 hu
   let p16:=fun hu=>k213 hu p5
   let p17:=nn (fun hu=>k757 p14 p9 p12 hu p15 p6 p16 p4 p2)
   let p18:=fun hu=>k385 hu p17
   let p19:=fun hu=>k754 hu p14 p2
   let p20:=fun hu=>k407 p2 hu
   let p21:=fun hu=>k111 p2 hu
   let p22:=nn (fun hu=>k668 hu p4 p18 p19 p20 p21 p9)
   let p23:=fun hu=>k205 a0 hu
   let p24:=fun hu=>k676 hu p22 p20 p23 p13 p12 p11
   let p25:=nn (fun hu=>k60 p24 hu p18)
   k251 p22 p25
  have k761:c 9 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k724 hu a1)
   let p1:=fun hu=>k314 hu p0
   let p2:=fun hu=>k745 hu a0 p0
   let p3:=nn (fun hu=>k35 a1 hu p2)
   let p4:=fun hu=>k111 p3 hu
   let p5:=fun hu=>k758 hu a0 a1
   let p6:=fun hu=>k176 hu p0
   let p7:=fun hu=>k760 hu a0 a1
   let p8:=nn (fun hu=>k15 p6 p7 hu)
   let p9:=fun hu=>k753 hu p3 p1
   let p10:=nn (fun hu=>k20 hu p9 a0)
   let p11:=fun hu=>k219 p10 hu
   let p12:=fun hu=>k248 p3 hu
   let p13:=nn (fun hu=>k755 p8 hu p11 p12)
   let p14:=fun hu=>k46 hu p13
   let p15:=fun hu=>k407 p3 hu
   let p16:=fun hu=>k667 hu p5 p14 p15
   let p17:=fun hu=>k328 p10 hu
   let p18:=nn (fun hu=>k95 p17 hu p5)
   let p19:=fun hu=>k143 hu p18
   let p20:=nn (fun hu=>k26 p16 p19 hu)
   let p21:=fun hu=>k227 p20 hu
   let p22:=nn (fun hu=>k59 hu p4 p21)
   let p23:=fun hu=>k113 p22 hu
   let p24:=nn (fun hu=>k705 p23 hu)
   let p25:=fun hu=>k334 p20 hu
   let p26:=nn (fun hu=>k690 p24 p25 hu)
   let p27:=fun hu=>k251 p26 hu
   let p28:=fun hu=>k350 hu p24
   let p29:=fun hu=>k596 hu p5 p16 p28
   let p30:=fun hu=>k164 p18 hu
   let p31:=nn (fun hu=>k106 p29 p30 hu)
   let p32:=fun hu=>k385 hu p31
   let p33:=nn (fun hu=>k60 hu p27 p32)
   let p34:=fun hu=>k129 p33 hu
   let p35:=fun hu=>k224 p8 hu
   let p36:=nn (fun hu=>k104 p34 hu p35)
   let p37:=fun hu=>k338 hu p36
   let p38:=fun hu=>k288 p33 hu
   let p39:=fun hu=>k253 p10 hu
   let p40:=fun hu=>k212 hu p31
   let p41:=nn (fun hu=>k63 p39 hu p40)
   let p42:=fun hu=>k272 p41 hu
   let p43:=nn (fun hu=>k73 p38 p42 hu)
   let p44:=fun hu=>k359 hu p43
   k18 p1 p37 p44
  have k762:c 28 = 0 → c 0 ≠ 2 → c 58 ≠ 2 → c 15 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 a0 hu
   let p1:=nn (fun hu=>k724 hu a4)
   let p2:=fun hu=>k314 hu p1
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k104 p3 hu a2)
   let p5:=fun hu=>k338 hu p4
   let p6:=nn (fun hu=>k18 p2 p5 hu)
   let p7:=fun hu=>k359 p6 hu
   let p8:=nn (fun hu=>k73 p0 hu p7)
   let p9:=fun hu=>k272 hu p8
   let p10:=nn (fun hu=>k761 hu a4)
   let p11:=fun hu=>k255 p10 hu
   let p12:=nn (fun hu=>k63 hu p9 p11)
   let p13:=fun hu=>k182 a3 hu
   let p14:=nn (fun hu=>k749 p6 hu p0 p13)
   let p15:=fun hu=>k33 hu p14
   let p16:=fun hu=>k364 a3 hu
   let p17:=fun hu=>k677 hu p15 a1 p16
   let p18:=fun hu=>k258 p14 hu
   let p19:=nn (fun hu=>k99 hu p17 p18)
   k172 p12 p19
  have k763:c 1 = 1 → c 7 = 2 → c 15 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k761 hu a3)
   let p1:=fun hu=>k248 a2 hu
   let p2:=fun hu=>k206 a1 hu
   let p3:=nn (fun hu=>k38 hu p1 p2)
   let p4:=fun hu=>k311 p3 hu
   let p5:=fun hu=>k179 a0 hu
   let p6:=nn (fun hu=>k608 p5 hu)
   let p7:=fun hu=>k276 hu p6
   let p8:=fun hu=>k224 a1 hu
   let p9:=fun hu=>k762 hu p7 p8 a2 a3
   let p10:=fun hu=>k251 a0 hu
   let p11:=nn (fun hu=>k60 p9 p10 hu)
   let p12:=fun hu=>k385 p11 hu
   let p13:=fun hu=>k400 a0 hu
   let p14:=fun hu=>k407 a2 hu
   let p15:=nn (fun hu=>k678 p0 p4 hu p12 p13 p14)
   let p16:=fun hu=>k172 p15 hu
   let p17:=nn (fun hu=>k724 hu a3)
   let p18:=fun hu=>k314 hu p17
   let p19:=fun hu=>k271 p15 hu
   let p20:=fun hu=>k290 p11 hu
   let p21:=nn (fun hu=>k73 p19 hu p20)
   let p22:=fun hu=>k358 hu p21
   let p23:=nn (fun hu=>k18 p18 p22 hu)
   let p24:=fun hu=>k182 a2 hu
   let p25:=nn (fun hu=>k749 p23 hu p19 p24)
   let p26:=fun hu=>k33 hu p25
   let p27:=fun hu=>k364 a2 hu
   let p28:=fun hu=>k677 hu p26 p7 p27
   let p29:=fun hu=>k258 p25 hu
   k99 p16 p28 p29
  have k764:c 39 = 1 → c 56 ≠ 1 → c 8 = 2 → c 36 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k63 hu p0 a4)
   let p2:=fun hu=>k172 p1 hu
   let p3:=fun hu=>k74 hu a0
   let p4:=nn (fun hu=>k749 a2 hu p3 a3)
   let p5:=fun hu=>k258 p4 hu
   k99 p2 a1 p5
  have k765:c 29 ≠ 0 → c 60 ≠ 2 → c 1 ≠ 1 → c 20 ≠ 0 → c 15 = 1 → c 9 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k407 a4 hu
   let p1:=nn (fun hu=>k678 a5 a3 a0 a1 hu p0)
   let p2:=fun hu=>k111 a4 hu
   let p3:=fun hu=>k683 hu a5 a3 a0 a2 p0 p2
   let p4:=nn (fun hu=>k705 p3 hu)
   k350 p1 p4
  have k766:c 28 = 2 → c 7 = 2 → c 15 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k385 a0 hu
   let p1:=fun hu=>k763 hu a1 a2 a3
   let p2:=fun hu=>k248 a2 hu
   let p3:=fun hu=>k206 a1 hu
   let p4:=nn (fun hu=>k38 hu p2 p3)
   let p5:=fun hu=>k311 p4 hu
   let p6:=nn (fun hu=>k761 hu a3)
   let p7:=nn (fun hu=>k765 hu p0 p1 p5 a2 p6)
   let p8:=fun hu=>k271 p7 hu
   let p9:=fun hu=>k290 a0 hu
   let p10:=nn (fun hu=>k73 p8 hu p9)
   let p11:=nn (fun hu=>k724 hu a3)
   let p12:=fun hu=>k314 hu p11
   let p13:=fun hu=>k358 hu p10
   let p14:=nn (fun hu=>k18 p12 p13 hu)
   let p15:=fun hu=>k182 a2 hu
   let p16:=fun hu=>k255 p6 hu
   let p17:=nn (fun hu=>k764 p10 hu p14 p15 p16)
   let p18:=nn (fun hu=>k749 p14 hu p8 p15)
   let p19:=fun hu=>k33 hu p18
   let p20:=fun hu=>k364 a2 hu
   let p21:=nn (fun hu=>k677 p17 p19 hu p20)
   k746 p21 p19 a2
  have k767:c 7 = 2 → c 15 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k761 hu a2)
   let p1:=fun hu=>k330 p0 hu
   let p2:=fun hu=>k248 a1 hu
   let p3:=fun hu=>k206 a0 hu
   let p4:=nn (fun hu=>k38 hu p2 p3)
   let p5:=fun hu=>k311 p4 hu
   let p6:=fun hu=>k407 a1 hu
   let p7:=fun hu=>k667 hu p1 p5 p6
   let p8:=fun hu=>k763 hu a0 a1 a2
   let p9:=fun hu=>k111 a1 hu
   let p10:=fun hu=>k766 hu a0 a1 a2
   let p11:=fun hu=>k664 hu p7 p1 p8 p9 p10
   let p12:=fun hu=>k747 p8 hu p7 p10 p9
   let p13:=nn (fun hu=>k765 hu p12 p8 p5 a1 p0)
   let p14:=fun hu=>k210 p13 hu
   let p15:=fun hu=>k641 hu p14 p8 p10
   let p16:=fun hu=>k690 hu p15 p8
   k705 p11 p16
  have k768:c 1 ≠ 1 → c 28 ≠ 2 → c 60 ≠ 0 → c 11 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k751 a0 a2 a1 hu a4)
   let p1:=fun hu=>k747 a0 hu a3 a1 a4
   let p2:=nn (fun hu=>k106 a2 hu p1)
   k164 p0 p2
  have k769:c 28 ≠ 2 → c 60 ≠ 0 → c 15 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k761 hu a3)
   let p1:=fun hu=>k330 p0 hu
   let p2:=nn (fun hu=>k724 hu a3)
   let p3:=fun hu=>k176 hu p2
   let p4:=fun hu=>k767 hu a2 a3
   let p5:=nn (fun hu=>k15 p3 hu p4)
   let p6:=fun hu=>k186 p5 hu
   let p7:=fun hu=>k221 p0 hu
   let p8:=nn (fun hu=>k55 hu p6 p7)
   let p9:=fun hu=>k360 hu p8
   let p10:=fun hu=>k407 a2 hu
   let p11:=fun hu=>k667 hu p1 p9 p10
   let p12:=fun hu=>k111 a2 hu
   let p13:=nn (fun hu=>k768 hu a0 a1 p11 p12)
   let p14:=fun hu=>k251 p13 hu
   let p15:=nn (fun hu=>k60 hu p14 a0)
   let p16:=fun hu=>k179 p13 hu
   let p17:=nn (fun hu=>k608 p16 hu)
   let p18:=fun hu=>k276 hu p17
   let p19:=fun hu=>k201 hu p8
   let p20:=fun hu=>k238 p13 hu
   let p21:=nn (fun hu=>k51 p19 p20 hu)
   let p22:=fun hu=>k301 p21 hu
   k762 p15 p18 p22 a2 a3
  have k770:c 29 = 0 → c 15 = 1 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=fun hu=>k210 a0 hu
   let p2:=nn (fun hu=>k769 hu p1 a1 a2)
   let p3:=fun hu=>k290 p2 hu
   let p4:=nn (fun hu=>k73 p0 hu p3)
   let p5:=nn (fun hu=>k724 hu a2)
   let p6:=fun hu=>k314 hu p5
   let p7:=fun hu=>k358 hu p4
   let p8:=nn (fun hu=>k18 p6 p7 hu)
   let p9:=fun hu=>k182 a1 hu
   let p10:=fun hu=>k65 a0 hu
   let p11:=nn (fun hu=>k764 p4 hu p8 p9 p10)
   let p12:=nn (fun hu=>k749 p8 hu p0 p9)
   let p13:=fun hu=>k33 hu p12
   let p14:=fun hu=>k364 a1 hu
   let p15:=nn (fun hu=>k677 p11 p13 hu p14)
   k746 p15 p13 a1
  have k771:c 60 ≠ 2 → c 29 ≠ 0 → c 20 ≠ 0 → c 15 = 1 → c 9 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k765 a1 a0 hu a2 a3 a4)
   let p1:=fun hu=>k407 a3 hu
   let p2:=nn (fun hu=>k678 a4 a2 a1 a0 hu p1)
   k400 p0 p2
  have k772:c 15 = 1 → c 15 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k770 hu a0 a1
   let p1:=nn (fun hu=>k724 hu a1)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k767 hu a0 a1
   let p4:=nn (fun hu=>k15 p2 hu p3)
   let p5:=fun hu=>k186 p4 hu
   let p6:=nn (fun hu=>k761 hu a1)
   let p7:=fun hu=>k221 p6 hu
   let p8:=nn (fun hu=>k55 hu p5 p7)
   let p9:=fun hu=>k360 hu p8
   let p10:=nn (fun hu=>k771 hu p0 p9 a0 p6)
   let p11:=fun hu=>k385 hu p10
   let p12:=fun hu=>k107 hu p10
   k769 p11 p12 a0 a1
  have k773:c 1 = 1 → c 58 ≠ 1 → c 24 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k60 hu p0 a3)
   let p2:=fun hu=>k129 p1 hu
   let p3:=fun hu=>k238 a0 hu
   let p4:=nn (fun hu=>k51 a2 p3 hu)
   let p5:=fun hu=>k301 p4 hu
   k104 p2 a1 p5
  have k774:c 39 = 2 → c 1 ≠ 1 → c 60 = 2 → c 56 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k162 hu a2
   let p1:=fun hu=>k690 hu p0 a1
   let p2:=nn (fun hu=>k705 hu p1)
   let p3:=fun hu=>k409 hu p2
   let p4:=fun hu=>k772 hu a4
   let p5:=nn (fun hu=>k35 a4 p4 hu)
   let p6:=fun hu=>k322 p5 hu
   let p7:=nn (fun hu=>k40 p3 hu p6)
   let p8:=fun hu=>k318 hu p7
   let p9:=fun hu=>k365 p5 hu
   let p10:=nn (fun hu=>k711 a1 hu a4)
   let p11:=fun hu=>k314 hu p10
   let p12:=fun hu=>k359 hu a0
   let p13:=nn (fun hu=>k18 p11 hu p12)
   let p14:=fun hu=>k244 p13 hu
   let p15:=fun hu=>k183 p5 hu
   let p16:=nn (fun hu=>k70 hu p14 p15)
   let p17:=fun hu=>k380 hu p16
   let p18:=nn (fun hu=>k595 p8 a3 hu p9 p17)
   let p19:=fun hu=>k327 hu a0
   let p20:=fun hu=>k408 p5 hu
   let p21:=fun hu=>k90 p10 hu
   let p22:=fun hu=>k249 p5 hu
   let p23:=nn (fun hu=>k491 p19 p20 p9 p21 p22 p15 p8 a1 hu a2 p6)
   let p24:=fun hu=>k167 p23 hu
   let p25:=nn (fun hu=>k608 p24 hu)
   k276 p18 p25
  have k775:c 1 ≠ 1 → c 60 = 2 → c 29 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 hu a1
   let p1:=nn (fun hu=>k63 a2 hu p0)
   let p2:=fun hu=>k162 hu a1
   let p3:=fun hu=>k690 hu p2 a0
   let p4:=nn (fun hu=>k705 hu p3)
   let p5:=fun hu=>k409 hu p4
   let p6:=fun hu=>k772 hu a3
   let p7:=nn (fun hu=>k35 a3 p6 hu)
   let p8:=fun hu=>k322 p7 hu
   let p9:=nn (fun hu=>k40 p5 hu p8)
   let p10:=fun hu=>k318 hu p9
   let p11:=nn (fun hu=>k761 hu a3)
   let p12:=fun hu=>k23 hu p11
   let p13:=fun hu=>k408 p7 hu
   let p14:=fun hu=>k365 p7 hu
   let p15:=fun hu=>k183 p7 hu
   let p16:=fun hu=>k173 p1 hu
   let p17:=fun hu=>k272 p1 hu
   let p18:=fun hu=>k774 hu a0 a1 p16 a3
   let p19:=nn (fun hu=>k73 hu p17 p18)
   let p20:=fun hu=>k325 hu p19
   let p21:=nn (fun hu=>k595 p10 p16 hu p14 p20)
   let p22:=fun hu=>k262 p21 hu
   let p23:=fun hu=>k455 p22 p13 hu a1 p8
   let p24:=fun hu=>k249 p7 hu
   let p25:=nn (fun hu=>k711 a0 hu a3)
   let p26:=fun hu=>k90 p25 hu
   let p27:=nn (fun hu=>k652 a1 a0 hu p1 p10 p12 p13 p14 p8 p15 p23 p24 p26 p17)
   let p28:=fun hu=>k276 p21 hu
   let p29:=nn (fun hu=>k608 hu p28)
   k167 p27 p29
  have k776:c 60 = 2 → c 28 ≠ 2 → c 29 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k772 hu a3
   let p1:=nn (fun hu=>k35 a3 p0 hu)
   let p2:=nn (fun hu=>k775 hu a0 a2 a3)
   let p3:=fun hu=>k5 hu p2
   let p4:=fun hu=>k251 p2 hu
   let p5:=nn (fun hu=>k60 hu p4 a1)
   let p6:=fun hu=>k288 p5 hu
   let p7:=fun hu=>k212 hu a0
   let p8:=nn (fun hu=>k63 a2 hu p7)
   let p9:=fun hu=>k272 p8 hu
   let p10:=nn (fun hu=>k73 p6 p9 hu)
   let p11:=fun hu=>k327 hu p10
   let p12:=nn (fun hu=>k606 p1 a0 hu p3 p11)
   let p13:=fun hu=>k380 hu p12
   let p14:=nn (fun hu=>k724 hu a3)
   let p15:=fun hu=>k314 hu p14
   let p16:=fun hu=>k359 hu p10
   let p17:=nn (fun hu=>k18 p15 hu p16)
   let p18:=fun hu=>k338 p17 hu
   let p19:=nn (fun hu=>k773 p2 p18 hu a1)
   let p20:=fun hu=>k201 p19 hu
   let p21:=fun hu=>k129 p5 hu
   let p22:=nn (fun hu=>k104 p21 p18 hu)
   let p23:=nn (fun hu=>k445 p1 p13 p9 p20 hu p22)
   let p24:=fun hu=>k165 hu a0
   let p25:=nn (fun hu=>k761 hu a3)
   let p26:=fun hu=>k23 hu p25
   k673 p23 p24 p26 p20
  have k777:c 24 = 0 → c 58 ≠ 1 → c 20 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k724 hu a3)
   let p1:=fun hu=>k176 hu p0
   let p2:=fun hu=>k201 a0 hu
   let p3:=fun hu=>k772 hu a3
   let p4:=nn (fun hu=>k35 a3 p3 hu)
   let p5:=fun hu=>k249 p4 hu
   let p6:=fun hu=>k443 hu p2 p5 a2
   let p7:=fun hu=>k299 a0 hu
   let p8:=nn (fun hu=>k104 p7 a1 hu)
   let p9:=fun hu=>k224 hu p8
   k15 p1 p6 p9
  have k778:c 14 = 0 → c 39 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k724 hu a2)
   let p1:=fun hu=>k314 hu p0
   let p2:=fun hu=>k325 a0 hu
   let p3:=nn (fun hu=>k73 p2 a1 hu)
   let p4:=fun hu=>k359 hu p3
   let p5:=nn (fun hu=>k18 p1 hu p4)
   let p6:=fun hu=>k380 a0 hu
   let p7:=fun hu=>k772 hu a2
   let p8:=nn (fun hu=>k35 a2 p7 hu)
   let p9:=fun hu=>k183 p8 hu
   let p10:=nn (fun hu=>k70 p6 hu p9)
   k244 p5 p10
  have k779:c 0 = 2 → c 56 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=nn (fun hu=>k99 hu a1 p0)
   let p2:=fun hu=>k392 hu p1
   let p3:=fun hu=>k276 a0 hu
   let p4:=nn (fun hu=>k608 hu p3)
   let p5:=fun hu=>k167 hu p4
   k10 p2 p5 a2
  have k780:c 29 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k761 hu a1)
   let p1:=fun hu=>k23 hu p0
   let p2:=fun hu=>k215 hu p0
   let p3:=fun hu=>k600 hu p1 p2 a0
   let p4:=fun hu=>k779 hu p3 p2
   let p5:=fun hu=>k772 hu a1
   let p6:=nn (fun hu=>k35 a1 p5 hu)
   let p7:=fun hu=>k365 p6 hu
   let p8:=fun hu=>k255 p0 hu
   let p9:=nn (fun hu=>k63 a0 hu p8)
   let p10:=fun hu=>k272 p9 hu
   let p11:=fun hu=>k778 hu p10 a1
   let p12:=nn (fun hu=>k595 hu p3 p4 p7 p11)
   let p13:=fun hu=>k318 p12 hu
   let p14:=fun hu=>k322 p6 hu
   let p15:=nn (fun hu=>k40 hu p13 p14)
   let p16:=fun hu=>k409 p15 hu
   let p17:=nn (fun hu=>k705 p16 hu)
   let p18:=fun hu=>k330 p0 hu
   let p19:=fun hu=>k112 p6 hu
   let p20:=fun hu=>k602 p17 hu p18 p19
   let p21:=fun hu=>k211 p9 hu
   let p22:=nn (fun hu=>k106 p20 p21 hu)
   let p23:=fun hu=>k385 hu p22
   k776 p22 p23 a0 a1
  have k781:c 0 = 1 → c 14 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k780 hu a2)
   let p1:=fun hu=>k271 p0 hu
   let p2:=fun hu=>k172 p0 hu
   let p3:=fun hu=>k261 a0 hu
   let p4:=nn (fun hu=>k99 p2 p3 hu)
   let p5:=fun hu=>k258 hu p4
   let p6:=nn (fun hu=>k31 a1 hu p5)
   let p7:=fun hu=>k326 p6 hu
   let p8:=nn (fun hu=>k73 p1 p7 hu)
   let p9:=fun hu=>k290 hu p8
   let p10:=fun hu=>k210 p0 hu
   let p11:=fun hu=>k318 a0 hu
   let p12:=fun hu=>k772 hu a2
   let p13:=nn (fun hu=>k35 a2 p12 hu)
   let p14:=fun hu=>k322 p13 hu
   let p15:=nn (fun hu=>k40 hu p11 p14)
   let p16:=fun hu=>k409 p15 hu
   let p17:=nn (fun hu=>k705 p16 hu)
   let p18:=fun hu=>k114 hu p17
   let p19:=fun hu=>k112 p13 hu
   let p20:=nn (fun hu=>k59 hu p18 p19)
   let p21:=fun hu=>k225 hu p20
   let p22:=nn (fun hu=>k768 hu p9 p10 p21 p18)
   let p23:=nn (fun hu=>k724 hu a2)
   let p24:=fun hu=>k314 hu p23
   let p25:=fun hu=>k381 p6 hu
   let p26:=fun hu=>k749 hu p5 p1 p25
   let p27:=nn (fun hu=>k18 p24 hu p26)
   let p28:=fun hu=>k338 p27 hu
   let p29:=nn (fun hu=>k773 p22 p28 hu p9)
   let p30:=nn (fun hu=>k777 p29 p28 hu a2)
   let p31:=nn (fun hu=>k761 hu a2)
   let p32:=fun hu=>k330 p31 hu
   let p33:=fun hu=>k23 hu p31
   let p34:=fun hu=>k201 p29 hu
   k673 p30 p32 p33 p34
  have k782:c 17 = 0 → c 0 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k409 a0 hu
   let p1:=nn (fun hu=>k705 p0 hu)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k317 hu a0
   let p4:=nn (fun hu=>k2 p3 a1 hu)
   let p5:=fun hu=>k276 p4 hu
   let p6:=nn (fun hu=>k608 hu p5)
   k636 p2 p6
  have k783:c 1 ≠ 1 → c 14 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k761 hu a2)
   let p1:=nn (fun hu=>k780 hu a2)
   let p2:=fun hu=>k772 hu a2
   let p3:=nn (fun hu=>k35 a2 p2 hu)
   let p4:=fun hu=>k408 p3 hu
   let p5:=fun hu=>k365 p3 hu
   let p6:=nn (fun hu=>k711 a0 hu a2)
   let p7:=fun hu=>k90 p6 hu
   let p8:=fun hu=>k249 p3 hu
   let p9:=fun hu=>k183 p3 hu
   let p10:=fun hu=>k781 hu a1 a2
   let p11:=fun hu=>k172 p1 hu
   let p12:=fun hu=>k485 hu p11 p5 p10
   let p13:=nn (fun hu=>k31 a1 p12 hu)
   let p14:=fun hu=>k258 p13 hu
   let p15:=nn (fun hu=>k99 p11 hu p14)
   let p16:=fun hu=>k393 hu p15
   let p17:=fun hu=>k322 p3 hu
   let p18:=fun hu=>k486 p1 p4 p5 p7 p8 p9 p10 a0 p16 hu p17
   let p19:=fun hu=>k64 p1 hu
   let p20:=nn (fun hu=>k709 p0 p18 hu a0 p19)
   let p21:=fun hu=>k782 hu p10
   let p22:=nn (fun hu=>k40 p21 hu p17)
   let p23:=fun hu=>k410 p22 hu
   let p24:=nn (fun hu=>k705 hu p23)
   let p25:=fun hu=>k113 hu p24
   let p26:=fun hu=>k112 p3 hu
   let p27:=nn (fun hu=>k59 p25 hu p26)
   k226 p20 p27
  have k784:c 14 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k761 hu a1)
   let p1:=fun hu=>k772 hu a1
   let p2:=nn (fun hu=>k35 a1 p1 hu)
   let p3:=nn (fun hu=>k783 hu a0 a1)
   let p4:=fun hu=>k400 p3 hu
   let p5:=nn (fun hu=>k780 hu a1)
   let p6:=fun hu=>k172 p5 hu
   let p7:=fun hu=>k365 p2 hu
   let p8:=fun hu=>k781 hu a0 a1
   let p9:=fun hu=>k485 hu p6 p7 p8
   let p10:=fun hu=>k64 p5 hu
   let p11:=nn (fun hu=>k722 p0 p2 hu p4 p9 p10)
   let p12:=fun hu=>k179 p3 hu
   let p13:=nn (fun hu=>k608 p12 hu)
   k276 p11 p13
  have k785:c 40 = 1 → c 15 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k761 hu a1)
   let p1:=fun hu=>k333 hu a0
   let p2:=fun hu=>k400 hu a0
   let p3:=nn (fun hu=>k780 hu a1)
   let p4:=fun hu=>k64 p3 hu
   let p5:=nn (fun hu=>k709 p0 hu p1 p2 p4)
   let p6:=fun hu=>k772 hu a1
   let p7:=nn (fun hu=>k35 a1 p6 hu)
   let p8:=fun hu=>k365 p7 hu
   let p9:=fun hu=>k322 p7 hu
   let p10:=nn (fun hu=>k711 p2 hu a1)
   let p11:=fun hu=>k90 p10 hu
   let p12:=fun hu=>k249 p7 hu
   let p13:=fun hu=>k183 p7 hu
   let p14:=fun hu=>k408 p7 hu
   let p15:=nn (fun hu=>k784 hu a1)
   let p16:=nn (fun hu=>k778 p15 hu a1)
   k706 p5 p8 p9 p11 p12 p13 p14 p2 p16
  have k786:c 15 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k761 hu a0)
   let p1:=fun hu=>k772 hu a0
   let p2:=nn (fun hu=>k35 a0 p1 hu)
   let p3:=fun hu=>k785 hu a0
   let p4:=nn (fun hu=>k784 hu a0)
   let p5:=fun hu=>k32 p4 hu
   let p6:=nn (fun hu=>k780 hu a0)
   let p7:=fun hu=>k64 p6 hu
   let p8:=nn (fun hu=>k722 p0 p2 hu p3 p5 p7)
   let p9:=fun hu=>k276 p8 hu
   let p10:=nn (fun hu=>k608 hu p9)
   let p11:=nn (fun hu=>k636 hu p10)
   let p12:=fun hu=>k145 p11 hu
   let p13:=nn (fun hu=>k705 hu p12)
   let p14:=fun hu=>k112 p2 hu
   let p15:=nn (fun hu=>k716 p13 p14 hu p3)
   let p16:=fun hu=>k408 p2 hu
   let p17:=fun hu=>k365 p2 hu
   let p18:=nn (fun hu=>k724 hu a0)
   let p19:=fun hu=>k90 p18 hu
   let p20:=fun hu=>k249 p2 hu
   let p21:=fun hu=>k183 p2 hu
   let p22:=fun hu=>k3 hu p8
   let p23:=fun hu=>k179 hu p10
   let p24:=fun hu=>k215 hu p0
   let p25:=nn (fun hu=>k779 p8 hu p24)
   let p26:=fun hu=>k393 hu p25
   let p27:=fun hu=>k322 p2 hu
   let p28:=fun hu=>k486 p6 p16 p17 p19 p20 p21 p22 p23 p26 hu p27
   let p29:=nn (fun hu=>k709 p0 p28 hu p23 p7)
   k27 p15 p29
  have k787:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k110 hu a0
   k786 p0
  have k788:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k380 hu a0
   let p1:=fun hu=>k181 hu a0
   k784 p0 p1
  have k789:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k247 hu a0
   k786 p0
  have k790:c 49 = 0 → False :=fun a0=>
   let p0:=fun hu=>k277 hu a0
   k786 p0
  have k791:c 18 = 0 → False :=fun a0=>
   let p0:=fun hu=>k132 hu a0
   let p1:=fun hu=>k363 hu a0
   k784 p0 p1
  have k792:c 57 = 0 → False :=fun a0=>
   let p0:=fun hu=>k406 hu a0
   k786 p0
  have k793:c 7 = 2 → c 24 ≠ 0 → c 28 ≠ 2 → c 39 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=fun hu=>k470 hu a1 p0 a4
   let p2:=nn (fun hu=>k60 p1 hu a2)
   let p3:=fun hu=>k17 hu a0
   let p4:=fun hu=>k790 hu
   let p5:=fun hu=>k788 hu
   let p6:=nn (fun hu=>k469 p2 p3 p4 p5 hu p0)
   let p7:=fun hu=>k289 p2 hu
   let p8:=nn (fun hu=>k73 a3 p7 hu)
   k327 p6 p8
  have k794:c 4 ≠ 1 → c 60 = 2 → c 39 ≠ 0 → c 54 ≠ 2 → c 25 ≠ 2 → c 9 ≠ 1 → c 9 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k477 hu a6 a4 a0
   let p1:=fun hu=>k385 hu a1
   let p2:=fun hu=>k793 hu p0 p1 a2 a7
   let p3:=fun hu=>k162 hu a1
   let p4:=fun hu=>k690 hu p3 a7
   let p5:=nn (fun hu=>k705 hu p4)
   let p6:=fun hu=>k349 hu p5
   let p7:=nn (fun hu=>k77 p6 hu p3)
   let p8:=fun hu=>k333 hu p7
   let p9:=nn (fun hu=>k786 hu)
   let p10:=fun hu=>k471 hu p2 p8 p9 a3
   let p11:=nn (fun hu=>k55 p10 hu a4)
   let p12:=fun hu=>k186 hu p11
   let p13:=nn (fun hu=>k15 hu p12 p2)
   let p14:=fun hu=>k222 p13 hu
   let p15:=nn (fun hu=>k643 a6 a5 a0 hu p10)
   let p16:=fun hu=>k301 p15 hu
   let p17:=fun hu=>k470 hu p0 p16 a7
   let p18:=nn (fun hu=>k60 p17 hu p1)
   let p19:=fun hu=>k130 p18 hu
   k104 p14 p19 p16
  have k795:c 60 = 2 → c 39 ≠ 0 → c 56 ≠ 0 → c 54 ≠ 2 → c 25 ≠ 2 → c 9 ≠ 1 → c 9 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k794 hu a0 a1 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k167 p0 hu
   let p2:=nn (fun hu=>k608 p1 hu)
   let p3:=fun hu=>k180 hu p2
   let p4:=nn (fun hu=>k4 hu a7 p3)
   let p5:=fun hu=>k237 p4 hu
   let p6:=fun hu=>k413 p0 hu
   let p7:=nn (fun hu=>k51 p5 p6 hu)
   let p8:=fun hu=>k385 hu a0
   let p9:=fun hu=>k793 hu p5 p8 a1 a7
   let p10:=fun hu=>k162 hu a0
   let p11:=fun hu=>k690 hu p10 a7
   let p12:=nn (fun hu=>k705 hu p11)
   let p13:=fun hu=>k349 hu p12
   let p14:=nn (fun hu=>k77 p13 hu p10)
   let p15:=fun hu=>k333 hu p14
   let p16:=nn (fun hu=>k786 hu)
   let p17:=fun hu=>k471 hu p9 p15 p16 a3
   let p18:=fun hu=>k250 p4 hu
   let p19:=nn (fun hu=>k60 p18 hu p8)
   let p20:=fun hu=>k790 hu
   let p21:=fun hu=>k788 hu
   let p22:=fun hu=>k393 p0 hu
   let p23:=nn (fun hu=>k99 a2 p22 hu)
   let p24:=fun hu=>k258 hu p23
   let p25:=fun hu=>k301 p7 hu
   let p26:=nn (fun hu=>k469 p19 hu p20 p21 p24 p25)
   let p27:=nn (fun hu=>k585 p26 p25 hu p20)
   k687 p7 p17 p27 p20
  have k796:c 9 = 2 → c 29 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k255 a0 hu
   let p1:=nn (fun hu=>k63 hu a1 p0)
   let p2:=fun hu=>k271 p1 hu
   let p3:=fun hu=>k172 p1 hu
   let p4:=fun hu=>k330 a0 hu
   let p5:=fun hu=>k221 a0 hu
   let p6:=fun hu=>k23 hu a0
   let p7:=fun hu=>k22 hu a0
   let p8:=fun hu=>k795 hu p2 p3 p4 p5 p6 p7 a2
   let p9:=nn (fun hu=>k713 a0 hu p8 a1)
   let p10:=fun hu=>k792 hu
   let p11:=fun hu=>k210 p1 hu
   let p12:=nn (fun hu=>k106 p11 hu p8)
   let p13:=nn (fun hu=>k704 p12 p4 hu a2)
   let p14:=fun hu=>k136 p13 hu
   let p15:=nn (fun hu=>k102 p10 p14 hu)
   let p16:=fun hu=>k287 hu p15
   let p17:=nn (fun hu=>k431 p9 p6 hu p16)
   let p18:=fun hu=>k185 hu p17
   let p19:=fun hu=>k164 hu p12
   let p20:=fun hu=>k226 p13 hu
   let p21:=nn (fun hu=>k751 a2 p11 hu p19 p20)
   let p22:=fun hu=>k131 p21 hu
   let p23:=fun hu=>k290 p21 hu
   let p24:=nn (fun hu=>k73 p2 hu p23)
   let p25:=fun hu=>k358 hu p24
   let p26:=fun hu=>k790 hu
   let p27:=fun hu=>k585 hu p22 p25 p26
   let p28:=nn (fun hu=>k15 p18 p27 hu)
   let p29:=fun hu=>k789 hu
   let p30:=fun hu=>k340 hu p9
   let p31:=nn (fun hu=>k44 p30 hu p16)
   let p32:=fun hu=>k312 hu p31
   let p33:=nn (fun hu=>k38 p29 p32 hu)
   k206 p28 p33
  have k797:c 20 ≠ 1 → c 9 = 1 → c 20 ≠ 0 → c 25 ≠ 2 → c 60 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k548 a1 a3 a0 hu)
   let p1:=nn (fun hu=>k707 p0 a4 hu a5)
   let p2:=fun hu=>k792 hu
   let p3:=nn (fun hu=>k44 a2 a0 hu)
   let p4:=fun hu=>k287 p3 hu
   let p5:=nn (fun hu=>k102 p2 hu p4)
   k136 p1 p5
  have k798:c 8 = 1 → c 39 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k358 a0 hu
   let p1:=nn (fun hu=>k73 hu p0 a1)
   let p2:=fun hu=>k325 hu p1
   let p3:=fun hu=>k788 hu
   let p4:=fun hu=>k244 a0 hu
   let p5:=nn (fun hu=>k70 p3 p4 hu)
   let p6:=fun hu=>k382 hu p5
   k31 p2 a2 p6
  have k799:c 25 = 0 → c 25 ≠ 2 → c 7 ≠ 1 → c 60 ≠ 2 → c 9 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k789 hu
   let p1:=fun hu=>k185 hu a0
   let p2:=nn (fun hu=>k15 p1 a2 hu)
   let p3:=fun hu=>k206 p2 hu
   let p4:=nn (fun hu=>k38 p0 hu p3)
   let p5:=fun hu=>k219 hu a0
   let p6:=nn (fun hu=>k20 p5 hu a4)
   let p7:=fun hu=>k360 hu a0
   let p8:=nn (fun hu=>k797 hu p6 p7 a1 a3 a5)
   k312 p4 p8
  have k800:c 28 = 2 → c 60 ≠ 2 → c 29 ≠ 1 → c 18 = 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k353 hu a3
   let p1:=fun hu=>k131 a0 hu
   let p2:=fun hu=>k61 hu a0
   let p3:=fun hu=>k290 a0 hu
   let p4:=fun hu=>k133 hu a3
   let p5:=fun hu=>k798 hu p3 p4
   let p6:=fun hu=>k790 hu
   let p7:=fun hu=>k585 hu p1 p5 p6
   let p8:=fun hu=>k710 hu p1 p2 p7 a4
   let p9:=fun hu=>k796 hu a2 a4
   let p10:=fun hu=>k799 hu p8 p7 a1 p9 a4
   let p11:=nn (fun hu=>k55 p10 hu p8)
   let p12:=fun hu=>k220 hu p11
   let p13:=fun hu=>k653 hu p2 a4 p12 p1 p7
   let p14:=nn (fun hu=>k20 hu p12 p9)
   let p15:=fun hu=>k253 p14 hu
   let p16:=fun hu=>k600 hu p12 p13 p15
   let p17:=fun hu=>k779 hu p16 p13
   let p18:=nn (fun hu=>k2 hu p0 p17)
   let p19:=nn (fun hu=>k699 p15 hu p12 p13 a2)
   k260 p18 p19
  have k801:c 28 ≠ 0 → c 9 = 0 → c 7 ≠ 1 → c 58 ≠ 2 → c 28 ≠ 2 → c 18 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k60 a0 hu a4)
   let p1:=fun hu=>k130 p0 hu
   let p2:=nn (fun hu=>k104 hu p1 a3)
   let p3:=fun hu=>k790 hu
   let p4:=nn (fun hu=>k544 p2 hu p3 a2)
   let p5:=fun hu=>k213 hu a1
   let p6:=fun hu=>k21 a1 hu
   let p7:=fun hu=>k653 hu a0 a6 p6 a3 a2
   let p8:=nn (fun hu=>k10 p5 hu p7)
   let p9:=fun hu=>k791 hu
   let p10:=nn (fun hu=>k41 p9 hu a5)
   let p11:=fun hu=>k353 hu p10
   let p12:=fun hu=>k22 a1 hu
   let p13:=fun hu=>k337 hu p2
   let p14:=nn (fun hu=>k738 p8 p11 a5 hu p12 p13)
   k245 p4 p14
  have k802:c 9 = 0 → c 7 ≠ 1 → c 58 ≠ 2 → c 28 ≠ 2 → c 60 ≠ 2 → c 18 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k801 hu a0 a1 a2 a3 a5 a6)
   let p1:=fun hu=>k383 p0 hu
   let p2:=fun hu=>k641 hu p1 a6 a3
   let p3:=fun hu=>k690 hu p2 a6
   let p4:=nn (fun hu=>k705 hu p3)
   let p5:=fun hu=>k349 hu p4
   let p6:=nn (fun hu=>k106 p1 hu a4)
   let p7:=fun hu=>k161 hu p6
   k77 p5 p7 p2
  have k803:c 28 = 0 → c 4 ≠ 1 → c 58 ≠ 2 → c 60 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k470 a0 hu a2 a4)
   let p1:=fun hu=>k412 hu p0
   let p2:=fun hu=>k52 p0 hu
   let p3:=fun hu=>k383 a0 hu
   let p4:=nn (fun hu=>k106 p3 hu a3)
   let p5:=fun hu=>k161 hu p4
   let p6:=fun hu=>k726 hu p2 p5
   k10 p1 a1 p6
  have k804:c 7 ≠ 1 → c 58 ≠ 2 → c 28 ≠ 2 → c 60 ≠ 2 → c 9 ≠ 2 → c 18 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k802 hu a0 a1 a2 a3 a5 a6
   let p1:=nn (fun hu=>k20 p0 hu a4)
   let p2:=fun hu=>k214 hu p1
   let p3:=fun hu=>k803 hu p2 a1 a3 a6
   let p4:=fun hu=>k710 hu a1 p3 a0 a6
   let p5:=fun hu=>k799 hu p4 a0 a3 a4 a6
   let p6:=fun hu=>k220 p1 hu
   k55 p5 p6 p4
  have k805:c 58 ≠ 2 → c 60 ≠ 2 → c 29 ≠ 1 → c 18 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k791 hu
   let p1:=nn (fun hu=>k41 p0 hu a3)
   let p2:=fun hu=>k800 hu a1 a2 p1 a4
   let p3:=fun hu=>k796 hu a2 a4
   let p4:=nn (fun hu=>k804 hu a0 p2 a1 p3 a3 a4)
   let p5:=fun hu=>k790 hu
   let p6:=nn (fun hu=>k585 p4 a0 hu p5)
   let p7:=fun hu=>k133 hu p1
   let p8:=nn (fun hu=>k798 p6 hu p7)
   let p9:=fun hu=>k273 hu p8
   let p10:=nn (fun hu=>k63 hu a2 p9)
   let p11:=fun hu=>k210 p10 hu
   let p12:=fun hu=>k223 p4 hu
   let p13:=nn (fun hu=>k104 hu p12 a0)
   let p14:=fun hu=>k129 hu p13
   let p15:=nn (fun hu=>k60 p14 hu p2)
   let p16:=fun hu=>k384 p15 hu
   k106 p11 p16 a1
  have k806:c 28 = 1 → c 8 ≠ 2 → c 60 ≠ 2 → c 29 ≠ 1 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k384 a0 hu
   let p1:=nn (fun hu=>k106 hu p0 a2)
   let p2:=fun hu=>k210 hu p1
   let p3:=nn (fun hu=>k63 p2 a3 hu)
   let p4:=fun hu=>k273 p3 hu
   let p5:=fun hu=>k798 hu p4 a4
   let p6:=nn (fun hu=>k18 hu p5 a1)
   let p7:=fun hu=>k289 a0 hu
   let p8:=nn (fun hu=>k73 hu p7 p4)
   k357 p6 p8
  have k807:c 60 ≠ 2 → c 29 ≠ 1 → c 18 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k805 hu a0 a1 a2 a3)
   let p1:=fun hu=>k339 hu p0
   let p2:=fun hu=>k791 hu
   let p3:=nn (fun hu=>k41 p2 hu a2)
   let p4:=fun hu=>k133 hu p3
   let p5:=fun hu=>k806 hu p1 a0 a1 p4
   let p6:=fun hu=>k131 hu p0
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k383 p7 hu
   let p9:=fun hu=>k641 hu p8 a3 p6
   let p10:=fun hu=>k690 hu p9 a3
   let p11:=nn (fun hu=>k705 hu p10)
   let p12:=fun hu=>k349 hu p11
   let p13:=nn (fun hu=>k106 p8 hu a0)
   let p14:=fun hu=>k161 hu p13
   k77 p12 p14 p9
  have k808:c 29 ≠ 1 → c 18 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k807 hu a0 a1 a2)
   let p1:=fun hu=>k212 hu p0
   let p2:=nn (fun hu=>k63 hu a0 p1)
   let p3:=fun hu=>k253 hu p2
   let p4:=fun hu=>k796 hu a0 a2
   let p5:=nn (fun hu=>k20 p3 hu p4)
   let p6:=fun hu=>k220 p5 hu
   let p7:=fun hu=>k329 p5 hu
   let p8:=fun hu=>k165 hu p0
   let p9:=nn (fun hu=>k95 hu p7 p8)
   let p10:=fun hu=>k340 hu p9
   let p11:=fun hu=>k792 hu
   let p12:=fun hu=>k162 hu p0
   let p13:=fun hu=>k690 hu p12 a2
   let p14:=nn (fun hu=>k705 hu p13)
   let p15:=fun hu=>k349 hu p14
   let p16:=nn (fun hu=>k77 p15 hu p12)
   let p17:=fun hu=>k107 hu p0
   let p18:=nn (fun hu=>k640 p16 hu p17 p7)
   let p19:=fun hu=>k137 p18 hu
   let p20:=nn (fun hu=>k102 p11 hu p19)
   let p21:=fun hu=>k286 hu p20
   let p22:=nn (fun hu=>k44 p10 p21 hu)
   let p23:=fun hu=>k362 p22 hu
   let p24:=nn (fun hu=>k55 hu p6 p23)
   let p25:=fun hu=>k789 hu
   let p26:=fun hu=>k214 hu p5
   let p27:=fun hu=>k477 hu p3 p23 p26
   let p28:=fun hu=>k385 hu p0
   let p29:=fun hu=>k271 p2 hu
   let p30:=fun hu=>k793 hu p27 p28 p29 a2
   k438 p24 p25 p21 p30
  have k809:c 9 = 0 → c 4 ≠ 2 → c 14 ≠ 2 → c 28 ≠ 2 → c 9 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k213 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a1)
   let p2:=fun hu=>k167 p1 hu
   let p3:=nn (fun hu=>k608 p2 hu)
   let p4:=fun hu=>k180 hu p3
   let p5:=nn (fun hu=>k4 hu a5 p4)
   let p6:=fun hu=>k237 p5 hu
   let p7:=fun hu=>k219 a0 hu
   let p8:=fun hu=>k427 hu p7 a4 a1
   let p9:=nn (fun hu=>k51 p6 p8 hu)
   let p10:=fun hu=>k250 p5 hu
   let p11:=nn (fun hu=>k60 p10 hu a3)
   let p12:=fun hu=>k790 hu
   let p13:=fun hu=>k788 hu
   let p14:=fun hu=>k301 p9 hu
   let p15:=nn (fun hu=>k469 p11 hu p12 p13 a2 p14)
   let p16:=nn (fun hu=>k585 p15 p14 hu p12)
   k687 p9 p7 p16 p12
  have k810:c 39 ≠ 0 → c 60 = 2 → c 18 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k791 hu
   let p1:=nn (fun hu=>k41 p0 hu a2)
   let p2:=fun hu=>k133 hu p1
   let p3:=nn (fun hu=>k808 hu a2 a3)
   let p4:=fun hu=>k272 p3 hu
   let p5:=nn (fun hu=>k73 a0 p4 hu)
   let p6:=fun hu=>k327 hu p5
   let p7:=nn (fun hu=>k31 hu p2 p6)
   let p8:=fun hu=>k256 p7 hu
   let p9:=fun hu=>k165 hu a1
   let p10:=fun hu=>k173 p3 hu
   let p11:=nn (fun hu=>k99 p8 p10 hu)
   let p12:=fun hu=>k394 hu p11
   let p13:=fun hu=>k385 hu a1
   let p14:=fun hu=>k254 hu p3
   let p15:=fun hu=>k809 hu p12 p6 p13 p14 a3
   let p16:=nn (fun hu=>k20 p15 p14 hu)
   let p17:=fun hu=>k221 p16 hu
   k795 a1 a0 p8 p9 p17 p14 p15 a3
  have k811:c 39 = 0 → c 18 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k791 hu
   let p1:=nn (fun hu=>k41 p0 hu a1)
   let p2:=fun hu=>k353 hu p1
   let p3:=nn (fun hu=>k808 hu a1 a2)
   let p4:=fun hu=>k173 p3 hu
   let p5:=fun hu=>k325 hu a0
   let p6:=nn (fun hu=>k595 p2 p4 hu a1 p5)
   let p7:=nn (fun hu=>k779 p6 p4 hu)
   let p8:=fun hu=>k288 hu a0
   let p9:=fun hu=>k254 hu p3
   let p10:=fun hu=>k357 hu a0
   let p11:=fun hu=>k75 a0 hu
   let p12:=fun hu=>k133 hu p1
   let p13:=fun hu=>k798 hu p11 p12
   let p14:=nn (fun hu=>k18 p10 p13 hu)
   let p15:=fun hu=>k339 p14 hu
   let p16:=fun hu=>k790 hu
   let p17:=fun hu=>k585 hu p15 p13 p16
   k653 p7 p8 a2 p9 p15 p17
  have k812:c 7 = 1 → c 11 ≠ 1 → c 54 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k17 a0 hu
   let p3:=nn (fun hu=>k786 hu)
   k471 p1 p2 a1 p3 a2
  have k813:c 18 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k808 hu a0 a1)
   let p1:=fun hu=>k211 p0 hu
   let p2:=fun hu=>k811 hu a0 a1
   let p3:=fun hu=>k810 p2 hu a0 a1
   let p4:=nn (fun hu=>k106 hu p1 p3)
   let p5:=fun hu=>k163 hu p4
   let p6:=fun hu=>k791 hu
   let p7:=nn (fun hu=>k41 p6 hu a0)
   let p8:=fun hu=>k133 hu p7
   let p9:=fun hu=>k272 p0 hu
   let p10:=nn (fun hu=>k73 p2 p9 hu)
   let p11:=fun hu=>k327 hu p10
   let p12:=nn (fun hu=>k31 hu p8 p11)
   let p13:=fun hu=>k256 p12 hu
   let p14:=fun hu=>k173 p0 hu
   let p15:=nn (fun hu=>k99 p13 p14 hu)
   let p16:=fun hu=>k394 hu p15
   let p17:=fun hu=>k290 hu p10
   let p18:=fun hu=>k254 hu p0
   let p19:=fun hu=>k809 hu p16 p11 p17 p18 a1
   let p20:=nn (fun hu=>k20 p19 p18 hu)
   let p21:=fun hu=>k330 p20 hu
   let p22:=nn (fun hu=>k95 p5 hu p21)
   let p23:=fun hu=>k143 hu p22
   let p24:=fun hu=>k221 p20 hu
   let p25:=fun hu=>k812 hu p23 p21 p24
   let p26:=fun hu=>k790 hu
   let p27:=fun hu=>k383 hu p4
   let p28:=nn (fun hu=>k60 p27 hu p17)
   let p29:=fun hu=>k788 hu
   let p30:=nn (fun hu=>k558 p25 p26 p28 p29 p11 p16 p18 hu)
   let p31:=nn (fun hu=>k477 p30 p19 p24 hu)
   let p32:=fun hu=>k167 p31 hu
   let p33:=fun hu=>k237 hu p30
   let p34:=nn (fun hu=>k4 p33 a1 hu)
   let p35:=fun hu=>k180 p34 hu
   k608 p32 p35
  have k814:c 24 = 0 → c 9 = 2 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k22 hu a1
   let p1:=fun hu=>k221 a1 hu
   let p2:=nn (fun hu=>k477 a0 p0 p1 hu)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k237 hu a0
   let p5:=nn (fun hu=>k4 p4 a2 hu)
   let p6:=fun hu=>k180 p5 hu
   k608 p3 p6
  have k815:c 58 ≠ 2 → c 9 = 2 → c 7 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k796 a1 hu a3)
   let p1:=fun hu=>k272 p0 hu
   let p2:=fun hu=>k814 hu a1 a3
   let p3:=fun hu=>k470 hu p2 a0 a3
   let p4:=fun hu=>k790 hu
   let p5:=fun hu=>k788 hu
   let p6:=nn (fun hu=>k813 hu a3)
   let p7:=fun hu=>k134 hu p6
   let p8:=fun hu=>k469 hu a2 p4 p5 p7 a0
   let p9:=nn (fun hu=>k60 p3 p8 hu)
   let p10:=fun hu=>k290 p9 hu
   let p11:=nn (fun hu=>k73 hu p1 p10)
   let p12:=fun hu=>k357 hu p11
   let p13:=fun hu=>k325 hu p11
   let p14:=nn (fun hu=>k31 p13 hu p7)
   let p15:=fun hu=>k381 p14 hu
   let p16:=nn (fun hu=>k70 p5 p15 hu)
   let p17:=fun hu=>k245 hu p16
   let p18:=nn (fun hu=>k18 p12 hu p17)
   let p19:=fun hu=>k544 hu p17 p4 a2
   let p20:=nn (fun hu=>k104 p19 hu a0)
   k338 p18 p20
  have k816:c 9 = 2 → c 7 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k814 hu a0 a2
   let p1:=nn (fun hu=>k815 hu a0 a1 a2)
   let p2:=fun hu=>k301 hu p1
   let p3:=nn (fun hu=>k51 p0 hu p2)
   let p4:=fun hu=>k224 hu p1
   let p5:=nn (fun hu=>k15 hu a1 p4)
   let p6:=fun hu=>k185 p5 hu
   let p7:=fun hu=>k23 hu a0
   let p8:=fun hu=>k215 hu a0
   k427 p3 p6 p7 p8
  have k817:c 9 ≠ 1 → c 25 ≠ 0 → c 24 = 1 → c 8 ≠ 2 → c 28 ≠ 2 → c 9 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k427 a2 a1 a0 hu)
   let p1:=fun hu=>k168 p0 hu
   let p2:=nn (fun hu=>k608 hu p1)
   let p3:=nn (fun hu=>k636 hu p2)
   let p4:=fun hu=>k145 p3 hu
   let p5:=nn (fun hu=>k705 hu p4)
   let p6:=fun hu=>k349 hu p5
   let p7:=nn (fun hu=>k20 hu a0 a5)
   let p8:=fun hu=>k253 p7 hu
   let p9:=fun hu=>k275 hu p2
   let p10:=nn (fun hu=>k813 hu a6)
   let p11:=fun hu=>k354 hu p10
   let p12:=nn (fun hu=>k2 hu p9 p11)
   let p13:=fun hu=>k260 p12 hu
   let p14:=fun hu=>k394 p0 hu
   let p15:=nn (fun hu=>k99 p13 hu p14)
   let p16:=fun hu=>k173 hu p15
   let p17:=nn (fun hu=>k63 p8 p16 hu)
   let p18:=fun hu=>k212 p17 hu
   let p19:=fun hu=>k257 hu p15
   let p20:=fun hu=>k806 hu a3 p18 p16 p19
   let p21:=nn (fun hu=>k60 hu p20 a4)
   let p22:=fun hu=>k383 p21 hu
   let p23:=fun hu=>k641 hu p22 a6 a4
   let p24:=nn (fun hu=>k77 p6 hu p23)
   let p25:=nn (fun hu=>k106 p22 hu p18)
   k161 p24 p25
  have k818:c 11 = 2 → c 54 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=fun hu=>k28 hu a0
   let p2:=fun hu=>k532 hu p0 p1 a1
   let p3:=nn (fun hu=>k44 p2 hu a2)
   let p4:=fun hu=>k792 hu
   let p5:=nn (fun hu=>k102 p4 hu p0)
   k286 p3 p5
  have k819:c 60 ≠ 0 → c 40 ≠ 0 → c 11 ≠ 2 → c 54 ≠ 1 → c 28 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k640 hu a2 a0 a3
   let p1:=fun hu=>k641 hu a0 a5 a4
   k77 a1 p0 p1
  have k820:c 4 = 2 → c 11 ≠ 2 → c 54 ≠ 1 → c 29 ≠ 1 → c 8 ≠ 2 → c 28 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k608 hu p0)
   let p2:=nn (fun hu=>k636 hu p1)
   let p3:=fun hu=>k145 p2 hu
   let p4:=nn (fun hu=>k705 hu p3)
   let p5:=fun hu=>k349 hu p4
   let p6:=nn (fun hu=>k819 hu p5 a1 a2 a5 a6)
   let p7:=fun hu=>k383 hu p6
   let p8:=fun hu=>k107 p6 hu
   let p9:=fun hu=>k275 hu p1
   let p10:=nn (fun hu=>k813 hu a6)
   let p11:=fun hu=>k354 hu p10
   let p12:=nn (fun hu=>k2 hu p9 p11)
   let p13:=fun hu=>k260 p12 hu
   let p14:=fun hu=>k394 a0 hu
   let p15:=nn (fun hu=>k99 p13 hu p14)
   let p16:=fun hu=>k257 hu p15
   let p17:=fun hu=>k806 hu a4 p8 a3 p16
   k60 p7 p17 a5
  have k821:c 60 = 0 → c 56 ≠ 0 → c 29 ≠ 1 → c 8 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k383 hu a0
   let p1:=nn (fun hu=>k60 p0 hu a4)
   let p2:=fun hu=>k107 a0 hu
   let p3:=nn (fun hu=>k806 p1 a3 p2 a2 hu)
   let p4:=fun hu=>k210 hu a0
   let p5:=nn (fun hu=>k63 p4 a2 hu)
   let p6:=fun hu=>k174 p5 hu
   let p7:=nn (fun hu=>k99 a1 hu p6)
   k257 p3 p7
  have k822:c 58 = 2 → c 24 ≠ 0 → c 7 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k51 a1 hu p0)
   let p2:=fun hu=>k413 hu p1
   let p3:=fun hu=>k224 hu a0
   let p4:=nn (fun hu=>k15 hu a2 p3)
   let p5:=fun hu=>k185 p4 hu
   let p6:=fun hu=>k339 hu a0
   let p7:=fun hu=>k131 hu a0
   let p8:=fun hu=>k816 hu a2 a3
   let p9:=nn (fun hu=>k817 hu p5 p1 p6 p7 p8 a3)
   let p10:=fun hu=>k329 p9 hu
   let p11:=fun hu=>k202 p1 hu
   let p12:=nn (fun hu=>k55 p5 p11 hu)
   let p13:=fun hu=>k362 hu p12
   let p14:=fun hu=>k818 hu p10 p13
   let p15:=fun hu=>k254 p9 hu
   let p16:=fun hu=>k820 hu p14 p10 p15 p6 p7 a3
   let p17:=nn (fun hu=>k10 hu p2 p16)
   let p18:=fun hu=>k392 p17 hu
   let p19:=fun hu=>k821 hu p18 p15 p6 p7
   let p20:=nn (fun hu=>k819 p19 hu p14 p10 p7 a3)
   let p21:=fun hu=>k641 hu p19 a3 p7
   let p22:=fun hu=>k669 hu p21 p17 p0
   let p23:=nn (fun hu=>k705 hu p22)
   k349 p20 p23
  have k823:c 14 = 1 → c 8 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k326 a0 hu
   let p1:=nn (fun hu=>k73 hu p0 a2)
   let p2:=fun hu=>k357 hu p1
   let p3:=fun hu=>k788 hu
   let p4:=fun hu=>k381 a0 hu
   let p5:=nn (fun hu=>k70 p3 p4 hu)
   let p6:=fun hu=>k245 hu p5
   k18 p2 a1 p6
  have k824:c 24 ≠ 0 → c 7 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k822 hu a0 a1 a2
   let p1:=fun hu=>k470 hu a0 p0 a2
   let p2:=fun hu=>k710 hu p0 p1 a1 a2
   let p3:=fun hu=>k790 hu
   let p4:=fun hu=>k788 hu
   let p5:=nn (fun hu=>k813 hu a2)
   let p6:=fun hu=>k134 hu p5
   let p7:=fun hu=>k469 hu a1 p3 p4 p6 p0
   let p8:=nn (fun hu=>k60 p1 p7 hu)
   let p9:=fun hu=>k385 p8 hu
   let p10:=fun hu=>k816 hu a1 a2
   let p11:=fun hu=>k799 hu p2 a1 p9 p10 a2
   let p12:=nn (fun hu=>k55 p11 hu p2)
   let p13:=fun hu=>k220 hu p12
   let p14:=nn (fun hu=>k20 hu p13 p10)
   let p15:=fun hu=>k253 p14 hu
   let p16:=fun hu=>k202 hu p12
   let p17:=nn (fun hu=>k51 a0 p16 hu)
   let p18:=fun hu=>k687 p17 p11 hu p3
   let p19:=fun hu=>k290 p8 hu
   let p20:=fun hu=>k823 hu p18 p19
   let p21:=nn (fun hu=>k31 hu p20 p6)
   let p22:=fun hu=>k256 p21 hu
   let p23:=fun hu=>k653 hu p1 a2 p13 p0 a1
   let p24:=nn (fun hu=>k699 p15 p22 p13 p23 hu)
   let p25:=fun hu=>k325 p21 hu
   let p26:=nn (fun hu=>k73 p25 hu p19)
   k272 p24 p26
  have k825:c 60 ≠ 0 → c 7 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k824 hu a1 a2)
   let p1:=fun hu=>k237 hu p0
   let p2:=nn (fun hu=>k4 p1 a2 hu)
   let p3:=fun hu=>k401 p2 hu
   let p4:=fun hu=>k690 hu p3 a2
   let p5:=nn (fun hu=>k705 hu p4)
   let p6:=fun hu=>k349 hu p5
   let p7:=nn (fun hu=>k77 p6 hu p3)
   let p8:=fun hu=>k180 p2 hu
   let p9:=nn (fun hu=>k608 hu p8)
   let p10:=fun hu=>k275 hu p9
   let p11:=nn (fun hu=>k813 hu a2)
   let p12:=fun hu=>k354 hu p11
   let p13:=nn (fun hu=>k2 hu p10 p12)
   let p14:=fun hu=>k260 p13 hu
   let p15:=fun hu=>k412 hu p0
   let p16:=fun hu=>k167 hu p9
   let p17:=nn (fun hu=>k10 p15 p16 hu)
   let p18:=fun hu=>k394 p17 hu
   let p19:=nn (fun hu=>k99 p14 hu p18)
   let p20:=fun hu=>k173 hu p19
   let p21:=fun hu=>k161 p7 hu
   let p22:=nn (fun hu=>k106 a0 p21 hu)
   let p23:=fun hu=>k212 hu p22
   let p24:=nn (fun hu=>k63 hu p20 p23)
   let p25:=fun hu=>k253 hu p24
   let p26:=fun hu=>k53 p0 hu
   let p27:=fun hu=>k201 p0 hu
   let p28:=nn (fun hu=>k643 p25 hu p16 p26 p27)
   let p29:=fun hu=>k329 p28 hu
   let p30:=nn (fun hu=>k640 p7 hu a0 p29)
   let p31:=nn (fun hu=>k477 p0 p25 hu p16)
   let p32:=fun hu=>k362 hu p31
   k818 p30 p29 p32
  have k826:c 7 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k825 hu a0 a1)
   let p1:=nn (fun hu=>k824 hu a0 a1)
   let p2:=fun hu=>k237 hu p1
   let p3:=nn (fun hu=>k4 p2 a1 hu)
   let p4:=fun hu=>k180 p3 hu
   let p5:=nn (fun hu=>k608 hu p4)
   let p6:=fun hu=>k275 hu p5
   let p7:=nn (fun hu=>k813 hu a1)
   let p8:=fun hu=>k354 hu p7
   let p9:=nn (fun hu=>k2 hu p6 p8)
   let p10:=fun hu=>k260 p9 hu
   let p11:=fun hu=>k299 p1 hu
   let p12:=fun hu=>k53 p1 hu
   let p13:=fun hu=>k383 hu p0
   let p14:=fun hu=>k560 hu p12 p13 a1
   let p15:=nn (fun hu=>k104 p11 p14 hu)
   let p16:=fun hu=>k339 hu p15
   let p17:=fun hu=>k131 hu p15
   let p18:=nn (fun hu=>k821 p0 p10 hu p16 p17)
   let p19:=fun hu=>k412 hu p1
   let p20:=fun hu=>k167 hu p5
   let p21:=nn (fun hu=>k10 p19 p20 hu)
   let p22:=fun hu=>k394 p21 hu
   let p23:=nn (fun hu=>k99 p10 hu p22)
   k173 p18 p23
  have k827:c 60 ≠ 0 → c 29 ≠ 1 → c 28 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k641 hu a0 a3 a2
   let p1:=fun hu=>k690 hu p0 a3
   let p2:=nn (fun hu=>k705 hu p1)
   let p3:=fun hu=>k349 hu p2
   let p4:=nn (fun hu=>k77 p3 hu p0)
   let p5:=fun hu=>k161 p4 hu
   let p6:=nn (fun hu=>k106 a0 p5 hu)
   let p7:=fun hu=>k212 hu p6
   let p8:=nn (fun hu=>k63 hu a1 p7)
   let p9:=fun hu=>k253 hu p8
   let p10:=fun hu=>k796 hu a1 a3
   let p11:=nn (fun hu=>k20 p9 hu p10)
   let p12:=fun hu=>k329 p11 hu
   let p13:=nn (fun hu=>k640 p4 hu a0 p12)
   let p14:=fun hu=>k789 hu
   let p15:=nn (fun hu=>k826 hu a3)
   let p16:=fun hu=>k205 p15 hu
   let p17:=nn (fun hu=>k38 p14 p16 hu)
   let p18:=fun hu=>k313 p17 hu
   k818 p13 p12 p18
  have k828:c 29 ≠ 1 → c 28 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k827 hu a0 a1 a2)
   let p1:=fun hu=>k790 hu
   let p2:=nn (fun hu=>k826 hu a2)
   let p3:=fun hu=>k177 p2 hu
   let p4:=nn (fun hu=>k89 p1 p3 hu)
   let p5:=fun hu=>k316 hu p4
   let p6:=nn (fun hu=>k821 p0 hu a0 p5 a1)
   let p7:=fun hu=>k260 hu p6
   let p8:=nn (fun hu=>k813 hu a2)
   let p9:=fun hu=>k354 hu p8
   let p10:=nn (fun hu=>k2 p7 hu p9)
   let p11:=fun hu=>k275 p10 hu
   let p12:=nn (fun hu=>k608 p11 hu)
   let p13:=fun hu=>k210 hu p0
   let p14:=nn (fun hu=>k63 p13 a0 hu)
   let p15:=fun hu=>k174 p14 hu
   let p16:=fun hu=>k383 hu p0
   let p17:=nn (fun hu=>k60 p16 hu a1)
   let p18:=fun hu=>k107 p0 hu
   let p19:=nn (fun hu=>k806 p17 p5 p18 a0 hu)
   let p20:=fun hu=>k32 hu p19
   let p21:=fun hu=>k42 hu p8
   let p22:=nn (fun hu=>k680 p12 p15 hu p20 p21)
   let p23:=fun hu=>k11 p22 hu
   let p24:=fun hu=>k134 hu p8
   let p25:=fun hu=>k214 p22 hu
   let p26:=fun hu=>k809 hu p23 p24 a1 p25 a2
   let p27:=fun hu=>k796 hu a0 a2
   k20 p26 p25 p27
  have k829:c 4 = 2 → c 56 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k394 a0 hu
   let p1:=nn (fun hu=>k99 hu a1 p0)
   let p2:=fun hu=>k260 hu p1
   let p3:=fun hu=>k168 a0 hu
   let p4:=nn (fun hu=>k608 hu p3)
   let p5:=fun hu=>k275 hu p4
   k2 p2 p5 a2
  have k830:c 28 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k826 hu a1)
   let p1:=nn (fun hu=>k828 hu a0 a1)
   let p2:=fun hu=>k173 p1 hu
   let p3:=nn (fun hu=>k813 hu a1)
   let p4:=fun hu=>k354 hu p3
   let p5:=fun hu=>k829 hu p2 p4
   let p6:=fun hu=>k134 hu p3
   let p7:=fun hu=>k254 hu p1
   let p8:=fun hu=>k809 hu p5 p6 a0 p7 a1
   let p9:=nn (fun hu=>k20 p8 p7 hu)
   let p10:=fun hu=>k330 p9 hu
   let p11:=fun hu=>k221 p9 hu
   let p12:=nn (fun hu=>k812 p0 hu p10 p11)
   let p13:=fun hu=>k27 hu p12
   let p14:=fun hu=>k226 p12 hu
   let p15:=fun hu=>k664 hu p13 p10 a1 p14 a0
   let p16:=fun hu=>k333 p12 hu
   let p17:=fun hu=>k596 hu p10 p13 p16
   let p18:=fun hu=>k641 hu p17 a1 a0
   let p19:=fun hu=>k690 hu p18 a1
   k705 p15 p19
  have k831:c 9 = 2 → c 54 ≠ 0 → c 7 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 a0 hu
   let p1:=fun hu=>k221 a0 hu
   let p2:=nn (fun hu=>k812 a2 hu p0 p1)
   let p3:=nn (fun hu=>k95 a1 hu p0)
   k143 p2 p3
  have k832:c 29 = 1 → c 1 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k830 hu a1)
   let p1:=fun hu=>k252 hu p0
   let p2:=nn (fun hu=>k4 hu a1 p1)
   let p3:=fun hu=>k237 p2 hu
   let p4:=fun hu=>k254 hu a0
   let p5:=fun hu=>k211 a0 hu
   let p6:=fun hu=>k385 p0 hu
   let p7:=nn (fun hu=>k106 hu p5 p6)
   let p8:=fun hu=>k163 hu p7
   let p9:=nn (fun hu=>k826 hu a1)
   let p10:=fun hu=>k831 hu p8 p9
   let p11:=nn (fun hu=>k20 hu p4 p10)
   let p12:=fun hu=>k219 p11 hu
   let p13:=fun hu=>k173 a0 hu
   let p14:=nn (fun hu=>k813 hu a1)
   let p15:=fun hu=>k354 hu p14
   let p16:=fun hu=>k829 hu p13 p15
   let p17:=fun hu=>k427 hu p12 p4 p16
   let p18:=fun hu=>k131 p0 hu
   let p19:=fun hu=>k790 hu
   let p20:=nn (fun hu=>k585 p9 p18 hu p19)
   let p21:=fun hu=>k687 hu p12 p20 p19
   k51 p3 p17 p21
  have k833:c 1 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k830 hu a0)
   let p1:=fun hu=>k252 hu p0
   let p2:=nn (fun hu=>k4 hu a0 p1)
   let p3:=fun hu=>k237 p2 hu
   let p4:=nn (fun hu=>k826 hu a0)
   let p5:=fun hu=>k131 p0 hu
   let p6:=fun hu=>k790 hu
   let p7:=nn (fun hu=>k585 p4 p5 hu p6)
   let p8:=fun hu=>k290 p0 hu
   let p9:=nn (fun hu=>k798 p7 p8 hu)
   let p10:=fun hu=>k257 p9 hu
   let p11:=fun hu=>k326 p9 hu
   let p12:=nn (fun hu=>k73 hu p11 p8)
   let p13:=fun hu=>k271 hu p12
   let p14:=fun hu=>k832 hu a0
   let p15:=nn (fun hu=>k63 p13 p14 hu)
   let p16:=fun hu=>k174 p15 hu
   let p17:=nn (fun hu=>k99 hu p10 p16)
   let p18:=fun hu=>k392 hu p17
   let p19:=nn (fun hu=>k813 hu a0)
   let p20:=fun hu=>k354 hu p19
   let p21:=fun hu=>k829 hu p10 p20
   let p22:=nn (fun hu=>k10 p18 hu p21)
   let p23:=fun hu=>k413 p22 hu
   let p24:=nn (fun hu=>k51 p3 p23 hu)
   let p25:=fun hu=>k214 p22 hu
   let p26:=fun hu=>k796 hu p14 a0
   let p27:=nn (fun hu=>k20 hu p25 p26)
   let p28:=fun hu=>k219 p27 hu
   k687 p24 p28 p7 p6
  have k834:c 50 = 1 → False :=fun a0=>
   let p0:=fun hu=>k179 hu a0
   k833 p0
  have k835:c 24 = 1 → False :=fun a0=>
   let p0:=fun hu=>k238 hu a0
   k833 p0
  have k836:c 28 = 1 → False :=fun a0=>
   let p0:=fun hu=>k62 a0 hu
   let p1:=fun hu=>k251 hu a0
   k830 p0 p1
  have k837:c 40 = 1 → False :=fun a0=>
   let p0:=fun hu=>k400 hu a0
   k833 p0
  have k838:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k608 hu p0)
   k834 p1
  have k839:c 0 = 2 → False :=fun a0=>
   let p0:=fun hu=>k276 a0 hu
   let p1:=nn (fun hu=>k608 hu p0)
   k834 p1
  have k840:c 7 = 1 → c 58 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k104 hu p0 a1)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k835 hu
   let p4:=fun hu=>k186 a0 hu
   let p5:=nn (fun hu=>k55 a2 p4 hu)
   let p6:=fun hu=>k203 hu p5
   k51 p2 p3 p6
  have k841:c 56 = 0 → c 14 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k791 hu
   let p1:=fun hu=>k260 hu a0
   let p2:=fun hu=>k839 hu
   let p3:=nn (fun hu=>k2 p1 hu p2)
   let p4:=fun hu=>k353 p3 hu
   let p5:=fun hu=>k256 hu a0
   let p6:=nn (fun hu=>k31 p5 a1 hu)
   let p7:=fun hu=>k134 p6 hu
   k41 p0 p4 p7
  have k842:c 14 ≠ 1 → c 39 ≠ 2 → c 29 ≠ 0 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k841 hu a0
   let p1:=fun hu=>k838 hu
   let p2:=fun hu=>k600 hu a3 p1 a2
   let p3:=nn (fun hu=>k99 p0 p2 hu)
   let p4:=fun hu=>k258 hu p3
   let p5:=nn (fun hu=>k31 hu a0 p4)
   let p6:=nn (fun hu=>k699 a2 p0 a3 p1 hu)
   let p7:=fun hu=>k272 p6 hu
   let p8:=nn (fun hu=>k73 hu p7 a1)
   k325 p5 p8
  have k843:c 28 = 2 → c 9 = 0 → c 9 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=fun hu=>k253 a1 hu
   let p2:=nn (fun hu=>k842 hu p0 p1 a2)
   let p3:=nn (fun hu=>k823 p2 hu p0)
   let p4:=fun hu=>k19 p3 hu
   let p5:=fun hu=>k790 hu
   let p6:=fun hu=>k131 a0 hu
   let p7:=fun hu=>k219 a1 hu
   let p8:=fun hu=>k840 hu p6 p7
   let p9:=fun hu=>k544 hu p4 p5 p8
   let p10:=fun hu=>k338 p3 hu
   k104 p9 p10 p6
  have k844:c 60 = 2 → c 54 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k787 hu
   let p1:=fun hu=>k837 hu
   let p2:=fun hu=>k162 hu a0
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k349 p3 hu
   let p5:=nn (fun hu=>k705 p4 hu)
   let p6:=fun hu=>k114 hu p5
   let p7:=fun hu=>k332 hu p3
   let p8:=fun hu=>k165 hu a0
   let p9:=nn (fun hu=>k95 a1 hu p8)
   let p10:=fun hu=>k143 hu p9
   let p11:=nn (fun hu=>k26 p7 p10 hu)
   let p12:=fun hu=>k227 p11 hu
   k59 p0 p6 p12
  have k845:c 9 = 0 → c 9 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k836 hu
   let p1:=fun hu=>k843 hu a0 a1
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k288 p2 hu
   let p4:=fun hu=>k253 a0 hu
   let p5:=fun hu=>k838 hu
   let p6:=fun hu=>k383 p2 hu
   let p7:=fun hu=>k328 a0 hu
   let p8:=fun hu=>k844 hu p7
   let p9:=nn (fun hu=>k106 p6 hu p8)
   let p10:=fun hu=>k211 hu p9
   let p11:=nn (fun hu=>k699 p4 hu a1 p5 p10)
   let p12:=nn (fun hu=>k841 p11 hu)
   let p13:=fun hu=>k326 p12 hu
   let p14:=nn (fun hu=>k63 p4 p10 hu)
   let p15:=fun hu=>k273 p14 hu
   k73 p3 p13 p15
  have k846:c 54 ≠ 0 → c 60 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k95 a0 hu a2)
   let p1:=fun hu=>k164 p0 hu
   let p2:=fun hu=>k844 hu a0
   k106 a1 p1 p2
  have k847:c 27 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k787 hu
   let p1:=nn (fun hu=>k59 p0 hu a0)
   let p2:=fun hu=>k114 p1 hu
   let p3:=nn (fun hu=>k705 hu p2)
   let p4:=fun hu=>k837 hu
   k716 p3 a0 a1 p4
  have k848:c 54 = 0 → c 9 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k792 hu
   let p1:=fun hu=>k142 hu a0
   let p2:=nn (fun hu=>k847 hu p1)
   let p3:=fun hu=>k227 hu p2
   let p4:=nn (fun hu=>k26 p1 hu p3)
   let p5:=fun hu=>k136 p4 hu
   let p6:=nn (fun hu=>k102 p0 p5 hu)
   let p7:=fun hu=>k287 hu p6
   let p8:=nn (fun hu=>k431 a0 a1 hu p7)
   let p9:=fun hu=>k185 hu p8
   let p10:=fun hu=>k789 hu
   let p11:=fun hu=>k340 hu a0
   let p12:=nn (fun hu=>k44 p11 hu p7)
   let p13:=fun hu=>k312 hu p12
   let p14:=nn (fun hu=>k38 p10 p13 hu)
   let p15:=fun hu=>k206 hu p14
   let p16:=nn (fun hu=>k15 p9 hu p15)
   let p17:=fun hu=>k201 hu p8
   let p18:=fun hu=>k835 hu
   let p19:=nn (fun hu=>k51 p17 p18 hu)
   let p20:=fun hu=>k301 p19 hu
   let p21:=fun hu=>k790 hu
   let p22:=nn (fun hu=>k585 p16 p20 hu p21)
   let p23:=nn (fun hu=>k833 hu)
   let p24:=fun hu=>k223 p16 hu
   let p25:=nn (fun hu=>k773 p23 p24 p17 hu)
   let p26:=fun hu=>k290 p25 hu
   let p27:=nn (fun hu=>k798 p22 p26 hu)
   let p28:=fun hu=>k19 p22 hu
   let p29:=fun hu=>k358 p22 hu
   let p30:=nn (fun hu=>k679 p23 p5 hu p13 p15 p24 p28 p29 p21)
   k133 p27 p30
  have k849:c 9 ≠ 0 → c 9 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k848 hu a1
   let p1:=nn (fun hu=>k20 a0 a1 hu)
   let p2:=fun hu=>k330 p1 hu
   let p3:=nn (fun hu=>k846 p0 hu p2)
   let p4:=fun hu=>k383 hu p3
   let p5:=fun hu=>k836 hu
   let p6:=nn (fun hu=>k60 p4 p5 hu)
   let p7:=fun hu=>k290 p6 hu
   let p8:=fun hu=>k210 hu p3
   let p9:=nn (fun hu=>k842 hu p7 p8 a1)
   let p10:=nn (fun hu=>k823 p9 hu p7)
   let p11:=fun hu=>k19 p10 hu
   let p12:=fun hu=>k790 hu
   let p13:=nn (fun hu=>k95 p0 hu p2)
   let p14:=fun hu=>k143 hu p13
   let p15:=fun hu=>k221 p1 hu
   let p16:=fun hu=>k812 hu p14 p2 p15
   let p17:=fun hu=>k544 hu p11 p12 p16
   let p18:=fun hu=>k338 p10 hu
   let p19:=fun hu=>k131 p6 hu
   k104 p17 p18 p19
  have k850:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=fun hu=>k845 hu p0
   k849 p1 p0
  have k851:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k220 hu a0
   let p1:=fun hu=>k845 hu p0
   k849 p1 p0
  have k852:c 54 = 1 → False :=fun a0=>
   let p0:=fun hu=>k329 hu a0
   let p1:=fun hu=>k845 hu p0
   k849 p1 p0
  have k853:c 4 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k850 hu
   let p1:=fun hu=>k838 hu
   k10 a0 p0 p1
  have k854:c 24 = 0 → False :=fun a0=>
   let p0:=fun hu=>k412 hu a0
   k853 p0
  have k855:c 25 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k854 hu
   let p1:=fun hu=>k835 hu
   let p2:=nn (fun hu=>k51 p0 p1 hu)
   let p3:=fun hu=>k851 hu
   let p4:=nn (fun hu=>k55 a0 p3 hu)
   k203 p2 p4
  have k856:c 24 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k854 hu
   let p1:=fun hu=>k835 hu
   k51 p0 p1 a0
  have k857:c 7 = 0 → False :=fun a0=>
   let p0:=fun hu=>k185 a0 hu
   k855 p0
  have k858:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k360 a0 hu
   k855 p0
  have k859:c 58 = 2 → False :=fun a0=>
   let p0:=fun hu=>k301 hu a0
   k856 p0
  have k860:c 20 = 1 → False :=fun a0=>
   let p0:=fun hu=>k857 hu
   let p1:=fun hu=>k789 hu
   let p2:=fun hu=>k312 hu a0
   let p3:=nn (fun hu=>k38 p1 p2 hu)
   let p4:=fun hu=>k206 hu p3
   let p5:=nn (fun hu=>k15 p0 hu p4)
   let p6:=fun hu=>k859 hu
   let p7:=fun hu=>k790 hu
   let p8:=nn (fun hu=>k585 p5 p6 hu p7)
   let p9:=nn (fun hu=>k833 hu)
   let p10:=nn (fun hu=>k853 hu)
   let p11:=fun hu=>k223 p5 hu
   let p12:=nn (fun hu=>k750 p9 p10 hu p11)
   let p13:=fun hu=>k290 p12 hu
   let p14:=nn (fun hu=>k798 p8 p13 hu)
   let p15:=fun hu=>k286 a0 hu
   let p16:=fun hu=>k19 p8 hu
   let p17:=fun hu=>k358 p8 hu
   let p18:=nn (fun hu=>k679 p9 p15 hu p2 p4 p11 p16 p17 p7)
   k133 p14 p18
  have k861:c 54 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k858 hu
   let p1:=fun hu=>k860 hu
   let p2:=nn (fun hu=>k44 p0 p1 hu)
   let p3:=fun hu=>k852 hu
   let p4:=nn (fun hu=>k95 a0 p3 hu)
   k342 p2 p4
  have k862:c 20 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k858 hu
   let p1:=fun hu=>k860 hu
   k44 p0 p1 a0
  have k863:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k142 a0 hu
   k861 p0
  have k864:c 57 = 2 → False :=fun a0=>
   let p0:=fun hu=>k287 hu a0
   k862 p0
  have k865:c 57 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k792 hu
   let p1:=fun hu=>k864 hu
   k102 p0 a0 p1
  have k866:c 11 = 2 → False :=fun a0=>
   let p0:=fun hu=>k227 a0 hu
   let p1:=fun hu=>k28 hu a0
   k847 p0 p1
  have k867:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k136 a0 hu
   k865 p0
  have k868:False :=
   let p0:=fun hu=>k863 hu
   let p1:=fun hu=>k867 hu
   let p2:=fun hu=>k866 hu
   k26 p0 p1 p2
  exact k868
