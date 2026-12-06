import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27815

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

end PEqualNP.Outside.L_lib_27815

open PEqualNP.Outside.L_lib_27815 in
theorem PEqualNP.Outside.L_lib_27815 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 32), (0, 36), (0, 51), (0, 54), (1, 12), (1, 17), (1, 18), (1, 42), (2, 27), (2, 43), (2, 46), (3, 22), (3, 38), (3, 56), (4, 12), (4, 17), (4, 31), (4, 36), (5, 6), (5, 9), (5, 18), (5, 22), (6, 21), (6, 31), (6, 40), (7, 23), (7, 38), (7, 54), (8, 10), (8, 43), (8, 55), (9, 31), (9, 36), (9, 51), (10, 30), (10, 44), (10, 50), (11, 24), (11, 37), (11, 43), (12, 23), (12, 45), (13, 35), (13, 39), (13, 40), (13, 47), (14, 37), (14, 43), (14, 46), (15, 32), (15, 38), (15, 54), (16, 20), (16, 24), (16, 43), (17, 25), (17, 28), (18, 25), (18, 51), (19, 27), (19, 43), (19, 55), (20, 41), (20, 44), (20, 50), (21, 22), (21, 38), (22, 25), (23, 42), (23, 49), (24, 29), (24, 41), (25, 56), (26, 32), (26, 38), (26, 56), (27, 35), (27, 39), (28, 32), (28, 36), (28, 56), (29, 34), (29, 37), (29, 40), (30, 48), (30, 53), (30, 55), (31, 45), (33, 34), (33, 37), (33, 46), (33, 52), (34, 48), (34, 53), (35, 46), (35, 52), (38, 41), (38, 49), (39, 53), (39, 55), (40, 45), (40, 53), (41, 47), (42, 51), (42, 54), (43, 50), (44, 47), (44, 48), (45, 49), (47, 52), (48, 52)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 38) (col0 41) (col0 n)
  have h : ∀ e ∈ [(0, 32), (0, 36), (0, 51), (0, 54), (1, 12), (1, 17), (1, 18), (1, 42), (2, 27), (2, 43), (2, 46), (3, 22), (3, 38), (3, 56), (4, 12), (4, 17), (4, 31), (4, 36), (5, 6), (5, 9), (5, 18), (5, 22), (6, 21), (6, 31), (6, 40), (7, 23), (7, 38), (7, 54), (8, 10), (8, 43), (8, 55), (9, 31), (9, 36), (9, 51), (10, 30), (10, 44), (10, 50), (11, 24), (11, 37), (11, 43), (12, 23), (12, 45), (13, 35), (13, 39), (13, 40), (13, 47), (14, 37), (14, 43), (14, 46), (15, 32), (15, 38), (15, 54), (16, 20), (16, 24), (16, 43), (17, 25), (17, 28), (18, 25), (18, 51), (19, 27), (19, 43), (19, 55), (20, 41), (20, 44), (20, 50), (21, 22), (21, 38), (22, 25), (23, 42), (23, 49), (24, 29), (24, 41), (25, 56), (26, 32), (26, 38), (26, 56), (27, 35), (27, 39), (28, 32), (28, 36), (28, 56), (29, 34), (29, 37), (29, 40), (30, 48), (30, 53), (30, 55), (31, 45), (33, 34), (33, 37), (33, 46), (33, 52), (34, 48), (34, 53), (35, 46), (35, 52), (38, 41), (38, 49), (39, 53), (39, 55), (40, 45), (40, 53), (41, 47), (42, 51), (42, 54), (43, 50), (44, 47), (44, 48), (45, 49), (47, 52), (48, 52)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 38) (col0 41) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 38 = 0 := perm_left (col0 38) (col0 41)
  have cv0 : c 41 = 1 := perm_right (col0 38) (col0 41) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have k0 : c 38 ≠ 0 → False := fun h => h cu0
  have k1 : c 41 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k6 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k7 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k9 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k10 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k11 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k13 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k14 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k15 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k17 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k18 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k19 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k20 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k21 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k22 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k24 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k25 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k27 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k28 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k29 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k30 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k31 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k33 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k35 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k36 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k37 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k38 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k39 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k40 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k41 : c 25 = 0 → c 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k42 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k43 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k44 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k45 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k46 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k47 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k48 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k49 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k50 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k51 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k52 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k53 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k54 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k56 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k57 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k58 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k59 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k60 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k61 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k62 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k63 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k64 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k65 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k66 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k67 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k68 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k69 : c 48 = 0 → c 48 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k71 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k72 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k73 : c 51 = 1 → c 51 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k74 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k75 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k76 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k77 : c 54 = 1 → c 54 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k78 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k79 : c 56 ≠ 0 → c 56 ≠ 1 → c 56 ≠ 2 → False := fun h0 h1 h2 => fc (c 56) h0 h1 h2
  have k80 : c 0 = 0 → c 32 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k81 : c 0 = 1 → c 32 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k82 : c 0 = 2 → c 32 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k83 : c 0 = 0 → c 36 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k84 : c 0 = 1 → c 36 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k85 : c 0 = 2 → c 36 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k86 : c 0 = 0 → c 51 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k87 : c 0 = 1 → c 51 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k88 : c 0 = 2 → c 51 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k89 : c 0 = 0 → c 54 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k90 : c 0 = 1 → c 54 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k91 : c 0 = 2 → c 54 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k92 : c 1 = 0 → c 12 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k93 : c 1 = 1 → c 12 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k94 : c 1 = 2 → c 12 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k95 : c 1 = 0 → c 17 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k96 : c 1 = 1 → c 17 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k97 : c 1 = 2 → c 17 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k98 : c 1 = 0 → c 18 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k99 : c 1 = 1 → c 18 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k100 : c 1 = 2 → c 18 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k101 : c 1 = 0 → c 42 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k102 : c 1 = 1 → c 42 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k103 : c 1 = 2 → c 42 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k104 : c 2 = 0 → c 27 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k105 : c 2 = 1 → c 27 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k106 : c 2 = 2 → c 27 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k107 : c 2 = 0 → c 43 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k108 : c 2 = 1 → c 43 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k109 : c 2 = 2 → c 43 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k110 : c 2 = 0 → c 46 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k111 : c 2 = 1 → c 46 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k112 : c 2 = 2 → c 46 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k113 : c 3 = 1 → c 22 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k114 : c 3 = 2 → c 22 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k115 : c 3 = 0 → c 38 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k116 : c 3 = 1 → c 56 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k117 : c 3 = 2 → c 56 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k118 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k119 : c 4 = 1 → c 12 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k120 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k121 : c 4 = 0 → c 17 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k122 : c 4 = 1 → c 17 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k123 : c 4 = 2 → c 17 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k124 : c 4 = 0 → c 31 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k125 : c 4 = 1 → c 31 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k126 : c 4 = 2 → c 31 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k127 : c 4 = 0 → c 36 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k128 : c 4 = 1 → c 36 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k129 : c 4 = 2 → c 36 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k130 : c 5 = 0 → c 6 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k131 : c 5 = 1 → c 6 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k132 : c 5 = 2 → c 6 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k133 : c 5 = 0 → c 9 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k134 : c 5 = 1 → c 9 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k135 : c 5 = 2 → c 9 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k136 : c 5 = 0 → c 18 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k137 : c 5 = 1 → c 18 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k138 : c 5 = 2 → c 18 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k139 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k140 : c 5 = 1 → c 22 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k141 : c 5 = 2 → c 22 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k142 : c 6 = 1 → c 21 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k143 : c 6 = 2 → c 21 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k144 : c 6 = 0 → c 31 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k145 : c 6 = 1 → c 31 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k146 : c 6 = 2 → c 31 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k147 : c 6 = 1 → c 40 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k148 : c 6 = 2 → c 40 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k149 : c 7 = 1 → c 23 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k150 : c 7 = 2 → c 23 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k151 : c 7 = 0 → c 38 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k152 : c 7 = 1 → c 54 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k153 : c 7 = 2 → c 54 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k154 : c 8 = 0 → c 10 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k155 : c 8 = 1 → c 10 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k156 : c 8 = 2 → c 10 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k157 : c 8 = 0 → c 43 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k158 : c 8 = 1 → c 43 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k159 : c 8 = 2 → c 43 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k160 : c 8 = 0 → c 55 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k161 : c 8 = 1 → c 55 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k162 : c 8 = 2 → c 55 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k163 : c 9 = 0 → c 31 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k164 : c 9 = 1 → c 31 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k165 : c 9 = 2 → c 31 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k166 : c 9 = 0 → c 36 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k167 : c 9 = 1 → c 36 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k168 : c 9 = 2 → c 36 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k169 : c 9 = 0 → c 51 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k170 : c 9 = 1 → c 51 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k171 : c 9 = 2 → c 51 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k172 : c 10 = 0 → c 30 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k173 : c 10 = 1 → c 30 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k174 : c 10 = 2 → c 30 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k175 : c 10 = 0 → c 44 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k176 : c 10 = 1 → c 44 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k177 : c 10 = 2 → c 44 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k178 : c 10 = 0 → c 50 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k179 : c 10 = 1 → c 50 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k180 : c 10 = 2 → c 50 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k181 : c 11 = 0 → c 24 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k182 : c 11 = 2 → c 24 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k183 : c 11 = 0 → c 37 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k184 : c 11 = 1 → c 37 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k185 : c 11 = 2 → c 37 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k186 : c 11 = 0 → c 43 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k187 : c 11 = 1 → c 43 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k188 : c 11 = 2 → c 43 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k189 : c 12 = 0 → c 23 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k190 : c 12 = 1 → c 23 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k191 : c 12 = 2 → c 23 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k192 : c 12 = 0 → c 45 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k193 : c 12 = 1 → c 45 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k194 : c 12 = 2 → c 45 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k195 : c 13 = 0 → c 35 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k196 : c 13 = 1 → c 35 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k197 : c 13 = 2 → c 35 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k198 : c 13 = 0 → c 39 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k199 : c 13 = 1 → c 39 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k200 : c 13 = 2 → c 39 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k201 : c 13 = 0 → c 40 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k202 : c 13 = 2 → c 40 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k203 : c 13 = 0 → c 47 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k204 : c 13 = 2 → c 47 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k205 : c 14 = 0 → c 37 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k206 : c 14 = 1 → c 37 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k207 : c 14 = 2 → c 37 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k208 : c 14 = 0 → c 43 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k209 : c 14 = 1 → c 43 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k210 : c 14 = 2 → c 43 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k211 : c 14 = 0 → c 46 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k212 : c 14 = 1 → c 46 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k213 : c 14 = 2 → c 46 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k214 : c 15 = 1 → c 32 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k215 : c 15 = 2 → c 32 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k216 : c 15 = 0 → c 38 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k217 : c 15 = 1 → c 54 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k218 : c 15 = 2 → c 54 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k219 : c 16 = 0 → c 20 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k220 : c 16 = 2 → c 20 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k221 : c 16 = 0 → c 24 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k222 : c 16 = 2 → c 24 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k223 : c 16 = 1 → c 43 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k224 : c 16 = 2 → c 43 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k225 : c 17 = 0 → c 25 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k226 : c 17 = 1 → c 25 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k227 : c 17 = 2 → c 25 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k228 : c 17 = 0 → c 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k229 : c 17 = 1 → c 28 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k230 : c 17 = 2 → c 28 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k231 : c 18 = 0 → c 25 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k232 : c 18 = 1 → c 25 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k233 : c 18 = 2 → c 25 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k234 : c 18 = 0 → c 51 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k235 : c 18 = 1 → c 51 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k236 : c 18 = 2 → c 51 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k237 : c 19 = 0 → c 27 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k238 : c 19 = 1 → c 27 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k239 : c 19 = 2 → c 27 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k240 : c 19 = 0 → c 43 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k241 : c 19 = 1 → c 43 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k242 : c 19 = 2 → c 43 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k243 : c 19 = 0 → c 55 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k244 : c 19 = 1 → c 55 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k245 : c 19 = 2 → c 55 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k246 : c 20 = 1 → c 41 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k247 : c 20 = 0 → c 44 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k248 : c 20 = 2 → c 44 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k249 : c 20 = 0 → c 50 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k250 : c 20 = 2 → c 50 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k251 : c 21 = 1 → c 22 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k252 : c 21 = 2 → c 22 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k253 : c 21 = 0 → c 38 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k254 : c 22 = 0 → c 25 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k255 : c 22 = 1 → c 25 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k256 : c 22 = 2 → c 25 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k257 : c 23 = 0 → c 42 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k258 : c 23 = 1 → c 42 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k259 : c 23 = 2 → c 42 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k260 : c 23 = 1 → c 49 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k261 : c 23 = 2 → c 49 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k262 : c 24 = 0 → c 29 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k263 : c 24 = 2 → c 29 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k264 : c 24 = 1 → c 41 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k265 : c 25 = 0 → c 56 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k266 : c 25 = 1 → c 56 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k267 : c 25 = 2 → c 56 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k268 : c 26 = 1 → c 32 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k269 : c 26 = 2 → c 32 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k270 : c 26 = 0 → c 38 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k271 : c 26 = 1 → c 56 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k272 : c 26 = 2 → c 56 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k273 : c 27 = 0 → c 35 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k274 : c 27 = 1 → c 35 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k275 : c 27 = 2 → c 35 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k276 : c 27 = 0 → c 39 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k277 : c 27 = 1 → c 39 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k278 : c 27 = 2 → c 39 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k279 : c 28 = 0 → c 32 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k280 : c 28 = 1 → c 32 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k281 : c 28 = 2 → c 32 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k282 : c 28 = 0 → c 36 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k283 : c 28 = 1 → c 36 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k284 : c 28 = 2 → c 36 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k285 : c 28 = 0 → c 56 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k286 : c 28 = 1 → c 56 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k287 : c 28 = 2 → c 56 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k288 : c 29 = 0 → c 34 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k289 : c 29 = 1 → c 34 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k290 : c 29 = 2 → c 34 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k291 : c 29 = 0 → c 37 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k292 : c 29 = 1 → c 37 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k293 : c 29 = 2 → c 37 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k294 : c 29 = 0 → c 40 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k295 : c 29 = 2 → c 40 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k296 : c 30 = 0 → c 48 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k297 : c 30 = 1 → c 48 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k298 : c 30 = 2 → c 48 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k299 : c 30 = 0 → c 53 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k300 : c 30 = 1 → c 53 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k301 : c 30 = 2 → c 53 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k302 : c 30 = 0 → c 55 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k303 : c 30 = 1 → c 55 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k304 : c 30 = 2 → c 55 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k305 : c 31 = 0 → c 45 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k306 : c 31 = 1 → c 45 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k307 : c 31 = 2 → c 45 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k308 : c 33 = 0 → c 34 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k309 : c 33 = 1 → c 34 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k310 : c 33 = 2 → c 34 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k311 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k312 : c 33 = 1 → c 37 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k313 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k314 : c 33 = 0 → c 46 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k315 : c 33 = 1 → c 46 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k316 : c 33 = 2 → c 46 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k317 : c 33 = 0 → c 52 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k318 : c 33 = 1 → c 52 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k319 : c 33 = 2 → c 52 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k320 : c 34 = 0 → c 48 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k321 : c 34 = 1 → c 48 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k322 : c 34 = 2 → c 48 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k323 : c 34 = 0 → c 53 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k324 : c 34 = 1 → c 53 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k325 : c 34 = 2 → c 53 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k326 : c 35 = 0 → c 46 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k327 : c 35 = 1 → c 46 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k328 : c 35 = 2 → c 46 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k329 : c 35 = 0 → c 52 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k330 : c 35 = 1 → c 52 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k331 : c 35 = 2 → c 52 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k332 : c 38 = 0 → c 49 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k333 : c 39 = 0 → c 53 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k334 : c 39 = 1 → c 53 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k335 : c 39 = 2 → c 53 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k336 : c 39 = 0 → c 55 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k337 : c 39 = 1 → c 55 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k338 : c 39 = 2 → c 55 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k339 : c 40 = 1 → c 45 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k340 : c 40 = 2 → c 45 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k341 : c 40 = 0 → c 53 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k342 : c 40 = 2 → c 53 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k343 : c 41 = 1 → c 47 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k344 : c 42 = 0 → c 51 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k345 : c 42 = 1 → c 51 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k346 : c 42 = 2 → c 51 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k347 : c 42 = 0 → c 54 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k348 : c 42 = 1 → c 54 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k349 : c 42 = 2 → c 54 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k350 : c 43 = 0 → c 50 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k351 : c 43 = 1 → c 50 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k352 : c 43 = 2 → c 50 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k353 : c 44 = 0 → c 47 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k354 : c 44 = 2 → c 47 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k355 : c 44 = 0 → c 48 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k356 : c 44 = 1 → c 48 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k357 : c 44 = 2 → c 48 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k358 : c 45 = 1 → c 49 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k359 : c 45 = 2 → c 49 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k360 : c 47 = 0 → c 52 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k361 : c 47 = 2 → c 52 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k362 : c 48 = 0 → c 52 = 0 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k363 : c 48 = 1 → c 52 = 1 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k364 : c 48 = 2 → c 52 = 2 → False := fun hu hv => e110 (hu.trans hv.symm)
  have k365:c 3 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k115 a0 p0
  have k366:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k151 a0 p0
  have k367:c 15 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k216 a0 p0
  have k368:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k246 a0 p0
  have k369:c 21 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k253 a0 p0
  have k370:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k264 a0 p0
  have k371:c 26 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k270 a0 p0
  have k372:c 49 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k332 p0 a0
  have k373:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k343 p0 a0
  have k374:c 48 = 1 → c 50 = 2 → c 52 = 2 → c 34 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k297 hu a0
   let p1:=fun hu=>k304 hu a4
   let p2:=nn (fun hu=>k46 hu p0 p1)
   let p3:=fun hu=>k172 hu p2
   let p4:=fun hu=>k180 hu a1
   let p5:=nn (fun hu=>k21 p3 hu p4)
   let p6:=fun hu=>k155 hu p5
   let p7:=fun hu=>k162 hu a4
   let p8:=nn (fun hu=>k17 hu p6 p7)
   let p9:=fun hu=>k157 p8 hu
   let p10:=fun hu=>k352 hu a1
   let p11:=nn (fun hu=>k63 p9 hu p10)
   let p12:=fun hu=>k241 hu p11
   let p13:=fun hu=>k245 hu a4
   let p14:=nn (fun hu=>k34 hu p12 p13)
   let p15:=fun hu=>k237 p14 hu
   let p16:=fun hu=>k321 hu a0
   let p17:=nn (fun hu=>k53 hu p16 a3)
   let p18:=fun hu=>k308 hu p17
   let p19:=fun hu=>k319 hu a2
   let p20:=nn (fun hu=>k51 p18 hu p19)
   let p21:=fun hu=>k315 p20 hu
   let p22:=fun hu=>k312 p20 hu
   let p23:=fun hu=>k370 hu
   let p24:=fun hu=>k368 hu
   let p25:=fun hu=>k250 hu a1
   let p26:=nn (fun hu=>k35 hu p24 p25)
   let p27:=fun hu=>k219 hu p26
   let p28:=fun hu=>k223 hu p11
   let p29:=nn (fun hu=>k29 p27 p28 hu)
   let p30:=fun hu=>k222 p29 hu
   let p31:=nn (fun hu=>k39 hu p23 p30)
   let p32:=fun hu=>k181 hu p31
   let p33:=fun hu=>k187 hu p11
   let p34:=nn (fun hu=>k23 p32 p33 hu)
   let p35:=fun hu=>k185 p34 hu
   let p36:=nn (fun hu=>k58 hu p22 p35)
   let p37:=fun hu=>k205 hu p36
   let p38:=fun hu=>k209 hu p11
   let p39:=nn (fun hu=>k27 p37 p38 hu)
   let p40:=fun hu=>k213 p39 hu
   let p41:=nn (fun hu=>k66 hu p21 p40)
   let p42:=fun hu=>k326 hu p41
   let p43:=fun hu=>k331 hu a2
   let p44:=nn (fun hu=>k55 p42 hu p43)
   let p45:=fun hu=>k274 hu p44
   let p46:=fun hu=>k110 hu p41
   let p47:=fun hu=>k108 hu p11
   let p48:=nn (fun hu=>k8 p46 p47 hu)
   let p49:=fun hu=>k106 p48 hu
   k43 p15 p45 p49
  have k375:c 46 = 1 → c 27 ≠ 1 → c 2 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 hu a0
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k111 hu a0
   let p4:=nn (fun hu=>k8 a2 p3 hu)
   let p5:=fun hu=>k106 p4 hu
   k43 p2 a1 p5
  have k376:c 1 = 2 → c 17 ≠ 1 → c 4 ≠ 2 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=nn (fun hu=>k30 hu a1 p0)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k94 a0 hu
   let p4:=nn (fun hu=>k24 a3 hu p3)
   let p5:=fun hu=>k119 hu p4
   k10 p2 p5 a2
  have k377:c 18 = 1 → c 5 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=fun hu=>k267 hu a2
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k254 hu p2
   let p4:=fun hu=>k365 hu
   let p5:=fun hu=>k117 hu a2
   let p6:=nn (fun hu=>k9 p4 hu p5)
   let p7:=fun hu=>k113 p6 hu
   let p8:=fun hu=>k137 hu a0
   let p9:=nn (fun hu=>k12 a1 p8 hu)
   let p10:=fun hu=>k141 p9 hu
   k37 p3 p7 p10
  have k378:c 18 = 0 → c 4 ≠ 2 → c 1 ≠ 1 → c 12 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k98 hu a0
   let p1:=nn (fun hu=>k5 p0 a2 hu)
   let p2:=fun hu=>k231 a0 hu
   let p3:=nn (fun hu=>k40 p2 hu a4)
   let p4:=fun hu=>k226 hu p3
   k376 p1 p4 a1 a3
  have k379:c 5 = 0 → c 31 ≠ 0 → c 6 ≠ 1 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=nn (fun hu=>k18 p0 hu a3)
   let p2:=fun hu=>k164 p1 hu
   let p3:=fun hu=>k130 a0 hu
   let p4:=nn (fun hu=>k14 p3 a2 hu)
   let p5:=fun hu=>k146 p4 hu
   k48 a1 p2 p5
  have k380:c 1 = 1 → c 12 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=fun hu=>k349 hu a2
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k257 hu p2
   let p4:=fun hu=>k366 hu
   let p5:=fun hu=>k153 hu a2
   let p6:=nn (fun hu=>k16 p4 hu p5)
   let p7:=fun hu=>k149 p6 hu
   let p8:=fun hu=>k93 a0 hu
   let p9:=nn (fun hu=>k24 a1 p8 hu)
   let p10:=fun hu=>k191 p9 hu
   k38 p3 p7 p10
  have k381:c 45 = 0 → c 18 = 0 → c 9 ≠ 2 → c 54 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k305 hu a0
   let p1:=fun hu=>k98 hu a1
   let p2:=fun hu=>k192 hu a0
   let p3:=fun hu=>k380 hu p2 a3
   let p4:=nn (fun hu=>k5 p1 p3 hu)
   let p5:=fun hu=>k231 a1 hu
   let p6:=fun hu=>k267 hu a4
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k226 hu p7
   let p9:=nn (fun hu=>k376 p4 p8 hu p2)
   let p10:=fun hu=>k126 p9 hu
   let p11:=nn (fun hu=>k48 p0 hu p10)
   let p12:=fun hu=>k164 hu p11
   let p13:=nn (fun hu=>k18 hu p12 a2)
   let p14:=fun hu=>k97 p4 hu
   let p15:=nn (fun hu=>k30 hu p8 p14)
   let p16:=fun hu=>k228 p15 hu
   let p17:=fun hu=>k287 hu a4
   let p18:=nn (fun hu=>k44 p16 hu p17)
   let p19:=fun hu=>k283 p18 hu
   let p20:=fun hu=>k129 p9 hu
   let p21:=nn (fun hu=>k57 hu p19 p20)
   k166 p13 p21
  have k382:c 9 = 1 → c 31 ≠ 2 → c 5 ≠ 0 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k144 hu p1
   let p3:=fun hu=>k134 hu a0
   let p4:=nn (fun hu=>k12 a2 p3 hu)
   let p5:=fun hu=>k132 p4 hu
   k14 p2 a3 p5
  have k383:c 4 = 2 → c 36 ≠ 0 → c 17 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=nn (fun hu=>k30 hu a2 p0)
   let p2:=fun hu=>k228 p1 hu
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k57 a1 hu p3)
   let p5:=fun hu=>k283 hu p4
   k44 p2 p5 a3
  have k384:c 18 = 0 → c 40 = 1 → c 9 ≠ 2 → c 54 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k381 hu a0 a2 a3 a4
   let p1:=fun hu=>k339 a1 hu
   let p2:=nn (fun hu=>k65 p0 p1 hu)
   let p3:=fun hu=>k307 hu p2
   let p4:=fun hu=>k136 hu a0
   let p5:=fun hu=>k147 hu a1
   let p6:=fun hu=>k382 hu p3 p4 p5
   let p7:=nn (fun hu=>k18 hu p6 a2)
   let p8:=fun hu=>k166 p7 hu
   let p9:=fun hu=>k231 a0 hu
   let p10:=fun hu=>k267 hu a4
   let p11:=nn (fun hu=>k40 p9 hu p10)
   let p12:=fun hu=>k226 hu p11
   let p13:=fun hu=>k287 hu a4
   let p14:=fun hu=>k383 hu p8 p12 p13
   let p15:=fun hu=>k163 p7 hu
   let p16:=nn (fun hu=>k48 p15 hu p3)
   let p17:=fun hu=>k125 hu p16
   let p18:=nn (fun hu=>k10 hu p17 p14)
   let p19:=fun hu=>k118 p18 hu
   let p20:=nn (fun hu=>k378 a0 p14 hu p19 p10)
   k380 p20 p19 a3
  have k385:c 4 = 2 → c 36 ≠ 1 → c 17 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k57 hu a1 p0)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k123 a0 hu
   let p4:=nn (fun hu=>k30 a2 hu p3)
   let p5:=fun hu=>k229 p4 hu
   k44 p2 p5 a3
  have k386:c 40 = 1 → c 51 = 2 → c 54 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k171 hu a1
   let p1:=fun hu=>k384 hu a0 p0 a2 a3
   let p2:=fun hu=>k236 hu a1
   let p3:=nn (fun hu=>k32 p1 hu p2)
   let p4:=nn (fun hu=>k377 p3 hu a3)
   let p5:=fun hu=>k147 hu a0
   let p6:=nn (fun hu=>k379 p4 hu p5 p0)
   let p7:=fun hu=>k124 hu p6
   let p8:=fun hu=>k133 p4 hu
   let p9:=nn (fun hu=>k18 p8 hu p0)
   let p10:=fun hu=>k167 p9 hu
   let p11:=fun hu=>k232 p3 hu
   let p12:=fun hu=>k267 hu a3
   let p13:=nn (fun hu=>k40 hu p11 p12)
   let p14:=fun hu=>k225 hu p13
   let p15:=fun hu=>k287 hu a3
   let p16:=fun hu=>k385 hu p10 p14 p15
   let p17:=nn (fun hu=>k10 p7 hu p16)
   let p18:=fun hu=>k119 p17 hu
   let p19:=fun hu=>k305 p6 hu
   let p20:=fun hu=>k339 a0 hu
   let p21:=nn (fun hu=>k65 p19 p20 hu)
   let p22:=fun hu=>k194 hu p21
   let p23:=nn (fun hu=>k24 hu p18 p22)
   let p24:=fun hu=>k92 hu p23
   let p25:=fun hu=>k99 hu p3
   let p26:=fun hu=>k122 p17 hu
   let p27:=nn (fun hu=>k30 p14 p26 hu)
   let p28:=fun hu=>k97 hu p27
   k5 p24 p25 p28
  have k387:c 34 = 1 → c 37 ≠ 1 → c 29 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k309 hu a0
   let p1:=nn (fun hu=>k51 hu p0 a3)
   let p2:=fun hu=>k311 p1 hu
   let p3:=fun hu=>k289 hu a0
   let p4:=nn (fun hu=>k45 a2 p3 hu)
   let p5:=fun hu=>k293 p4 hu
   k58 p2 a1 p5
  have k388:c 43 = 0 → c 14 ≠ 2 → c 29 ≠ 0 → c 52 = 2 → c 34 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k208 hu a0
   let p1:=nn (fun hu=>k27 p0 hu a1)
   let p2:=fun hu=>k206 p1 hu
   let p3:=fun hu=>k319 hu a3
   let p4:=fun hu=>k387 hu p2 a2 p3
   let p5:=nn (fun hu=>k53 hu p4 a4)
   let p6:=fun hu=>k320 p5 hu
   let p7:=fun hu=>k364 hu a3
   let p8:=nn (fun hu=>k68 p6 hu p7)
   let p9:=fun hu=>k297 hu p8
   let p10:=fun hu=>k304 hu a5
   let p11:=nn (fun hu=>k46 hu p9 p10)
   let p12:=fun hu=>k172 hu p11
   let p13:=fun hu=>k157 hu a0
   let p14:=fun hu=>k162 hu a5
   let p15:=nn (fun hu=>k17 p13 hu p14)
   let p16:=fun hu=>k155 p15 hu
   let p17:=fun hu=>k373 hu
   let p18:=fun hu=>k361 hu a3
   let p19:=nn (fun hu=>k67 hu p17 p18)
   let p20:=fun hu=>k353 hu p19
   let p21:=fun hu=>k356 hu p8
   let p22:=nn (fun hu=>k64 p20 p21 hu)
   let p23:=fun hu=>k177 hu p22
   k21 p12 p16 p23
  have k389:c 48 = 1 → c 52 = 2 → c 34 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k368 hu
   let p1:=fun hu=>k373 hu
   let p2:=fun hu=>k361 hu a1
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k353 hu p3
   let p5:=fun hu=>k356 hu a0
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   let p7:=fun hu=>k248 hu p6
   let p8:=nn (fun hu=>k35 hu p0 p7)
   let p9:=fun hu=>k249 p8 hu
   let p10:=fun hu=>k297 hu a0
   let p11:=fun hu=>k304 hu a3
   let p12:=nn (fun hu=>k46 hu p10 p11)
   let p13:=fun hu=>k172 hu p12
   let p14:=fun hu=>k177 hu p6
   let p15:=nn (fun hu=>k21 p13 hu p14)
   let p16:=fun hu=>k179 p15 hu
   let p17:=fun hu=>k374 a0 hu a1 a2 a3
   k71 p9 p16 p17
  have k390:c 43 = 1 → c 16 ≠ 0 → c 10 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k368 hu
   let p1:=fun hu=>k223 hu a0
   let p2:=nn (fun hu=>k29 a1 p1 hu)
   let p3:=fun hu=>k220 p2 hu
   let p4:=nn (fun hu=>k35 hu p0 p3)
   let p5:=fun hu=>k249 p4 hu
   let p6:=fun hu=>k351 a0 hu
   let p7:=fun hu=>k158 hu a0
   let p8:=nn (fun hu=>k17 hu p7 a3)
   let p9:=fun hu=>k154 p8 hu
   let p10:=nn (fun hu=>k21 p9 a2 hu)
   let p11:=fun hu=>k180 p10 hu
   k71 p5 p6 p11
  have k391:c 29 ≠ 0 → c 52 = 2 → c 34 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k389 hu a1 a2 a3
   let p1:=fun hu=>k364 hu a1
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k320 hu p2
   let p4:=nn (fun hu=>k53 p3 hu a2)
   let p5:=fun hu=>k309 hu p4
   let p6:=fun hu=>k319 hu a1
   let p7:=nn (fun hu=>k51 hu p5 p6)
   let p8:=fun hu=>k314 p7 hu
   let p9:=fun hu=>k370 hu
   let p10:=fun hu=>k289 hu p4
   let p11:=nn (fun hu=>k45 a0 p10 hu)
   let p12:=fun hu=>k263 hu p11
   let p13:=nn (fun hu=>k39 hu p9 p12)
   let p14:=fun hu=>k221 hu p13
   let p15:=fun hu=>k296 hu p2
   let p16:=fun hu=>k304 hu a3
   let p17:=nn (fun hu=>k46 p15 hu p16)
   let p18:=fun hu=>k173 hu p17
   let p19:=fun hu=>k162 hu a3
   let p20:=fun hu=>k390 hu p14 p18 p19
   let p21:=fun hu=>k181 hu p13
   let p22:=nn (fun hu=>k387 p4 hu a0 p6)
   let p23:=fun hu=>k184 hu p22
   let p24:=nn (fun hu=>k23 p21 p23 hu)
   let p25:=fun hu=>k188 p24 hu
   let p26:=nn (fun hu=>k63 hu p20 p25)
   let p27:=fun hu=>k240 hu p26
   let p28:=fun hu=>k245 hu a3
   let p29:=nn (fun hu=>k34 p27 hu p28)
   let p30:=fun hu=>k238 p29 hu
   let p31:=fun hu=>k107 hu p26
   let p32:=fun hu=>k331 hu a1
   let p33:=fun hu=>k375 hu p30 p31 p32
   let p34:=nn (fun hu=>k388 p26 hu a0 a1 a2 a3)
   let p35:=fun hu=>k213 p34 hu
   k66 p8 p33 p35
  have k392:c 25 = 0 → c 1 ≠ 1 → c 5 ≠ 1 → c 9 ≠ 2 → c 4 ≠ 2 → c 17 ≠ 1 → c 40 = 1 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k225 hu a0
   let p1:=nn (fun hu=>k30 p0 a5 hu)
   let p2:=fun hu=>k97 hu p1
   let p3:=nn (fun hu=>k5 hu a1 p2)
   let p4:=fun hu=>k92 p3 hu
   let p5:=fun hu=>k254 hu a0
   let p6:=nn (fun hu=>k37 p5 a7 hu)
   let p7:=fun hu=>k141 hu p6
   let p8:=nn (fun hu=>k12 hu a2 p7)
   let p9:=fun hu=>k147 hu a6
   let p10:=nn (fun hu=>k379 p8 hu p9 a3)
   let p11:=fun hu=>k124 hu p10
   let p12:=nn (fun hu=>k10 p11 hu a4)
   let p13:=fun hu=>k119 p12 hu
   let p14:=fun hu=>k305 p10 hu
   let p15:=fun hu=>k339 a6 hu
   let p16:=nn (fun hu=>k65 p14 p15 hu)
   let p17:=fun hu=>k194 hu p16
   k24 p4 p13 p17
  have k393:c 9 = 1 → c 4 ≠ 2 → c 17 ≠ 1 → c 40 = 1 → c 54 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k170 a0 hu
   let p1:=fun hu=>k386 a3 hu a4 a5
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k344 hu p2
   let p4:=fun hu=>k349 hu a4
   let p5:=nn (fun hu=>k62 p3 hu p4)
   let p6:=fun hu=>k102 hu p5
   let p7:=fun hu=>k20 a0 hu
   let p8:=fun hu=>k384 hu a3 p7 a4 a5
   let p9:=fun hu=>k134 hu a0
   let p10:=fun hu=>k365 hu
   let p11:=fun hu=>k117 hu a5
   let p12:=nn (fun hu=>k9 p10 hu p11)
   let p13:=fun hu=>k113 p12 hu
   let p14:=fun hu=>k392 hu p6 p9 p7 a1 a2 a3 p13
   let p15:=fun hu=>k267 hu a5
   let p16:=nn (fun hu=>k40 p14 hu p15)
   let p17:=fun hu=>k232 hu p16
   let p18:=nn (fun hu=>k32 p8 p17 hu)
   let p19:=fun hu=>k100 hu p18
   let p20:=nn (fun hu=>k5 hu p6 p19)
   let p21:=fun hu=>k92 p20 hu
   let p22:=fun hu=>k138 hu p18
   let p23:=nn (fun hu=>k12 hu p9 p22)
   let p24:=fun hu=>k147 hu a3
   let p25:=nn (fun hu=>k379 p23 hu p24 p7)
   let p26:=fun hu=>k124 hu p25
   let p27:=nn (fun hu=>k10 p26 hu a1)
   let p28:=fun hu=>k119 p27 hu
   let p29:=fun hu=>k305 p25 hu
   let p30:=fun hu=>k339 a3 hu
   let p31:=nn (fun hu=>k65 p29 p30 hu)
   let p32:=fun hu=>k194 hu p31
   k24 p21 p28 p32
  have k394:c 12 ≠ 0 → c 4 = 1 → c 9 ≠ 1 → c 4 ≠ 2 → c 17 ≠ 1 → c 51 ≠ 2 → c 45 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k380 hu a0 a7
   let p1:=fun hu=>k376 hu a4 a3 a0
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k101 p2 hu
   let p4:=fun hu=>k349 hu a7
   let p5:=nn (fun hu=>k62 p3 hu p4)
   let p6:=fun hu=>k345 p5 hu
   let p7:=nn (fun hu=>k72 hu p6 a5)
   let p8:=fun hu=>k169 hu p7
   let p9:=fun hu=>k119 a1 hu
   let p10:=nn (fun hu=>k24 a0 p9 hu)
   let p11:=fun hu=>k194 p10 hu
   let p12:=nn (fun hu=>k65 hu a6 p11)
   let p13:=fun hu=>k305 hu p12
   let p14:=fun hu=>k125 a1 hu
   let p15:=nn (fun hu=>k48 p13 p14 hu)
   let p16:=fun hu=>k165 hu p15
   k18 p8 a2 p16
  have k395:c 4 = 1 → c 18 ≠ 1 → c 9 ≠ 1 → c 4 ≠ 2 → c 17 ≠ 1 → c 51 ≠ 2 → c 45 ≠ 1 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k394 hu a0 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k92 hu p0
   let p2:=fun hu=>k128 a0 hu
   let p3:=fun hu=>k125 a0 hu
   let p4:=fun hu=>k192 p0 hu
   let p5:=nn (fun hu=>k65 p4 a6 hu)
   let p6:=fun hu=>k307 hu p5
   let p7:=nn (fun hu=>k48 hu p3 p6)
   let p8:=fun hu=>k163 hu p7
   let p9:=nn (fun hu=>k18 p8 a2 hu)
   let p10:=fun hu=>k168 p9 hu
   let p11:=nn (fun hu=>k57 hu p2 p10)
   let p12:=fun hu=>k83 hu p11
   let p13:=fun hu=>k91 hu a7
   let p14:=nn (fun hu=>k2 p12 hu p13)
   let p15:=fun hu=>k87 p14 hu
   let p16:=nn (fun hu=>k72 hu p15 a5)
   let p17:=fun hu=>k344 hu p16
   let p18:=fun hu=>k349 hu a7
   let p19:=nn (fun hu=>k62 p17 hu p18)
   let p20:=fun hu=>k102 hu p19
   let p21:=fun hu=>k234 hu p16
   let p22:=nn (fun hu=>k32 p21 a1 hu)
   let p23:=fun hu=>k100 hu p22
   k5 p1 p20 p23
  have k396:c 4 = 0 → c 9 ≠ 1 → c 4 ≠ 2 → c 17 ≠ 1 → c 51 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k127 a0 hu
   let p1:=fun hu=>k118 a0 hu
   let p2:=fun hu=>k380 hu p1 a5
   let p3:=fun hu=>k376 hu a3 a2 p1
   let p4:=nn (fun hu=>k5 hu p2 p3)
   let p5:=fun hu=>k101 p4 hu
   let p6:=fun hu=>k349 hu a5
   let p7:=nn (fun hu=>k62 p5 hu p6)
   let p8:=fun hu=>k345 p7 hu
   let p9:=nn (fun hu=>k72 hu p8 a4)
   let p10:=fun hu=>k86 hu p9
   let p11:=fun hu=>k91 hu a5
   let p12:=nn (fun hu=>k2 p10 hu p11)
   let p13:=fun hu=>k84 p12 hu
   let p14:=fun hu=>k169 hu p9
   let p15:=nn (fun hu=>k18 p14 a1 hu)
   let p16:=fun hu=>k168 p15 hu
   k57 p0 p13 p16
  have k397:c 4 ≠ 2 → c 17 ≠ 1 → c 40 = 1 → c 54 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k393 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k386 a2 hu a3 a4
   let p2:=fun hu=>k396 hu p0 a0 a1 p1 a3
   let p3:=nn (fun hu=>k10 p2 hu a0)
   let p4:=fun hu=>k339 a2 hu
   let p5:=nn (fun hu=>k395 p3 hu p0 a0 a1 p1 p4 a3)
   let p6:=fun hu=>k232 p5 hu
   let p7:=fun hu=>k267 hu a4
   let p8:=nn (fun hu=>k40 hu p6 p7)
   let p9:=fun hu=>k225 hu p8
   let p10:=nn (fun hu=>k394 hu p3 p0 a0 a1 p1 p4 a3)
   let p11:=fun hu=>k92 hu p10
   let p12:=fun hu=>k99 hu p5
   let p13:=nn (fun hu=>k5 p11 p12 hu)
   let p14:=fun hu=>k97 p13 hu
   k30 p9 a1 p14
  have k398:c 17 ≠ 1 → c 40 = 1 → c 54 = 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k397 hu a0 a1 a2 a3)
   let p1:=fun hu=>k123 p0 hu
   let p2:=nn (fun hu=>k30 hu a0 p1)
   let p3:=fun hu=>k95 hu p2
   let p4:=fun hu=>k287 hu a3
   let p5:=nn (fun hu=>k383 p0 hu a0 p4)
   let p6:=fun hu=>k83 hu p5
   let p7:=fun hu=>k91 hu a2
   let p8:=nn (fun hu=>k2 p6 hu p7)
   let p9:=fun hu=>k87 p8 hu
   let p10:=fun hu=>k386 a1 hu a2 a3
   let p11:=nn (fun hu=>k72 hu p9 p10)
   let p12:=fun hu=>k344 hu p11
   let p13:=fun hu=>k349 hu a2
   let p14:=nn (fun hu=>k62 p12 hu p13)
   let p15:=fun hu=>k102 hu p14
   let p16:=fun hu=>k234 hu p11
   let p17:=fun hu=>k225 p2 hu
   let p18:=fun hu=>k267 hu a3
   let p19:=nn (fun hu=>k40 p17 hu p18)
   let p20:=fun hu=>k232 hu p19
   let p21:=nn (fun hu=>k32 p16 p20 hu)
   let p22:=fun hu=>k100 hu p21
   k5 p3 p15 p22
  have k399:c 51 = 1 → c 18 ≠ 0 → c 1 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k345 hu a0
   let p1:=nn (fun hu=>k62 hu p0 a3)
   let p2:=fun hu=>k101 hu p1
   let p3:=fun hu=>k235 hu a0
   let p4:=nn (fun hu=>k32 a1 p3 hu)
   let p5:=fun hu=>k100 hu p4
   k5 p2 a2 p5
  have k400:c 40 = 1 → c 54 = 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k398 hu a0 a1 a2)
   let p1:=fun hu=>k122 hu p0
   let p2:=fun hu=>k226 p0 hu
   let p3:=fun hu=>k267 hu a2
   let p4:=nn (fun hu=>k40 hu p2 p3)
   let p5:=fun hu=>k231 hu p4
   let p6:=fun hu=>k96 hu p0
   let p7:=fun hu=>k349 hu a1
   let p8:=fun hu=>k399 hu p5 p6 p7
   let p9:=fun hu=>k386 a0 hu a1 a2
   let p10:=nn (fun hu=>k72 hu p8 p9)
   let p11:=fun hu=>k86 hu p10
   let p12:=fun hu=>k91 hu a1
   let p13:=nn (fun hu=>k2 p11 hu p12)
   let p14:=fun hu=>k84 p13 hu
   let p15:=fun hu=>k31 hu p0
   let p16:=fun hu=>k287 hu a2
   let p17:=fun hu=>k385 hu p14 p15 p16
   let p18:=nn (fun hu=>k10 hu p1 p17)
   let p19:=fun hu=>k124 p18 hu
   let p20:=fun hu=>k147 hu a0
   let p21:=fun hu=>k229 p0 hu
   let p22:=nn (fun hu=>k44 hu p21 p16)
   let p23:=fun hu=>k282 p22 hu
   let p24:=nn (fun hu=>k57 p23 p14 hu)
   let p25:=fun hu=>k168 hu p24
   let p26:=fun hu=>k379 hu p19 p20 p25
   let p27:=fun hu=>k254 hu p4
   let p28:=fun hu=>k365 hu
   let p29:=fun hu=>k117 hu a2
   let p30:=nn (fun hu=>k9 p28 hu p29)
   let p31:=fun hu=>k113 p30 hu
   let p32:=nn (fun hu=>k37 p27 p31 hu)
   let p33:=fun hu=>k141 hu p32
   let p34:=nn (fun hu=>k12 p26 hu p33)
   let p35:=fun hu=>k169 hu p10
   let p36:=nn (fun hu=>k18 p35 hu p25)
   k134 p34 p36
  have k401:c 51 = 0 → c 31 ≠ 2 → c 36 ≠ 0 → c 4 ≠ 1 → c 17 ≠ 0 → c 0 ≠ 2 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k169 hu a0
   let p1:=fun hu=>k86 hu a0
   let p2:=nn (fun hu=>k2 p1 hu a5)
   let p3:=fun hu=>k84 p2 hu
   let p4:=nn (fun hu=>k57 a2 p3 hu)
   let p5:=fun hu=>k168 hu p4
   let p6:=nn (fun hu=>k18 p0 hu p5)
   let p7:=fun hu=>k385 hu p3 a4 a6
   let p8:=nn (fun hu=>k10 hu a3 p7)
   let p9:=fun hu=>k124 p8 hu
   let p10:=nn (fun hu=>k48 p9 hu a1)
   k164 p6 p10
  have k402:c 52 = 0 → c 27 ≠ 1 → c 13 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 hu a0
   let p1:=fun hu=>k373 hu
   let p2:=nn (fun hu=>k67 p0 p1 hu)
   let p3:=fun hu=>k204 hu p2
   let p4:=nn (fun hu=>k26 a2 hu p3)
   let p5:=fun hu=>k199 p4 hu
   let p6:=nn (fun hu=>k59 hu p5 a3)
   let p7:=fun hu=>k276 hu p6
   let p8:=fun hu=>k329 hu a0
   let p9:=fun hu=>k196 p4 hu
   let p10:=nn (fun hu=>k55 p8 p9 hu)
   let p11:=fun hu=>k275 hu p10
   k43 p7 a1 p11
  have k403:c 35 = 2 → c 27 ≠ 1 → c 13 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k275 hu a0
   let p1:=nn (fun hu=>k43 hu a1 p0)
   let p2:=fun hu=>k276 p1 hu
   let p3:=fun hu=>k197 hu a0
   let p4:=nn (fun hu=>k26 a2 hu p3)
   let p5:=fun hu=>k199 p4 hu
   k59 p2 p5 a3
  have k404:c 43 = 0 → c 29 ≠ 0 → c 13 ≠ 0 → c 34 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k240 hu a0
   let p1:=fun hu=>k245 hu a4
   let p2:=nn (fun hu=>k34 p0 hu p1)
   let p3:=fun hu=>k238 p2 hu
   let p4:=fun hu=>k338 hu a4
   let p5:=fun hu=>k402 hu p3 a2 p4
   let p6:=fun hu=>k391 a1 hu a3 a4
   let p7:=nn (fun hu=>k74 p5 hu p6)
   let p8:=fun hu=>k318 hu p7
   let p9:=fun hu=>k330 hu p7
   let p10:=fun hu=>k403 hu p3 a2 p4
   let p11:=nn (fun hu=>k55 hu p9 p10)
   let p12:=fun hu=>k326 p11 hu
   let p13:=fun hu=>k107 hu a0
   let p14:=fun hu=>k375 hu p3 p13 p10
   let p15:=nn (fun hu=>k66 p12 p14 hu)
   let p16:=fun hu=>k316 hu p15
   let p17:=nn (fun hu=>k51 hu p8 p16)
   let p18:=fun hu=>k308 p17 hu
   let p19:=fun hu=>k208 hu a0
   let p20:=fun hu=>k213 hu p15
   let p21:=nn (fun hu=>k27 p19 hu p20)
   let p22:=fun hu=>k206 p21 hu
   let p23:=fun hu=>k387 hu p22 a1 p16
   k53 p18 p23 a3
  have k405:c 33 = 2 → c 37 ≠ 1 → c 14 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 a0 hu
   let p1:=nn (fun hu=>k58 hu a1 p0)
   let p2:=fun hu=>k205 hu p1
   let p3:=fun hu=>k316 a0 hu
   let p4:=nn (fun hu=>k66 a3 hu p3)
   let p5:=fun hu=>k212 hu p4
   k27 p2 p5 a2
  have k406:c 37 ≠ 1 → c 14 ≠ 2 → c 46 ≠ 0 → c 33 ≠ 1 → c 29 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k405 hu a0 a1 a2
   let p1:=nn (fun hu=>k51 hu a3 p0)
   let p2:=fun hu=>k308 p1 hu
   let p3:=fun hu=>k387 hu a0 a4 p0
   k53 p2 p3 a5
  have k407:c 43 = 2 → c 46 ≠ 0 → c 33 ≠ 1 → c 29 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 hu a0
   let p1:=nn (fun hu=>k406 hu p0 a1 a2 a3 a4)
   let p2:=fun hu=>k184 hu p1
   let p3:=fun hu=>k188 hu a0
   let p4:=nn (fun hu=>k23 hu p2 p3)
   let p5:=fun hu=>k181 p4 hu
   let p6:=fun hu=>k370 hu
   let p7:=fun hu=>k292 hu p1
   let p8:=nn (fun hu=>k45 a3 p7 hu)
   let p9:=fun hu=>k263 hu p8
   k39 p5 p6 p9
  have k408:c 52 = 1 → c 35 ≠ 2 → c 10 ≠ 1 → c 43 ≠ 0 → c 29 ≠ 0 → c 34 ≠ 2 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k330 hu a0
   let p1:=nn (fun hu=>k55 hu p0 a1)
   let p2:=fun hu=>k326 p1 hu
   let p3:=fun hu=>k318 hu a0
   let p4:=fun hu=>k407 hu p2 p3 a4 a5
   let p5:=nn (fun hu=>k63 a3 hu p4)
   let p6:=nn (fun hu=>k390 p5 hu a2 a6)
   let p7:=fun hu=>k221 p6 hu
   let p8:=fun hu=>k370 hu
   let p9:=nn (fun hu=>k39 p7 p8 hu)
   let p10:=fun hu=>k263 p9 hu
   let p11:=nn (fun hu=>k45 a4 hu p10)
   let p12:=fun hu=>k292 p11 hu
   let p13:=nn (fun hu=>k406 p12 hu p2 p3 a4 a5)
   let p14:=fun hu=>k187 hu p5
   let p15:=fun hu=>k182 hu p9
   let p16:=nn (fun hu=>k23 hu p14 p15)
   let p17:=fun hu=>k183 p16 hu
   let p18:=nn (fun hu=>k58 p17 p12 hu)
   k207 p13 p18
  have k409:c 35 ≠ 2 → c 10 ≠ 1 → c 29 ≠ 0 → c 13 ≠ 0 → c 34 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k404 hu a2 a3 a4 a5
   let p1:=fun hu=>k162 hu a5
   let p2:=fun hu=>k408 hu a0 a1 p0 a2 a4 p1
   let p3:=fun hu=>k391 a2 hu a4 a5
   let p4:=nn (fun hu=>k74 hu p2 p3)
   let p5:=fun hu=>k338 hu a5
   let p6:=nn (fun hu=>k402 p4 hu a3 p5)
   let p7:=fun hu=>k329 hu p4
   let p8:=nn (fun hu=>k55 p7 hu a0)
   k274 p6 p8
  have k410:c 14 = 2 → c 37 ≠ 1 → c 10 ≠ 1 → c 43 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=nn (fun hu=>k63 a3 hu p0)
   let p2:=nn (fun hu=>k390 p1 hu a2 a4)
   let p3:=fun hu=>k221 p2 hu
   let p4:=fun hu=>k370 hu
   let p5:=fun hu=>k207 a0 hu
   let p6:=nn (fun hu=>k58 hu a1 p5)
   let p7:=fun hu=>k183 hu p6
   let p8:=fun hu=>k187 hu p1
   let p9:=nn (fun hu=>k23 p7 p8 hu)
   let p10:=fun hu=>k182 p9 hu
   k39 p3 p4 p10
  have k411:c 46 ≠ 0 → c 14 ≠ 2 → c 37 ≠ 1 → c 46 ≠ 2 → c 29 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k66 a0 hu a3)
   let p1:=fun hu=>k315 hu p0
   k406 a2 a1 a0 p1 a4 a5
  have k412:c 37 ≠ 1 → c 2 ≠ 1 → c 46 ≠ 2 → c 10 ≠ 1 → c 43 ≠ 0 → c 29 ≠ 0 → c 34 ≠ 2 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k410 hu a0 a3 a4 a7
   let p1:=nn (fun hu=>k411 hu p0 a0 a2 a5 a6)
   let p2:=fun hu=>k211 hu p1
   let p3:=nn (fun hu=>k27 p2 hu p0)
   let p4:=fun hu=>k209 p3 hu
   let p5:=fun hu=>k110 hu p1
   let p6:=nn (fun hu=>k8 p5 a1 hu)
   let p7:=fun hu=>k109 p6 hu
   k63 a4 p4 p7
  have k413:c 2 ≠ 1 → c 46 ≠ 2 → c 8 ≠ 2 → c 10 ≠ 1 → c 43 ≠ 0 → c 29 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k370 hu
   let p1:=nn (fun hu=>k412 hu a0 a1 a3 a4 a5 a6 a2)
   let p2:=fun hu=>k292 hu p1
   let p3:=nn (fun hu=>k45 a5 p2 hu)
   let p4:=fun hu=>k263 hu p3
   let p5:=nn (fun hu=>k39 hu p0 p4)
   let p6:=fun hu=>k181 hu p5
   let p7:=fun hu=>k184 hu p1
   let p8:=nn (fun hu=>k23 p6 p7 hu)
   let p9:=fun hu=>k221 hu p5
   let p10:=fun hu=>k390 hu p9 a3 a2
   let p11:=nn (fun hu=>k63 a4 p10 hu)
   k188 p8 p11
  have k414:c 10 ≠ 1 → c 29 ≠ 0 → c 13 ≠ 0 → c 34 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k409 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k328 p0 hu
   let p2:=fun hu=>k162 hu a4
   let p3:=fun hu=>k404 hu a1 a2 a3 a4
   let p4:=nn (fun hu=>k413 hu p1 p2 a0 p3 a1 a3)
   let p5:=fun hu=>k338 hu a4
   let p6:=nn (fun hu=>k403 p0 hu a2 p5)
   k105 p4 p6
  have k415:c 44 = 2 → c 48 ≠ 0 → c 52 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k354 a0 hu
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k360 p2 hu
   let p4:=fun hu=>k357 a0 hu
   let p5:=nn (fun hu=>k68 a1 hu p4)
   let p6:=fun hu=>k363 p5 hu
   k74 p3 p6 a2
  have k416:c 37 = 1 → c 16 ≠ 2 → c 43 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k292 hu a0
   let p2:=nn (fun hu=>k45 a3 p1 hu)
   let p3:=fun hu=>k263 hu p2
   let p4:=nn (fun hu=>k39 hu p0 p3)
   let p5:=fun hu=>k221 hu p4
   let p6:=nn (fun hu=>k29 p5 hu a1)
   let p7:=fun hu=>k223 p6 hu
   let p8:=fun hu=>k181 hu p4
   let p9:=fun hu=>k184 hu a0
   let p10:=nn (fun hu=>k23 p8 p9 hu)
   let p11:=fun hu=>k188 p10 hu
   k63 a2 p7 p11
  have k417:c 43 = 1 → c 35 ≠ 1 → c 37 ≠ 1 → c 16 ≠ 2 → c 52 ≠ 2 → c 29 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k223 hu a0
   let p1:=nn (fun hu=>k29 hu p0 a3)
   let p2:=fun hu=>k221 p1 hu
   let p3:=fun hu=>k370 hu
   let p4:=nn (fun hu=>k39 p2 p3 hu)
   let p5:=fun hu=>k263 p4 hu
   let p6:=nn (fun hu=>k45 a5 hu p5)
   let p7:=fun hu=>k289 p6 hu
   let p8:=nn (fun hu=>k53 hu p7 a6)
   let p9:=fun hu=>k308 hu p8
   let p10:=fun hu=>k187 hu a0
   let p11:=fun hu=>k182 hu p4
   let p12:=nn (fun hu=>k23 hu p10 p11)
   let p13:=fun hu=>k183 p12 hu
   let p14:=nn (fun hu=>k58 p13 a2 hu)
   let p15:=fun hu=>k313 hu p14
   let p16:=nn (fun hu=>k51 p9 hu p15)
   let p17:=fun hu=>k318 p16 hu
   let p18:=nn (fun hu=>k74 hu p17 a4)
   let p19:=fun hu=>k329 hu p18
   let p20:=fun hu=>k209 hu a0
   let p21:=fun hu=>k207 hu p14
   let p22:=nn (fun hu=>k27 hu p20 p21)
   let p23:=fun hu=>k211 p22 hu
   let p24:=nn (fun hu=>k411 p23 p21 a2 hu a5 a6)
   let p25:=fun hu=>k328 hu p24
   k55 p19 a1 p25
  have k418:c 52 = 0 → c 14 ≠ 2 → c 2 ≠ 2 → c 35 ≠ 1 → c 37 ≠ 1 → c 29 ≠ 0 → c 13 ≠ 0 → c 34 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k402 a0 hu a6 a8)
   let p1:=fun hu=>k105 hu p0
   let p2:=nn (fun hu=>k8 hu p1 a2)
   let p3:=fun hu=>k329 hu a0
   let p4:=nn (fun hu=>k55 p3 a3 hu)
   let p5:=fun hu=>k328 p4 hu
   let p6:=nn (fun hu=>k411 hu a1 a4 p5 a5 a7)
   k110 p2 p6
  have k419:c 53 = 2 → c 40 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k342 hu a0
   let p1:=nn (fun hu=>k61 hu a1 p0)
   let p2:=fun hu=>k294 hu p1
   let p3:=fun hu=>k201 hu p1
   let p4:=fun hu=>k325 hu a0
   let p5:=nn (fun hu=>k414 hu p2 p3 p4 a2)
   let p6:=fun hu=>k176 p5 hu
   let p7:=fun hu=>k173 p5 hu
   let p8:=fun hu=>k301 hu a0
   let p9:=nn (fun hu=>k46 hu p7 p8)
   let p10:=fun hu=>k296 p9 hu
   let p11:=fun hu=>k391 p2 hu p4 a2
   let p12:=fun hu=>k415 hu p10 p11
   let p13:=nn (fun hu=>k64 hu p6 p12)
   let p14:=fun hu=>k247 hu p13
   let p15:=fun hu=>k368 hu
   let p16:=nn (fun hu=>k35 p14 p15 hu)
   let p17:=fun hu=>k220 hu p16
   let p18:=fun hu=>k404 hu p2 p3 p4 a2
   let p19:=fun hu=>k416 hu p17 p18 p2
   let p20:=fun hu=>k353 p13 hu
   let p21:=fun hu=>k373 hu
   let p22:=nn (fun hu=>k67 p20 p21 hu)
   let p23:=fun hu=>k204 hu p22
   let p24:=nn (fun hu=>k26 p3 hu p23)
   let p25:=fun hu=>k196 p24 hu
   let p26:=fun hu=>k417 hu p25 p19 p17 p11 p2 p4
   let p27:=nn (fun hu=>k63 p18 p26 hu)
   let p28:=fun hu=>k210 hu p27
   let p29:=fun hu=>k109 hu p27
   let p30:=fun hu=>k335 hu a0
   let p31:=fun hu=>k418 hu p28 p29 p25 p19 p2 p3 p4 p30
   let p32:=nn (fun hu=>k74 p31 hu p11)
   let p33:=fun hu=>k318 hu p32
   let p34:=nn (fun hu=>k406 p19 p28 hu p33 p2 p4)
   let p35:=fun hu=>k326 hu p34
   let p36:=nn (fun hu=>k55 p35 p25 hu)
   let p37:=fun hu=>k110 hu p34
   let p38:=nn (fun hu=>k8 p37 hu p29)
   let p39:=fun hu=>k105 p38 hu
   k403 p36 p39 p3 p30
  have k420:c 13 ≠ 0 → c 43 ≠ 0 → c 29 ≠ 0 → c 34 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k414 hu a2 a0 a3 a4)
   let p1:=fun hu=>k176 p0 hu
   let p2:=fun hu=>k173 p0 hu
   let p3:=fun hu=>k304 hu a4
   let p4:=nn (fun hu=>k46 hu p2 p3)
   let p5:=fun hu=>k296 p4 hu
   let p6:=fun hu=>k391 a2 hu a3 a4
   let p7:=fun hu=>k415 hu p5 p6
   let p8:=nn (fun hu=>k64 hu p1 p7)
   let p9:=fun hu=>k247 hu p8
   let p10:=fun hu=>k368 hu
   let p11:=nn (fun hu=>k35 p9 p10 hu)
   let p12:=fun hu=>k220 hu p11
   let p13:=fun hu=>k416 hu p12 a1 a2
   let p14:=fun hu=>k353 p8 hu
   let p15:=fun hu=>k373 hu
   let p16:=nn (fun hu=>k67 p14 p15 hu)
   let p17:=fun hu=>k204 hu p16
   let p18:=nn (fun hu=>k26 a0 hu p17)
   let p19:=fun hu=>k196 p18 hu
   let p20:=fun hu=>k417 hu p19 p13 p12 p6 a2 a3
   let p21:=nn (fun hu=>k63 a1 p20 hu)
   let p22:=fun hu=>k210 hu p21
   let p23:=fun hu=>k109 hu p21
   let p24:=fun hu=>k338 hu a4
   let p25:=fun hu=>k418 hu p22 p23 p19 p13 a2 a0 a3 p24
   let p26:=nn (fun hu=>k74 p25 hu p6)
   let p27:=fun hu=>k318 hu p26
   let p28:=nn (fun hu=>k406 p13 p22 hu p27 a2 a3)
   let p29:=fun hu=>k326 hu p28
   let p30:=nn (fun hu=>k55 p29 p19 hu)
   let p31:=fun hu=>k110 hu p28
   let p32:=nn (fun hu=>k8 p31 hu p23)
   let p33:=fun hu=>k105 p32 hu
   k403 p30 p33 a0 p24
  have k421:c 13 = 0 → c 29 ≠ 0 → c 34 ≠ 2 → c 53 ≠ 2 → c 40 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k59 p0 hu a5)
   let p2:=fun hu=>k334 p1 hu
   let p3:=nn (fun hu=>k75 hu p2 a3)
   let p4:=fun hu=>k323 hu p3
   let p5:=fun hu=>k201 a0 hu
   let p6:=nn (fun hu=>k61 p5 a4 hu)
   let p7:=fun hu=>k295 hu p6
   let p8:=nn (fun hu=>k45 a1 hu p7)
   let p9:=fun hu=>k289 p8 hu
   k53 p4 p9 a2
  have k422:c 13 ≠ 0 → c 29 ≠ 0 → c 55 = 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k404 hu a1 a0 a3 a2
   k420 a0 p0 a1 a3 a2
  have k423:c 29 ≠ 0 → c 34 ≠ 2 → c 40 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k419 hu a2 a3
   let p1:=fun hu=>k338 hu a3
   let p2:=fun hu=>k421 hu a0 a1 p0 a2 p1
   k422 p2 a0 a3 a1
  have k424:c 33 = 0 → c 43 ≠ 0 → c 52 ≠ 2 → c 35 ≠ 0 → c 27 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=nn (fun hu=>k74 p0 hu a2)
   let p2:=fun hu=>k330 hu p1
   let p3:=nn (fun hu=>k55 a3 p2 hu)
   let p4:=fun hu=>k275 hu p3
   let p5:=nn (fun hu=>k43 hu a4 p4)
   let p6:=fun hu=>k237 hu p5
   let p7:=nn (fun hu=>k34 p6 hu a5)
   let p8:=fun hu=>k241 p7 hu
   let p9:=fun hu=>k104 hu p5
   let p10:=fun hu=>k314 a0 hu
   let p11:=fun hu=>k328 p3 hu
   let p12:=nn (fun hu=>k66 p10 hu p11)
   let p13:=fun hu=>k111 hu p12
   let p14:=nn (fun hu=>k8 p9 p13 hu)
   let p15:=fun hu=>k109 p14 hu
   k63 a1 p8 p15
  have k425:c 43 = 1 → c 46 ≠ 2 → c 35 ≠ 0 → c 27 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k108 hu a0
   let p1:=fun hu=>k241 hu a0
   let p2:=nn (fun hu=>k34 hu p1 a4)
   let p3:=fun hu=>k237 p2 hu
   let p4:=nn (fun hu=>k43 p3 a3 hu)
   let p5:=fun hu=>k106 hu p4
   let p6:=nn (fun hu=>k8 hu p0 p5)
   let p7:=fun hu=>k110 p6 hu
   let p8:=fun hu=>k275 p4 hu
   let p9:=nn (fun hu=>k55 a2 hu p8)
   let p10:=fun hu=>k327 p9 hu
   k66 p7 p10 a1
  have k426:c 43 ≠ 0 → c 52 ≠ 2 → c 35 ≠ 0 → c 27 ≠ 1 → c 33 ≠ 1 → c 37 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k424 hu a0 a1 a2 a3 a6
   let p1:=nn (fun hu=>k51 p0 a4 hu)
   let p2:=fun hu=>k313 p1 hu
   let p3:=nn (fun hu=>k58 a5 hu p2)
   let p4:=fun hu=>k206 hu p3
   let p5:=fun hu=>k316 p1 hu
   let p6:=fun hu=>k425 hu p5 a2 a3 a6
   let p7:=nn (fun hu=>k63 a0 p6 hu)
   let p8:=fun hu=>k210 hu p7
   let p9:=nn (fun hu=>k27 hu p4 p8)
   let p10:=fun hu=>k211 p9 hu
   let p11:=nn (fun hu=>k66 p10 hu p5)
   let p12:=fun hu=>k111 hu p11
   let p13:=fun hu=>k109 hu p7
   let p14:=nn (fun hu=>k8 hu p12 p13)
   let p15:=fun hu=>k104 p14 hu
   let p16:=fun hu=>k327 hu p11
   let p17:=nn (fun hu=>k55 a2 p16 hu)
   let p18:=fun hu=>k275 hu p17
   k43 p15 a3 p18
  have k427:c 34 ≠ 2 → c 40 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k423 hu a0 a1 a2)
   let p1:=fun hu=>k288 p0 hu
   let p2:=nn (fun hu=>k53 p1 hu a0)
   let p3:=fun hu=>k324 p2 hu
   let p4:=fun hu=>k419 hu a1 a2
   let p5:=nn (fun hu=>k75 hu p3 p4)
   let p6:=fun hu=>k333 hu p5
   let p7:=fun hu=>k338 hu a2
   let p8:=nn (fun hu=>k59 p6 hu p7)
   let p9:=fun hu=>k199 hu p8
   let p10:=fun hu=>k294 p0 hu
   let p11:=nn (fun hu=>k61 p10 a1 hu)
   let p12:=fun hu=>k202 hu p11
   let p13:=nn (fun hu=>k26 hu p9 p12)
   let p14:=fun hu=>k195 p13 hu
   let p15:=fun hu=>k309 hu p2
   let p16:=fun hu=>k291 p0 hu
   let p17:=fun hu=>k203 p13 hu
   let p18:=fun hu=>k373 hu
   let p19:=nn (fun hu=>k67 p17 p18 hu)
   let p20:=fun hu=>k361 p19 hu
   let p21:=fun hu=>k277 hu p8
   let p22:=fun hu=>k245 hu a2
   let p23:=nn (fun hu=>k426 hu p20 p14 p21 p15 p16 p22)
   let p24:=fun hu=>k186 hu p23
   let p25:=fun hu=>k262 hu p0
   let p26:=fun hu=>k370 hu
   let p27:=nn (fun hu=>k39 p25 p26 hu)
   let p28:=fun hu=>k182 hu p27
   let p29:=nn (fun hu=>k23 p24 hu p28)
   let p30:=fun hu=>k184 p29 hu
   let p31:=nn (fun hu=>k58 p16 p30 hu)
   let p32:=fun hu=>k313 hu p31
   let p33:=nn (fun hu=>k51 hu p15 p32)
   let p34:=fun hu=>k317 p33 hu
   let p35:=nn (fun hu=>k74 p34 hu p20)
   let p36:=fun hu=>k330 hu p35
   let p37:=fun hu=>k314 p33 hu
   let p38:=fun hu=>k208 hu p23
   let p39:=fun hu=>k207 hu p31
   let p40:=nn (fun hu=>k27 p38 hu p39)
   let p41:=fun hu=>k212 p40 hu
   let p42:=nn (fun hu=>k66 p37 p41 hu)
   let p43:=fun hu=>k328 hu p42
   k55 p14 p36 p43
  have k428:c 13 = 0 → c 40 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=fun hu=>k338 hu a2
   let p2:=nn (fun hu=>k59 p0 hu p1)
   let p3:=fun hu=>k334 p2 hu
   let p4:=fun hu=>k419 hu a1 a2
   let p5:=nn (fun hu=>k75 hu p3 p4)
   let p6:=fun hu=>k299 hu p5
   let p7:=fun hu=>k304 hu a2
   let p8:=nn (fun hu=>k46 p6 hu p7)
   let p9:=fun hu=>k297 p8 hu
   let p10:=nn (fun hu=>k427 hu a1 a2)
   let p11:=fun hu=>k322 p10 hu
   let p12:=nn (fun hu=>k68 hu p9 p11)
   let p13:=fun hu=>k362 p12 hu
   let p14:=fun hu=>k203 a0 hu
   let p15:=fun hu=>k373 hu
   let p16:=nn (fun hu=>k67 p14 p15 hu)
   let p17:=fun hu=>k361 p16 hu
   let p18:=nn (fun hu=>k74 p13 hu p17)
   let p19:=fun hu=>k318 hu p18
   let p20:=fun hu=>k310 hu p10
   let p21:=nn (fun hu=>k51 hu p19 p20)
   let p22:=fun hu=>k311 p21 hu
   let p23:=fun hu=>k195 a0 hu
   let p24:=fun hu=>k277 hu p2
   let p25:=fun hu=>k245 hu a2
   let p26:=nn (fun hu=>k424 p21 hu p17 p23 p24 p25)
   let p27:=fun hu=>k208 hu p26
   let p28:=fun hu=>k314 p21 hu
   let p29:=fun hu=>k330 hu p18
   let p30:=nn (fun hu=>k55 p23 p29 hu)
   let p31:=fun hu=>k328 p30 hu
   let p32:=nn (fun hu=>k66 p28 hu p31)
   let p33:=fun hu=>k212 hu p32
   let p34:=nn (fun hu=>k27 p27 p33 hu)
   let p35:=fun hu=>k207 p34 hu
   let p36:=nn (fun hu=>k58 p22 hu p35)
   let p37:=fun hu=>k292 hu p36
   let p38:=fun hu=>k290 hu p10
   let p39:=nn (fun hu=>k45 hu p37 p38)
   let p40:=fun hu=>k262 hu p39
   let p41:=fun hu=>k370 hu
   let p42:=fun hu=>k186 hu p26
   let p43:=fun hu=>k184 hu p36
   let p44:=nn (fun hu=>k23 p42 p43 hu)
   let p45:=fun hu=>k182 p44 hu
   k39 p40 p41 p45
  have k429:c 39 = 1 → c 13 ≠ 0 → c 53 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a2)
   let p2:=fun hu=>k341 hu p1
   let p3:=fun hu=>k199 hu a0
   let p4:=nn (fun hu=>k26 a1 p3 hu)
   let p5:=fun hu=>k202 p4 hu
   k61 p2 a3 p5
  have k430:c 43 = 0 → c 40 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k428 hu a1 a2
   let p1:=fun hu=>k419 hu a1 a2
   let p2:=fun hu=>k429 hu p0 p1 a1
   let p3:=fun hu=>k338 hu a2
   let p4:=nn (fun hu=>k59 hu p2 p3)
   let p5:=fun hu=>k333 p4 hu
   let p6:=nn (fun hu=>k75 p5 hu p1)
   let p7:=fun hu=>k300 hu p6
   let p8:=fun hu=>k304 hu a2
   let p9:=nn (fun hu=>k46 hu p7 p8)
   let p10:=fun hu=>k296 p9 hu
   let p11:=nn (fun hu=>k427 hu a1 a2)
   let p12:=fun hu=>k322 p11 hu
   let p13:=nn (fun hu=>k68 p10 hu p12)
   let p14:=fun hu=>k356 hu p13
   let p15:=fun hu=>k172 hu p9
   let p16:=fun hu=>k157 hu a0
   let p17:=fun hu=>k162 hu a2
   let p18:=nn (fun hu=>k17 p16 hu p17)
   let p19:=fun hu=>k155 p18 hu
   let p20:=nn (fun hu=>k21 p15 p19 hu)
   let p21:=fun hu=>k177 p20 hu
   let p22:=nn (fun hu=>k64 hu p14 p21)
   let p23:=fun hu=>k353 p22 hu
   let p24:=fun hu=>k373 hu
   let p25:=fun hu=>k240 hu a0
   let p26:=fun hu=>k245 hu a2
   let p27:=nn (fun hu=>k34 p25 hu p26)
   let p28:=fun hu=>k238 p27 hu
   let p29:=fun hu=>k402 hu p28 p0 p3
   let p30:=fun hu=>k363 p13 hu
   let p31:=nn (fun hu=>k74 p29 p30 hu)
   let p32:=fun hu=>k361 hu p31
   k67 p23 p24 p32
  have k431:c 27 ≠ 1 → c 43 ≠ 0 → c 52 ≠ 1 → c 44 ≠ 1 → c 10 ≠ 0 → c 27 ≠ 0 → c 13 ≠ 0 → c 33 ≠ 2 → c 29 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k368 hu
   let p1:=fun hu=>k373 hu
   let p2:=fun hu=>k402 hu a0 a6 a9
   let p3:=nn (fun hu=>k74 p2 a2 hu)
   let p4:=fun hu=>k361 hu p3
   let p5:=nn (fun hu=>k67 hu p1 p4)
   let p6:=fun hu=>k353 hu p5
   let p7:=nn (fun hu=>k64 p6 a3 hu)
   let p8:=fun hu=>k248 hu p7
   let p9:=nn (fun hu=>k35 hu p0 p8)
   let p10:=fun hu=>k249 p9 hu
   let p11:=fun hu=>k177 hu p7
   let p12:=nn (fun hu=>k21 a4 hu p11)
   let p13:=fun hu=>k179 p12 hu
   let p14:=nn (fun hu=>k71 p10 p13 hu)
   let p15:=fun hu=>k352 hu p14
   let p16:=nn (fun hu=>k63 a1 hu p15)
   let p17:=fun hu=>k108 hu p16
   let p18:=nn (fun hu=>k43 a5 a0 hu)
   let p19:=fun hu=>k106 hu p18
   let p20:=nn (fun hu=>k8 hu p17 p19)
   let p21:=fun hu=>k110 p20 hu
   let p22:=fun hu=>k370 hu
   let p23:=fun hu=>k219 hu p9
   let p24:=fun hu=>k223 hu p16
   let p25:=nn (fun hu=>k29 p23 p24 hu)
   let p26:=fun hu=>k222 p25 hu
   let p27:=nn (fun hu=>k39 hu p22 p26)
   let p28:=fun hu=>k262 p27 hu
   let p29:=nn (fun hu=>k45 p28 hu a8)
   let p30:=fun hu=>k292 p29 hu
   let p31:=fun hu=>k181 hu p27
   let p32:=fun hu=>k187 hu p16
   let p33:=nn (fun hu=>k23 p31 p32 hu)
   let p34:=fun hu=>k185 p33 hu
   let p35:=nn (fun hu=>k58 hu p30 p34)
   let p36:=fun hu=>k311 hu p35
   let p37:=nn (fun hu=>k51 p36 hu a7)
   let p38:=fun hu=>k315 p37 hu
   let p39:=fun hu=>k205 hu p35
   let p40:=fun hu=>k209 hu p16
   let p41:=nn (fun hu=>k27 p39 p40 hu)
   let p42:=fun hu=>k213 p41 hu
   k66 p21 p38 p42
  have k432:c 52 = 2 → c 35 ≠ 1 → c 43 ≠ 0 → c 44 ≠ 1 → c 10 ≠ 0 → c 33 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k326 p1 hu
   let p3:=fun hu=>k370 hu
   let p4:=fun hu=>k368 hu
   let p5:=fun hu=>k373 hu
   let p6:=fun hu=>k361 hu a0
   let p7:=nn (fun hu=>k67 hu p5 p6)
   let p8:=fun hu=>k353 hu p7
   let p9:=nn (fun hu=>k64 p8 a3 hu)
   let p10:=fun hu=>k248 hu p9
   let p11:=nn (fun hu=>k35 hu p4 p10)
   let p12:=fun hu=>k219 hu p11
   let p13:=fun hu=>k249 p11 hu
   let p14:=fun hu=>k177 hu p9
   let p15:=nn (fun hu=>k21 a4 hu p14)
   let p16:=fun hu=>k179 p15 hu
   let p17:=nn (fun hu=>k71 p13 p16 hu)
   let p18:=fun hu=>k352 hu p17
   let p19:=nn (fun hu=>k63 a2 hu p18)
   let p20:=fun hu=>k223 hu p19
   let p21:=nn (fun hu=>k29 p12 p20 hu)
   let p22:=fun hu=>k222 p21 hu
   let p23:=nn (fun hu=>k39 hu p3 p22)
   let p24:=fun hu=>k262 p23 hu
   let p25:=nn (fun hu=>k45 p24 hu a6)
   let p26:=fun hu=>k292 p25 hu
   let p27:=fun hu=>k181 hu p23
   let p28:=fun hu=>k187 hu p19
   let p29:=nn (fun hu=>k23 p27 p28 hu)
   let p30:=fun hu=>k185 p29 hu
   let p31:=nn (fun hu=>k58 hu p26 p30)
   let p32:=fun hu=>k311 hu p31
   let p33:=nn (fun hu=>k51 p32 hu a5)
   let p34:=fun hu=>k315 p33 hu
   let p35:=fun hu=>k205 hu p31
   let p36:=fun hu=>k209 hu p19
   let p37:=nn (fun hu=>k27 p35 p36 hu)
   let p38:=fun hu=>k213 p37 hu
   k66 p2 p34 p38
  have k433:c 40 ≠ 1 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k428 hu a0 a1
   let p1:=fun hu=>k419 hu a0 a1
   let p2:=fun hu=>k429 hu p0 p1 a0
   let p3:=fun hu=>k338 hu a1
   let p4:=nn (fun hu=>k59 hu p2 p3)
   let p5:=fun hu=>k333 p4 hu
   let p6:=nn (fun hu=>k75 p5 hu p1)
   let p7:=fun hu=>k300 hu p6
   let p8:=fun hu=>k304 hu a1
   let p9:=nn (fun hu=>k46 hu p7 p8)
   let p10:=fun hu=>k296 p9 hu
   let p11:=nn (fun hu=>k427 hu a0 a1)
   let p12:=fun hu=>k322 p11 hu
   let p13:=nn (fun hu=>k68 p10 hu p12)
   let p14:=fun hu=>k363 p13 hu
   let p15:=fun hu=>k430 hu a0 a1
   let p16:=fun hu=>k356 hu p13
   let p17:=fun hu=>k172 hu p9
   let p18:=fun hu=>k276 hu p4
   let p19:=fun hu=>k310 hu p11
   let p20:=fun hu=>k290 hu p11
   let p21:=nn (fun hu=>k431 hu p15 p14 p16 p17 p18 p0 p19 p20 p3)
   let p22:=fun hu=>k274 p21 hu
   let p23:=fun hu=>k432 hu p22 p15 p16 p17 p19 p20
   let p24:=nn (fun hu=>k74 hu p14 p23)
   let p25:=fun hu=>k317 hu p24
   let p26:=nn (fun hu=>k51 p25 hu p19)
   let p27:=fun hu=>k312 p26 hu
   let p28:=fun hu=>k315 p26 hu
   let p29:=fun hu=>k329 hu p24
   let p30:=nn (fun hu=>k55 p29 p22 hu)
   let p31:=fun hu=>k328 p30 hu
   let p32:=nn (fun hu=>k66 hu p28 p31)
   let p33:=fun hu=>k211 hu p32
   let p34:=fun hu=>k110 hu p32
   let p35:=fun hu=>k105 hu p21
   let p36:=nn (fun hu=>k8 p34 p35 hu)
   let p37:=fun hu=>k109 p36 hu
   let p38:=nn (fun hu=>k63 p15 hu p37)
   let p39:=fun hu=>k209 hu p38
   let p40:=nn (fun hu=>k27 p33 p39 hu)
   let p41:=fun hu=>k207 p40 hu
   let p42:=nn (fun hu=>k58 hu p27 p41)
   let p43:=fun hu=>k183 hu p42
   let p44:=fun hu=>k187 hu p38
   let p45:=fun hu=>k223 hu p38
   let p46:=fun hu=>k415 hu p10 p23
   let p47:=nn (fun hu=>k64 hu p16 p46)
   let p48:=fun hu=>k247 hu p47
   let p49:=fun hu=>k368 hu
   let p50:=nn (fun hu=>k35 p48 p49 hu)
   let p51:=fun hu=>k220 hu p50
   let p52:=nn (fun hu=>k29 hu p45 p51)
   let p53:=fun hu=>k221 p52 hu
   let p54:=fun hu=>k370 hu
   let p55:=nn (fun hu=>k39 p53 p54 hu)
   let p56:=fun hu=>k182 hu p55
   k23 p43 p44 p56
  have k434:c 4 = 2 → c 51 = 2 → c 17 ≠ 1 → c 6 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k287 hu a4
   let p1:=nn (fun hu=>k383 a0 hu a2 p0)
   let p2:=fun hu=>k166 hu p1
   let p3:=fun hu=>k171 hu a1
   let p4:=nn (fun hu=>k18 p2 hu p3)
   let p5:=fun hu=>k126 a0 hu
   let p6:=nn (fun hu=>k382 p4 p5 hu a3)
   let p7:=fun hu=>k123 a0 hu
   let p8:=nn (fun hu=>k30 hu a2 p7)
   let p9:=fun hu=>k225 p8 hu
   let p10:=fun hu=>k267 hu a4
   let p11:=nn (fun hu=>k40 p9 hu p10)
   let p12:=fun hu=>k232 hu p11
   let p13:=fun hu=>k236 hu a1
   let p14:=nn (fun hu=>k32 hu p12 p13)
   k136 p6 p14
  have k435:c 54 = 1 → c 0 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k90 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a1)
   let p2:=fun hu=>k80 p1 hu
   let p3:=fun hu=>k367 hu
   let p4:=fun hu=>k217 hu a0
   let p5:=nn (fun hu=>k28 p3 p4 hu)
   let p6:=fun hu=>k215 p5 hu
   k50 p2 a2 p6
  have k436:c 17 = 0 → c 1 ≠ 1 → c 4 ≠ 2 → c 18 ≠ 2 → c 9 ≠ 2 → c 40 = 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k95 hu a0
   let p1:=nn (fun hu=>k5 p0 a1 hu)
   let p2:=fun hu=>k31 a0 hu
   let p3:=nn (fun hu=>k376 p1 p2 a2 hu)
   let p4:=fun hu=>k192 p3 hu
   let p5:=fun hu=>k339 a5 hu
   let p6:=nn (fun hu=>k65 p4 p5 hu)
   let p7:=fun hu=>k307 hu p6
   let p8:=fun hu=>k225 a0 hu
   let p9:=nn (fun hu=>k40 p8 hu a6)
   let p10:=fun hu=>k232 hu p9
   let p11:=nn (fun hu=>k32 hu p10 a3)
   let p12:=fun hu=>k136 hu p11
   let p13:=fun hu=>k147 hu a5
   let p14:=fun hu=>k382 hu p7 p12 p13
   let p15:=nn (fun hu=>k18 hu p14 a4)
   let p16:=fun hu=>k121 hu a0
   let p17:=nn (fun hu=>k10 p16 hu a2)
   let p18:=fun hu=>k125 p17 hu
   let p19:=nn (fun hu=>k48 hu p18 p7)
   k163 p15 p19
  have k437:c 51 = 2 → c 17 ≠ 1 → c 40 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k88 hu a0
   let p1:=fun hu=>k371 hu
   let p2:=fun hu=>k272 hu a3
   let p3:=nn (fun hu=>k42 p1 hu p2)
   let p4:=fun hu=>k268 p3 hu
   let p5:=fun hu=>k435 hu p0 p4
   let p6:=fun hu=>k400 a2 hu a3
   let p7:=nn (fun hu=>k76 hu p5 p6)
   let p8:=fun hu=>k347 hu p7
   let p9:=fun hu=>k346 hu a0
   let p10:=nn (fun hu=>k62 p8 hu p9)
   let p11:=fun hu=>k102 hu p10
   let p12:=fun hu=>k147 hu a2
   let p13:=fun hu=>k434 hu a0 a1 p12 a3
   let p14:=fun hu=>k236 hu a0
   let p15:=fun hu=>k171 hu a0
   let p16:=fun hu=>k267 hu a3
   let p17:=fun hu=>k436 hu p11 p13 p14 p15 a2 p16
   let p18:=nn (fun hu=>k30 p17 a1 hu)
   let p19:=fun hu=>k97 hu p18
   let p20:=nn (fun hu=>k5 hu p11 p19)
   let p21:=fun hu=>k98 p20 hu
   let p22:=nn (fun hu=>k32 p21 hu p14)
   let p23:=fun hu=>k137 hu p22
   let p24:=fun hu=>k365 hu
   let p25:=fun hu=>k117 hu a3
   let p26:=nn (fun hu=>k9 p24 hu p25)
   let p27:=fun hu=>k113 p26 hu
   let p28:=fun hu=>k392 hu p11 p23 p15 p13 a1 a2 p27
   let p29:=fun hu=>k232 p22 hu
   k40 p28 p29 p16
  have k438:c 18 = 1 → c 9 ≠ 2 → c 4 ≠ 2 → c 17 ≠ 1 → c 40 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=fun hu=>k267 hu a5
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k99 hu a0
   let p4:=fun hu=>k137 hu a0
   let p5:=fun hu=>k365 hu
   let p6:=fun hu=>k117 hu a5
   let p7:=nn (fun hu=>k9 p5 hu p6)
   let p8:=fun hu=>k113 p7 hu
   k392 p2 p3 p4 a1 a2 a3 a4 p8
  have k439:c 31 = 0 → c 12 ≠ 0 → c 4 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k124 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a2)
   let p2:=fun hu=>k119 p1 hu
   let p3:=fun hu=>k305 a0 hu
   let p4:=nn (fun hu=>k65 p3 a3 hu)
   let p5:=fun hu=>k194 hu p4
   k24 a1 p2 p5
  have k440:c 0 ≠ 2 → c 0 ≠ 1 → c 54 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k2 hu a1 a0)
   let p1:=fun hu=>k89 p0 hu
   let p2:=fun hu=>k435 hu a0 a3
   k76 p1 p2 a2
  have k441:c 9 = 0 → c 51 ≠ 2 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k272 hu a3
   let p2:=nn (fun hu=>k42 p0 hu p1)
   let p3:=fun hu=>k268 p2 hu
   let p4:=fun hu=>k169 a0 hu
   let p5:=nn (fun hu=>k72 p4 hu a1)
   let p6:=fun hu=>k87 hu p5
   let p7:=nn (fun hu=>k440 hu p6 a2 p3)
   let p8:=fun hu=>k82 p7 hu
   let p9:=nn (fun hu=>k50 hu p3 p8)
   let p10:=fun hu=>k279 hu p9
   let p11:=fun hu=>k166 a0 hu
   let p12:=fun hu=>k85 p7 hu
   let p13:=nn (fun hu=>k57 p11 hu p12)
   let p14:=fun hu=>k283 hu p13
   let p15:=fun hu=>k287 hu a3
   k44 p10 p14 p15
  have k442:c 18 = 2 → c 42 ≠ 0 → c 5 ≠ 1 → c 9 ≠ 2 → c 4 ≠ 2 → c 40 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k138 hu a0
   let p1:=nn (fun hu=>k12 hu a2 p0)
   let p2:=fun hu=>k147 hu a5
   let p3:=nn (fun hu=>k379 p1 hu p2 a3)
   let p4:=fun hu=>k339 a5 hu
   let p5:=nn (fun hu=>k439 p3 hu a4 p4)
   let p6:=fun hu=>k189 p5 hu
   let p7:=fun hu=>k372 hu
   let p8:=fun hu=>k192 p5 hu
   let p9:=nn (fun hu=>k65 p8 p4 hu)
   let p10:=fun hu=>k359 p9 hu
   let p11:=nn (fun hu=>k70 p7 hu p10)
   let p12:=fun hu=>k260 hu p11
   let p13:=fun hu=>k92 hu p5
   let p14:=fun hu=>k100 hu a0
   let p15:=nn (fun hu=>k5 p13 hu p14)
   let p16:=fun hu=>k102 p15 hu
   let p17:=nn (fun hu=>k62 a1 p16 hu)
   let p18:=fun hu=>k259 hu p17
   k38 p6 p12 p18
  have k443:c 9 ≠ 2 → c 4 ≠ 2 → c 17 ≠ 1 → c 40 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k437 hu a2 a3 a4
   let p1:=fun hu=>k400 a3 hu a4
   let p2:=fun hu=>k441 hu p0 p1 a4
   let p3:=nn (fun hu=>k18 p2 hu a0)
   let p4:=fun hu=>k170 p3 hu
   let p5:=nn (fun hu=>k72 hu p4 p0)
   let p6:=fun hu=>k234 hu p5
   let p7:=fun hu=>k438 hu a0 a1 a2 a3 a4
   let p8:=fun hu=>k344 hu p5
   let p9:=fun hu=>k134 hu p3
   let p10:=fun hu=>k442 hu p8 p9 a0 a1 a3
   k32 p6 p7 p10
  have k444:c 12 = 0 → c 23 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k372 hu
   let p1:=fun hu=>k189 a0 hu
   let p2:=nn (fun hu=>k38 p1 hu a1)
   let p3:=fun hu=>k260 p2 hu
   let p4:=fun hu=>k192 a0 hu
   let p5:=nn (fun hu=>k65 p4 a2 hu)
   let p6:=fun hu=>k359 p5 hu
   k70 p0 p3 p6
  have k445:c 4 ≠ 1 → c 51 = 0 → c 36 ≠ 2 → c 31 ≠ 2 → c 4 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k10 hu a0 a4)
   let p1:=fun hu=>k127 p0 hu
   let p2:=nn (fun hu=>k57 p1 hu a2)
   let p3:=fun hu=>k283 hu p2
   let p4:=fun hu=>k287 hu a5
   let p5:=nn (fun hu=>k44 hu p3 p4)
   let p6:=fun hu=>k371 hu
   let p7:=fun hu=>k272 hu a5
   let p8:=nn (fun hu=>k42 p6 hu p7)
   let p9:=fun hu=>k268 p8 hu
   let p10:=fun hu=>k121 p0 hu
   let p11:=nn (fun hu=>k401 a1 a3 p1 a0 p10 hu p4)
   let p12:=fun hu=>k82 p11 hu
   let p13:=nn (fun hu=>k50 hu p9 p12)
   k279 p5 p13
  have k446:c 51 = 0 → c 36 ≠ 2 → c 31 ≠ 2 → c 4 ≠ 2 → c 17 ≠ 1 → c 45 ≠ 1 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k445 hu a0 a1 a2 a3 a6)
   let p1:=fun hu=>k125 p0 hu
   let p2:=nn (fun hu=>k48 hu p1 a2)
   let p3:=nn (fun hu=>k439 p2 hu a3 a5)
   let p4:=fun hu=>k92 hu p3
   let p5:=fun hu=>k344 hu a0
   let p6:=nn (fun hu=>k444 p3 hu a5)
   let p7:=fun hu=>k259 p6 hu
   let p8:=nn (fun hu=>k62 p5 hu p7)
   let p9:=fun hu=>k102 hu p8
   let p10:=nn (fun hu=>k5 p4 p9 hu)
   let p11:=fun hu=>k97 p10 hu
   let p12:=nn (fun hu=>k30 hu a4 p11)
   let p13:=fun hu=>k225 p12 hu
   let p14:=fun hu=>k234 hu a0
   let p15:=fun hu=>k100 p10 hu
   let p16:=nn (fun hu=>k32 p14 hu p15)
   let p17:=fun hu=>k232 p16 hu
   let p18:=fun hu=>k267 hu a6
   k40 p13 p17 p18
  have k447:c 4 ≠ 2 → c 17 ≠ 1 → c 40 = 1 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k443 hu a0 a1 a2 a3)
   let p1:=fun hu=>k168 p0 hu
   let p2:=fun hu=>k165 p0 hu
   let p3:=fun hu=>k339 a2 hu
   let p4:=fun hu=>k446 hu p1 p2 a0 a1 p3 a3
   let p5:=fun hu=>k437 hu a1 a2 a3
   let p6:=nn (fun hu=>k72 p4 hu p5)
   let p7:=fun hu=>k345 hu p6
   let p8:=fun hu=>k371 hu
   let p9:=fun hu=>k272 hu a3
   let p10:=nn (fun hu=>k42 p8 hu p9)
   let p11:=fun hu=>k268 p10 hu
   let p12:=fun hu=>k87 hu p6
   let p13:=fun hu=>k400 a2 hu a3
   let p14:=nn (fun hu=>k440 hu p12 p13 p11)
   let p15:=fun hu=>k82 p14 hu
   let p16:=nn (fun hu=>k50 hu p11 p15)
   let p17:=fun hu=>k279 hu p16
   let p18:=fun hu=>k287 hu a3
   let p19:=nn (fun hu=>k44 p17 hu p18)
   let p20:=fun hu=>k283 p19 hu
   let p21:=nn (fun hu=>k57 hu p20 p1)
   let p22:=fun hu=>k127 hu p21
   let p23:=nn (fun hu=>k10 p22 hu a0)
   let p24:=fun hu=>k125 p23 hu
   let p25:=nn (fun hu=>k48 hu p24 p2)
   let p26:=nn (fun hu=>k439 p25 hu a0 p3)
   let p27:=nn (fun hu=>k444 p26 hu p3)
   let p28:=fun hu=>k259 p27 hu
   let p29:=nn (fun hu=>k62 hu p7 p28)
   let p30:=fun hu=>k347 p29 hu
   let p31:=fun hu=>k366 hu
   let p32:=fun hu=>k150 hu p27
   let p33:=nn (fun hu=>k16 p31 hu p32)
   let p34:=fun hu=>k152 p33 hu
   k76 p30 p34 p13
  have k448:c 23 = 2 → c 42 ≠ 1 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=nn (fun hu=>k62 hu a1 p0)
   let p2:=fun hu=>k347 p1 hu
   let p3:=fun hu=>k366 hu
   let p4:=fun hu=>k150 hu a0
   let p5:=nn (fun hu=>k16 p3 hu p4)
   let p6:=fun hu=>k152 p5 hu
   k76 p2 p6 a2
  have k449:c 42 ≠ 1 → c 1 ≠ 0 → c 12 ≠ 2 → c 54 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k448 hu a0 a3
   let p1:=fun hu=>k444 hu p0 a4
   let p2:=nn (fun hu=>k24 p1 hu a2)
   let p3:=fun hu=>k190 p2 hu
   let p4:=nn (fun hu=>k38 hu p3 p0)
   let p5:=fun hu=>k257 p4 hu
   let p6:=fun hu=>k93 hu p2
   let p7:=nn (fun hu=>k5 a1 p6 hu)
   let p8:=fun hu=>k103 p7 hu
   k62 p5 a0 p8
  have k450:c 17 ≠ 1 → c 40 = 1 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k447 hu a0 a1 a2)
   let p1:=fun hu=>k123 p0 hu
   let p2:=nn (fun hu=>k30 hu a0 p1)
   let p3:=fun hu=>k95 hu p2
   let p4:=fun hu=>k120 p0 hu
   let p5:=fun hu=>k400 a1 hu a2
   let p6:=fun hu=>k339 a1 hu
   let p7:=nn (fun hu=>k449 hu p3 p4 p5 p6)
   let p8:=fun hu=>k345 p7 hu
   let p9:=fun hu=>k437 hu a0 a1 a2
   let p10:=nn (fun hu=>k72 hu p8 p9)
   let p11:=fun hu=>k234 hu p10
   let p12:=fun hu=>k225 p2 hu
   let p13:=fun hu=>k267 hu a2
   let p14:=nn (fun hu=>k40 p12 hu p13)
   let p15:=fun hu=>k232 hu p14
   let p16:=fun hu=>k102 hu p7
   let p17:=nn (fun hu=>k5 p3 p16 hu)
   let p18:=fun hu=>k100 p17 hu
   k32 p11 p15 p18
  have k451:c 40 = 1 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k450 hu a0 a1)
   let p1:=fun hu=>k122 hu p0
   let p2:=fun hu=>k229 p0 hu
   let p3:=fun hu=>k287 hu a1
   let p4:=nn (fun hu=>k44 hu p2 p3)
   let p5:=fun hu=>k279 p4 hu
   let p6:=fun hu=>k371 hu
   let p7:=fun hu=>k272 hu a1
   let p8:=nn (fun hu=>k42 p6 hu p7)
   let p9:=fun hu=>k268 p8 hu
   let p10:=nn (fun hu=>k50 p5 p9 hu)
   let p11:=fun hu=>k82 hu p10
   let p12:=fun hu=>k400 a0 hu a1
   let p13:=nn (fun hu=>k440 p11 hu p12 p9)
   let p14:=fun hu=>k84 p13 hu
   let p15:=fun hu=>k31 hu p0
   let p16:=fun hu=>k385 hu p14 p15 p3
   let p17:=nn (fun hu=>k10 hu p1 p16)
   let p18:=fun hu=>k124 p17 hu
   let p19:=fun hu=>k147 hu a0
   let p20:=fun hu=>k282 p4 hu
   let p21:=nn (fun hu=>k57 p20 p14 hu)
   let p22:=fun hu=>k168 hu p21
   let p23:=fun hu=>k379 hu p18 p19 p22
   let p24:=fun hu=>k226 p0 hu
   let p25:=fun hu=>k267 hu a1
   let p26:=nn (fun hu=>k40 hu p24 p25)
   let p27:=fun hu=>k254 hu p26
   let p28:=fun hu=>k365 hu
   let p29:=fun hu=>k117 hu a1
   let p30:=nn (fun hu=>k9 p28 hu p29)
   let p31:=fun hu=>k113 p30 hu
   let p32:=nn (fun hu=>k37 p27 p31 hu)
   let p33:=fun hu=>k141 hu p32
   let p34:=nn (fun hu=>k12 p23 hu p33)
   let p35:=fun hu=>k134 p34 hu
   let p36:=nn (fun hu=>k18 hu p35 p22)
   let p37:=fun hu=>k231 hu p26
   let p38:=fun hu=>k137 p34 hu
   let p39:=nn (fun hu=>k32 p37 p38 hu)
   let p40:=fun hu=>k236 p39 hu
   k441 p36 p40 p12 a1
  have k452:c 45 ≠ 1 → c 31 = 0 → c 1 ≠ 2 → c 4 ≠ 2 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k439 a1 hu a3 a0)
   let p1:=fun hu=>k92 hu p0
   let p2:=nn (fun hu=>k444 p0 hu a0)
   let p3:=nn (fun hu=>k448 p2 hu a4)
   let p4:=fun hu=>k102 hu p3
   k5 p1 p4 a2
  have k453:c 34 = 2 → c 30 ≠ 2 → c 48 ≠ 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k322 a0 hu
   let p1:=nn (fun hu=>k68 hu a2 p0)
   let p2:=fun hu=>k296 hu p1
   let p3:=fun hu=>k325 a0 hu
   let p4:=nn (fun hu=>k75 a3 hu p3)
   let p5:=fun hu=>k300 hu p4
   k46 p2 p5 a1
  have k454:c 10 = 2 → c 44 = 1 → c 52 ≠ 2 → c 27 = 1 → c 43 ≠ 0 → c 40 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k274 a3 hu
   let p1:=fun hu=>k105 hu a3
   let p2:=fun hu=>k156 hu a0
   let p3:=fun hu=>k22 hu a0
   let p4:=fun hu=>k294 hu a5
   let p5:=fun hu=>k174 a0 hu
   let p6:=fun hu=>k356 a1 hu
   let p7:=fun hu=>k341 a5 hu
   let p8:=fun hu=>k453 hu p5 p6 p7
   let p9:=nn (fun hu=>k413 p1 hu p2 p3 a4 p4 p8)
   let p10:=fun hu=>k328 hu p9
   let p11:=nn (fun hu=>k55 hu p0 p10)
   let p12:=fun hu=>k408 hu p10 p3 a4 p4 p8 p2
   let p13:=nn (fun hu=>k74 hu p12 a2)
   k329 p11 p13
  have k455:c 53 = 2 → c 30 ≠ 0 → c 39 ≠ 1 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu a0
   let p1:=nn (fun hu=>k59 hu a2 p0)
   let p2:=fun hu=>k336 p1 hu
   let p3:=fun hu=>k301 hu a0
   let p4:=nn (fun hu=>k46 a1 hu p3)
   let p5:=fun hu=>k303 p4 hu
   k78 p2 p5 a3
  have k456:c 43 = 1 → c 11 ≠ 2 → c 50 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k368 hu
   let p1:=fun hu=>k351 a0 hu
   let p2:=nn (fun hu=>k71 a2 p1 hu)
   let p3:=fun hu=>k250 hu p2
   let p4:=nn (fun hu=>k35 hu p0 p3)
   let p5:=fun hu=>k219 hu p4
   let p6:=fun hu=>k223 hu a0
   let p7:=fun hu=>k187 hu a0
   let p8:=nn (fun hu=>k23 hu p7 a1)
   let p9:=fun hu=>k181 p8 hu
   let p10:=fun hu=>k370 hu
   let p11:=nn (fun hu=>k39 p9 p10 hu)
   let p12:=fun hu=>k222 hu p11
   k29 p5 p6 p12
  have k457:c 43 = 2 → c 8 ≠ 0 → c 19 ≠ 1 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k34 hu a2 p0)
   let p2:=fun hu=>k243 p1 hu
   let p3:=fun hu=>k159 hu a0
   let p4:=nn (fun hu=>k17 a1 hu p3)
   let p5:=fun hu=>k161 p4 hu
   k78 p2 p5 a3
  have k458:c 44 = 1 → c 52 ≠ 2 → c 27 = 1 → c 43 ≠ 0 → c 40 = 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k356 a0 hu
   let p1:=fun hu=>k176 hu a0
   let p2:=fun hu=>k454 hu a0 a1 a2 a3 a4
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k172 p3 hu
   let p5:=fun hu=>k341 a4 hu
   let p6:=fun hu=>k277 a2 hu
   let p7:=fun hu=>k455 hu p4 p6 a5
   let p8:=nn (fun hu=>k75 p5 hu p7)
   let p9:=fun hu=>k300 hu p8
   let p10:=nn (fun hu=>k46 p4 p9 hu)
   let p11:=fun hu=>k298 p10 hu
   let p12:=nn (fun hu=>k68 hu p0 p11)
   let p13:=fun hu=>k362 p12 hu
   let p14:=nn (fun hu=>k74 p13 hu a1)
   let p15:=fun hu=>k318 hu p14
   let p16:=fun hu=>k320 hu p12
   let p17:=fun hu=>k324 hu p8
   let p18:=nn (fun hu=>k53 p16 p17 hu)
   let p19:=fun hu=>k310 hu p18
   let p20:=nn (fun hu=>k51 hu p15 p19)
   let p21:=fun hu=>k311 p20 hu
   let p22:=fun hu=>k294 hu a4
   let p23:=fun hu=>k290 hu p18
   let p24:=nn (fun hu=>k45 p22 hu p23)
   let p25:=fun hu=>k292 p24 hu
   let p26:=fun hu=>k154 hu p3
   let p27:=fun hu=>k238 hu a2
   let p28:=fun hu=>k457 hu p26 p27 a5
   let p29:=nn (fun hu=>k63 a3 hu p28)
   let p30:=fun hu=>k178 p3 hu
   let p31:=nn (fun hu=>k456 p29 hu p30)
   let p32:=fun hu=>k185 p31 hu
   k58 p21 p25 p32
  have k459:c 43 = 1 → c 37 ≠ 1 → c 16 ≠ 2 → c 48 ≠ 0 → c 52 ≠ 2 → c 35 ≠ 1 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k209 hu a0
   let p1:=fun hu=>k187 hu a0
   let p2:=fun hu=>k223 hu a0
   let p3:=nn (fun hu=>k29 hu p2 a2)
   let p4:=fun hu=>k221 p3 hu
   let p5:=fun hu=>k370 hu
   let p6:=nn (fun hu=>k39 p4 p5 hu)
   let p7:=fun hu=>k182 hu p6
   let p8:=nn (fun hu=>k23 hu p1 p7)
   let p9:=fun hu=>k183 p8 hu
   let p10:=nn (fun hu=>k58 p9 a1 hu)
   let p11:=fun hu=>k207 hu p10
   let p12:=nn (fun hu=>k27 hu p0 p11)
   let p13:=nn (fun hu=>k417 a0 a5 a1 a2 a4 a6 hu)
   let p14:=fun hu=>k322 p13 hu
   let p15:=nn (fun hu=>k68 a3 hu p14)
   let p16:=fun hu=>k363 p15 hu
   let p17:=nn (fun hu=>k74 hu p16 a4)
   let p18:=fun hu=>k317 hu p17
   let p19:=fun hu=>k310 hu p13
   let p20:=nn (fun hu=>k51 p18 hu p19)
   let p21:=fun hu=>k315 p20 hu
   let p22:=fun hu=>k329 hu p17
   let p23:=nn (fun hu=>k55 p22 a5 hu)
   let p24:=fun hu=>k328 p23 hu
   let p25:=nn (fun hu=>k66 hu p21 p24)
   k211 p12 p25
  have k460:c 52 = 0 → c 33 ≠ 2 → c 46 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 hu a0
   let p1:=nn (fun hu=>k51 p0 hu a1)
   let p2:=fun hu=>k315 p1 hu
   let p3:=fun hu=>k329 hu a0
   let p4:=nn (fun hu=>k55 p3 a3 hu)
   let p5:=fun hu=>k328 p4 hu
   k66 a2 p2 p5
  have k461:c 44 = 0 → c 52 ≠ 2 → c 27 = 1 → c 43 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k247 hu a0
   let p1:=fun hu=>k368 hu
   let p2:=nn (fun hu=>k35 p0 p1 hu)
   let p3:=fun hu=>k220 hu p2
   let p4:=fun hu=>k416 hu p3 a3 a4
   let p5:=fun hu=>k355 a0 hu
   let p6:=fun hu=>k274 a2 hu
   let p7:=fun hu=>k459 hu p4 p3 p5 a1 p6 a4
   let p8:=nn (fun hu=>k63 a3 p7 hu)
   let p9:=fun hu=>k210 hu p8
   let p10:=fun hu=>k105 hu a2
   let p11:=fun hu=>k109 hu p8
   let p12:=nn (fun hu=>k8 hu p10 p11)
   let p13:=fun hu=>k110 p12 hu
   let p14:=fun hu=>k405 hu p4 p9 p13
   let p15:=fun hu=>k460 hu p14 p13 p6
   let p16:=nn (fun hu=>k74 p15 hu a1)
   let p17:=fun hu=>k318 hu p16
   let p18:=nn (fun hu=>k406 p4 p9 p13 p17 a4 hu)
   let p19:=fun hu=>k363 hu p16
   let p20:=nn (fun hu=>k68 p5 p19 hu)
   k322 p18 p20
  have k462:c 52 ≠ 2 → c 27 = 1 → c 43 ≠ 0 → c 40 = 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k294 hu a3
   let p2:=fun hu=>k461 hu a0 a1 a2 p1
   let p3:=fun hu=>k458 hu a0 a1 a2 a3 a4
   let p4:=nn (fun hu=>k64 p2 p3 hu)
   let p5:=fun hu=>k354 p4 hu
   let p6:=nn (fun hu=>k67 hu p0 p5)
   let p7:=fun hu=>k360 p6 hu
   let p8:=nn (fun hu=>k74 p7 hu a0)
   let p9:=fun hu=>k318 hu p8
   let p10:=nn (fun hu=>k415 p4 hu a0)
   let p11:=fun hu=>k320 hu p10
   let p12:=fun hu=>k341 a3 hu
   let p13:=fun hu=>k296 hu p10
   let p14:=fun hu=>k277 a1 hu
   let p15:=fun hu=>k455 hu p13 p14 a4
   let p16:=nn (fun hu=>k75 p12 hu p15)
   let p17:=fun hu=>k324 hu p16
   let p18:=nn (fun hu=>k53 p11 p17 hu)
   let p19:=fun hu=>k310 hu p18
   let p20:=nn (fun hu=>k51 hu p9 p19)
   let p21:=fun hu=>k311 p20 hu
   let p22:=fun hu=>k290 hu p18
   let p23:=nn (fun hu=>k45 p1 hu p22)
   let p24:=fun hu=>k292 p23 hu
   let p25:=nn (fun hu=>k58 p21 p24 hu)
   let p26:=fun hu=>k185 hu p25
   let p27:=fun hu=>k368 hu
   let p28:=fun hu=>k248 hu p4
   let p29:=nn (fun hu=>k35 hu p27 p28)
   let p30:=fun hu=>k249 p29 hu
   let p31:=fun hu=>k456 hu p26 p30
   let p32:=nn (fun hu=>k63 a2 p31 hu)
   let p33:=fun hu=>k238 hu a1
   let p34:=nn (fun hu=>k457 p32 hu p33 a4)
   let p35:=fun hu=>k154 p34 hu
   let p36:=fun hu=>k352 p32 hu
   let p37:=nn (fun hu=>k71 p30 hu p36)
   let p38:=fun hu=>k179 hu p37
   let p39:=fun hu=>k177 hu p4
   k21 p35 p38 p39
  have k463:c 10 ≠ 0 → c 29 ≠ 2 → c 34 = 2 → c 52 = 2 → c 35 ≠ 1 → c 43 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k310 hu a2
   let p1:=nn (fun hu=>k432 a3 a4 a5 hu a0 p0 a1)
   let p2:=fun hu=>k176 hu p1
   let p3:=nn (fun hu=>k21 a0 p2 hu)
   let p4:=fun hu=>k356 p1 hu
   let p5:=nn (fun hu=>k453 a2 hu p4 a6)
   k174 p3 p5
  have k464:c 37 ≠ 1 → c 33 = 0 → c 27 = 1 → c 43 ≠ 0 → c 40 = 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k311 a1 hu
   let p1:=nn (fun hu=>k58 p0 a0 hu)
   let p2:=fun hu=>k185 hu p1
   let p3:=fun hu=>k308 a1 hu
   let p4:=fun hu=>k294 hu a4
   let p5:=fun hu=>k52 a1 hu
   let p6:=fun hu=>k387 hu a0 p4 p5
   let p7:=nn (fun hu=>k53 p3 p6 hu)
   let p8:=fun hu=>k290 hu p7
   let p9:=nn (fun hu=>k462 hu a2 a3 a4 a5)
   let p10:=fun hu=>k274 a2 hu
   let p11:=fun hu=>k341 a4 hu
   let p12:=nn (fun hu=>k463 hu p8 p7 p9 p10 a3 p11)
   let p13:=fun hu=>k178 p12 hu
   let p14:=fun hu=>k456 hu p2 p13
   let p15:=fun hu=>k154 hu p12
   let p16:=fun hu=>k238 hu a2
   let p17:=fun hu=>k457 hu p15 p16 a5
   k63 a3 p14 p17
  have k465:c 34 = 1 → c 48 ≠ 2 → c 39 ≠ 1 → c 53 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k324 a0 hu
   let p1:=nn (fun hu=>k75 a3 p0 hu)
   let p2:=fun hu=>k321 a0 hu
   let p3:=nn (fun hu=>k68 hu p2 a1)
   let p4:=fun hu=>k296 hu p3
   k455 p1 p4 a2 a4
  have k466:c 43 = 2 → c 44 = 2 → c 19 ≠ 1 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k457 a0 hu a2 a3)
   let p1:=fun hu=>k154 p0 hu
   let p2:=fun hu=>k177 hu a1
   let p3:=nn (fun hu=>k21 p1 hu p2)
   let p4:=fun hu=>k368 hu
   let p5:=fun hu=>k248 hu a1
   let p6:=nn (fun hu=>k35 hu p4 p5)
   let p7:=fun hu=>k249 p6 hu
   let p8:=fun hu=>k352 a0 hu
   let p9:=nn (fun hu=>k71 p7 hu p8)
   k179 p3 p9
  have k467:c 34 = 0 → c 44 ≠ 0 → c 46 ≠ 0 → c 48 ≠ 2 → c 33 ≠ 2 → c 19 ≠ 1 → c 43 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a3)
   let p2:=fun hu=>k356 hu p1
   let p3:=nn (fun hu=>k64 a1 p2 hu)
   let p4:=fun hu=>k466 hu p3 a5 a7
   let p5:=nn (fun hu=>k63 a6 hu p4)
   let p6:=fun hu=>k209 hu p5
   let p7:=fun hu=>k308 hu a0
   let p8:=nn (fun hu=>k51 p7 hu a4)
   let p9:=fun hu=>k315 p8 hu
   let p10:=nn (fun hu=>k66 a2 p9 hu)
   let p11:=fun hu=>k213 hu p10
   let p12:=nn (fun hu=>k27 hu p6 p11)
   let p13:=fun hu=>k205 p12 hu
   let p14:=fun hu=>k312 p8 hu
   let p15:=fun hu=>k368 hu
   let p16:=fun hu=>k248 hu p3
   let p17:=nn (fun hu=>k35 hu p15 p16)
   let p18:=fun hu=>k249 p17 hu
   let p19:=nn (fun hu=>k456 p5 hu p18)
   let p20:=fun hu=>k185 p19 hu
   k58 p13 p14 p20
  have k468:c 27 = 1 → c 43 ≠ 0 → c 40 = 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k373 hu
   let p1:=nn (fun hu=>k462 hu a0 a1 a2 a3)
   let p2:=fun hu=>k361 hu p1
   let p3:=nn (fun hu=>k67 hu p0 p2)
   let p4:=fun hu=>k353 hu p3
   let p5:=fun hu=>k274 a0 hu
   let p6:=fun hu=>k331 hu p1
   let p7:=nn (fun hu=>k55 hu p5 p6)
   let p8:=fun hu=>k326 p7 hu
   let p9:=fun hu=>k364 hu p1
   let p10:=fun hu=>k319 hu p1
   let p11:=fun hu=>k238 hu a0
   let p12:=fun hu=>k467 hu p4 p8 p9 p10 p11 a1 a3
   let p13:=fun hu=>k277 a0 hu
   let p14:=fun hu=>k341 a2 hu
   let p15:=fun hu=>k465 hu p9 p13 p14 a3
   let p16:=nn (fun hu=>k53 p12 p15 hu)
   let p17:=fun hu=>k290 hu p16
   let p18:=nn (fun hu=>k463 hu p17 p16 p1 p5 a1 p14)
   let p19:=fun hu=>k154 hu p18
   let p20:=fun hu=>k457 hu p19 p11 a3
   let p21:=nn (fun hu=>k63 a1 hu p20)
   let p22:=fun hu=>k209 hu p21
   let p23:=fun hu=>k294 hu a2
   let p24:=nn (fun hu=>k45 p23 hu p17)
   let p25:=fun hu=>k292 p24 hu
   let p26:=fun hu=>k464 p25 hu a0 a1 a2 a3
   let p27:=nn (fun hu=>k51 p26 hu p10)
   let p28:=fun hu=>k315 p27 hu
   let p29:=nn (fun hu=>k66 p8 p28 hu)
   let p30:=fun hu=>k213 hu p29
   let p31:=nn (fun hu=>k27 hu p22 p30)
   let p32:=fun hu=>k178 p18 hu
   let p33:=nn (fun hu=>k456 p21 hu p32)
   let p34:=fun hu=>k185 p33 hu
   let p35:=nn (fun hu=>k58 hu p25 p34)
   k205 p31 p35
  have k469:c 34 = 2 → c 52 = 2 → c 37 ≠ 2 → c 43 = 1 → c 27 ≠ 1 → c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k294 hu a5
   let p1:=fun hu=>k290 hu a0
   let p2:=nn (fun hu=>k45 p0 hu p1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=nn (fun hu=>k58 hu p3 a2)
   let p5:=fun hu=>k311 hu p4
   let p6:=fun hu=>k310 hu a0
   let p7:=nn (fun hu=>k51 p5 hu p6)
   let p8:=fun hu=>k315 p7 hu
   let p9:=fun hu=>k205 hu p4
   let p10:=fun hu=>k209 hu a3
   let p11:=nn (fun hu=>k27 p9 p10 hu)
   let p12:=fun hu=>k213 p11 hu
   let p13:=nn (fun hu=>k66 hu p8 p12)
   let p14:=fun hu=>k110 hu p13
   let p15:=fun hu=>k108 hu a3
   let p16:=nn (fun hu=>k8 p14 p15 hu)
   let p17:=fun hu=>k106 p16 hu
   let p18:=nn (fun hu=>k43 hu a4 p17)
   let p19:=fun hu=>k276 p18 hu
   let p20:=fun hu=>k201 hu a5
   let p21:=fun hu=>k325 a0 hu
   let p22:=fun hu=>k429 hu p20 p21 a6
   let p23:=fun hu=>k326 hu p13
   let p24:=fun hu=>k331 hu a1
   let p25:=nn (fun hu=>k55 p23 hu p24)
   let p26:=fun hu=>k196 hu p25
   let p27:=nn (fun hu=>k26 p20 p26 hu)
   let p28:=fun hu=>k200 p27 hu
   k59 p19 p22 p28
  have k470:c 34 = 0 → c 52 = 2 → c 44 ≠ 0 → c 43 = 1 → c 27 ≠ 1 → c 43 ≠ 0 → c 13 ≠ 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k364 hu a1
   let p1:=fun hu=>k319 hu a1
   let p2:=fun hu=>k241 hu a3
   let p3:=fun hu=>k288 hu a0
   let p4:=fun hu=>k54 a0 hu
   let p5:=fun hu=>k391 p3 a1 p4 hu
   let p6:=nn (fun hu=>k467 a0 a2 hu p0 p1 p2 a5 p5)
   let p7:=fun hu=>k110 hu p6
   let p8:=fun hu=>k108 hu a3
   let p9:=nn (fun hu=>k8 p7 p8 hu)
   let p10:=fun hu=>k106 p9 hu
   let p11:=nn (fun hu=>k43 hu a4 p10)
   let p12:=fun hu=>k276 p11 hu
   let p13:=fun hu=>k326 hu p6
   let p14:=fun hu=>k331 hu a1
   let p15:=nn (fun hu=>k55 p13 hu p14)
   let p16:=fun hu=>k196 hu p15
   let p17:=nn (fun hu=>k26 a6 p16 hu)
   let p18:=fun hu=>k200 p17 hu
   let p19:=nn (fun hu=>k59 p12 hu p18)
   let p20:=fun hu=>k337 p19 hu
   let p21:=nn (fun hu=>k78 hu p20 p5)
   let p22:=fun hu=>k302 hu p21
   let p23:=fun hu=>k320 a0 hu
   let p24:=nn (fun hu=>k68 p23 hu p0)
   let p25:=fun hu=>k297 hu p24
   let p26:=nn (fun hu=>k429 p19 a6 hu a7)
   let p27:=fun hu=>k301 hu p26
   k46 p22 p25 p27
  have k471:c 52 = 2 → c 50 ≠ 0 → c 43 = 1 → c 43 ≠ 0 → c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k433 a5 hu
   let p1:=fun hu=>k468 hu a3 a4 p0
   let p2:=fun hu=>k373 hu
   let p3:=fun hu=>k361 hu a0
   let p4:=nn (fun hu=>k67 hu p2 p3)
   let p5:=fun hu=>k353 hu p4
   let p6:=fun hu=>k201 hu a4
   let p7:=fun hu=>k470 hu a0 p5 a2 p1 a3 p6 a5
   let p8:=nn (fun hu=>k456 a2 hu a1)
   let p9:=fun hu=>k185 p8 hu
   let p10:=fun hu=>k469 hu a0 p9 a2 p1 a4 a5
   let p11:=nn (fun hu=>k53 p7 hu p10)
   let p12:=fun hu=>k364 hu a0
   let p13:=fun hu=>k341 a4 hu
   let p14:=nn (fun hu=>k465 p11 p12 hu p13 p0)
   let p15:=fun hu=>k337 p14 hu
   let p16:=nn (fun hu=>k78 hu p15 p0)
   let p17:=fun hu=>k243 hu p16
   let p18:=fun hu=>k241 hu a2
   let p19:=nn (fun hu=>k34 p17 p18 hu)
   let p20:=fun hu=>k239 p19 hu
   let p21:=nn (fun hu=>k43 hu p1 p20)
   let p22:=fun hu=>k104 hu p21
   let p23:=fun hu=>k108 hu a2
   let p24:=nn (fun hu=>k8 p22 p23 hu)
   let p25:=fun hu=>k309 hu p11
   let p26:=fun hu=>k319 hu a0
   let p27:=nn (fun hu=>k51 hu p25 p26)
   let p28:=fun hu=>k314 p27 hu
   let p29:=fun hu=>k331 hu a0
   let p30:=fun hu=>k375 hu p1 p22 p29
   let p31:=nn (fun hu=>k66 p28 p30 hu)
   k112 p24 p31
  have k472:c 39 = 1 → c 52 ≠ 2 → c 19 ≠ 1 → c 27 ≠ 1 → c 13 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k60 a0 hu
   let p1:=fun hu=>k402 hu a3 a4 p0
   let p2:=nn (fun hu=>k74 p1 hu a1)
   let p3:=fun hu=>k330 hu p2
   let p4:=fun hu=>k403 hu a3 a4 p0
   let p5:=nn (fun hu=>k55 hu p3 p4)
   let p6:=fun hu=>k273 hu p5
   let p7:=fun hu=>k337 a0 hu
   let p8:=nn (fun hu=>k78 hu p7 a5)
   let p9:=fun hu=>k243 hu p8
   let p10:=nn (fun hu=>k34 p9 a2 hu)
   let p11:=fun hu=>k239 p10 hu
   k43 p6 a3 p11
  have k473:c 34 = 1 → c 39 ≠ 1 → c 44 ≠ 0 → c 10 ≠ 2 → c 53 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k324 a0 hu
   let p1:=nn (fun hu=>k75 a4 p0 hu)
   let p2:=nn (fun hu=>k455 p1 hu a1 a5)
   let p3:=fun hu=>k172 hu p2
   let p4:=nn (fun hu=>k465 a0 hu a1 a4 a5)
   let p5:=fun hu=>k357 hu p4
   let p6:=nn (fun hu=>k64 a2 hu p5)
   let p7:=fun hu=>k176 hu p6
   k21 p3 p7 a3
  have k474:c 48 ≠ 0 → c 39 ≠ 1 → c 52 ≠ 2 → c 44 ≠ 0 → c 10 ≠ 2 → c 53 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k415 hu a0 a2
   let p1:=nn (fun hu=>k64 a3 hu p0)
   let p2:=fun hu=>k176 hu p1
   let p3:=nn (fun hu=>k21 hu p2 a4)
   let p4:=fun hu=>k172 p3 hu
   let p5:=fun hu=>k356 p1 hu
   let p6:=nn (fun hu=>k68 a0 p5 hu)
   let p7:=fun hu=>k298 hu p6
   let p8:=nn (fun hu=>k46 p4 hu p7)
   let p9:=fun hu=>k455 hu p4 a1 a6
   let p10:=nn (fun hu=>k75 a5 hu p9)
   k300 p8 p10
  have k475:c 50 ≠ 0 → c 43 = 1 → c 43 ≠ 0 → c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k471 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k241 hu a1
   let p2:=fun hu=>k433 a4 hu
   let p3:=fun hu=>k468 hu a2 a3 p2
   let p4:=fun hu=>k201 hu a3
   let p5:=fun hu=>k472 hu p0 p1 p3 p4 p2
   let p6:=fun hu=>k368 hu
   let p7:=fun hu=>k351 a1 hu
   let p8:=nn (fun hu=>k71 a0 p7 hu)
   let p9:=fun hu=>k250 hu p8
   let p10:=nn (fun hu=>k35 hu p6 p9)
   let p11:=fun hu=>k247 p10 hu
   let p12:=fun hu=>k180 hu p8
   let p13:=fun hu=>k341 a3 hu
   let p14:=nn (fun hu=>k474 hu p5 p0 p11 p12 p13 p2)
   let p15:=fun hu=>k362 p14 hu
   let p16:=nn (fun hu=>k74 p15 hu p0)
   let p17:=fun hu=>k318 hu p16
   let p18:=fun hu=>k320 hu p14
   let p19:=fun hu=>k473 hu p5 p11 p12 p13 p2
   let p20:=nn (fun hu=>k53 p18 p19 hu)
   let p21:=fun hu=>k310 hu p20
   let p22:=nn (fun hu=>k51 hu p17 p21)
   let p23:=fun hu=>k311 p22 hu
   let p24:=fun hu=>k294 hu a3
   let p25:=fun hu=>k290 hu p20
   let p26:=nn (fun hu=>k45 p24 hu p25)
   let p27:=fun hu=>k292 p26 hu
   let p28:=nn (fun hu=>k456 a1 hu a0)
   let p29:=fun hu=>k185 p28 hu
   k58 p23 p27 p29
  have k476:c 35 = 1 → c 52 ≠ 2 → c 27 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k330 a0 hu
   let p1:=nn (fun hu=>k74 hu p0 a1)
   let p2:=fun hu=>k196 hu a0
   let p3:=nn (fun hu=>k26 a3 p2 hu)
   let p4:=fun hu=>k200 p3 hu
   k402 p1 a2 a3 p4
  have k477:c 52 ≠ 2 → c 37 ≠ 1 → c 44 ≠ 2 → c 16 ≠ 2 → c 10 ≠ 0 → c 43 = 1 → c 27 ≠ 1 → c 40 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k201 hu a7
   let p1:=fun hu=>k476 hu a0 a6 p0
   let p2:=fun hu=>k294 hu a7
   let p3:=nn (fun hu=>k459 a5 a1 a3 hu a0 p1 p2)
   let p4:=fun hu=>k355 hu p3
   let p5:=nn (fun hu=>k64 p4 hu a2)
   let p6:=fun hu=>k176 hu p5
   let p7:=nn (fun hu=>k417 a5 p1 a1 a3 a0 p2 hu)
   let p8:=fun hu=>k69 p3 hu
   let p9:=fun hu=>k341 a7 hu
   let p10:=nn (fun hu=>k453 p7 hu p8 p9)
   let p11:=fun hu=>k174 hu p10
   k21 a4 p6 p11
  have k478:c 43 = 1 → c 43 ≠ 0 → c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k475 hu a0 a1 a2 a3)
   let p1:=fun hu=>k178 hu p0
   let p2:=fun hu=>k373 hu
   let p3:=fun hu=>k249 hu p0
   let p4:=fun hu=>k368 hu
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k220 hu p5
   let p7:=fun hu=>k294 hu a2
   let p8:=fun hu=>k416 hu p6 a1 p7
   let p9:=fun hu=>k248 p5 hu
   let p10:=fun hu=>k433 a3 hu
   let p11:=fun hu=>k468 hu a1 a2 p10
   let p12:=nn (fun hu=>k477 hu p8 p9 p6 p1 a0 p11 a2)
   let p13:=fun hu=>k361 hu p12
   let p14:=nn (fun hu=>k67 hu p2 p13)
   let p15:=fun hu=>k353 hu p14
   let p16:=nn (fun hu=>k64 p15 hu p9)
   let p17:=fun hu=>k176 hu p16
   let p18:=nn (fun hu=>k21 p1 p17 hu)
   let p19:=fun hu=>k201 hu a2
   let p20:=fun hu=>k470 hu p12 p15 a0 p11 a1 p19 a3
   let p21:=fun hu=>k319 hu p12
   let p22:=fun hu=>k387 hu p8 p7 p21
   let p23:=nn (fun hu=>k53 p20 p22 hu)
   let p24:=fun hu=>k356 p16 hu
   let p25:=fun hu=>k341 a2 hu
   let p26:=nn (fun hu=>k453 p23 hu p24 p25)
   k174 p18 p26
  have k479:c 10 = 2 → c 34 = 2 → c 44 ≠ 0 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k64 a2 hu p0)
   let p2:=fun hu=>k174 a0 hu
   let p3:=nn (fun hu=>k453 a1 p2 hu a3)
   k356 p1 p3
  have k480:c 39 = 2 → c 35 ≠ 2 → c 27 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 hu a0
   let p1:=nn (fun hu=>k43 hu a2 p0)
   let p2:=fun hu=>k273 p1 hu
   let p3:=fun hu=>k200 hu a0
   let p4:=nn (fun hu=>k26 a3 hu p3)
   let p5:=fun hu=>k196 p4 hu
   k55 p2 p5 a1
  have k481:c 34 = 2 → c 39 ≠ 2 → c 44 ≠ 0 → c 43 = 2 → c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k201 hu a4
   let p1:=fun hu=>k325 a0 hu
   let p2:=fun hu=>k429 hu p0 p1 a5
   let p3:=nn (fun hu=>k59 hu p2 a1)
   let p4:=fun hu=>k336 p3 hu
   let p5:=fun hu=>k433 a5 hu
   let p6:=nn (fun hu=>k78 p4 hu p5)
   let p7:=fun hu=>k244 hu p6
   let p8:=nn (fun hu=>k457 a3 hu p7 p5)
   let p9:=fun hu=>k154 p8 hu
   let p10:=fun hu=>k466 a3 hu p7 p5
   let p11:=nn (fun hu=>k64 a2 hu p10)
   let p12:=fun hu=>k176 hu p11
   let p13:=fun hu=>k341 a4 hu
   let p14:=fun hu=>k479 hu a0 a2 p13
   k21 p9 p12 p14
  have k482:c 52 = 2 → c 43 ≠ 0 → c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k478 hu a1 a2 a3
   let p1:=nn (fun hu=>k63 a1 p0 hu)
   let p2:=fun hu=>k373 hu
   let p3:=fun hu=>k361 hu a0
   let p4:=nn (fun hu=>k67 hu p2 p3)
   let p5:=fun hu=>k353 hu p4
   let p6:=fun hu=>k224 hu p1
   let p7:=fun hu=>k294 hu a2
   let p8:=fun hu=>k416 hu p6 a1 p7
   let p9:=fun hu=>k319 hu a0
   let p10:=fun hu=>k387 hu p8 p7 p9
   let p11:=fun hu=>k331 hu a0
   let p12:=fun hu=>k433 a3 hu
   let p13:=fun hu=>k468 hu a1 a2 p12
   let p14:=fun hu=>k201 hu a2
   let p15:=fun hu=>k480 hu p11 p13 p14
   let p16:=fun hu=>k481 hu p15 p5 p1 a2 a3
   let p17:=nn (fun hu=>k53 hu p10 p16)
   let p18:=fun hu=>k320 p17 hu
   let p19:=fun hu=>k364 hu a0
   let p20:=nn (fun hu=>k68 p18 hu p19)
   let p21:=fun hu=>k356 hu p20
   let p22:=nn (fun hu=>k64 p5 p21 hu)
   let p23:=nn (fun hu=>k466 p1 p22 hu p12)
   let p24:=fun hu=>k244 p23 hu
   let p25:=nn (fun hu=>k78 hu p24 p12)
   let p26:=fun hu=>k336 hu p25
   let p27:=nn (fun hu=>k59 p26 hu p15)
   let p28:=fun hu=>k302 hu p25
   let p29:=fun hu=>k297 hu p20
   let p30:=nn (fun hu=>k46 p28 p29 hu)
   let p31:=fun hu=>k301 p30 hu
   k429 p27 p14 p31 a3
  have k483:c 39 ≠ 2 → c 43 ≠ 0 → c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k478 hu a1 a2 a3
   let p1:=nn (fun hu=>k63 a1 p0 hu)
   let p2:=fun hu=>k224 hu p1
   let p3:=fun hu=>k294 hu a2
   let p4:=fun hu=>k416 hu p2 a1 p3
   let p5:=fun hu=>k210 hu p1
   let p6:=fun hu=>k482 hu a1 a2 a3
   let p7:=fun hu=>k433 a3 hu
   let p8:=fun hu=>k468 hu a1 a2 p7
   let p9:=fun hu=>k201 hu a2
   let p10:=fun hu=>k476 hu p6 p8 p9
   let p11:=fun hu=>k403 hu p8 p9 a0
   let p12:=nn (fun hu=>k55 hu p10 p11)
   let p13:=fun hu=>k326 p12 hu
   let p14:=fun hu=>k402 hu p8 p9 a0
   let p15:=nn (fun hu=>k74 p14 hu p6)
   let p16:=fun hu=>k318 hu p15
   let p17:=nn (fun hu=>k406 p4 p5 p13 p16 p3 hu)
   let p18:=nn (fun hu=>k481 p17 a0 hu p1 a2 a3)
   let p19:=fun hu=>k355 p18 hu
   let p20:=fun hu=>k363 hu p15
   let p21:=fun hu=>k341 a2 hu
   let p22:=nn (fun hu=>k453 p17 hu p20 p21)
   let p23:=fun hu=>k298 p22 hu
   k68 p19 p20 p23
  have k484:c 43 ≠ 0 → c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k482 hu a0 a1 a2
   let p1:=nn (fun hu=>k483 hu a0 a1 a2)
   let p2:=fun hu=>k433 a2 hu
   let p3:=fun hu=>k468 hu a0 a1 p2
   let p4:=fun hu=>k201 hu a1
   let p5:=nn (fun hu=>k480 p1 hu p3 p4)
   let p6:=fun hu=>k56 hu p5
   let p7:=fun hu=>k478 hu a0 a1 a2
   let p8:=nn (fun hu=>k63 a0 p7 hu)
   let p9:=fun hu=>k242 hu p8
   let p10:=fun hu=>k424 hu a0 p0 p6 p3 p9
   let p11:=fun hu=>k60 hu p1
   let p12:=fun hu=>k278 hu p1
   let p13:=nn (fun hu=>k43 hu p3 p12)
   let p14:=fun hu=>k237 hu p13
   let p15:=nn (fun hu=>k34 p14 hu p9)
   let p16:=fun hu=>k244 p15 hu
   let p17:=nn (fun hu=>k78 hu p16 p2)
   let p18:=fun hu=>k160 hu p17
   let p19:=fun hu=>k159 hu p8
   let p20:=nn (fun hu=>k17 p18 hu p19)
   let p21:=fun hu=>k155 p20 hu
   let p22:=fun hu=>k302 hu p17
   let p23:=fun hu=>k341 a1 hu
   let p24:=fun hu=>k335 p1 hu
   let p25:=nn (fun hu=>k75 p23 hu p24)
   let p26:=fun hu=>k300 hu p25
   let p27:=nn (fun hu=>k46 p22 p26 hu)
   let p28:=fun hu=>k174 hu p27
   let p29:=nn (fun hu=>k21 hu p21 p28)
   let p30:=fun hu=>k175 p29 hu
   let p31:=nn (fun hu=>k474 hu p11 p0 p30 p28 p23 p2)
   let p32:=fun hu=>k362 p31 hu
   let p33:=nn (fun hu=>k74 p32 hu p0)
   let p34:=fun hu=>k318 hu p33
   let p35:=fun hu=>k320 hu p31
   let p36:=fun hu=>k324 hu p25
   let p37:=nn (fun hu=>k53 p35 p36 hu)
   let p38:=fun hu=>k310 hu p37
   k51 p10 p34 p38
  have k485:c 33 = 0 → c 37 ≠ 1 → c 46 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=nn (fun hu=>k66 p0 hu a2)
   let p2:=fun hu=>k212 hu p1
   let p3:=fun hu=>k311 a0 hu
   let p4:=nn (fun hu=>k58 p3 a1 hu)
   let p5:=fun hu=>k207 hu p4
   k27 a3 p2 p5
  have k486:c 10 = 2 → c 30 ≠ 1 → c 8 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=nn (fun hu=>k46 hu a1 p0)
   let p2:=fun hu=>k302 p1 hu
   let p3:=fun hu=>k156 hu a0
   let p4:=nn (fun hu=>k17 a2 hu p3)
   let p5:=fun hu=>k161 p4 hu
   k78 p2 p5 a3
  have k487:c 48 = 0 → c 34 ≠ 1 → c 52 ≠ 2 → c 46 ≠ 2 → c 14 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=nn (fun hu=>k74 p0 hu a2)
   let p2:=fun hu=>k318 hu p1
   let p3:=fun hu=>k320 hu a0
   let p4:=nn (fun hu=>k53 p3 a1 hu)
   let p5:=fun hu=>k310 hu p4
   let p6:=nn (fun hu=>k51 hu p2 p5)
   let p7:=fun hu=>k290 hu p4
   let p8:=nn (fun hu=>k45 a5 hu p7)
   let p9:=fun hu=>k292 p8 hu
   k485 p6 p9 a3 a4
  have k488:c 39 = 2 → c 27 ≠ 1 → c 50 ≠ 0 → c 14 ≠ 0 → c 8 ≠ 0 → c 53 ≠ 0 → c 29 ≠ 0 → c 13 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k335 a0 hu
   let p1:=nn (fun hu=>k75 a5 hu p0)
   let p2:=fun hu=>k324 hu p1
   let p3:=nn (fun hu=>k480 a0 hu a1 a7)
   let p4:=fun hu=>k331 p3 hu
   let p5:=fun hu=>k328 p3 hu
   let p6:=fun hu=>k487 hu p2 p4 p5 a3 a6
   let p7:=fun hu=>k60 hu a0
   let p8:=fun hu=>k300 hu p1
   let p9:=fun hu=>k486 hu p8 a4 a8
   let p10:=nn (fun hu=>k474 p6 p7 p4 hu p9 a5 a8)
   let p11:=fun hu=>k175 hu p10
   let p12:=nn (fun hu=>k21 p11 hu p9)
   let p13:=fun hu=>k179 p12 hu
   let p14:=fun hu=>k247 hu p10
   let p15:=fun hu=>k368 hu
   let p16:=nn (fun hu=>k35 p14 p15 hu)
   let p17:=fun hu=>k250 p16 hu
   k71 a2 p13 p17
  have k489:c 39 = 0 → c 27 ≠ 1 → c 19 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k336 a0 hu
   let p1:=nn (fun hu=>k78 p0 hu a3)
   let p2:=fun hu=>k244 hu p1
   let p3:=fun hu=>k276 hu a0
   let p4:=nn (fun hu=>k43 p3 a1 hu)
   let p5:=fun hu=>k239 hu p4
   k34 a2 p2 p5
  have k490:c 52 = 2 → c 48 ≠ 1 → c 34 ≠ 2 → c 46 ≠ 1 → c 14 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k364 hu a0
   let p1:=nn (fun hu=>k68 hu a1 p0)
   let p2:=fun hu=>k320 hu p1
   let p3:=nn (fun hu=>k53 p2 hu a2)
   let p4:=fun hu=>k319 hu a0
   let p5:=nn (fun hu=>k387 p3 hu a5 p4)
   let p6:=fun hu=>k206 hu p5
   let p7:=nn (fun hu=>k27 a4 p6 hu)
   let p8:=fun hu=>k309 hu p3
   let p9:=nn (fun hu=>k51 hu p8 p4)
   let p10:=fun hu=>k314 p9 hu
   let p11:=nn (fun hu=>k66 p10 a3 hu)
   k213 p7 p11
  have k491:c 27 ≠ 1 → c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k484 hu a1 a2)
   let p1:=fun hu=>k208 hu p0
   let p2:=fun hu=>k201 hu a1
   let p3:=fun hu=>k350 p0 hu
   let p4:=fun hu=>k157 hu p0
   let p5:=fun hu=>k341 a1 hu
   let p6:=fun hu=>k294 hu a1
   let p7:=fun hu=>k433 a2 hu
   let p8:=fun hu=>k488 hu a0 p3 p1 p4 p5 p6 p2 p7
   let p9:=fun hu=>k402 hu a0 p2 p8
   let p10:=fun hu=>k240 hu p0
   let p11:=fun hu=>k489 hu a0 p10 p7
   let p12:=nn (fun hu=>k59 p11 hu p8)
   let p13:=fun hu=>k337 p12 hu
   let p14:=nn (fun hu=>k78 hu p13 p7)
   let p15:=fun hu=>k302 hu p14
   let p16:=nn (fun hu=>k429 p12 p2 hu a2)
   let p17:=fun hu=>k301 hu p16
   let p18:=nn (fun hu=>k46 p15 hu p17)
   let p19:=fun hu=>k297 p18 hu
   let p20:=fun hu=>k325 hu p16
   let p21:=fun hu=>k107 hu p0
   let p22:=fun hu=>k403 hu a0 p2 p8
   let p23:=fun hu=>k375 hu a0 p21 p22
   let p24:=fun hu=>k490 hu p19 p20 p23 p1 p6
   let p25:=nn (fun hu=>k74 p9 hu p24)
   let p26:=fun hu=>k330 hu p25
   let p27:=nn (fun hu=>k55 hu p26 p22)
   let p28:=fun hu=>k326 p27 hu
   let p29:=nn (fun hu=>k66 p28 p23 hu)
   let p30:=fun hu=>k213 hu p29
   let p31:=nn (fun hu=>k27 p1 hu p30)
   let p32:=fun hu=>k318 hu p25
   let p33:=nn (fun hu=>k406 hu p30 p28 p32 p6 p20)
   k206 p31 p33
  have k492:c 30 = 1 → c 39 ≠ 1 → c 53 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=fun hu=>k47 hu a0
   let p2:=fun hu=>k455 hu p1 a1 a3
   k75 a2 p0 p2
  have k493:c 33 = 0 → c 34 ≠ 1 → c 46 ≠ 2 → c 14 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k485 a0 hu a2 a3)
   let p1:=fun hu=>k292 hu p0
   let p2:=fun hu=>k308 a0 hu
   let p3:=nn (fun hu=>k53 p2 a1 hu)
   let p4:=fun hu=>k290 hu p3
   k45 a4 p1 p4
  have k494:c 44 = 0 → c 10 ≠ 2 → c 50 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k175 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a1)
   let p2:=fun hu=>k179 p1 hu
   let p3:=fun hu=>k247 hu a0
   let p4:=fun hu=>k368 hu
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k250 p5 hu
   k71 a2 p2 p6
  have k495:c 52 ≠ 2 → c 44 ≠ 0 → c 10 ≠ 2 → c 46 ≠ 2 → c 39 ≠ 1 → c 14 ≠ 0 → c 53 ≠ 0 → c 29 ≠ 0 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k474 hu a4 a0 a1 a2 a6 a8)
   let p1:=fun hu=>k473 hu a4 a1 a2 a6 a8
   k487 p0 p1 a0 a3 a5 a7
  have k496:c 40 = 0 → c 40 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k491 hu a0 a1)
   let p1:=fun hu=>k274 p0 hu
   let p2:=fun hu=>k277 p0 hu
   let p3:=fun hu=>k341 a0 hu
   let p4:=fun hu=>k433 a1 hu
   let p5:=fun hu=>k492 hu p2 p3 p4
   let p6:=nn (fun hu=>k484 hu a0 a1)
   let p7:=fun hu=>k157 hu p6
   let p8:=fun hu=>k486 hu p5 p7 p4
   let p9:=fun hu=>k350 p6 hu
   let p10:=fun hu=>k494 hu p8 p9
   let p11:=fun hu=>k107 hu p6
   let p12:=fun hu=>k105 hu p0
   let p13:=nn (fun hu=>k8 p11 p12 hu)
   let p14:=fun hu=>k112 p13 hu
   let p15:=fun hu=>k208 hu p6
   let p16:=fun hu=>k294 hu a0
   let p17:=nn (fun hu=>k495 hu p10 p8 p14 p2 p15 p3 p16 p4)
   let p18:=fun hu=>k331 hu p17
   let p19:=nn (fun hu=>k55 hu p1 p18)
   let p20:=fun hu=>k326 p19 hu
   let p21:=fun hu=>k364 hu p17
   let p22:=fun hu=>k465 hu p21 p2 p3 p4
   let p23:=fun hu=>k493 hu p22 p14 p15 p16
   let p24:=fun hu=>k319 hu p17
   let p25:=nn (fun hu=>k51 p23 hu p24)
   let p26:=fun hu=>k315 p25 hu
   k66 p20 p26 p14
  have k497:c 6 = 0 → c 5 ≠ 2 → c 51 ≠ 2 → c 4 ≠ 2 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k144 a0 hu
   let p1:=fun hu=>k441 hu a2 a4 a5
   let p2:=fun hu=>k130 hu a0
   let p3:=nn (fun hu=>k12 p2 hu a1)
   let p4:=fun hu=>k134 p3 hu
   let p5:=nn (fun hu=>k18 p1 p4 hu)
   let p6:=fun hu=>k165 p5 hu
   let p7:=nn (fun hu=>k48 p0 hu p6)
   let p8:=fun hu=>k125 hu p7
   let p9:=nn (fun hu=>k10 hu p8 a3)
   let p10:=fun hu=>k127 p9 hu
   let p11:=fun hu=>k168 p5 hu
   let p12:=nn (fun hu=>k57 p10 hu p11)
   let p13:=fun hu=>k283 hu p12
   let p14:=fun hu=>k287 hu a5
   let p15:=nn (fun hu=>k44 hu p13 p14)
   let p16:=fun hu=>k371 hu
   let p17:=fun hu=>k272 hu a5
   let p18:=nn (fun hu=>k42 p16 hu p17)
   let p19:=fun hu=>k268 p18 hu
   let p20:=fun hu=>k445 p8 hu p11 p6 a3 a5
   let p21:=nn (fun hu=>k72 p20 hu a2)
   let p22:=fun hu=>k87 hu p21
   let p23:=nn (fun hu=>k440 hu p22 a4 p19)
   let p24:=fun hu=>k82 p23 hu
   let p25:=nn (fun hu=>k50 hu p19 p24)
   k279 p15 p25
  have k498:c 5 ≠ 2 → c 51 ≠ 2 → c 4 ≠ 2 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k497 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k451 hu a4
   let p2:=fun hu=>k496 hu p1
   let p3:=nn (fun hu=>k61 p2 p1 hu)
   let p4:=fun hu=>k148 hu p3
   let p5:=nn (fun hu=>k14 p0 hu p4)
   let p6:=fun hu=>k131 hu p5
   let p7:=nn (fun hu=>k12 hu p6 a0)
   let p8:=fun hu=>k139 p7 hu
   let p9:=fun hu=>k365 hu
   let p10:=fun hu=>k117 hu a4
   let p11:=nn (fun hu=>k9 p9 hu p10)
   let p12:=fun hu=>k113 p11 hu
   let p13:=fun hu=>k369 hu
   let p14:=fun hu=>k142 p5 hu
   let p15:=nn (fun hu=>k36 p13 p14 hu)
   let p16:=fun hu=>k252 p15 hu
   k37 p8 p12 p16
  have k499:c 51 ≠ 2 → c 4 ≠ 2 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k498 hu a0 a1 a2 a3)
   let p1:=fun hu=>k13 hu p0
   let p2:=fun hu=>k377 hu p1 a3
   let p3:=fun hu=>k138 p0 hu
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k234 p4 hu
   let p6:=fun hu=>k441 hu a0 a2 a3
   let p7:=fun hu=>k135 p0 hu
   let p8:=nn (fun hu=>k18 p6 hu p7)
   let p9:=fun hu=>k170 p8 hu
   k72 p5 p9 a0
  have k500:c 5 = 0 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k369 hu
   let p1:=fun hu=>k130 a0 hu
   let p2:=fun hu=>k451 hu a1
   let p3:=fun hu=>k496 hu p2
   let p4:=nn (fun hu=>k61 p3 p2 hu)
   let p5:=fun hu=>k148 hu p4
   let p6:=nn (fun hu=>k14 p1 hu p5)
   let p7:=fun hu=>k142 p6 hu
   let p8:=fun hu=>k139 a0 hu
   let p9:=fun hu=>k365 hu
   let p10:=fun hu=>k117 hu a1
   let p11:=nn (fun hu=>k9 p9 hu p10)
   let p12:=fun hu=>k113 p11 hu
   let p13:=nn (fun hu=>k37 p8 p12 hu)
   let p14:=fun hu=>k252 hu p13
   k36 p0 p7 p14
  have k501:c 4 ≠ 2 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k372 hu
   let p1:=fun hu=>k500 hu a2
   let p2:=fun hu=>k377 hu p1 a2
   let p3:=nn (fun hu=>k499 hu a0 a1 a2)
   let p4:=fun hu=>k236 hu p3
   let p5:=nn (fun hu=>k32 hu p2 p4)
   let p6:=fun hu=>k88 hu p3
   let p7:=fun hu=>k371 hu
   let p8:=fun hu=>k272 hu a2
   let p9:=nn (fun hu=>k42 p7 hu p8)
   let p10:=fun hu=>k268 p9 hu
   let p11:=fun hu=>k435 hu p6 p10
   let p12:=nn (fun hu=>k76 hu p11 a1)
   let p13:=fun hu=>k347 hu p12
   let p14:=fun hu=>k346 hu p3
   let p15:=nn (fun hu=>k62 p13 hu p14)
   let p16:=fun hu=>k102 hu p15
   let p17:=fun hu=>k267 hu a2
   let p18:=nn (fun hu=>k378 p5 a0 p16 hu p17)
   let p19:=fun hu=>k192 p18 hu
   let p20:=fun hu=>k451 hu a2
   let p21:=fun hu=>k496 hu p20
   let p22:=nn (fun hu=>k61 p21 p20 hu)
   let p23:=fun hu=>k340 p22 hu
   let p24:=nn (fun hu=>k65 p19 hu p23)
   let p25:=fun hu=>k358 p24 hu
   let p26:=fun hu=>k189 p18 hu
   let p27:=fun hu=>k258 hu p15
   let p28:=nn (fun hu=>k38 p26 p27 hu)
   let p29:=fun hu=>k261 p28 hu
   k70 p0 p25 p29
  have k502:c 51 = 2 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k501 hu a1 a2)
   let p1:=fun hu=>k88 hu a0
   let p2:=fun hu=>k371 hu
   let p3:=fun hu=>k272 hu a2
   let p4:=nn (fun hu=>k42 p2 hu p3)
   let p5:=fun hu=>k268 p4 hu
   let p6:=nn (fun hu=>k440 p1 hu a1 p5)
   let p7:=fun hu=>k84 p6 hu
   let p8:=fun hu=>k287 hu a2
   let p9:=nn (fun hu=>k385 p0 p7 hu p8)
   let p10:=fun hu=>k31 p9 hu
   let p11:=nn (fun hu=>k434 p0 a0 p10 hu a2)
   let p12:=fun hu=>k145 p11 hu
   let p13:=fun hu=>k126 p0 hu
   let p14:=nn (fun hu=>k48 hu p12 p13)
   let p15:=fun hu=>k305 p14 hu
   let p16:=fun hu=>k451 hu a2
   let p17:=fun hu=>k496 hu p16
   let p18:=nn (fun hu=>k61 p17 p16 hu)
   let p19:=fun hu=>k340 p18 hu
   let p20:=nn (fun hu=>k65 p15 hu p19)
   let p21:=fun hu=>k193 hu p20
   let p22:=fun hu=>k120 p0 hu
   let p23:=nn (fun hu=>k24 hu p21 p22)
   let p24:=fun hu=>k189 p23 hu
   let p25:=fun hu=>k435 hu p1 p5
   let p26:=nn (fun hu=>k76 hu p25 a1)
   let p27:=fun hu=>k347 hu p26
   let p28:=fun hu=>k346 hu a0
   let p29:=nn (fun hu=>k62 p27 hu p28)
   let p30:=fun hu=>k258 hu p29
   let p31:=fun hu=>k372 hu
   let p32:=fun hu=>k358 p20 hu
   let p33:=nn (fun hu=>k70 p31 p32 hu)
   let p34:=fun hu=>k261 hu p33
   k38 p24 p30 p34
  have k503:c 0 = 1 → c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k500 hu a2
   let p1:=fun hu=>k87 a0 hu
   let p2:=fun hu=>k502 hu a1 a2
   let p3:=nn (fun hu=>k72 hu p1 p2)
   let p4:=fun hu=>k234 hu p3
   let p5:=fun hu=>k377 hu p0 a2
   let p6:=nn (fun hu=>k32 p4 p5 hu)
   let p7:=fun hu=>k138 hu p6
   let p8:=nn (fun hu=>k12 p0 hu p7)
   let p9:=fun hu=>k131 p8 hu
   let p10:=fun hu=>k451 hu a2
   let p11:=fun hu=>k496 hu p10
   let p12:=nn (fun hu=>k61 p11 p10 hu)
   let p13:=fun hu=>k148 hu p12
   let p14:=nn (fun hu=>k14 hu p9 p13)
   let p15:=fun hu=>k144 p14 hu
   let p16:=nn (fun hu=>k501 hu a1 a2)
   let p17:=fun hu=>k84 a0 hu
   let p18:=fun hu=>k287 hu a2
   let p19:=nn (fun hu=>k385 p16 p17 hu p18)
   let p20:=fun hu=>k95 hu p19
   let p21:=fun hu=>k100 hu p6
   let p22:=nn (fun hu=>k5 p20 hu p21)
   let p23:=fun hu=>k102 p22 hu
   let p24:=fun hu=>k120 p16 hu
   let p25:=nn (fun hu=>k449 p23 p20 p24 a1 hu)
   let p26:=fun hu=>k306 hu p25
   let p27:=fun hu=>k126 p16 hu
   k48 p15 p26 p27
  have k504:c 5 = 2 → c 9 ≠ 0 → c 51 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=nn (fun hu=>k32 hu a3 p0)
   let p2:=fun hu=>k234 p1 hu
   let p3:=fun hu=>k135 a0 hu
   let p4:=nn (fun hu=>k18 a1 hu p3)
   let p5:=fun hu=>k170 p4 hu
   k72 p2 p5 a2
  have k505:c 54 ≠ 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k501 hu a0 a1)
   let p1:=fun hu=>k371 hu
   let p2:=fun hu=>k272 hu a1
   let p3:=nn (fun hu=>k42 p1 hu p2)
   let p4:=fun hu=>k268 p3 hu
   let p5:=fun hu=>k503 hu a0 a1
   let p6:=nn (fun hu=>k440 hu p5 a0 p4)
   let p7:=fun hu=>k82 p6 hu
   let p8:=nn (fun hu=>k50 hu p4 p7)
   let p9:=fun hu=>k279 hu p8
   let p10:=fun hu=>k287 hu a1
   let p11:=nn (fun hu=>k44 p9 hu p10)
   let p12:=fun hu=>k283 p11 hu
   let p13:=nn (fun hu=>k385 p0 p12 hu p10)
   let p14:=fun hu=>k95 hu p13
   let p15:=fun hu=>k120 p0 hu
   let p16:=fun hu=>k500 hu a1
   let p17:=fun hu=>k502 hu a0 a1
   let p18:=fun hu=>k441 hu p17 a0 a1
   let p19:=fun hu=>k377 hu p16 a1
   let p20:=fun hu=>k504 hu p18 p17 p19
   let p21:=nn (fun hu=>k12 p16 hu p20)
   let p22:=fun hu=>k131 p21 hu
   let p23:=fun hu=>k451 hu a1
   let p24:=fun hu=>k496 hu p23
   let p25:=nn (fun hu=>k61 p24 p23 hu)
   let p26:=fun hu=>k148 hu p25
   let p27:=nn (fun hu=>k14 hu p22 p26)
   let p28:=fun hu=>k144 p27 hu
   let p29:=fun hu=>k126 p0 hu
   let p30:=nn (fun hu=>k48 p28 hu p29)
   let p31:=fun hu=>k306 p30 hu
   let p32:=nn (fun hu=>k449 hu p14 p15 a0 p31)
   let p33:=fun hu=>k345 p32 hu
   let p34:=nn (fun hu=>k72 hu p33 p17)
   let p35:=fun hu=>k234 hu p34
   let p36:=fun hu=>k340 p25 hu
   let p37:=nn (fun hu=>k65 hu p31 p36)
   let p38:=fun hu=>k192 hu p37
   let p39:=nn (fun hu=>k24 p38 hu p15)
   let p40:=fun hu=>k93 hu p39
   let p41:=nn (fun hu=>k5 p14 p40 hu)
   let p42:=fun hu=>k100 p41 hu
   k32 p35 p19 p42
  have k506:c 18 = 0 → c 51 ≠ 2 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a1)
   let p2:=fun hu=>k170 hu p1
   let p3:=fun hu=>k87 hu p1
   let p4:=nn (fun hu=>k505 hu a2)
   let p5:=fun hu=>k91 hu p4
   let p6:=nn (fun hu=>k2 hu p3 p5)
   let p7:=fun hu=>k83 p6 hu
   let p8:=fun hu=>k231 a0 hu
   let p9:=fun hu=>k267 hu a2
   let p10:=nn (fun hu=>k40 p8 hu p9)
   let p11:=fun hu=>k226 hu p10
   let p12:=fun hu=>k287 hu a2
   let p13:=fun hu=>k383 hu p7 p11 p12
   let p14:=fun hu=>k396 hu p2 p13 p11 a1 p4
   let p15:=nn (fun hu=>k10 p14 hu p13)
   let p16:=fun hu=>k33 a0 hu
   let p17:=nn (fun hu=>k395 p15 p16 p2 p13 p11 a1 hu p4)
   let p18:=fun hu=>k372 hu
   let p19:=fun hu=>k345 hu p1
   let p20:=fun hu=>k349 hu p4
   let p21:=nn (fun hu=>k62 hu p19 p20)
   let p22:=fun hu=>k257 hu p21
   let p23:=fun hu=>k366 hu
   let p24:=fun hu=>k153 hu p4
   let p25:=nn (fun hu=>k16 p23 hu p24)
   let p26:=fun hu=>k149 p25 hu
   let p27:=nn (fun hu=>k38 p22 p26 hu)
   let p28:=fun hu=>k261 p27 hu
   let p29:=nn (fun hu=>k70 p18 hu p28)
   k358 p17 p29
  have k507:c 51 = 1 → c 18 ≠ 0 → c 56 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k170 hu a0
   let p1:=fun hu=>k87 hu a0
   let p2:=nn (fun hu=>k505 hu a2)
   let p3:=fun hu=>k91 hu p2
   let p4:=nn (fun hu=>k2 hu p1 p3)
   let p5:=fun hu=>k83 p4 hu
   let p6:=fun hu=>k349 hu p2
   let p7:=nn (fun hu=>k399 a0 a1 hu p6)
   let p8:=fun hu=>k96 p7 hu
   let p9:=fun hu=>k287 hu a2
   let p10:=fun hu=>k383 hu p5 p8 p9
   let p11:=fun hu=>k73 a0 hu
   let p12:=fun hu=>k396 hu p0 p10 p8 p11 p2
   let p13:=nn (fun hu=>k10 p12 hu p10)
   let p14:=fun hu=>k235 hu a0
   let p15:=nn (fun hu=>k395 p13 p14 p0 p10 p8 p11 hu p2)
   let p16:=fun hu=>k372 hu
   let p17:=fun hu=>k345 hu a0
   let p18:=nn (fun hu=>k62 hu p17 p6)
   let p19:=fun hu=>k257 hu p18
   let p20:=fun hu=>k366 hu
   let p21:=fun hu=>k153 hu p2
   let p22:=nn (fun hu=>k16 p20 hu p21)
   let p23:=fun hu=>k149 p22 hu
   let p24:=nn (fun hu=>k38 p19 p23 hu)
   let p25:=fun hu=>k261 p24 hu
   let p26:=nn (fun hu=>k70 p16 hu p25)
   k358 p15 p26
  have k508:c 51 ≠ 2 → c 56 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k506 hu a0 a1
   let p1:=fun hu=>k507 hu p0 a1
   let p2:=nn (fun hu=>k72 hu p1 a0)
   let p3:=fun hu=>k169 hu p2
   let p4:=fun hu=>k500 hu a1
   let p5:=fun hu=>k377 hu p4 a1
   let p6:=fun hu=>k504 hu p3 a0 p5
   let p7:=nn (fun hu=>k12 p4 hu p6)
   let p8:=fun hu=>k134 p7 hu
   let p9:=nn (fun hu=>k18 p3 p8 hu)
   let p10:=fun hu=>k168 p9 hu
   let p11:=fun hu=>k165 p9 hu
   let p12:=fun hu=>k86 hu p2
   let p13:=nn (fun hu=>k505 hu a1)
   let p14:=fun hu=>k91 hu p13
   let p15:=nn (fun hu=>k2 p12 hu p14)
   let p16:=fun hu=>k84 p15 hu
   let p17:=fun hu=>k344 hu p2
   let p18:=fun hu=>k349 hu p13
   let p19:=nn (fun hu=>k62 p17 hu p18)
   let p20:=fun hu=>k102 hu p19
   let p21:=nn (fun hu=>k32 p0 p5 hu)
   let p22:=fun hu=>k100 hu p21
   let p23:=nn (fun hu=>k5 hu p20 p22)
   let p24:=fun hu=>k95 p23 hu
   let p25:=fun hu=>k287 hu a1
   let p26:=fun hu=>k385 hu p16 p24 p25
   let p27:=nn (fun hu=>k445 hu p2 p10 p11 p26 a1)
   let p28:=fun hu=>k131 p7 hu
   let p29:=fun hu=>k451 hu a1
   let p30:=fun hu=>k496 hu p29
   let p31:=nn (fun hu=>k61 p30 p29 hu)
   let p32:=fun hu=>k148 hu p31
   let p33:=nn (fun hu=>k14 hu p28 p32)
   let p34:=fun hu=>k144 p33 hu
   let p35:=nn (fun hu=>k48 p34 hu p11)
   k125 p27 p35
  have k509:c 56 = 2 → False :=fun a0=>
   let p0:=fun hu=>k500 hu a0
   let p1:=fun hu=>k377 hu p0 a0
   let p2:=nn (fun hu=>k508 hu a0)
   let p3:=fun hu=>k236 hu p2
   let p4:=nn (fun hu=>k32 hu p1 p3)
   let p5:=fun hu=>k98 hu p4
   let p6:=fun hu=>k366 hu
   let p7:=nn (fun hu=>k505 hu a0)
   let p8:=fun hu=>k153 hu p7
   let p9:=nn (fun hu=>k16 p6 hu p8)
   let p10:=fun hu=>k149 p9 hu
   let p11:=fun hu=>k372 hu
   let p12:=fun hu=>k171 hu p2
   let p13:=fun hu=>k381 hu p4 p12 p7 a0
   let p14:=fun hu=>k451 hu a0
   let p15:=fun hu=>k496 hu p14
   let p16:=nn (fun hu=>k61 p15 p14 hu)
   let p17:=fun hu=>k340 p16 hu
   let p18:=nn (fun hu=>k65 p13 hu p17)
   let p19:=fun hu=>k358 p18 hu
   let p20:=nn (fun hu=>k70 p11 p19 hu)
   let p21:=fun hu=>k261 hu p20
   let p22:=nn (fun hu=>k38 hu p10 p21)
   let p23:=fun hu=>k189 hu p22
   let p24:=fun hu=>k380 hu p23 p7
   let p25:=nn (fun hu=>k5 p5 p24 hu)
   let p26:=fun hu=>k193 hu p18
   let p27:=nn (fun hu=>k24 p23 p26 hu)
   k94 p25 p27
  have k510:c 45 = 1 → c 12 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k193 hu a0
   let p1:=nn (fun hu=>k24 hu p0 a1)
   let p2:=fun hu=>k189 p1 hu
   let p3:=fun hu=>k372 hu
   let p4:=fun hu=>k358 a0 hu
   let p5:=nn (fun hu=>k70 p3 p4 hu)
   let p6:=fun hu=>k261 hu p5
   k38 p2 a2 p6
  have k511:c 36 ≠ 0 → c 28 ≠ 2 → c 4 = 2 → c 54 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k129 a2 hu
   let p1:=nn (fun hu=>k57 a0 hu p0)
   let p2:=fun hu=>k84 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a4)
   let p4:=fun hu=>k80 p3 hu
   let p5:=fun hu=>k367 hu
   let p6:=fun hu=>k89 p3 hu
   let p7:=nn (fun hu=>k76 p6 a3 hu)
   let p8:=fun hu=>k218 hu p7
   let p9:=nn (fun hu=>k28 p5 hu p8)
   let p10:=fun hu=>k214 p9 hu
   let p11:=fun hu=>k371 hu
   let p12:=nn (fun hu=>k383 a2 a0 hu a1)
   let p13:=fun hu=>k229 p12 hu
   let p14:=nn (fun hu=>k44 hu p13 a1)
   let p15:=fun hu=>k285 p14 hu
   let p16:=fun hu=>k509 hu
   let p17:=nn (fun hu=>k79 p15 hu p16)
   let p18:=fun hu=>k271 hu p17
   let p19:=nn (fun hu=>k42 p11 p18 hu)
   let p20:=fun hu=>k269 p19 hu
   k50 p4 p10 p20
  have k512:c 9 = 1 → c 31 ≠ 2 → c 45 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k382 a0 a1 a3 hu)
   let p1:=fun hu=>k147 p0 hu
   let p2:=fun hu=>k496 hu p1
   let p3:=nn (fun hu=>k61 p2 p1 hu)
   let p4:=fun hu=>k164 a0 hu
   let p5:=nn (fun hu=>k48 hu p4 a1)
   let p6:=fun hu=>k305 p5 hu
   let p7:=nn (fun hu=>k65 p6 a2 hu)
   k340 p3 p7
  have k513:c 4 = 2 → c 45 ≠ 1 → c 54 ≠ 1 → c 5 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k126 a0 hu
   let p2:=fun hu=>k512 hu p1 a1 a3
   let p3:=fun hu=>k171 hu a4
   let p4:=nn (fun hu=>k18 hu p2 p3)
   let p5:=fun hu=>k166 p4 hu
   let p6:=fun hu=>k129 a0 hu
   let p7:=nn (fun hu=>k57 p5 hu p6)
   let p8:=fun hu=>k84 hu p7
   let p9:=fun hu=>k88 hu a4
   let p10:=nn (fun hu=>k2 hu p8 p9)
   let p11:=fun hu=>k80 p10 hu
   let p12:=nn (fun hu=>k511 p5 hu a0 a2 p9)
   let p13:=fun hu=>k281 p12 hu
   let p14:=nn (fun hu=>k50 p11 hu p13)
   let p15:=fun hu=>k214 hu p14
   let p16:=fun hu=>k89 p10 hu
   let p17:=nn (fun hu=>k76 p16 a2 hu)
   let p18:=fun hu=>k218 hu p17
   k28 p0 p15 p18
  have k514:c 28 = 2 → c 36 ≠ 0 → c 54 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k284 a0 hu
   let p2:=nn (fun hu=>k57 a1 hu p1)
   let p3:=fun hu=>k84 hu p2
   let p4:=nn (fun hu=>k2 hu p3 a3)
   let p5:=fun hu=>k80 p4 hu
   let p6:=fun hu=>k281 a0 hu
   let p7:=nn (fun hu=>k50 p5 hu p6)
   let p8:=fun hu=>k214 hu p7
   let p9:=fun hu=>k89 p4 hu
   let p10:=nn (fun hu=>k76 p9 a2 hu)
   let p11:=fun hu=>k218 hu p10
   k28 p0 p8 p11
  have k515:c 32 = 1 → c 54 ≠ 1 → c 0 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k81 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a2)
   let p2:=fun hu=>k89 p1 hu
   let p3:=fun hu=>k367 hu
   let p4:=fun hu=>k214 hu a0
   let p5:=nn (fun hu=>k28 p3 p4 hu)
   let p6:=fun hu=>k218 p5 hu
   k76 p2 a1 p6
  have k516:c 17 ≠ 1 → c 31 ≠ 0 → c 4 ≠ 2 → c 45 ≠ 1 → c 1 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k376 a4 a0 a2 hu)
   let p1:=fun hu=>k118 hu p0
   let p2:=nn (fun hu=>k10 p1 hu a2)
   let p3:=fun hu=>k125 p2 hu
   let p4:=fun hu=>k192 p0 hu
   let p5:=nn (fun hu=>k65 p4 a3 hu)
   let p6:=fun hu=>k307 hu p5
   k48 a1 p3 p6
  have k517:c 28 = 0 → c 32 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k285 a0 hu
   let p2:=fun hu=>k509 hu
   let p3:=nn (fun hu=>k79 p1 hu p2)
   let p4:=fun hu=>k271 hu p3
   let p5:=fun hu=>k279 a0 hu
   let p6:=nn (fun hu=>k50 p5 a1 hu)
   let p7:=fun hu=>k269 hu p6
   k42 p0 p4 p7
  have k518:c 36 = 0 → c 4 ≠ 2 → c 45 ≠ 1 → c 1 = 2 → c 5 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a1)
   let p2:=fun hu=>k122 p1 hu
   let p3:=nn (fun hu=>k516 p2 hu a1 a2 a3)
   let p4:=fun hu=>k166 hu a0
   let p5:=nn (fun hu=>k18 p4 hu a5)
   let p6:=nn (fun hu=>k512 p5 hu a2 a4)
   k49 p3 p6
  have k519:c 42 = 1 → c 18 = 0 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k348 a0 hu
   let p1:=fun hu=>k88 hu a2
   let p2:=fun hu=>k515 hu p0 p1
   let p3:=fun hu=>k517 hu p2
   let p4:=fun hu=>k98 hu a1
   let p5:=fun hu=>k102 hu a0
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k94 p6 hu
   let p8:=fun hu=>k258 hu a0
   let p9:=fun hu=>k510 hu p7 p8
   let p10:=fun hu=>k136 hu a1
   let p11:=fun hu=>k513 hu p9 p0 p10 a2
   let p12:=fun hu=>k171 hu a2
   let p13:=fun hu=>k518 hu p11 p9 p6 p10 p12
   let p14:=fun hu=>k514 hu p13 p0 p1
   let p15:=nn (fun hu=>k44 p3 hu p14)
   let p16:=fun hu=>k229 hu p15
   let p17:=nn (fun hu=>k516 p16 hu p11 p9 p6)
   let p18:=fun hu=>k163 hu p17
   let p19:=fun hu=>k49 p17 hu
   let p20:=fun hu=>k512 hu p19 p9 p10
   k18 p18 p20 p12
  have k520:c 31 = 2 → c 17 ≠ 1 → c 4 ≠ 2 → c 45 ≠ 1 → c 54 = 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k49 hu a0
   let p1:=fun hu=>k516 a1 p0 a2 a3 hu
   let p2:=nn (fun hu=>k5 a5 hu p1)
   let p3:=fun hu=>k307 a0 hu
   let p4:=nn (fun hu=>k65 hu a3 p3)
   let p5:=fun hu=>k192 hu p4
   k380 p2 p5 a4
  have k521:c 17 ≠ 1 → c 4 ≠ 2 → c 45 ≠ 1 → c 54 = 2 → c 18 = 0 → c 9 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k98 hu a4
   let p1:=fun hu=>k520 hu a0 a1 a2 a3 p0
   let p2:=fun hu=>k136 hu a4
   let p3:=fun hu=>k512 hu p1 a2 p2
   let p4:=nn (fun hu=>k18 hu p3 a5)
   let p5:=fun hu=>k163 p4 hu
   let p6:=nn (fun hu=>k48 p5 hu p1)
   let p7:=fun hu=>k125 hu p6
   let p8:=nn (fun hu=>k10 hu p7 a1)
   let p9:=fun hu=>k516 a0 p5 a1 a2 hu
   let p10:=nn (fun hu=>k5 p0 hu p9)
   let p11:=nn (fun hu=>k380 p10 hu a3)
   k118 p8 p11
  have k522:c 54 ≠ 1 → c 18 = 0 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k88 hu a2
   let p1:=fun hu=>k515 hu a0 p0
   let p2:=fun hu=>k517 hu p1
   let p3:=fun hu=>k519 hu a1 a2
   let p4:=fun hu=>k346 hu a2
   let p5:=nn (fun hu=>k62 hu p3 p4)
   let p6:=fun hu=>k257 hu p5
   let p7:=fun hu=>k366 hu
   let p8:=fun hu=>k347 p5 hu
   let p9:=nn (fun hu=>k76 p8 a0 hu)
   let p10:=fun hu=>k153 hu p9
   let p11:=nn (fun hu=>k16 p7 hu p10)
   let p12:=fun hu=>k149 p11 hu
   let p13:=nn (fun hu=>k38 p6 p12 hu)
   let p14:=fun hu=>k191 hu p13
   let p15:=fun hu=>k510 hu p14 p12
   let p16:=fun hu=>k136 hu a1
   let p17:=fun hu=>k513 hu p15 a0 p16 a2
   let p18:=fun hu=>k171 hu a2
   let p19:=nn (fun hu=>k521 hu p17 p15 p9 a1 p18)
   let p20:=fun hu=>k229 p19 hu
   let p21:=nn (fun hu=>k44 p2 p20 hu)
   let p22:=fun hu=>k122 hu p19
   let p23:=nn (fun hu=>k10 hu p22 p17)
   let p24:=fun hu=>k127 p23 hu
   k514 p21 p24 a0 p0
  have k523:c 28 = 2 → c 17 ≠ 1 → c 4 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 hu a0
   let p1:=nn (fun hu=>k30 hu a1 p0)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k284 a0 hu
   let p4:=nn (fun hu=>k57 a3 hu p3)
   let p5:=fun hu=>k128 hu p4
   k10 p2 p5 a2
  have k524:c 17 ≠ 1 → c 4 ≠ 2 → c 36 ≠ 0 → c 28 ≠ 1 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k523 hu a0 a1 a2
   let p1:=nn (fun hu=>k44 hu a3 p0)
   let p2:=fun hu=>k285 p1 hu
   let p3:=fun hu=>k509 hu
   let p4:=nn (fun hu=>k79 p2 hu p3)
   let p5:=fun hu=>k266 hu p4
   let p6:=fun hu=>k228 hu p1
   let p7:=nn (fun hu=>k30 p6 a0 hu)
   let p8:=fun hu=>k227 p7 hu
   k40 a4 p5 p8
  have k525:c 4 ≠ 2 → c 12 ≠ 1 → c 36 ≠ 0 → c 28 ≠ 1 → c 25 ≠ 0 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k524 hu a0 a2 a3 a4)
   let p1:=fun hu=>k122 hu p0
   let p2:=nn (fun hu=>k10 hu p1 a0)
   let p3:=fun hu=>k118 p2 hu
   let p4:=fun hu=>k96 hu p0
   let p5:=nn (fun hu=>k5 a5 p4 hu)
   let p6:=fun hu=>k94 p5 hu
   k24 p3 a1 p6
  have k526:c 18 = 0 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k522 hu a0 a1)
   let p1:=fun hu=>k90 hu p0
   let p2:=fun hu=>k88 hu a1
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k83 p3 hu
   let p5:=fun hu=>k519 hu a0 a1
   let p6:=fun hu=>k346 hu a1
   let p7:=nn (fun hu=>k62 hu p5 p6)
   let p8:=fun hu=>k257 hu p7
   let p9:=fun hu=>k77 p0 hu
   let p10:=fun hu=>k448 hu p5 p9
   let p11:=nn (fun hu=>k38 p8 hu p10)
   let p12:=fun hu=>k190 hu p11
   let p13:=nn (fun hu=>k435 p0 p2 hu)
   let p14:=fun hu=>k280 hu p13
   let p15:=fun hu=>k231 a0 hu
   let p16:=fun hu=>k98 hu a0
   let p17:=nn (fun hu=>k525 hu p12 p4 p14 p15 p16)
   let p18:=fun hu=>k129 p17 hu
   let p19:=nn (fun hu=>k57 p4 hu p18)
   let p20:=fun hu=>k167 hu p19
   let p21:=fun hu=>k171 hu a1
   let p22:=nn (fun hu=>k18 hu p20 p21)
   let p23:=fun hu=>k120 p17 hu
   let p24:=nn (fun hu=>k449 p5 p16 p23 p9 hu)
   let p25:=fun hu=>k306 hu p24
   let p26:=fun hu=>k126 p17 hu
   let p27:=nn (fun hu=>k48 hu p25 p26)
   k163 p22 p27
  have k527:c 9 = 0 → c 4 = 2 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=fun hu=>k126 a1 hu
   let p2:=nn (fun hu=>k48 p0 hu p1)
   let p3:=fun hu=>k306 p2 hu
   let p4:=fun hu=>k133 hu a0
   let p5:=nn (fun hu=>k513 a1 p3 hu p4 a2)
   let p6:=fun hu=>k348 hu p5
   let p7:=fun hu=>k120 a1 hu
   let p8:=fun hu=>k77 p5 hu
   let p9:=nn (fun hu=>k449 p6 hu p7 p8 p3)
   let p10:=fun hu=>k346 hu a2
   let p11:=nn (fun hu=>k62 hu p6 p10)
   k101 p9 p11
  have k528:c 40 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k61 hu a0 a1)
   k496 p0 a0
  have k529:c 22 = 2 → c 25 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k256 a0 hu
   let p1:=nn (fun hu=>k40 hu a1 p0)
   let p2:=fun hu=>k265 p1 hu
   let p3:=fun hu=>k365 hu
   let p4:=fun hu=>k114 hu a0
   let p5:=nn (fun hu=>k9 p3 hu p4)
   let p6:=fun hu=>k116 p5 hu
   let p7:=fun hu=>k509 hu
   k79 p2 p6 p7
  have k530:c 23 = 1 → c 54 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a2)
   let p2:=fun hu=>k347 p1 hu
   let p3:=fun hu=>k366 hu
   let p4:=fun hu=>k149 hu a0
   let p5:=nn (fun hu=>k16 p3 p4 hu)
   let p6:=fun hu=>k153 p5 hu
   k76 p2 a1 p6
  have k531:c 4 = 2 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k527 hu a0 a1
   let p1:=fun hu=>k171 hu a1
   let p2:=nn (fun hu=>k18 p0 hu p1)
   let p3:=fun hu=>k164 p2 hu
   let p4:=fun hu=>k126 a0 hu
   let p5:=nn (fun hu=>k48 hu p3 p4)
   let p6:=fun hu=>k144 hu p5
   let p7:=fun hu=>k305 p5 hu
   let p8:=fun hu=>k120 a0 hu
   let p9:=fun hu=>k167 p2 hu
   let p10:=fun hu=>k129 a0 hu
   let p11:=nn (fun hu=>k57 hu p9 p10)
   let p12:=fun hu=>k83 hu p11
   let p13:=fun hu=>k88 hu a1
   let p14:=nn (fun hu=>k2 p12 hu p13)
   let p15:=fun hu=>k90 p14 hu
   let p16:=fun hu=>k346 hu a1
   let p17:=fun hu=>k530 hu p15 p16
   let p18:=fun hu=>k510 hu p8 p17
   let p19:=nn (fun hu=>k65 p7 p18 hu)
   let p20:=fun hu=>k340 hu p19
   let p21:=nn (fun hu=>k528 hu p20)
   let p22:=fun hu=>k147 hu p21
   let p23:=nn (fun hu=>k14 p6 p22 hu)
   let p24:=fun hu=>k369 hu
   let p25:=nn (fun hu=>k512 p2 p4 p18 hu)
   let p26:=fun hu=>k139 p25 hu
   let p27:=fun hu=>k526 hu a1
   let p28:=fun hu=>k236 hu a1
   let p29:=nn (fun hu=>k32 p27 hu p28)
   let p30:=fun hu=>k232 p29 hu
   let p31:=fun hu=>k529 hu p30
   let p32:=nn (fun hu=>k37 p26 hu p31)
   let p33:=fun hu=>k251 hu p32
   let p34:=nn (fun hu=>k36 p24 p33 hu)
   k143 p23 p34
  have k532:c 45 = 2 → c 6 ≠ 2 → c 45 ≠ 1 → c 54 ≠ 1 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k88 hu a4
   let p1:=fun hu=>k515 hu a3 p0
   let p2:=fun hu=>k517 hu p1
   let p3:=fun hu=>k307 hu a0
   let p4:=fun hu=>k340 hu a0
   let p5:=nn (fun hu=>k528 hu p4)
   let p6:=fun hu=>k147 hu p5
   let p7:=nn (fun hu=>k14 hu p6 a1)
   let p8:=fun hu=>k130 hu p7
   let p9:=fun hu=>k382 hu p3 p8 p6
   let p10:=fun hu=>k171 hu a4
   let p11:=nn (fun hu=>k18 hu p9 p10)
   let p12:=fun hu=>k166 p11 hu
   let p13:=fun hu=>k514 hu p12 a3 p0
   let p14:=nn (fun hu=>k44 p2 hu p13)
   let p15:=fun hu=>k286 p14 hu
   let p16:=fun hu=>k509 hu
   let p17:=nn (fun hu=>k79 hu p15 p16)
   let p18:=fun hu=>k265 hu p17
   let p19:=fun hu=>k526 hu a4
   let p20:=fun hu=>k236 hu a4
   let p21:=nn (fun hu=>k32 p19 hu p20)
   let p22:=fun hu=>k232 p21 hu
   let p23:=fun hu=>k144 p7 hu
   let p24:=nn (fun hu=>k48 p23 hu p3)
   let p25:=fun hu=>k125 hu p24
   let p26:=fun hu=>k531 hu a4
   let p27:=nn (fun hu=>k10 hu p25 p26)
   let p28:=fun hu=>k121 p27 hu
   let p29:=fun hu=>k229 hu p14
   let p30:=nn (fun hu=>k30 p28 p29 hu)
   let p31:=fun hu=>k227 p30 hu
   k40 p18 p22 p31
  have k533:c 4 = 0 → c 54 ≠ 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k88 hu a2
   let p1:=fun hu=>k515 hu a1 p0
   let p2:=fun hu=>k517 hu p1
   let p3:=fun hu=>k127 a0 hu
   let p4:=fun hu=>k514 hu p3 a1 p0
   let p5:=nn (fun hu=>k44 p2 hu p4)
   let p6:=fun hu=>k286 p5 hu
   let p7:=fun hu=>k509 hu
   let p8:=nn (fun hu=>k79 hu p6 p7)
   let p9:=fun hu=>k265 hu p8
   let p10:=fun hu=>k526 hu a2
   let p11:=fun hu=>k236 hu a2
   let p12:=nn (fun hu=>k32 p10 hu p11)
   let p13:=fun hu=>k232 p12 hu
   let p14:=fun hu=>k121 a0 hu
   let p15:=fun hu=>k229 hu p5
   let p16:=nn (fun hu=>k30 p14 p15 hu)
   let p17:=fun hu=>k227 p16 hu
   k40 p9 p13 p17
  have k534:c 6 = 2 → c 18 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k137 hu a1
   let p1:=fun hu=>k132 hu a0
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k139 p2 hu
   let p4:=fun hu=>k369 hu
   let p5:=fun hu=>k143 a0 hu
   let p6:=nn (fun hu=>k36 p4 hu p5)
   let p7:=fun hu=>k251 p6 hu
   let p8:=fun hu=>k232 a1 hu
   let p9:=fun hu=>k529 hu p8
   k37 p3 p7 p9
  have k535:c 54 ≠ 1 → c 12 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k533 hu a0 a2
   let p1:=fun hu=>k531 hu a2
   let p2:=nn (fun hu=>k10 p0 hu p1)
   let p3:=fun hu=>k119 p2 hu
   let p4:=nn (fun hu=>k24 hu p3 a1)
   let p5:=fun hu=>k192 p4 hu
   let p6:=fun hu=>k346 hu a2
   let p7:=fun hu=>k530 hu a0 p6
   let p8:=fun hu=>k510 hu a1 p7
   let p9:=fun hu=>k526 hu a2
   let p10:=fun hu=>k236 hu a2
   let p11:=nn (fun hu=>k32 p9 hu p10)
   let p12:=fun hu=>k534 hu p11
   let p13:=fun hu=>k532 hu p12 p8 a0 a2
   k65 p5 p8 p13
  have k536:c 12 ≠ 2 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k535 hu a0 a1)
   let p1:=fun hu=>k348 hu p0
   let p2:=fun hu=>k346 hu a1
   let p3:=nn (fun hu=>k62 hu p1 p2)
   let p4:=fun hu=>k101 hu p3
   let p5:=fun hu=>k77 p0 hu
   let p6:=nn (fun hu=>k449 p1 p4 a0 p5 hu)
   let p7:=nn (fun hu=>k510 p6 a0 hu)
   let p8:=fun hu=>k190 hu p7
   let p9:=nn (fun hu=>k24 hu p8 a0)
   let p10:=fun hu=>k118 hu p9
   let p11:=fun hu=>k531 hu a1
   let p12:=nn (fun hu=>k10 p10 hu p11)
   let p13:=fun hu=>k90 hu p0
   let p14:=fun hu=>k88 hu a1
   let p15:=nn (fun hu=>k2 hu p13 p14)
   let p16:=fun hu=>k83 p15 hu
   let p17:=nn (fun hu=>k435 p0 p14 hu)
   let p18:=fun hu=>k280 hu p17
   let p19:=nn (fun hu=>k525 p11 p8 p16 p18 hu p4)
   let p20:=fun hu=>k225 hu p19
   let p21:=fun hu=>k526 hu a1
   let p22:=fun hu=>k236 hu a1
   let p23:=nn (fun hu=>k32 p21 hu p22)
   let p24:=fun hu=>k99 hu p23
   let p25:=nn (fun hu=>k5 p4 p24 hu)
   let p26:=fun hu=>k97 p25 hu
   let p27:=nn (fun hu=>k30 p20 hu p26)
   k122 p12 p27
  have k537:c 51 = 2 → False :=fun a0=>
   let p0:=fun hu=>k526 hu a0
   let p1:=fun hu=>k236 hu a0
   let p2:=nn (fun hu=>k32 p0 hu p1)
   let p3:=fun hu=>k232 p2 hu
   let p4:=fun hu=>k99 hu p2
   let p5:=nn (fun hu=>k536 hu a0)
   let p6:=fun hu=>k94 hu p5
   let p7:=nn (fun hu=>k5 hu p4 p6)
   let p8:=fun hu=>k95 p7 hu
   let p9:=fun hu=>k101 p7 hu
   let p10:=fun hu=>k346 hu a0
   let p11:=nn (fun hu=>k62 p9 hu p10)
   let p12:=fun hu=>k348 p11 hu
   let p13:=fun hu=>k533 hu p12 a0
   let p14:=fun hu=>k531 hu a0
   let p15:=nn (fun hu=>k10 p13 hu p14)
   let p16:=fun hu=>k122 p15 hu
   let p17:=nn (fun hu=>k30 p8 p16 hu)
   let p18:=fun hu=>k227 p17 hu
   let p19:=nn (fun hu=>k40 hu p3 p18)
   let p20:=fun hu=>k265 p19 hu
   let p21:=fun hu=>k88 hu a0
   let p22:=fun hu=>k515 hu p12 p21
   let p23:=fun hu=>k517 hu p22
   let p24:=fun hu=>k230 p17 hu
   let p25:=nn (fun hu=>k44 p23 hu p24)
   let p26:=fun hu=>k286 p25 hu
   let p27:=fun hu=>k509 hu
   k79 p20 p26 p27
  have k538:c 36 = 2 → c 28 ≠ 2 → c 25 ≠ 2 → c 9 ≠ 0 → c 6 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k369 hu
   let p1:=fun hu=>k168 hu a0
   let p2:=nn (fun hu=>k18 a3 hu p1)
   let p3:=fun hu=>k134 hu p2
   let p4:=fun hu=>k537 hu
   let p5:=fun hu=>k85 hu a0
   let p6:=fun hu=>k515 hu a5 p5
   let p7:=fun hu=>k517 hu p6
   let p8:=nn (fun hu=>k44 p7 hu a1)
   let p9:=fun hu=>k286 p8 hu
   let p10:=fun hu=>k509 hu
   let p11:=nn (fun hu=>k79 hu p9 p10)
   let p12:=fun hu=>k265 hu p11
   let p13:=nn (fun hu=>k40 p12 hu a2)
   let p14:=fun hu=>k232 hu p13
   let p15:=fun hu=>k504 hu a3 p4 p14
   let p16:=nn (fun hu=>k12 hu p3 p15)
   let p17:=fun hu=>k130 p16 hu
   let p18:=nn (fun hu=>k14 p17 hu a4)
   let p19:=fun hu=>k142 p18 hu
   let p20:=fun hu=>k139 p16 hu
   let p21:=fun hu=>k255 hu p13
   let p22:=nn (fun hu=>k37 p20 p21 hu)
   let p23:=fun hu=>k252 hu p22
   k36 p0 p19 p23
  have k539:c 5 = 0 → c 22 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k369 hu
   let p1:=fun hu=>k130 a0 hu
   let p2:=nn (fun hu=>k14 p1 hu a2)
   let p3:=fun hu=>k142 p2 hu
   let p4:=fun hu=>k139 a0 hu
   let p5:=nn (fun hu=>k37 p4 a1 hu)
   let p6:=fun hu=>k252 hu p5
   k36 p0 p3 p6
  have k540:c 9 ≠ 0 → c 9 ≠ 2 → c 18 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k18 a0 hu a1)
   let p1:=fun hu=>k134 hu p0
   let p2:=nn (fun hu=>k12 a3 p1 hu)
   let p3:=fun hu=>k537 hu
   k504 p2 a0 p3 a2
  have k541:c 9 = 0 → c 25 = 1 → c 12 ≠ 0 → c 4 = 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=fun hu=>k128 a3 hu
   let p2:=nn (fun hu=>k57 p0 p1 hu)
   let p3:=fun hu=>k85 hu p2
   let p4:=fun hu=>k169 a0 hu
   let p5:=fun hu=>k537 hu
   let p6:=nn (fun hu=>k72 p4 hu p5)
   let p7:=fun hu=>k87 hu p6
   let p8:=fun hu=>k122 a3 hu
   let p9:=fun hu=>k41 hu a1
   let p10:=nn (fun hu=>k524 p8 a4 p0 hu p9)
   let p11:=fun hu=>k280 p10 hu
   let p12:=nn (fun hu=>k440 p3 p7 hu p11)
   let p13:=fun hu=>k380 hu a2 p12
   let p14:=fun hu=>k376 hu p8 a4 a2
   let p15:=nn (fun hu=>k5 hu p13 p14)
   let p16:=fun hu=>k349 hu p12
   let p17:=nn (fun hu=>k399 p6 hu p13 p16)
   k98 p15 p17
  have k542:c 25 = 1 → c 5 ≠ 0 → c 12 ≠ 0 → c 4 = 1 → c 4 ≠ 2 → c 45 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k541 hu a0 a2 a3 a4
   let p1:=fun hu=>k537 hu
   let p2:=fun hu=>k232 hu a0
   let p3:=fun hu=>k504 hu p0 p1 p2
   let p4:=nn (fun hu=>k12 a1 hu p3)
   let p5:=fun hu=>k131 p4 hu
   let p6:=fun hu=>k339 hu a5
   let p7:=nn (fun hu=>k528 p6 hu)
   let p8:=fun hu=>k148 hu p7
   let p9:=nn (fun hu=>k14 hu p5 p8)
   let p10:=fun hu=>k125 a3 hu
   let p11:=nn (fun hu=>k540 p0 hu p2 a1)
   let p12:=fun hu=>k165 p11 hu
   let p13:=nn (fun hu=>k48 hu p10 p12)
   k144 p9 p13
  have k543:c 25 = 2 → c 5 ≠ 0 → c 12 = 2 → c 4 = 1 → c 45 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k128 a3 hu
   let p1:=fun hu=>k122 a3 hu
   let p2:=fun hu=>k227 hu a0
   let p3:=nn (fun hu=>k30 hu p1 p2)
   let p4:=fun hu=>k95 hu p3
   let p5:=fun hu=>k94 hu a2
   let p6:=nn (fun hu=>k5 p4 hu p5)
   let p7:=fun hu=>k25 hu a2
   let p8:=fun hu=>k380 p6 p7 hu
   let p9:=nn (fun hu=>k76 hu a5 p8)
   let p10:=fun hu=>k89 hu p9
   let p11:=fun hu=>k99 p6 hu
   let p12:=fun hu=>k233 hu a0
   let p13:=nn (fun hu=>k32 hu p11 p12)
   let p14:=fun hu=>k234 p13 hu
   let p15:=fun hu=>k537 hu
   let p16:=nn (fun hu=>k72 p14 hu p15)
   let p17:=fun hu=>k87 hu p16
   let p18:=nn (fun hu=>k2 p10 p17 hu)
   let p19:=fun hu=>k85 p18 hu
   let p20:=nn (fun hu=>k57 hu p0 p19)
   let p21:=fun hu=>k166 hu p20
   let p22:=fun hu=>k504 hu p21 p15 p11
   let p23:=nn (fun hu=>k12 a1 hu p22)
   let p24:=fun hu=>k131 p23 hu
   let p25:=fun hu=>k339 hu a4
   let p26:=nn (fun hu=>k528 p25 hu)
   let p27:=fun hu=>k148 hu p26
   let p28:=nn (fun hu=>k14 hu p24 p27)
   let p29:=fun hu=>k125 a3 hu
   let p30:=nn (fun hu=>k540 p21 hu p11 a1)
   let p31:=fun hu=>k165 p30 hu
   let p32:=nn (fun hu=>k48 hu p29 p31)
   k144 p28 p32
  have k544:c 28 = 0 → c 36 ≠ 1 → c 54 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k517 a0 hu)
   let p1:=fun hu=>k282 a0 hu
   let p2:=nn (fun hu=>k57 p1 a1 hu)
   let p3:=fun hu=>k85 hu p2
   k515 p0 a2 p3
  have k545:c 5 ≠ 0 → c 25 ≠ 0 → c 12 = 2 → c 4 = 1 → c 4 ≠ 2 → c 45 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k25 hu a2
   let p1:=fun hu=>k542 hu a0 p0 a3 a4 a5
   let p2:=fun hu=>k543 hu a0 a2 a3 a5 a6
   k40 a1 p1 p2
  have k546:c 25 = 2 → c 18 ≠ 0 → c 1 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k227 hu a0
   let p1:=nn (fun hu=>k30 hu a3 p0)
   let p2:=fun hu=>k95 hu p1
   let p3:=fun hu=>k233 hu a0
   let p4:=nn (fun hu=>k32 a1 hu p3)
   let p5:=fun hu=>k99 hu p4
   k5 p2 p5 a2
  have k547:c 25 = 0 → c 28 ≠ 0 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=fun hu=>k509 hu
   let p2:=nn (fun hu=>k79 p0 hu p1)
   let p3:=fun hu=>k286 hu p2
   let p4:=fun hu=>k225 hu a0
   let p5:=nn (fun hu=>k30 p4 a2 hu)
   let p6:=fun hu=>k230 p5 hu
   k44 a1 p3 p6
  have k548:c 12 = 2 → c 4 = 1 → c 4 ≠ 2 → c 45 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k128 a1 hu
   let p1:=fun hu=>k544 hu p0 a4
   let p2:=fun hu=>k122 a1 hu
   let p3:=fun hu=>k547 hu p1 p2
   let p4:=nn (fun hu=>k545 hu p3 a0 a1 a2 a3 a4)
   let p5:=fun hu=>k339 hu a3
   let p6:=nn (fun hu=>k528 p5 hu)
   let p7:=fun hu=>k148 hu p6
   let p8:=nn (fun hu=>k539 p4 hu p7)
   let p9:=fun hu=>k136 p4 hu
   let p10:=fun hu=>k94 hu a0
   let p11:=fun hu=>k546 hu p9 p10 p2
   let p12:=nn (fun hu=>k40 p3 hu p11)
   k255 p8 p12
  have k549:c 9 = 0 → c 0 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=fun hu=>k537 hu
   let p2:=nn (fun hu=>k72 p0 hu p1)
   let p3:=fun hu=>k87 hu p2
   let p4:=fun hu=>k166 a0 hu
   let p5:=nn (fun hu=>k57 p4 a2 hu)
   let p6:=fun hu=>k85 hu p5
   k2 a1 p3 p6
  have k550:c 5 ≠ 0 → c 9 ≠ 0 → c 18 ≠ 1 → c 45 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 hu a3
   let p1:=nn (fun hu=>k540 a1 hu a2 a0)
   let p2:=fun hu=>k165 p1 hu
   let p3:=nn (fun hu=>k48 hu p0 p2)
   let p4:=fun hu=>k144 hu p3
   let p5:=fun hu=>k135 hu p1
   let p6:=nn (fun hu=>k12 a0 hu p5)
   let p7:=fun hu=>k131 p6 hu
   let p8:=fun hu=>k339 hu a3
   let p9:=nn (fun hu=>k528 p8 hu)
   let p10:=fun hu=>k148 hu p9
   k14 p4 p7 p10
  have k551:c 4 = 1 → c 4 ≠ 2 → c 45 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k548 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k510 a2 p0 hu)
   let p2:=nn (fun hu=>k530 p1 a3 hu)
   let p3:=fun hu=>k349 p2 hu
   let p4:=nn (fun hu=>k76 hu a3 p3)
   let p5:=fun hu=>k89 hu p4
   let p6:=fun hu=>k128 a0 hu
   let p7:=fun hu=>k549 hu p5 p6
   let p8:=fun hu=>k119 a0 hu
   let p9:=nn (fun hu=>k24 hu p8 p0)
   let p10:=fun hu=>k92 hu p9
   let p11:=fun hu=>k103 hu p2
   let p12:=nn (fun hu=>k5 p10 hu p11)
   let p13:=fun hu=>k99 p12 hu
   let p14:=nn (fun hu=>k550 hu p7 p13 a2)
   let p15:=fun hu=>k339 hu a2
   let p16:=nn (fun hu=>k528 p15 hu)
   let p17:=fun hu=>k148 hu p16
   let p18:=nn (fun hu=>k539 p14 hu p17)
   let p19:=fun hu=>k544 hu p6 a3
   let p20:=fun hu=>k122 a0 hu
   let p21:=fun hu=>k547 hu p19 p20
   let p22:=fun hu=>k136 p14 hu
   let p23:=fun hu=>k546 hu p22 p11 p20
   let p24:=nn (fun hu=>k40 p21 hu p23)
   k255 p18 p24
  have k552:c 36 ≠ 1 → c 4 = 0 → c 4 ≠ 2 → c 6 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k127 a1 hu
   let p1:=nn (fun hu=>k57 p0 a0 hu)
   let p2:=fun hu=>k85 hu p1
   let p3:=fun hu=>k284 hu p1
   let p4:=fun hu=>k121 a1 hu
   let p5:=fun hu=>k544 hu a0 a4
   let p6:=nn (fun hu=>k44 p5 hu p3)
   let p7:=fun hu=>k229 hu p6
   let p8:=nn (fun hu=>k30 p4 p7 hu)
   let p9:=fun hu=>k227 p8 hu
   let p10:=nn (fun hu=>k538 p1 p3 p9 hu a3 a4)
   let p11:=nn (fun hu=>k549 p10 hu a0)
   let p12:=fun hu=>k3 p11 hu
   let p13:=fun hu=>k19 p10 hu
   let p14:=fun hu=>k533 a1 a4 hu
   let p15:=fun hu=>k396 a1 p13 a2 p7 p14 hu
   let p16:=fun hu=>k515 hu a4 p2
   k440 p2 p12 p15 p16
  have k553:c 0 ≠ 2 → c 28 ≠ 1 → c 36 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k515 hu a3 a0
   let p1:=fun hu=>k517 hu p0
   let p2:=fun hu=>k514 hu a2 a3 a0
   k44 p1 a1 p2
  have k554:c 17 = 1 → c 18 ≠ 1 → c 5 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k226 a0 hu
   let p1:=fun hu=>k96 hu a0
   let p2:=nn (fun hu=>k5 hu p1 a3)
   let p3:=fun hu=>k98 p2 hu
   let p4:=nn (fun hu=>k32 p3 a1 hu)
   let p5:=fun hu=>k233 p4 hu
   let p6:=nn (fun hu=>k40 hu p0 p5)
   let p7:=fun hu=>k254 hu p6
   let p8:=fun hu=>k138 hu p4
   let p9:=nn (fun hu=>k12 a2 hu p8)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k529 hu p0
   k37 p7 p10 p11
  have k555:c 4 ≠ 2 → c 45 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k551 hu a0 a1 a2
   let p1:=nn (fun hu=>k10 hu p0 a0)
   let p2:=fun hu=>k339 hu a1
   let p3:=nn (fun hu=>k528 p2 hu)
   let p4:=fun hu=>k148 hu p3
   let p5:=nn (fun hu=>k552 hu p1 a0 p4 a2)
   let p6:=fun hu=>k167 hu p5
   let p7:=fun hu=>k124 p1 hu
   let p8:=fun hu=>k306 hu a1
   let p9:=nn (fun hu=>k48 p7 p8 hu)
   let p10:=fun hu=>k165 hu p9
   let p11:=nn (fun hu=>k18 hu p6 p10)
   let p12:=fun hu=>k133 hu p11
   let p13:=fun hu=>k169 p11 hu
   let p14:=fun hu=>k537 hu
   let p15:=nn (fun hu=>k72 p13 hu p14)
   let p16:=fun hu=>k235 hu p15
   let p17:=fun hu=>k118 p1 hu
   let p18:=fun hu=>k193 hu a1
   let p19:=nn (fun hu=>k24 p17 p18 hu)
   let p20:=fun hu=>k94 hu p19
   let p21:=fun hu=>k554 hu p16 p12 p20
   let p22:=fun hu=>k127 p1 hu
   let p23:=fun hu=>k283 hu p5
   let p24:=nn (fun hu=>k524 p21 a0 p22 p23 hu)
   let p25:=fun hu=>k254 hu p24
   let p26:=fun hu=>k41 p24 hu
   let p27:=fun hu=>k529 hu p26
   let p28:=nn (fun hu=>k37 p25 hu p27)
   let p29:=fun hu=>k140 hu p28
   let p30:=fun hu=>k231 hu p24
   let p31:=nn (fun hu=>k32 p30 p16 hu)
   let p32:=fun hu=>k138 hu p31
   k12 p12 p29 p32
  have k556:c 45 = 1 → c 54 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k555 hu a0 a1)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k48 hu p0 p2)
   let p4:=fun hu=>k163 hu p3
   let p5:=fun hu=>k193 hu a0
   let p6:=fun hu=>k120 p1 hu
   let p7:=nn (fun hu=>k24 hu p5 p6)
   let p8:=fun hu=>k92 hu p7
   let p9:=nn (fun hu=>k510 a0 p6 hu)
   let p10:=nn (fun hu=>k530 p9 a1 hu)
   let p11:=fun hu=>k103 hu p10
   let p12:=nn (fun hu=>k5 p8 hu p11)
   let p13:=fun hu=>k99 p12 hu
   let p14:=nn (fun hu=>k550 hu p4 p13 a0)
   let p15:=fun hu=>k339 hu a0
   let p16:=nn (fun hu=>k528 p15 hu)
   let p17:=fun hu=>k148 hu p16
   let p18:=nn (fun hu=>k539 p14 hu p17)
   let p19:=fun hu=>k96 p12 hu
   let p20:=fun hu=>k123 p1 hu
   let p21:=nn (fun hu=>k30 hu p19 p20)
   let p22:=fun hu=>k225 p21 hu
   let p23:=fun hu=>k136 p14 hu
   let p24:=fun hu=>k546 hu p23 p11 p19
   let p25:=nn (fun hu=>k40 p22 hu p24)
   k255 p18 p25
  have k557:c 6 = 1 → c 31 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k145 a0 hu
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k305 p1 hu
   let p3:=fun hu=>k147 a0 hu
   let p4:=nn (fun hu=>k528 p3 hu)
   let p5:=fun hu=>k340 p4 hu
   k65 p2 a2 p5
  have k558:c 36 ≠ 0 → c 0 ≠ 2 → c 54 ≠ 1 → c 4 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k511 a0 hu a3 a2 a1)
   k514 p0 a0 a2 a1
  have k559:c 42 ≠ 1 → c 1 ≠ 0 → c 4 = 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 a2 hu
   let p1:=fun hu=>k556 hu a3
   let p2:=nn (fun hu=>k449 a0 a1 p0 hu p1)
   let p3:=fun hu=>k91 hu p2
   let p4:=nn (fun hu=>k558 hu p3 a3 a2)
   let p5:=fun hu=>k83 hu p4
   let p6:=nn (fun hu=>k2 p5 hu p3)
   let p7:=fun hu=>k349 hu p2
   let p8:=nn (fun hu=>k62 hu a0 p7)
   let p9:=fun hu=>k344 p8 hu
   let p10:=fun hu=>k531 a2 hu
   let p11:=nn (fun hu=>k72 p9 hu p10)
   k87 p6 p11
  have k560:c 4 = 2 → c 17 ≠ 1 → c 9 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=fun hu=>k556 hu a3
   let p2:=fun hu=>k557 hu p0 p1
   let p3:=fun hu=>k123 a0 hu
   let p4:=nn (fun hu=>k30 hu a1 p3)
   let p5:=fun hu=>k95 hu p4
   let p6:=nn (fun hu=>k559 hu p5 a0 a3)
   let p7:=fun hu=>k345 p6 hu
   let p8:=fun hu=>k531 a0 hu
   let p9:=nn (fun hu=>k72 hu p7 p8)
   let p10:=fun hu=>k234 hu p9
   let p11:=fun hu=>k102 hu p6
   let p12:=nn (fun hu=>k5 p5 p11 hu)
   let p13:=fun hu=>k100 p12 hu
   let p14:=nn (fun hu=>k32 p10 hu p13)
   let p15:=fun hu=>k534 hu p14
   let p16:=nn (fun hu=>k14 hu p2 p15)
   let p17:=fun hu=>k130 hu p16
   let p18:=fun hu=>k137 hu p14
   let p19:=nn (fun hu=>k12 p17 p18 hu)
   let p20:=fun hu=>k382 hu p0 p17 p2
   let p21:=nn (fun hu=>k18 a2 p20 hu)
   k135 p19 p21
  have k561:c 1 ≠ 0 → c 1 ≠ 1 → c 4 ≠ 2 → c 17 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k5 a0 a1 hu)
   let p1:=nn (fun hu=>k376 p0 a3 a2 hu)
   let p2:=nn (fun hu=>k444 p1 hu a4)
   let p3:=fun hu=>k118 hu p1
   let p4:=nn (fun hu=>k10 p3 hu a2)
   let p5:=nn (fun hu=>k516 a3 hu a2 a4 p0)
   let p6:=fun hu=>k144 hu p5
   let p7:=fun hu=>k49 p5 hu
   let p8:=fun hu=>k557 hu p7 a4
   let p9:=nn (fun hu=>k14 p6 p8 hu)
   let p10:=fun hu=>k534 p9 hu
   let p11:=fun hu=>k100 p0 hu
   let p12:=nn (fun hu=>k32 hu p10 p11)
   let p13:=fun hu=>k136 hu p12
   let p14:=fun hu=>k382 hu p7 p13 p8
   let p15:=fun hu=>k94 p0 hu
   let p16:=fun hu=>k536 p15 hu
   let p17:=fun hu=>k395 p4 p10 p14 a2 a3 p16 a4 hu
   let p18:=nn (fun hu=>k448 p2 hu p17)
   let p19:=fun hu=>k234 p12 hu
   let p20:=nn (fun hu=>k72 p19 hu p16)
   k345 p18 p20
  have k562:c 31 ≠ 2 → c 6 ≠ 2 → c 31 ≠ 0 → c 17 ≠ 1 → c 9 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k560 hu a3 a4 a5
   let p1:=nn (fun hu=>k48 a2 hu a0)
   let p2:=fun hu=>k125 hu p1
   let p3:=nn (fun hu=>k10 hu p2 p0)
   let p4:=fun hu=>k127 p3 hu
   let p5:=nn (fun hu=>k552 hu p3 p0 a1 a5)
   let p6:=fun hu=>k283 hu p5
   let p7:=nn (fun hu=>k524 a3 p0 p4 p6 hu)
   let p8:=fun hu=>k254 hu p7
   let p9:=fun hu=>k145 hu p1
   let p10:=nn (fun hu=>k14 hu p9 a1)
   let p11:=fun hu=>k130 hu p10
   let p12:=fun hu=>k164 hu p1
   let p13:=nn (fun hu=>k18 a4 p12 hu)
   let p14:=fun hu=>k135 hu p13
   let p15:=nn (fun hu=>k12 p11 hu p14)
   let p16:=fun hu=>k140 p15 hu
   let p17:=fun hu=>k41 p7 hu
   let p18:=fun hu=>k529 hu p17
   k37 p8 p16 p18
  have k563:c 6 ≠ 2 → c 1 = 0 → c 17 ≠ 1 → c 9 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k92 a1 hu
   let p1:=fun hu=>k560 hu a2 a3 a4
   let p2:=fun hu=>k556 hu a4
   let p3:=fun hu=>k439 hu p0 p1 p2
   let p4:=nn (fun hu=>k562 hu a0 p3 a2 a3 a4)
   let p5:=fun hu=>k165 hu p4
   let p6:=nn (fun hu=>k18 a3 hu p5)
   let p7:=fun hu=>k167 p6 hu
   let p8:=fun hu=>k544 hu p7 a4
   let p9:=fun hu=>k547 hu p8 a2
   let p10:=fun hu=>k98 a1 hu
   let p11:=fun hu=>k6 a1 hu
   let p12:=fun hu=>k546 hu p10 p11 a2
   let p13:=nn (fun hu=>k40 p9 hu p12)
   let p14:=fun hu=>k232 hu p13
   let p15:=fun hu=>k255 hu p13
   let p16:=fun hu=>k539 hu p15 a0
   k540 a3 p5 p14 p16
  have k564:c 1 = 0 → c 17 ≠ 1 → c 9 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k560 hu a1 a2 a3
   let p1:=fun hu=>k92 a0 hu
   let p2:=fun hu=>k556 hu a3
   let p3:=fun hu=>k439 hu p1 p0 p2
   let p4:=nn (fun hu=>k563 hu a0 a1 a2 a3)
   let p5:=fun hu=>k146 p4 hu
   let p6:=nn (fun hu=>k48 p3 hu p5)
   let p7:=fun hu=>k125 hu p6
   let p8:=nn (fun hu=>k10 hu p7 p0)
   let p9:=fun hu=>k127 p8 hu
   let p10:=fun hu=>k164 hu p6
   let p11:=nn (fun hu=>k18 a2 p10 hu)
   let p12:=fun hu=>k168 p11 hu
   let p13:=nn (fun hu=>k57 p9 hu p12)
   let p14:=fun hu=>k283 hu p13
   let p15:=nn (fun hu=>k524 a1 p0 p9 p14 hu)
   let p16:=fun hu=>k254 hu p15
   let p17:=fun hu=>k369 hu
   let p18:=fun hu=>k143 p4 hu
   let p19:=nn (fun hu=>k36 p17 hu p18)
   let p20:=fun hu=>k251 p19 hu
   let p21:=fun hu=>k41 p15 hu
   let p22:=fun hu=>k529 hu p21
   k37 p16 p20 p22
  have k565:c 25 = 0 → c 22 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k254 hu a0
   let p1:=fun hu=>k41 a0 hu
   let p2:=fun hu=>k529 hu p1
   k37 p0 a1 p2
  have k566:c 31 = 0 → c 9 ≠ 1 → c 18 ≠ 1 → c 1 ≠ 2 → c 4 ≠ 2 → c 17 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k124 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a4)
   let p2:=fun hu=>k537 hu
   let p3:=nn (fun hu=>k452 a6 a0 a3 a4 hu)
   k395 p1 a2 a1 a4 a5 p2 a6 p3
  have k567:c 9 ≠ 1 → c 6 = 2 → c 18 ≠ 1 → c 1 ≠ 2 → c 4 ≠ 2 → c 17 ≠ 1 → c 9 ≠ 0 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k566 hu a0 a2 a3 a4 a5 a7
   let p1:=fun hu=>k146 a1 hu
   let p2:=nn (fun hu=>k48 p0 hu p1)
   let p3:=fun hu=>k125 hu p2
   let p4:=nn (fun hu=>k10 hu p3 a4)
   let p5:=fun hu=>k127 p4 hu
   let p6:=fun hu=>k369 hu
   let p7:=fun hu=>k143 a1 hu
   let p8:=nn (fun hu=>k36 p6 hu p7)
   let p9:=fun hu=>k251 p8 hu
   let p10:=fun hu=>k565 hu p9
   let p11:=nn (fun hu=>k524 a5 a4 p5 hu p10)
   let p12:=nn (fun hu=>k18 a6 a0 hu)
   let p13:=fun hu=>k168 p12 hu
   let p14:=nn (fun hu=>k57 p5 hu p13)
   k283 p11 p14
  have k568:c 6 = 2 → c 42 ≠ 1 → c 18 ≠ 1 → c 1 ≠ 2 → c 4 ≠ 2 → c 17 ≠ 1 → c 9 ≠ 0 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k567 hu a0 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k146 a0 hu
   let p2:=fun hu=>k15 hu a0
   let p3:=nn (fun hu=>k382 p0 p1 hu p2)
   let p4:=fun hu=>k136 p3 hu
   let p5:=fun hu=>k170 p0 hu
   let p6:=fun hu=>k537 hu
   let p7:=nn (fun hu=>k72 hu p5 p6)
   let p8:=fun hu=>k344 hu p7
   let p9:=fun hu=>k134 hu p0
   let p10:=fun hu=>k20 p0 hu
   let p11:=fun hu=>k148 a0 hu
   let p12:=nn (fun hu=>k528 hu p11)
   let p13:=fun hu=>k442 hu p8 p9 p10 a4 p12
   k32 p4 a2 p13
  have k569:c 9 = 1 → c 17 ≠ 1 → c 9 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k20 a0 hu
   let p1:=fun hu=>k564 hu a1 a2 a3
   let p2:=fun hu=>k560 hu a1 a2 a3
   let p3:=fun hu=>k556 hu a3
   let p4:=nn (fun hu=>k561 p1 hu p2 a1 p3)
   let p5:=fun hu=>k99 p4 hu
   let p6:=nn (fun hu=>k540 a2 p0 p5 hu)
   let p7:=fun hu=>k167 a0 hu
   let p8:=fun hu=>k544 hu p7 a3
   let p9:=fun hu=>k547 hu p8 a1
   let p10:=fun hu=>k170 a0 hu
   let p11:=fun hu=>k537 hu
   let p12:=nn (fun hu=>k72 hu p10 p11)
   let p13:=fun hu=>k234 hu p12
   let p14:=fun hu=>k7 p4 hu
   let p15:=fun hu=>k546 hu p13 p14 a1
   let p16:=nn (fun hu=>k40 p9 hu p15)
   let p17:=fun hu=>k255 hu p16
   let p18:=fun hu=>k102 p4 hu
   let p19:=fun hu=>k568 hu p18 p5 p14 p2 a1 a2 p3
   k539 p6 p17 p19
  have k570:c 17 ≠ 1 → c 9 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k569 hu a0 a1 a2
   let p1:=nn (fun hu=>k18 a1 p0 hu)
   let p2:=fun hu=>k165 p1 hu
   let p3:=fun hu=>k564 hu a0 a1 a2
   let p4:=fun hu=>k560 hu a0 a1 a2
   let p5:=fun hu=>k556 hu a2
   let p6:=nn (fun hu=>k561 p3 hu p4 a0 p5)
   let p7:=fun hu=>k99 p6 hu
   let p8:=fun hu=>k7 p6 hu
   let p9:=fun hu=>k567 p0 hu p7 p8 p4 a0 a1 p5
   let p10:=fun hu=>k566 hu p0 p7 p8 p4 a0 p5
   k562 p2 p9 p10 a0 a1 a2
  have k571:c 5 = 0 → c 6 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k369 hu
   let p1:=fun hu=>k139 a0 hu
   let p2:=nn (fun hu=>k37 p1 hu a2)
   let p3:=fun hu=>k251 hu p2
   let p4:=fun hu=>k130 a0 hu
   let p5:=nn (fun hu=>k14 p4 a1 hu)
   let p6:=fun hu=>k143 p5 hu
   k36 p0 p3 p6
  have k572:c 18 ≠ 1 → c 5 ≠ 0 → c 17 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k554 a2 a0 a1 hu)
   let p1:=fun hu=>k100 p0 hu
   let p2:=nn (fun hu=>k32 hu a0 p1)
   let p3:=fun hu=>k234 p2 hu
   let p4:=fun hu=>k537 hu
   let p5:=nn (fun hu=>k72 p3 hu p4)
   let p6:=fun hu=>k345 hu p5
   let p7:=fun hu=>k6 hu p0
   let p8:=fun hu=>k94 p0 hu
   let p9:=fun hu=>k556 hu a3
   let p10:=nn (fun hu=>k449 p6 p7 p8 hu p9)
   let p11:=fun hu=>k91 hu p10
   let p12:=fun hu=>k229 a2 hu
   let p13:=fun hu=>k122 hu a2
   let p14:=fun hu=>k559 p6 p7 hu a3
   let p15:=nn (fun hu=>k10 hu p13 p14)
   let p16:=fun hu=>k127 p15 hu
   k553 p11 p12 p16 a3
  have k573:c 9 = 2 → c 17 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=fun hu=>k556 hu a2
   let p2:=fun hu=>k557 hu p0 p1
   let p3:=fun hu=>k226 a1 hu
   let p4:=fun hu=>k529 hu p3
   let p5:=fun hu=>k571 hu p2 p4
   let p6:=fun hu=>k135 hu a0
   let p7:=nn (fun hu=>k12 p5 hu p6)
   let p8:=nn (fun hu=>k572 hu p5 a1 a2)
   k137 p7 p8
  have k574:c 9 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k570 hu a0 a1)
   let p1:=fun hu=>k573 hu p0 a1
   let p2:=nn (fun hu=>k18 a0 hu p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k544 hu p3 a1
   let p5:=fun hu=>k229 p0 hu
   let p6:=nn (fun hu=>k44 p4 p5 hu)
   let p7:=fun hu=>k284 p6 hu
   let p8:=nn (fun hu=>k57 hu p3 p7)
   let p9:=fun hu=>k127 hu p8
   let p10:=fun hu=>k122 hu p0
   let p11:=nn (fun hu=>k10 p9 p10 hu)
   let p12:=fun hu=>k126 p11 hu
   let p13:=fun hu=>k556 hu a1
   let p14:=nn (fun hu=>k512 p2 p12 p13 hu)
   let p15:=fun hu=>k557 hu p12 p13
   let p16:=fun hu=>k226 p0 hu
   let p17:=fun hu=>k529 hu p16
   k571 p14 p15 p17
  have k575:c 4 = 2 → c 54 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k574 hu a1)
   let p1:=fun hu=>k169 p0 hu
   let p2:=fun hu=>k531 a0 hu
   let p3:=nn (fun hu=>k72 p1 hu p2)
   let p4:=fun hu=>k345 hu p3
   let p5:=fun hu=>k120 a0 hu
   let p6:=fun hu=>k166 p0 hu
   let p7:=nn (fun hu=>k558 p6 hu a1 a0)
   let p8:=fun hu=>k91 p7 hu
   let p9:=fun hu=>k556 hu a1
   let p10:=nn (fun hu=>k449 p4 hu p5 p8 p9)
   let p11:=fun hu=>k235 hu p3
   let p12:=fun hu=>k133 hu p0
   let p13:=fun hu=>k572 p11 p12 hu a1
   let p14:=fun hu=>k123 a0 hu
   let p15:=nn (fun hu=>k30 hu p13 p14)
   k95 p10 p15
  have k576:c 25 = 0 → c 9 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k133 hu a1
   let p1:=nn (fun hu=>k565 a0 hu)
   let p2:=fun hu=>k140 hu p1
   let p3:=nn (fun hu=>k12 p0 p2 hu)
   let p4:=fun hu=>k231 hu a0
   let p5:=fun hu=>k169 a1 hu
   let p6:=fun hu=>k537 hu
   let p7:=nn (fun hu=>k72 p5 hu p6)
   let p8:=fun hu=>k235 hu p7
   let p9:=nn (fun hu=>k32 p4 p8 hu)
   k138 p3 p9
  have k577:c 54 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k574 hu a0)
   let p1:=fun hu=>k19 p0 hu
   let p2:=fun hu=>k575 hu a0
   let p3:=fun hu=>k169 p0 hu
   let p4:=fun hu=>k537 hu
   let p5:=nn (fun hu=>k72 p3 hu p4)
   let p6:=fun hu=>k235 hu p5
   let p7:=fun hu=>k133 hu p0
   let p8:=fun hu=>k572 p6 p7 hu a0
   let p9:=fun hu=>k166 p0 hu
   let p10:=fun hu=>k576 hu p0
   let p11:=nn (fun hu=>k524 p8 p2 p9 hu p10)
   let p12:=fun hu=>k283 p11 hu
   let p13:=nn (fun hu=>k549 p0 hu p12)
   let p14:=fun hu=>k4 p13 hu
   let p15:=fun hu=>k87 hu p5
   let p16:=fun hu=>k280 p11 hu
   let p17:=nn (fun hu=>k440 p14 p15 hu p16)
   let p18:=fun hu=>k396 hu p1 p2 p8 p4 p17
   let p19:=fun hu=>k556 hu a0
   let p20:=fun hu=>k395 hu p6 p1 p2 p8 p4 p19 p17
   k10 p18 p20 p2
  have k578:c 54 = 2 → False :=fun a0=>
   let p0:=fun hu=>k77 hu a0
   k577 p0
  have k579:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k3 hu a0
   let p1:=fun hu=>k84 a0 hu
   let p2:=fun hu=>k549 hu p0 p1
   let p3:=fun hu=>k90 a0 hu
   k574 p2 p3
  have k580:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k152 a0 hu
   k577 p0
  have k581:c 42 = 1 → False :=fun a0=>
   let p0:=fun hu=>k348 a0 hu
   k577 p0
  have k582:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k580 hu
   let p2:=fun hu=>k150 hu a0
   k16 p0 p1 p2
  have k583:c 25 ≠ 0 → c 36 ≠ 0 → c 17 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k577 hu)
   let p1:=nn (fun hu=>k524 a2 a3 a1 hu a0)
   let p2:=fun hu=>k280 p1 hu
   let p3:=nn (fun hu=>k435 p0 hu p2)
   let p4:=fun hu=>k283 p1 hu
   let p5:=nn (fun hu=>k57 a1 p4 hu)
   k85 p3 p5
  have k584:c 9 = 0 → c 4 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k576 hu a0
   let p1:=fun hu=>k166 a0 hu
   k583 p0 p1 a2 a1
  have k585:c 36 ≠ 0 → c 5 ≠ 0 → c 4 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k584 hu a2 a3
   let p1:=nn (fun hu=>k583 hu a0 a3 a2)
   let p2:=nn (fun hu=>k565 p1 hu)
   let p3:=fun hu=>k140 hu p2
   let p4:=nn (fun hu=>k12 a1 p3 hu)
   let p5:=fun hu=>k135 p4 hu
   let p6:=nn (fun hu=>k18 p0 hu p5)
   let p7:=fun hu=>k170 p6 hu
   let p8:=fun hu=>k537 hu
   let p9:=nn (fun hu=>k72 hu p7 p8)
   let p10:=fun hu=>k86 hu p9
   let p11:=fun hu=>k579 hu
   let p12:=fun hu=>k167 p6 hu
   let p13:=nn (fun hu=>k57 a0 p12 hu)
   let p14:=fun hu=>k85 hu p13
   k2 p10 p11 p14
  have k586:c 18 = 1 → c 25 ≠ 0 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=nn (fun hu=>k40 a1 p0 hu)
   let p2:=fun hu=>k33 hu a0
   let p3:=nn (fun hu=>k546 p1 p2 hu a2)
   let p4:=fun hu=>k235 a0 hu
   let p5:=fun hu=>k537 hu
   let p6:=nn (fun hu=>k72 hu p4 p5)
   let p7:=fun hu=>k344 hu p6
   let p8:=fun hu=>k581 hu
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   k103 p3 p9
  have k587:c 5 ≠ 0 → c 4 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k585 hu a0 a1 a2)
   let p1:=fun hu=>k127 hu p0
   let p2:=nn (fun hu=>k10 p1 hu a1)
   let p3:=fun hu=>k125 p2 hu
   let p4:=fun hu=>k584 hu a1 a2
   let p5:=fun hu=>k282 hu p0
   let p6:=fun hu=>k547 hu p5 a2
   let p7:=fun hu=>k586 hu p6 a2
   let p8:=nn (fun hu=>k540 p4 hu p7 a0)
   let p9:=fun hu=>k165 p8 hu
   let p10:=nn (fun hu=>k48 hu p3 p9)
   let p11:=fun hu=>k582 hu
   let p12:=fun hu=>k550 a0 p4 p7 hu
   let p13:=fun hu=>k444 hu p11 p12
   k439 p10 p13 a1 p12
  have k588:c 25 ≠ 0 → c 4 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k587 hu a1 a2)
   let p1:=fun hu=>k136 p0 hu
   let p2:=fun hu=>k586 hu a0 a2
   let p3:=nn (fun hu=>k32 p1 p2 hu)
   let p4:=fun hu=>k233 p3 hu
   let p5:=nn (fun hu=>k40 a0 hu p4)
   let p6:=fun hu=>k255 hu p5
   let p7:=nn (fun hu=>k539 p0 p6 hu)
   let p8:=fun hu=>k581 hu
   let p9:=fun hu=>k100 hu p3
   let p10:=fun hu=>k584 hu a1 a2
   let p11:=nn (fun hu=>k568 p7 p8 p2 p9 a1 a2 p10 hu)
   let p12:=fun hu=>k339 hu p11
   let p13:=fun hu=>k148 p7 hu
   k528 p12 p13
  have k589:c 9 = 2 → c 31 ≠ 1 → c 36 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k48 hu a1 p0)
   let p2:=fun hu=>k124 hu p1
   let p3:=fun hu=>k168 a0 hu
   let p4:=nn (fun hu=>k57 a2 hu p3)
   let p5:=fun hu=>k128 hu p4
   k10 p2 p5 a3
  have k590:c 4 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k584 hu a0 a1
   let p1:=nn (fun hu=>k587 hu a0 a1)
   let p2:=nn (fun hu=>k588 hu a0 a1)
   let p3:=fun hu=>k41 p2 hu
   let p4:=fun hu=>k529 hu p3
   let p5:=nn (fun hu=>k571 p1 hu p4)
   let p6:=fun hu=>k145 p5 hu
   let p7:=nn (fun hu=>k547 p2 hu a1)
   let p8:=fun hu=>k282 p7 hu
   let p9:=fun hu=>k589 hu p6 p8 a0
   let p10:=nn (fun hu=>k18 p0 hu p9)
   let p11:=fun hu=>k170 p10 hu
   let p12:=fun hu=>k537 hu
   let p13:=nn (fun hu=>k72 hu p11 p12)
   let p14:=fun hu=>k86 hu p13
   let p15:=fun hu=>k579 hu
   let p16:=fun hu=>k167 p10 hu
   let p17:=nn (fun hu=>k57 p8 p16 hu)
   let p18:=fun hu=>k85 hu p17
   k2 p14 p15 p18
  have k591:c 17 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k590 hu a0)
   let p1:=fun hu=>k123 p0 hu
   let p2:=nn (fun hu=>k30 hu a0 p1)
   let p3:=fun hu=>k225 p2 hu
   let p4:=fun hu=>k581 hu
   let p5:=fun hu=>k95 hu p2
   let p6:=fun hu=>k120 p0 hu
   let p7:=fun hu=>k578 hu
   let p8:=nn (fun hu=>k449 p4 p5 p6 p7 hu)
   let p9:=fun hu=>k306 hu p8
   let p10:=fun hu=>k126 p0 hu
   let p11:=nn (fun hu=>k48 hu p9 p10)
   let p12:=fun hu=>k163 hu p11
   let p13:=fun hu=>k586 hu p3 a0
   let p14:=nn (fun hu=>k550 hu p12 p13 p8)
   let p15:=fun hu=>k339 hu p8
   let p16:=nn (fun hu=>k528 p15 hu)
   let p17:=fun hu=>k148 hu p16
   let p18:=nn (fun hu=>k539 p14 hu p17)
   let p19:=fun hu=>k255 p18 hu
   let p20:=fun hu=>k136 p14 hu
   let p21:=nn (fun hu=>k32 p20 p13 hu)
   let p22:=fun hu=>k233 p21 hu
   k40 p3 p19 p22
  have k592:c 1 = 1 → False :=fun a0=>
   let p0:=fun hu=>k96 a0 hu
   k591 p0
  have k593:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k11 a0 hu
   let p1:=fun hu=>k122 a0 hu
   k590 p0 p1
  have k594:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k226 hu a0
   k591 p0
  have k595:c 22 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k529 a0 hu)
   k594 p0
  have k596:c 9 = 0 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k581 hu
   let p1:=fun hu=>k120 a1 hu
   let p2:=fun hu=>k578 hu
   let p3:=fun hu=>k163 a0 hu
   let p4:=fun hu=>k126 a1 hu
   let p5:=nn (fun hu=>k48 p3 hu p4)
   let p6:=fun hu=>k306 p5 hu
   let p7:=nn (fun hu=>k449 p0 hu p1 p2 p6)
   let p8:=nn (fun hu=>k591 hu)
   let p9:=fun hu=>k169 a0 hu
   let p10:=fun hu=>k531 a1 hu
   let p11:=nn (fun hu=>k72 p9 hu p10)
   let p12:=fun hu=>k235 hu p11
   let p13:=fun hu=>k133 hu a0
   let p14:=nn (fun hu=>k554 p8 p12 p13 hu)
   k6 p7 p14
  have k597:c 45 ≠ 1 → c 18 ≠ 1 → c 4 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k591 hu)
   let p1:=fun hu=>k126 a2 hu
   let p2:=fun hu=>k557 hu p1 a0
   let p3:=fun hu=>k595 hu
   let p4:=fun hu=>k571 hu p2 p3
   let p5:=fun hu=>k581 hu
   let p6:=fun hu=>k120 a2 hu
   let p7:=fun hu=>k578 hu
   let p8:=nn (fun hu=>k449 p5 hu p6 p7 a0)
   let p9:=fun hu=>k6 p8 hu
   k554 p0 a1 p4 p9
  have k598:c 18 ≠ 1 → c 4 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k597 hu a0 a1)
   let p1:=fun hu=>k193 hu p0
   let p2:=fun hu=>k120 a1 hu
   let p3:=nn (fun hu=>k24 hu p1 p2)
   let p4:=fun hu=>k92 hu p3
   let p5:=fun hu=>k592 hu
   let p6:=nn (fun hu=>k5 p4 p5 hu)
   let p7:=fun hu=>k596 hu a1
   let p8:=nn (fun hu=>k550 hu p7 a0 p0)
   let p9:=fun hu=>k136 p8 hu
   let p10:=nn (fun hu=>k32 p9 a0 hu)
   k100 p6 p10
  have k599:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k596 hu a0
   let p1:=fun hu=>k126 a0 hu
   let p2:=fun hu=>k592 hu
   let p3:=nn (fun hu=>k598 hu a0)
   let p4:=fun hu=>k235 p3 hu
   let p5:=fun hu=>k531 a0 hu
   let p6:=nn (fun hu=>k72 hu p4 p5)
   let p7:=fun hu=>k344 hu p6
   let p8:=fun hu=>k581 hu
   let p9:=nn (fun hu=>k62 p7 p8 hu)
   let p10:=fun hu=>k103 hu p9
   let p11:=nn (fun hu=>k5 hu p2 p10)
   let p12:=fun hu=>k92 p11 hu
   let p13:=fun hu=>k120 a0 hu
   let p14:=nn (fun hu=>k24 p12 hu p13)
   let p15:=fun hu=>k193 p14 hu
   let p16:=fun hu=>k557 hu p1 p15
   let p17:=fun hu=>k595 hu
   let p18:=fun hu=>k571 hu p16 p17
   let p19:=fun hu=>k382 hu p1 p18 p16
   let p20:=fun hu=>k137 hu p3
   let p21:=nn (fun hu=>k12 p18 p20 hu)
   let p22:=fun hu=>k135 p21 hu
   k18 p0 p19 p22
  have k600:c 4 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k593 hu
   let p1:=fun hu=>k599 hu
   k10 a0 p0 p1
  have k601:c 12 = 0 → False :=fun a0=>
   let p0:=fun hu=>k118 hu a0
   k600 p0
  have k602:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k124 hu a0
   k600 p0
  have k603:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k127 hu a0
   k600 p0
  have k604:c 18 = 1 → False :=fun a0=>
   let p0:=fun hu=>k137 hu a0
   let p1:=fun hu=>k235 a0 hu
   let p2:=fun hu=>k537 hu
   let p3:=nn (fun hu=>k72 hu p1 p2)
   let p4:=fun hu=>k169 hu p3
   let p5:=fun hu=>k603 hu
   let p6:=fun hu=>k86 hu p3
   let p7:=fun hu=>k579 hu
   let p8:=nn (fun hu=>k2 p6 p7 hu)
   let p9:=fun hu=>k85 p8 hu
   let p10:=nn (fun hu=>k57 p5 hu p9)
   let p11:=fun hu=>k167 hu p10
   let p12:=nn (fun hu=>k18 p4 p11 hu)
   let p13:=fun hu=>k135 hu p12
   let p14:=nn (fun hu=>k12 hu p0 p13)
   let p15:=fun hu=>k599 hu
   let p16:=nn (fun hu=>k589 p12 hu p5 p15)
   let p17:=fun hu=>k145 hu p16
   let p18:=fun hu=>k232 a0 hu
   let p19:=fun hu=>k529 hu p18
   k571 p14 p17 p19
  have k605:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k170 a0 hu
   let p1:=fun hu=>k537 hu
   let p2:=nn (fun hu=>k72 hu p0 p1)
   let p3:=fun hu=>k86 hu p2
   let p4:=fun hu=>k579 hu
   let p5:=fun hu=>k603 hu
   let p6:=fun hu=>k167 a0 hu
   let p7:=nn (fun hu=>k57 p5 p6 hu)
   let p8:=fun hu=>k85 hu p7
   k2 p3 p4 p8
  have k606:c 5 = 0 → c 45 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=fun hu=>k605 hu
   let p2:=nn (fun hu=>k18 p0 p1 hu)
   let p3:=fun hu=>k165 p2 hu
   let p4:=fun hu=>k557 hu p3 a1
   let p5:=fun hu=>k595 hu
   k571 a0 p4 p5
  have k607:c 45 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k581 hu
   let p1:=nn (fun hu=>k591 hu)
   let p2:=fun hu=>k604 hu
   let p3:=fun hu=>k606 hu a0
   let p4:=nn (fun hu=>k554 p1 p2 p3 hu)
   let p5:=fun hu=>k6 hu p4
   let p6:=fun hu=>k94 p4 hu
   let p7:=fun hu=>k578 hu
   k449 p0 p5 p6 p7 a0
  have k608:c 12 = 1 → False :=fun a0=>
   let p0:=fun hu=>k193 a0 hu
   k607 p0
  have k609:c 31 = 1 → False :=fun a0=>
   let p0:=fun hu=>k306 a0 hu
   k607 p0
  have k610:c 12 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k601 hu
   let p1:=fun hu=>k608 hu
   k24 p0 p1 a0
  have k611:c 31 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k602 hu
   let p1:=fun hu=>k609 hu
   k48 p0 p1 a0
  have k612:c 9 = 2 → False :=fun a0=>
   let p0:=fun hu=>k165 a0 hu
   k611 p0
  have k613:c 1 = 2 → False :=fun a0=>
   let p0:=fun hu=>k94 a0 hu
   k610 p0
  have k614:c 9 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k605 hu
   let p1:=fun hu=>k612 hu
   k18 a0 p0 p1
  have k615:c 5 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k591 hu)
   let p1:=fun hu=>k604 hu
   let p2:=fun hu=>k613 hu
   k554 p0 p1 a0 p2
  have k616:False :=
   let p0:=nn (fun hu=>k615 hu)
   let p1:=nn (fun hu=>k614 hu)
   k133 p0 p1
  exact k616
