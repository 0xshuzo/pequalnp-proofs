import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27660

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

end PEqualNP.Outside.L_lib_27660

open PEqualNP.Outside.L_lib_27660 in
theorem PEqualNP.Outside.L_lib_27660 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 6), (0, 10), (0, 16), (0, 34), (1, 6), (1, 29), (1, 40), (2, 5), (2, 14), (2, 15), (2, 43), (3, 15), (3, 20), (3, 38), (4, 23), (4, 30), (4, 46), (4, 53), (5, 11), (5, 33), (5, 49), (6, 42), (6, 51), (7, 9), (7, 35), (7, 46), (7, 53), (8, 14), (8, 15), (8, 20), (8, 50), (9, 26), (9, 30), (9, 45), (10, 21), (10, 28), (10, 42), (11, 38), (11, 39), (12, 22), (12, 27), (12, 29), (12, 39), (13, 36), (13, 41), (13, 42), (13, 44), (13, 54), (14, 38), (15, 49), (16, 25), (16, 47), (16, 51), (17, 18), (17, 26), (17, 31), (17, 37), (18, 23), (18, 25), (18, 46), (19, 41), (19, 44), (19, 48), (20, 22), (20, 27), (21, 30), (21, 45), (21, 53), (22, 38), (23, 34), (23, 35), (24, 26), (24, 31), (24, 40), (24, 45), (25, 34), (25, 37), (26, 46), (27, 50), (27, 52), (28, 34), (28, 35), (28, 53), (29, 32), (29, 33), (29, 51), (29, 55), (30, 35), (31, 32), (31, 55), (32, 37), (33, 39), (33, 43), (36, 41), (36, 42), (36, 48), (37, 47), (38, 43), (38, 47), (38, 49), (38, 50), (38, 52), (39, 52), (40, 42), (40, 55), (44, 45), (44, 54), (48, 54)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 36) (col0 42) (col0 n)
  have h : ∀ e ∈ [(0, 6), (0, 10), (0, 16), (0, 34), (1, 6), (1, 29), (1, 40), (2, 5), (2, 14), (2, 15), (2, 43), (3, 15), (3, 20), (3, 38), (4, 23), (4, 30), (4, 46), (4, 53), (5, 11), (5, 33), (5, 49), (6, 42), (6, 51), (7, 9), (7, 35), (7, 46), (7, 53), (8, 14), (8, 15), (8, 20), (8, 50), (9, 26), (9, 30), (9, 45), (10, 21), (10, 28), (10, 42), (11, 38), (11, 39), (12, 22), (12, 27), (12, 29), (12, 39), (13, 36), (13, 41), (13, 42), (13, 44), (13, 54), (14, 38), (15, 49), (16, 25), (16, 47), (16, 51), (17, 18), (17, 26), (17, 31), (17, 37), (18, 23), (18, 25), (18, 46), (19, 41), (19, 44), (19, 48), (20, 22), (20, 27), (21, 30), (21, 45), (21, 53), (22, 38), (23, 34), (23, 35), (24, 26), (24, 31), (24, 40), (24, 45), (25, 34), (25, 37), (26, 46), (27, 50), (27, 52), (28, 34), (28, 35), (28, 53), (29, 32), (29, 33), (29, 51), (29, 55), (30, 35), (31, 32), (31, 55), (32, 37), (33, 39), (33, 43), (36, 41), (36, 42), (36, 48), (37, 47), (38, 43), (38, 47), (38, 49), (38, 50), (38, 52), (39, 52), (40, 42), (40, 55), (44, 45), (44, 54), (48, 54)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 36) (col0 42) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 36 = 0 := perm_left (col0 36) (col0 42)
  have cv0 : c 42 = 1 := perm_right (col0 36) (col0 42) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e107 := (peel h).1
  have k0 : c 36 ≠ 0 → False := fun h => h cu0
  have k1 : c 42 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k11 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k17 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k18 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k19 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k20 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k21 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k22 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k23 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k24 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k27 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k28 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k29 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k30 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k33 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k34 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k35 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k36 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k38 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k39 : c 23 = 0 → c 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k40 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k41 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k42 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k43 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k45 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k46 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k47 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k49 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k50 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k51 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k52 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k54 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k55 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k56 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k57 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k59 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k60 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k61 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k62 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k63 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k64 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k65 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k66 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k67 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k68 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k69 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k70 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k71 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k72 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k73 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k74 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k75 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k76 : c 49 = 1 → c 49 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k77 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k78 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k79 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k80 : c 51 = 0 → c 51 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k81 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k82 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k83 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k84 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k85 : c 38 = 0 → c 47 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k86 : c 38 = 1 → c 47 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k87 : c 38 = 2 → c 47 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k88 : c 39 = 0 → c 52 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k89 : c 39 = 1 → c 52 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k90 : c 39 = 2 → c 52 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k91 : c 20 = 0 → c 22 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k92 : c 20 = 1 → c 22 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k93 : c 20 = 2 → c 22 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k94 : c 13 = 2 → c 54 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k95 : c 5 = 0 → c 33 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k96 : c 5 = 1 → c 33 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k97 : c 5 = 2 → c 33 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k98 : c 12 = 0 → c 29 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k99 : c 12 = 1 → c 29 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k100 : c 12 = 2 → c 29 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k101 : c 5 = 0 → c 11 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k102 : c 5 = 1 → c 11 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k103 : c 5 = 2 → c 11 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k104 : c 12 = 0 → c 27 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k105 : c 12 = 1 → c 27 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k106 : c 12 = 2 → c 27 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k107 : c 10 = 1 → c 42 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k108 : c 9 = 0 → c 45 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k109 : c 9 = 1 → c 45 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k110 : c 9 = 2 → c 45 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k111 : c 7 = 0 → c 9 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k112 : c 7 = 1 → c 9 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k113 : c 7 = 2 → c 9 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k114 : c 27 = 0 → c 50 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k115 : c 27 = 1 → c 50 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k116 : c 27 = 2 → c 50 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k117 : c 15 = 0 → c 49 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k118 : c 15 = 1 → c 49 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k119 : c 15 = 2 → c 49 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k120 : c 36 = 0 → c 41 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k121 : c 40 = 1 → c 42 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k122 : c 5 = 0 → c 49 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k123 : c 5 = 1 → c 49 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k124 : c 5 = 2 → c 49 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k125 : c 6 = 0 → c 51 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k126 : c 6 = 2 → c 51 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k127 : c 31 = 0 → c 32 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k128 : c 31 = 1 → c 32 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k129 : c 31 = 2 → c 32 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k130 : c 28 = 0 → c 35 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k131 : c 28 = 1 → c 35 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k132 : c 28 = 2 → c 35 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k133 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k134 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k135 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k136 : c 14 = 0 → c 38 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k137 : c 14 = 1 → c 38 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k138 : c 14 = 2 → c 38 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k139 : c 9 = 0 → c 30 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k140 : c 9 = 1 → c 30 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k141 : c 9 = 2 → c 30 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k142 : c 30 = 0 → c 35 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k143 : c 30 = 1 → c 35 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k144 : c 30 = 2 → c 35 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k145 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k146 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k147 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k148 : c 21 = 0 → c 45 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k149 : c 21 = 2 → c 45 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k150 : c 16 = 0 → c 25 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k151 : c 16 = 1 → c 25 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k152 : c 16 = 2 → c 25 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k153 : c 12 = 0 → c 22 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k154 : c 12 = 1 → c 22 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k155 : c 12 = 2 → c 22 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k156 : c 22 = 0 → c 38 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k157 : c 22 = 1 → c 38 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k158 : c 22 = 2 → c 38 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k159 : c 11 = 0 → c 39 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k160 : c 11 = 1 → c 39 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k161 : c 11 = 2 → c 39 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k162 : c 0 = 0 → c 10 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k163 : c 0 = 2 → c 10 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k164 : c 13 = 2 → c 41 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k165 : c 29 = 0 → c 32 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k166 : c 29 = 1 → c 32 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k167 : c 29 = 2 → c 32 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k168 : c 3 = 0 → c 38 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k169 : c 3 = 1 → c 38 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k170 : c 3 = 2 → c 38 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k171 : c 29 = 0 → c 51 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k172 : c 29 = 1 → c 51 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k173 : c 29 = 2 → c 51 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k174 : c 25 = 0 → c 37 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k175 : c 25 = 1 → c 37 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k176 : c 25 = 2 → c 37 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k177 : c 7 = 0 → c 53 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k178 : c 7 = 1 → c 53 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k179 : c 7 = 2 → c 53 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k180 : c 2 = 0 → c 43 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k181 : c 2 = 1 → c 43 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k182 : c 2 = 2 → c 43 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k183 : c 19 = 0 → c 44 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k184 : c 1 = 0 → c 29 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k185 : c 1 = 1 → c 29 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k186 : c 37 = 0 → c 47 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k187 : c 37 = 1 → c 47 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k188 : c 37 = 2 → c 47 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k189 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k190 : c 17 = 1 → c 18 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k191 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k192 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k193 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k194 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k195 : c 18 = 0 → c 23 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k196 : c 18 = 1 → c 23 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k197 : c 18 = 2 → c 23 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k198 : c 29 = 0 → c 33 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k199 : c 29 = 1 → c 33 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k200 : c 29 = 2 → c 33 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k201 : c 21 = 0 → c 53 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k202 : c 21 = 1 → c 53 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k203 : c 21 = 2 → c 53 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k204 : c 31 = 0 → c 55 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k205 : c 31 = 1 → c 55 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k206 : c 31 = 2 → c 55 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k207 : c 17 = 0 → c 37 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k208 : c 17 = 1 → c 37 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k209 : c 17 = 2 → c 37 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k210 : c 33 = 0 → c 39 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k211 : c 33 = 1 → c 39 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k212 : c 33 = 2 → c 39 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k213 : c 4 = 0 → c 53 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k214 : c 4 = 1 → c 53 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k215 : c 4 = 2 → c 53 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k216 : c 3 = 0 → c 15 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k217 : c 3 = 1 → c 15 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k218 : c 3 = 2 → c 15 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k219 : c 28 = 0 → c 53 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k220 : c 28 = 1 → c 53 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k221 : c 28 = 2 → c 53 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k222 : c 38 = 0 → c 43 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k223 : c 38 = 1 → c 43 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k224 : c 38 = 2 → c 43 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k225 : c 10 = 0 → c 21 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k226 : c 10 = 2 → c 21 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k227 : c 18 = 0 → c 25 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k228 : c 18 = 1 → c 25 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k229 : c 18 = 2 → c 25 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k230 : c 20 = 0 → c 27 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k231 : c 20 = 1 → c 27 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k232 : c 20 = 2 → c 27 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k233 : c 48 = 1 → c 54 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k234 : c 29 = 0 → c 55 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k235 : c 29 = 1 → c 55 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k236 : c 29 = 2 → c 55 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k237 : c 38 = 0 → c 50 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k238 : c 38 = 1 → c 50 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k239 : c 38 = 2 → c 50 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k240 : c 16 = 0 → c 47 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k241 : c 16 = 1 → c 47 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k242 : c 16 = 2 → c 47 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k243 : c 6 = 1 → c 42 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k244 : c 13 = 2 → c 44 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k245 : c 7 = 0 → c 46 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k246 : c 7 = 1 → c 46 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k247 : c 7 = 2 → c 46 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k248 : c 33 = 0 → c 43 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k249 : c 33 = 1 → c 43 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k250 : c 33 = 2 → c 43 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k251 : c 24 = 0 → c 26 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k252 : c 24 = 1 → c 26 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k253 : c 24 = 2 → c 26 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k254 : c 1 = 0 → c 40 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k255 : c 1 = 2 → c 40 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k256 : c 18 = 0 → c 46 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k257 : c 18 = 1 → c 46 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k258 : c 18 = 2 → c 46 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k259 : c 24 = 0 → c 45 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k260 : c 24 = 2 → c 45 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k261 : c 17 = 0 → c 26 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k262 : c 17 = 1 → c 26 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k263 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k264 : c 13 = 1 → c 42 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k265 : c 17 = 0 → c 31 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k266 : c 17 = 1 → c 31 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k267 : c 17 = 2 → c 31 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k268 : c 24 = 0 → c 31 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k269 : c 24 = 1 → c 31 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k270 : c 24 = 2 → c 31 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k271 : c 3 = 0 → c 20 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k272 : c 3 = 1 → c 20 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k273 : c 3 = 2 → c 20 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k274 : c 7 = 0 → c 35 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k275 : c 7 = 1 → c 35 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k276 : c 7 = 2 → c 35 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k277 : c 16 = 0 → c 51 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k278 : c 16 = 1 → c 51 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k279 : c 16 = 2 → c 51 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k280 : c 26 = 0 → c 46 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k281 : c 26 = 1 → c 46 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k282 : c 26 = 2 → c 46 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k283 : c 44 = 0 → c 54 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k284 : c 44 = 1 → c 54 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k285 : c 19 = 1 → c 41 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k286 : c 27 = 0 → c 52 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k287 : c 27 = 1 → c 52 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k288 : c 27 = 2 → c 52 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k289 : c 24 = 0 → c 40 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k290 : c 24 = 2 → c 40 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k291 : c 4 = 0 → c 46 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k292 : c 4 = 1 → c 46 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k293 : c 4 = 2 → c 46 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k294 : c 23 = 0 → c 34 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k295 : c 23 = 1 → c 34 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k296 : c 23 = 2 → c 34 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k297 : c 8 = 0 → c 14 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k298 : c 8 = 1 → c 14 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k299 : c 8 = 2 → c 14 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k300 : c 19 = 2 → c 48 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k301 : c 10 = 0 → c 28 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k302 : c 10 = 2 → c 28 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k303 : c 8 = 0 → c 50 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k304 : c 8 = 1 → c 50 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k305 : c 8 = 2 → c 50 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k306 : c 21 = 0 → c 30 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k307 : c 21 = 1 → c 30 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k308 : c 21 = 2 → c 30 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k309 : c 36 = 0 → c 48 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k310 : c 12 = 0 → c 39 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k311 : c 12 = 1 → c 39 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k312 : c 12 = 2 → c 39 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k313 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k314 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k315 : c 40 = 0 → c 55 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k316 : c 40 = 2 → c 55 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k317 : c 38 = 0 → c 49 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k318 : c 38 = 1 → c 49 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k319 : c 38 = 2 → c 49 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k320 : c 2 = 0 → c 5 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k321 : c 2 = 1 → c 5 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k322 : c 2 = 2 → c 5 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k323 : c 28 = 0 → c 34 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k324 : c 28 = 1 → c 34 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k325 : c 28 = 2 → c 34 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k326 : c 32 = 0 → c 37 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k327 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k328 : c 32 = 2 → c 37 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k329 : c 2 = 0 → c 15 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k330 : c 2 = 1 → c 15 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k331 : c 2 = 2 → c 15 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k332 : c 0 = 0 → c 6 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k333 : c 0 = 2 → c 6 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k334 : c 44 = 1 → c 45 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k335 : c 38 = 0 → c 52 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k336 : c 38 = 1 → c 52 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k337 : c 38 = 2 → c 52 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k338 : c 8 = 0 → c 20 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k339 : c 8 = 1 → c 20 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k340 : c 8 = 2 → c 20 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k341 : c 23 = 0 → c 35 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k342 : c 23 = 1 → c 35 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k343 : c 23 = 2 → c 35 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k344 : c 25 = 0 → c 34 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k345 : c 25 = 1 → c 34 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k346 : c 25 = 2 → c 34 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k347 : c 0 = 0 → c 16 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k348 : c 0 = 1 → c 16 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k349 : c 0 = 2 → c 16 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k350 : c 13 = 0 → c 36 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k351 : c 2 = 0 → c 14 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k352 : c 2 = 1 → c 14 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k353 : c 2 = 2 → c 14 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k354 : c 8 = 0 → c 15 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k355 : c 8 = 1 → c 15 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k356 : c 8 = 2 → c 15 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k357 : c 9 = 0 → c 26 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k358 : c 9 = 1 → c 26 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k359 : c 9 = 2 → c 26 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k360 : c 4 = 0 → c 30 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k361 : c 4 = 1 → c 30 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k362 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k363:c 10 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k107 a0 p0
  have k364:c 41 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k120 p0 a0
  have k365:c 40 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k121 a0 p0
  have k366:c 6 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k243 a0 p0
  have k367:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k264 a0 p0
  have k368:c 48 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k309 p0 a0
  have k369:c 13 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k350 a0 p0
  have k370:c 13 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k369 hu
   let p1:=fun hu=>k367 hu
   k21 p0 p1 a0
  have k371:c 54 = 2 → False :=fun a0=>
   let p0:=fun hu=>k94 hu a0
   k370 p0
  have k372:c 41 = 2 → False :=fun a0=>
   let p0:=fun hu=>k164 hu a0
   k370 p0
  have k373:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k244 hu a0
   k370 p0
  have k374:c 41 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k372 hu
   k68 p0 a0 p1
  have k375:c 19 = 1 → False :=fun a0=>
   let p0:=fun hu=>k285 a0 hu
   k374 p0
  have k376:c 54 = 1 → False :=fun a0=>
   let p0:=fun hu=>k284 hu a0
   let p1:=fun hu=>k373 hu
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k183 hu p2
   let p4:=fun hu=>k375 hu
   let p5:=fun hu=>k368 hu
   let p6:=fun hu=>k233 hu a0
   let p7:=nn (fun hu=>k74 p5 p6 hu)
   let p8:=fun hu=>k300 hu p7
   k32 p3 p4 p8
  have k377:c 54 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k371 hu
   k83 a0 p0 p1
  have k378:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k283 a0 hu
   k377 p0
  have k379:c 44 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k373 hu
   k70 p0 a0 p1
  have k380:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k334 hu a0
   k379 p0
  have k381:c 34 = 2 → c 25 ≠ 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k126 hu a2
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k332 hu p2
   let p4:=fun hu=>k194 hu a0
   let p5:=nn (fun hu=>k2 p3 hu p4)
   let p6:=fun hu=>k346 hu a0
   let p7:=nn (fun hu=>k42 hu a1 p6)
   let p8:=fun hu=>k150 hu p7
   let p9:=fun hu=>k279 hu a2
   let p10:=nn (fun hu=>k26 p8 hu p9)
   k348 p5 p10
  have k382:c 34 = 1 → c 0 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k324 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a2)
   let p2:=fun hu=>k301 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k193 hu a0
   let p5:=nn (fun hu=>k2 a1 p4 hu)
   let p6:=fun hu=>k163 p5 hu
   k17 p2 p3 p6
  have k383:c 34 = 0 → c 9 = 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k140 a1 hu
   let p1:=fun hu=>k112 hu a1
   let p2:=fun hu=>k179 hu a2
   let p3:=nn (fun hu=>k13 hu p1 p2)
   let p4:=fun hu=>k274 p3 hu
   let p5:=fun hu=>k323 hu a0
   let p6:=fun hu=>k221 hu a2
   let p7:=nn (fun hu=>k48 p5 hu p6)
   let p8:=fun hu=>k131 p7 hu
   let p9:=nn (fun hu=>k60 p4 p8 hu)
   let p10:=fun hu=>k144 hu p9
   let p11:=nn (fun hu=>k51 hu p0 p10)
   let p12:=fun hu=>k360 hu p11
   let p13:=fun hu=>k294 hu a0
   let p14:=fun hu=>k343 hu p9
   let p15:=nn (fun hu=>k38 p13 hu p14)
   let p16:=fun hu=>k146 hu p15
   let p17:=fun hu=>k215 hu a2
   k7 p12 p16 p17
  have k384:c 9 = 1 → c 18 ≠ 2 → c 51 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k383 hu a0 a3
   let p1:=fun hu=>k366 hu
   let p2:=fun hu=>k126 hu a2
   let p3:=nn (fun hu=>k12 hu p1 p2)
   let p4:=fun hu=>k332 hu p3
   let p5:=fun hu=>k221 hu a3
   let p6:=fun hu=>k382 hu p4 p5
   let p7:=nn (fun hu=>k58 p0 p6 hu)
   let p8:=nn (fun hu=>k381 p7 hu a2)
   let p9:=fun hu=>k228 hu p8
   let p10:=nn (fun hu=>k29 hu p9 a1)
   let p11:=fun hu=>k195 p10 hu
   let p12:=fun hu=>k296 hu p7
   let p13:=nn (fun hu=>k38 p11 hu p12)
   let p14:=fun hu=>k146 hu p13
   let p15:=fun hu=>k215 hu a3
   let p16:=nn (fun hu=>k7 hu p14 p15)
   let p17:=fun hu=>k360 p16 hu
   let p18:=fun hu=>k140 a0 hu
   let p19:=fun hu=>k112 hu a0
   let p20:=fun hu=>k179 hu a3
   let p21:=nn (fun hu=>k13 hu p19 p20)
   let p22:=fun hu=>k274 p21 hu
   let p23:=fun hu=>k342 p13 hu
   let p24:=nn (fun hu=>k60 p22 p23 hu)
   let p25:=fun hu=>k144 hu p24
   k51 p17 p18 p25
  have k385:c 45 = 2 → c 9 ≠ 1 → c 26 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 hu a0
   let p1:=nn (fun hu=>k15 hu a1 p0)
   let p2:=fun hu=>k357 p1 hu
   let p3:=fun hu=>k260 hu a0
   let p4:=nn (fun hu=>k40 a3 hu p3)
   let p5:=fun hu=>k252 p4 hu
   k44 p2 p5 a2
  have k386:c 34 = 2 → c 23 ≠ 1 → c 18 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k296 hu a0
   let p1:=nn (fun hu=>k38 hu a1 p0)
   let p2:=fun hu=>k195 hu p1
   let p3:=nn (fun hu=>k381 a0 hu a3)
   let p4:=fun hu=>k228 hu p3
   k29 p2 p4 a2
  have k387:c 46 = 2 → c 51 = 2 → c 53 = 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k258 hu a0
   let p2:=fun hu=>k384 hu p1 a1 a2
   let p3:=fun hu=>k282 hu a0
   let p4:=fun hu=>k385 hu p2 p3 a3
   let p5:=nn (fun hu=>k71 hu p0 p4)
   let p6:=fun hu=>k148 hu p5
   let p7:=fun hu=>k203 hu a2
   let p8:=nn (fun hu=>k35 p6 hu p7)
   let p9:=fun hu=>k307 p8 hu
   let p10:=fun hu=>k108 hu p5
   let p11:=nn (fun hu=>k15 p10 p2 hu)
   let p12:=fun hu=>k141 p11 hu
   let p13:=nn (fun hu=>k51 hu p9 p12)
   let p14:=fun hu=>k142 p13 hu
   let p15:=fun hu=>k366 hu
   let p16:=fun hu=>k126 hu a1
   let p17:=nn (fun hu=>k12 hu p15 p16)
   let p18:=fun hu=>k332 hu p17
   let p19:=fun hu=>k221 hu a2
   let p20:=fun hu=>k382 hu p18 p19
   let p21:=fun hu=>k360 hu p13
   let p22:=fun hu=>k215 hu a2
   let p23:=nn (fun hu=>k7 p21 hu p22)
   let p24:=fun hu=>k146 p23 hu
   let p25:=fun hu=>k386 hu p24 p1 a1
   let p26:=nn (fun hu=>k58 hu p20 p25)
   let p27:=fun hu=>k323 hu p26
   let p28:=nn (fun hu=>k48 p27 hu p19)
   let p29:=fun hu=>k131 p28 hu
   let p30:=fun hu=>k294 hu p26
   let p31:=nn (fun hu=>k38 p30 p24 hu)
   let p32:=fun hu=>k343 p31 hu
   k60 p14 p29 p32
  have k388:c 35 = 0 → c 9 ≠ 1 → c 18 ≠ 2 → c 46 ≠ 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k274 hu a0
   let p1:=fun hu=>k179 hu a4
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=fun hu=>k246 p2 hu
   let p4:=nn (fun hu=>k72 hu p3 a3)
   let p5:=fun hu=>k256 hu p4
   let p6:=nn (fun hu=>k29 p5 hu a2)
   let p7:=fun hu=>k190 hu p6
   let p8:=fun hu=>k142 hu a0
   let p9:=fun hu=>k291 hu p4
   let p10:=fun hu=>k215 hu a4
   let p11:=nn (fun hu=>k7 p9 hu p10)
   let p12:=fun hu=>k361 p11 hu
   let p13:=nn (fun hu=>k51 p8 p12 hu)
   let p14:=fun hu=>k141 hu p13
   let p15:=nn (fun hu=>k15 hu a1 p14)
   let p16:=fun hu=>k108 p15 hu
   let p17:=fun hu=>k380 hu
   let p18:=nn (fun hu=>k71 p16 p17 hu)
   let p19:=fun hu=>k365 hu
   let p20:=fun hu=>k316 hu a5
   let p21:=nn (fun hu=>k67 hu p19 p20)
   let p22:=fun hu=>k289 hu p21
   let p23:=nn (fun hu=>k385 p18 a1 hu p22)
   let p24:=fun hu=>k263 hu p23
   let p25:=nn (fun hu=>k28 hu p7 p24)
   let p26:=fun hu=>k260 hu p18
   let p27:=nn (fun hu=>k40 p22 hu p26)
   let p28:=fun hu=>k269 p27 hu
   let p29:=fun hu=>k206 hu a5
   let p30:=nn (fun hu=>k53 hu p28 p29)
   k265 p25 p30
  have k389:c 34 = 0 → c 35 ≠ 0 → c 9 ≠ 1 → c 46 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k294 hu a0
   let p1:=fun hu=>k323 hu a0
   let p2:=fun hu=>k221 hu a4
   let p3:=nn (fun hu=>k48 p1 hu p2)
   let p4:=fun hu=>k131 p3 hu
   let p5:=nn (fun hu=>k60 a1 p4 hu)
   let p6:=fun hu=>k343 hu p5
   let p7:=nn (fun hu=>k38 p0 hu p6)
   let p8:=fun hu=>k146 hu p7
   let p9:=fun hu=>k215 hu a4
   let p10:=nn (fun hu=>k7 hu p8 p9)
   let p11:=fun hu=>k291 p10 hu
   let p12:=nn (fun hu=>k72 p11 hu a3)
   let p13:=fun hu=>k246 hu p12
   let p14:=fun hu=>k179 hu a4
   let p15:=nn (fun hu=>k13 hu p13 p14)
   let p16:=fun hu=>k111 p15 hu
   let p17:=nn (fun hu=>k15 p16 a2 hu)
   let p18:=fun hu=>k360 p10 hu
   let p19:=fun hu=>k144 hu p5
   let p20:=nn (fun hu=>k51 p18 hu p19)
   let p21:=fun hu=>k307 hu p20
   let p22:=fun hu=>k203 hu a4
   let p23:=nn (fun hu=>k35 hu p21 p22)
   let p24:=fun hu=>k148 p23 hu
   let p25:=fun hu=>k380 hu
   let p26:=nn (fun hu=>k71 p24 p25 hu)
   k110 p17 p26
  have k390:c 18 ≠ 2 → c 51 = 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k384 hu a0 a1 a2
   let p1:=fun hu=>k365 hu
   let p2:=fun hu=>k316 hu a3
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k289 hu p3
   let p5:=fun hu=>k387 hu a1 a2 p4
   let p6:=fun hu=>k388 hu p0 a0 p5 a2 a3
   let p7:=fun hu=>k389 hu p6 p0 p5 a2
   let p8:=fun hu=>k366 hu
   let p9:=fun hu=>k126 hu a1
   let p10:=nn (fun hu=>k12 hu p8 p9)
   let p11:=fun hu=>k332 hu p10
   let p12:=fun hu=>k221 hu a2
   let p13:=fun hu=>k382 hu p11 p12
   let p14:=nn (fun hu=>k58 p7 p13 hu)
   let p15:=nn (fun hu=>k386 p14 hu a0 a1)
   let p16:=fun hu=>k196 hu p15
   let p17:=nn (fun hu=>k29 hu p16 a0)
   let p18:=fun hu=>k256 p17 hu
   let p19:=nn (fun hu=>k72 p18 hu p5)
   let p20:=fun hu=>k246 hu p19
   let p21:=fun hu=>k179 hu a2
   let p22:=nn (fun hu=>k13 hu p20 p21)
   let p23:=fun hu=>k111 p22 hu
   let p24:=nn (fun hu=>k15 p23 p0 hu)
   let p25:=fun hu=>k146 hu p15
   let p26:=fun hu=>k215 hu a2
   let p27:=nn (fun hu=>k7 hu p25 p26)
   let p28:=fun hu=>k360 p27 hu
   let p29:=fun hu=>k342 p15 hu
   let p30:=nn (fun hu=>k60 p6 p29 hu)
   let p31:=fun hu=>k144 hu p30
   let p32:=nn (fun hu=>k51 p28 hu p31)
   let p33:=fun hu=>k307 hu p32
   let p34:=fun hu=>k203 hu a2
   let p35:=nn (fun hu=>k35 hu p33 p34)
   let p36:=fun hu=>k148 p35 hu
   let p37:=fun hu=>k380 hu
   let p38:=nn (fun hu=>k71 p36 p37 hu)
   k110 p24 p38
  have k391:c 4 = 0 → c 23 ≠ 2 → c 46 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k360 a0 hu
   let p1:=fun hu=>k291 a0 hu
   let p2:=nn (fun hu=>k72 p1 hu a2)
   let p3:=fun hu=>k246 hu p2
   let p4:=fun hu=>k179 hu a3
   let p5:=nn (fun hu=>k13 hu p3 p4)
   let p6:=fun hu=>k274 p5 hu
   let p7:=fun hu=>k145 a0 hu
   let p8:=nn (fun hu=>k38 p7 hu a1)
   let p9:=fun hu=>k342 p8 hu
   let p10:=nn (fun hu=>k60 p6 p9 hu)
   let p11:=fun hu=>k144 hu p10
   let p12:=nn (fun hu=>k51 p0 hu p11)
   let p13:=fun hu=>k307 hu p12
   let p14:=fun hu=>k203 hu a3
   let p15:=nn (fun hu=>k35 hu p13 p14)
   let p16:=fun hu=>k148 p15 hu
   let p17:=fun hu=>k380 hu
   let p18:=fun hu=>k111 p5 hu
   let p19:=fun hu=>k140 hu p12
   let p20:=nn (fun hu=>k15 p18 p19 hu)
   let p21:=fun hu=>k110 p20 hu
   k71 p16 p17 p21
  have k392:c 20 = 1 → c 12 ≠ 1 → c 22 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a3)
   let p2:=fun hu=>k104 hu p1
   let p3:=fun hu=>k92 a0 hu
   let p4:=nn (fun hu=>k37 a2 p3 hu)
   let p5:=fun hu=>k155 hu p4
   k19 p2 a1 p5
  have k393:c 2 = 1 → c 5 ≠ 2 → c 33 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k321 a0 hu
   let p1:=nn (fun hu=>k9 hu p0 a1)
   let p2:=fun hu=>k95 p1 hu
   let p3:=fun hu=>k181 a0 hu
   let p4:=nn (fun hu=>k69 a3 p3 hu)
   let p5:=fun hu=>k250 hu p4
   k55 p2 a2 p5
  have k394:c 15 = 1 → c 8 ≠ 2 → c 20 ≠ 1 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a1)
   let p2:=fun hu=>k338 p1 hu
   let p3:=fun hu=>k217 hu a0
   let p4:=nn (fun hu=>k6 a3 p3 hu)
   let p5:=fun hu=>k273 p4 hu
   k33 p2 a2 p5
  have k395:c 49 = 2 → c 15 ≠ 1 → c 8 ≠ 2 → c 33 ≠ 1 → c 43 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k119 hu a0
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k354 hu p1
   let p3:=nn (fun hu=>k14 p2 hu a2)
   let p4:=fun hu=>k298 p3 hu
   let p5:=fun hu=>k329 hu p1
   let p6:=fun hu=>k124 hu a0
   let p7:=fun hu=>k393 hu p6 a3 a4
   let p8:=nn (fun hu=>k5 p5 p7 hu)
   let p9:=fun hu=>k353 p8 hu
   k22 a5 p4 p9
  have k396:c 5 = 2 → c 33 ≠ 1 → c 11 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k210 p1 hu
   let p3:=fun hu=>k103 a0 hu
   let p4:=nn (fun hu=>k18 a2 hu p3)
   let p5:=fun hu=>k160 p4 hu
   k65 p2 p5 a3
  have k397:c 8 ≠ 2 → c 5 ≠ 2 → c 49 ≠ 0 → c 20 ≠ 1 → c 33 ≠ 1 → c 43 ≠ 0 → c 3 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k394 hu a0 a3 a6
   let p1:=fun hu=>k395 hu p0 a0 a4 a5 a7
   let p2:=nn (fun hu=>k75 a2 hu p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=nn (fun hu=>k9 hu p3 a1)
   let p5:=fun hu=>k320 hu p4
   let p6:=fun hu=>k393 hu a1 a4 a5
   let p7:=nn (fun hu=>k5 p5 p6 hu)
   let p8:=fun hu=>k331 p7 hu
   let p9:=nn (fun hu=>k23 hu p0 p8)
   let p10:=fun hu=>k354 hu p9
   let p11:=fun hu=>k353 p7 hu
   let p12:=nn (fun hu=>k22 a7 hu p11)
   let p13:=fun hu=>k298 hu p12
   k14 p10 p13 a0
  have k398:c 51 = 2 → c 52 = 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k390 hu a0 a2 a3)
   let p1:=fun hu=>k197 p0 hu
   let p2:=fun hu=>k258 p0 hu
   let p3:=fun hu=>k391 hu p1 p2 a2
   let p4:=fun hu=>k215 hu a2
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=fun hu=>k292 p5 hu
   let p7:=nn (fun hu=>k72 hu p6 p2)
   let p8:=fun hu=>k280 hu p7
   let p9:=fun hu=>k361 p5 hu
   let p10:=fun hu=>k146 p5 hu
   let p11:=nn (fun hu=>k38 hu p10 p1)
   let p12:=fun hu=>k341 p11 hu
   let p13:=fun hu=>k245 hu p7
   let p14:=fun hu=>k179 hu a2
   let p15:=nn (fun hu=>k13 p13 hu p14)
   let p16:=fun hu=>k275 p15 hu
   let p17:=nn (fun hu=>k60 p12 p16 hu)
   let p18:=fun hu=>k144 hu p17
   let p19:=nn (fun hu=>k51 hu p9 p18)
   let p20:=fun hu=>k139 hu p19
   let p21:=fun hu=>k112 p15 hu
   let p22:=nn (fun hu=>k15 p20 p21 hu)
   let p23:=fun hu=>k359 p22 hu
   let p24:=nn (fun hu=>k44 p8 hu p23)
   let p25:=fun hu=>k262 hu p24
   let p26:=fun hu=>k191 hu p0
   let p27:=nn (fun hu=>k28 hu p25 p26)
   let p28:=fun hu=>k265 p27 hu
   let p29:=fun hu=>k206 hu a3
   let p30:=nn (fun hu=>k53 p28 hu p29)
   let p31:=fun hu=>k128 p30 hu
   let p32:=fun hu=>k207 p27 hu
   let p33:=fun hu=>k294 p11 hu
   let p34:=fun hu=>k366 hu
   let p35:=fun hu=>k126 hu a0
   let p36:=nn (fun hu=>k12 hu p34 p35)
   let p37:=fun hu=>k332 hu p36
   let p38:=fun hu=>k221 hu a2
   let p39:=fun hu=>k382 hu p37 p38
   let p40:=nn (fun hu=>k58 p33 p39 hu)
   let p41:=nn (fun hu=>k381 p40 hu a0)
   let p42:=fun hu=>k175 p41 hu
   let p43:=nn (fun hu=>k61 p32 p42 hu)
   let p44:=fun hu=>k328 hu p43
   let p45:=nn (fun hu=>k54 hu p31 p44)
   let p46:=fun hu=>k165 hu p45
   let p47:=fun hu=>k173 hu a0
   let p48:=nn (fun hu=>k50 p46 hu p47)
   let p49:=fun hu=>k99 hu p48
   let p50:=fun hu=>k151 hu p41
   let p51:=fun hu=>k279 hu a0
   let p52:=nn (fun hu=>k26 hu p50 p51)
   let p53:=fun hu=>k240 p52 hu
   let p54:=fun hu=>k188 p43 hu
   let p55:=nn (fun hu=>k73 p53 hu p54)
   let p56:=fun hu=>k86 hu p55
   let p57:=fun hu=>k337 hu a1
   let p58:=nn (fun hu=>k62 hu p56 p57)
   let p59:=fun hu=>k156 hu p58
   let p60:=fun hu=>k288 hu a1
   let p61:=fun hu=>k392 hu p49 p59 p60
   let p62:=fun hu=>k199 p48 hu
   let p63:=fun hu=>k133 hu p58
   let p64:=fun hu=>k90 hu a1
   let p65:=fun hu=>k396 hu p62 p63 p64
   let p66:=fun hu=>k317 p58 hu
   let p67:=fun hu=>k222 p58 hu
   let p68:=fun hu=>k168 hu p58
   let p69:=fun hu=>k136 hu p58
   let p70:=nn (fun hu=>k397 hu p65 p66 p61 p62 p67 p68 p69)
   let p71:=fun hu=>k340 p70 hu
   let p72:=nn (fun hu=>k33 hu p61 p71)
   let p73:=fun hu=>k230 p72 hu
   let p74:=fun hu=>k237 p58 hu
   let p75:=fun hu=>k305 p70 hu
   let p76:=nn (fun hu=>k77 p74 hu p75)
   let p77:=fun hu=>k115 hu p76
   k46 p73 p77 p60
  have k399:c 29 = 1 → c 51 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=nn (fun hu=>k79 hu p0 a1)
   let p2:=fun hu=>k125 hu p1
   let p3:=fun hu=>k366 hu
   let p4:=fun hu=>k185 hu a0
   let p5:=nn (fun hu=>k4 a2 p4 hu)
   let p6:=fun hu=>k314 p5 hu
   k12 p2 p3 p6
  have k400:c 20 ≠ 1 → c 5 ≠ 2 → c 33 ≠ 1 → c 38 = 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k317 a3 hu
   let p1:=fun hu=>k222 a3 hu
   let p2:=fun hu=>k168 hu a3
   let p3:=fun hu=>k136 hu a3
   let p4:=nn (fun hu=>k397 hu a1 p0 a0 a2 p1 p2 p3)
   let p5:=fun hu=>k340 p4 hu
   let p6:=nn (fun hu=>k33 hu a0 p5)
   let p7:=fun hu=>k230 p6 hu
   let p8:=fun hu=>k237 a3 hu
   let p9:=fun hu=>k305 p4 hu
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k115 hu p10
   k46 p7 p11 a4
  have k401:c 18 = 2 → c 46 ≠ 2 → c 47 ≠ 0 → c 16 ≠ 1 → c 32 ≠ 0 → c 53 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=fun hu=>k391 hu p0 a1 a5
   let p2:=fun hu=>k215 hu a5
   let p3:=nn (fun hu=>k7 p1 hu p2)
   let p4:=fun hu=>k292 p3 hu
   let p5:=nn (fun hu=>k72 hu p4 a1)
   let p6:=fun hu=>k280 hu p5
   let p7:=fun hu=>k361 p3 hu
   let p8:=fun hu=>k146 p3 hu
   let p9:=nn (fun hu=>k38 hu p8 p0)
   let p10:=fun hu=>k341 p9 hu
   let p11:=fun hu=>k245 hu p5
   let p12:=fun hu=>k179 hu a5
   let p13:=nn (fun hu=>k13 p11 hu p12)
   let p14:=fun hu=>k275 p13 hu
   let p15:=nn (fun hu=>k60 p10 p14 hu)
   let p16:=fun hu=>k144 hu p15
   let p17:=nn (fun hu=>k51 hu p7 p16)
   let p18:=fun hu=>k139 hu p17
   let p19:=fun hu=>k112 p13 hu
   let p20:=nn (fun hu=>k15 p18 p19 hu)
   let p21:=fun hu=>k359 p20 hu
   let p22:=nn (fun hu=>k44 p6 hu p21)
   let p23:=fun hu=>k262 hu p22
   let p24:=fun hu=>k191 hu a0
   let p25:=nn (fun hu=>k28 hu p23 p24)
   let p26:=fun hu=>k207 p25 hu
   let p27:=fun hu=>k265 p25 hu
   let p28:=nn (fun hu=>k53 p27 hu a6)
   let p29:=fun hu=>k128 p28 hu
   let p30:=nn (fun hu=>k54 a4 p29 hu)
   let p31:=fun hu=>k328 p30 hu
   let p32:=nn (fun hu=>k61 p26 hu p31)
   let p33:=fun hu=>k175 hu p32
   let p34:=fun hu=>k229 a0 hu
   let p35:=nn (fun hu=>k42 hu p33 p34)
   let p36:=fun hu=>k150 hu p35
   let p37:=fun hu=>k187 p32 hu
   let p38:=nn (fun hu=>k73 a2 p37 hu)
   let p39:=fun hu=>k242 hu p38
   k26 p36 a3 p39
  have k402:c 16 = 0 → c 34 ≠ 0 → c 25 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k42 p0 a2 hu)
   let p2:=fun hu=>k347 hu a0
   let p3:=fun hu=>k382 hu p2 a3
   let p4:=nn (fun hu=>k58 a1 p3 hu)
   k346 p1 p4
  have k403:c 46 = 0 → c 46 ≠ 2 → c 47 ≠ 0 → c 51 ≠ 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k256 hu a0
   let p1:=fun hu=>k365 hu
   let p2:=fun hu=>k316 hu a5
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k254 hu p3
   let p5:=fun hu=>k399 hu a3 p4
   let p6:=fun hu=>k236 hu a5
   let p7:=nn (fun hu=>k50 hu p5 p6)
   let p8:=fun hu=>k171 p7 hu
   let p9:=nn (fun hu=>k79 p8 hu a3)
   let p10:=fun hu=>k278 hu p9
   let p11:=fun hu=>k165 p7 hu
   let p12:=fun hu=>k206 hu a5
   let p13:=fun hu=>k401 hu a1 a2 p10 p11 a4 p12
   let p14:=nn (fun hu=>k29 p0 hu p13)
   let p15:=fun hu=>k190 hu p14
   let p16:=fun hu=>k228 p14 hu
   let p17:=fun hu=>k245 hu a0
   let p18:=fun hu=>k179 hu a4
   let p19:=nn (fun hu=>k13 p17 hu p18)
   let p20:=fun hu=>k112 p19 hu
   let p21:=fun hu=>k388 hu p20 p13 a1 a4 a5
   let p22:=fun hu=>k389 hu p21 p20 a1 a4
   let p23:=fun hu=>k221 hu a4
   let p24:=fun hu=>k402 hu p22 p16 p23
   let p25:=nn (fun hu=>k26 p24 p10 hu)
   let p26:=fun hu=>k152 p25 hu
   let p27:=nn (fun hu=>k42 hu p16 p26)
   let p28:=fun hu=>k174 p27 hu
   let p29:=fun hu=>k242 p25 hu
   let p30:=nn (fun hu=>k73 a2 hu p29)
   let p31:=fun hu=>k187 hu p30
   let p32:=nn (fun hu=>k61 p28 p31 hu)
   let p33:=fun hu=>k209 hu p32
   let p34:=nn (fun hu=>k28 hu p15 p33)
   let p35:=fun hu=>k265 p34 hu
   let p36:=fun hu=>k328 hu p32
   let p37:=nn (fun hu=>k54 p11 hu p36)
   let p38:=fun hu=>k128 hu p37
   k53 p35 p38 p12
  have k404:c 46 ≠ 2 → c 47 ≠ 0 → c 51 ≠ 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k403 hu a0 a1 a2 a3 a4
   let p1:=nn (fun hu=>k72 p0 hu a0)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k179 hu a3
   let p4:=nn (fun hu=>k13 hu p2 p3)
   let p5:=fun hu=>k274 p4 hu
   let p6:=fun hu=>k292 hu p1
   let p7:=fun hu=>k215 hu a3
   let p8:=nn (fun hu=>k7 hu p6 p7)
   let p9:=nn (fun hu=>k391 p8 hu a0 a3)
   let p10:=fun hu=>k343 p9 hu
   let p11:=nn (fun hu=>k60 p5 hu p10)
   let p12:=fun hu=>k131 hu p11
   let p13:=fun hu=>k221 hu a3
   let p14:=nn (fun hu=>k48 hu p12 p13)
   let p15:=fun hu=>k323 p14 hu
   let p16:=fun hu=>k296 p9 hu
   let p17:=nn (fun hu=>k58 p15 hu p16)
   let p18:=fun hu=>k345 hu p17
   let p19:=fun hu=>k402 hu p15 p18 p13
   let p20:=fun hu=>k365 hu
   let p21:=fun hu=>k316 hu a4
   let p22:=nn (fun hu=>k67 hu p20 p21)
   let p23:=fun hu=>k254 hu p22
   let p24:=fun hu=>k399 hu a2 p23
   let p25:=fun hu=>k236 hu a4
   let p26:=nn (fun hu=>k50 hu p24 p25)
   let p27:=fun hu=>k171 p26 hu
   let p28:=nn (fun hu=>k79 p27 hu a2)
   let p29:=fun hu=>k278 hu p28
   let p30:=nn (fun hu=>k26 p19 p29 hu)
   let p31:=fun hu=>k257 hu p1
   let p32:=fun hu=>k197 hu p9
   let p33:=nn (fun hu=>k29 hu p31 p32)
   let p34:=fun hu=>k227 p33 hu
   let p35:=nn (fun hu=>k42 p34 p18 hu)
   k152 p30 p35
  have k405:c 34 = 0 → c 35 ≠ 0 → c 26 ≠ 2 → c 53 = 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k383 a0 hu a3
   let p2:=fun hu=>k385 hu p1 a2 a4
   let p3:=nn (fun hu=>k71 hu p0 p2)
   let p4:=fun hu=>k148 hu p3
   let p5:=fun hu=>k203 hu a3
   let p6:=nn (fun hu=>k35 p4 hu p5)
   let p7:=fun hu=>k307 p6 hu
   let p8:=fun hu=>k108 hu p3
   let p9:=nn (fun hu=>k15 p8 p1 hu)
   let p10:=fun hu=>k141 p9 hu
   let p11:=nn (fun hu=>k51 hu p7 p10)
   let p12:=fun hu=>k360 hu p11
   let p13:=fun hu=>k294 hu a0
   let p14:=fun hu=>k323 hu a0
   let p15:=fun hu=>k221 hu a3
   let p16:=nn (fun hu=>k48 p14 hu p15)
   let p17:=fun hu=>k131 p16 hu
   let p18:=nn (fun hu=>k60 a1 p17 hu)
   let p19:=fun hu=>k343 hu p18
   let p20:=nn (fun hu=>k38 p13 hu p19)
   let p21:=fun hu=>k146 hu p20
   let p22:=fun hu=>k215 hu a3
   k7 p12 p21 p22
  have k406:c 25 ≠ 1 → c 34 ≠ 0 → c 18 ≠ 2 → c 47 ≠ 0 → c 16 ≠ 1 → c 32 ≠ 0 → c 28 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k402 hu a1 a0 a6
   let p1:=nn (fun hu=>k26 p0 a4 hu)
   let p2:=fun hu=>k152 p1 hu
   let p3:=nn (fun hu=>k42 hu a0 p2)
   let p4:=fun hu=>k227 hu p3
   let p5:=nn (fun hu=>k29 p4 hu a2)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k174 p3 hu
   let p8:=fun hu=>k242 p1 hu
   let p9:=nn (fun hu=>k73 a3 hu p8)
   let p10:=fun hu=>k187 hu p9
   let p11:=nn (fun hu=>k61 p7 p10 hu)
   let p12:=fun hu=>k209 hu p11
   let p13:=nn (fun hu=>k28 hu p6 p12)
   let p14:=fun hu=>k265 p13 hu
   let p15:=fun hu=>k328 hu p11
   let p16:=nn (fun hu=>k54 a5 hu p15)
   let p17:=fun hu=>k128 hu p16
   k53 p14 p17 a7
  have k407:c 30 = 1 → c 26 ≠ 2 → c 21 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k35 hu p0 a2)
   let p2:=fun hu=>k380 hu
   let p3:=fun hu=>k140 hu a0
   let p4:=fun hu=>k385 hu p3 a1 a3
   let p5:=nn (fun hu=>k71 hu p2 p4)
   k148 p1 p5
  have k408:c 30 = 0 → c 47 ≠ 0 → c 51 ≠ 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=nn (fun hu=>k404 hu a1 a2 a3 a4)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k365 hu
   let p4:=fun hu=>k316 hu a4
   let p5:=nn (fun hu=>k67 hu p3 p4)
   let p6:=fun hu=>k289 hu p5
   let p7:=fun hu=>k405 hu p0 p2 a3 p6
   let p8:=fun hu=>k258 hu p1
   let p9:=fun hu=>k254 hu p5
   let p10:=fun hu=>k399 hu a2 p9
   let p11:=fun hu=>k236 hu a4
   let p12:=nn (fun hu=>k50 hu p10 p11)
   let p13:=fun hu=>k171 p12 hu
   let p14:=nn (fun hu=>k79 p13 hu a2)
   let p15:=fun hu=>k278 hu p14
   let p16:=fun hu=>k165 p12 hu
   let p17:=fun hu=>k221 hu a3
   let p18:=fun hu=>k206 hu a4
   let p19:=nn (fun hu=>k406 hu p7 p8 a1 p15 p16 p17 p18)
   let p20:=fun hu=>k228 hu p19
   let p21:=nn (fun hu=>k29 hu p20 p8)
   let p22:=fun hu=>k195 p21 hu
   let p23:=fun hu=>k360 hu a0
   let p24:=fun hu=>k215 hu a3
   let p25:=nn (fun hu=>k7 p23 hu p24)
   let p26:=fun hu=>k146 p25 hu
   let p27:=fun hu=>k345 p19 hu
   let p28:=nn (fun hu=>k58 p7 p27 hu)
   let p29:=fun hu=>k296 hu p28
   k38 p22 p26 p29
  have k409:c 35 ≠ 0 → c 47 ≠ 0 → c 51 ≠ 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k404 hu a1 a2 a3 a4)
   let p1:=fun hu=>k282 hu p0
   let p2:=fun hu=>k365 hu
   let p3:=fun hu=>k316 hu a4
   let p4:=nn (fun hu=>k67 hu p2 p3)
   let p5:=fun hu=>k289 hu p4
   let p6:=fun hu=>k405 hu a0 p1 a3 p5
   let p7:=fun hu=>k258 hu p0
   let p8:=fun hu=>k254 hu p4
   let p9:=fun hu=>k399 hu a2 p8
   let p10:=fun hu=>k236 hu a4
   let p11:=nn (fun hu=>k50 hu p9 p10)
   let p12:=fun hu=>k171 p11 hu
   let p13:=nn (fun hu=>k79 p12 hu a2)
   let p14:=fun hu=>k278 hu p13
   let p15:=fun hu=>k165 p11 hu
   let p16:=fun hu=>k221 hu a3
   let p17:=fun hu=>k206 hu a4
   let p18:=nn (fun hu=>k406 hu p6 p7 a1 p14 p15 p16 p17)
   let p19:=fun hu=>k228 hu p18
   let p20:=nn (fun hu=>k29 hu p19 p7)
   let p21:=fun hu=>k195 p20 hu
   let p22:=fun hu=>k408 hu a1 a2 a3 a4
   let p23:=fun hu=>k203 hu a3
   let p24:=fun hu=>k407 hu p1 p23 p5
   let p25:=nn (fun hu=>k51 p22 p24 hu)
   let p26:=fun hu=>k144 p25 hu
   let p27:=nn (fun hu=>k60 a0 hu p26)
   let p28:=fun hu=>k342 hu p27
   let p29:=fun hu=>k345 p18 hu
   let p30:=nn (fun hu=>k58 p6 p29 hu)
   let p31:=fun hu=>k296 hu p30
   k38 p21 p28 p31
  have k410:c 47 ≠ 0 → c 51 ≠ 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k409 hu a0 a1 a2 a3)
   let p1:=fun hu=>k274 hu p0
   let p2:=fun hu=>k179 hu a2
   let p3:=nn (fun hu=>k13 p1 hu p2)
   let p4:=fun hu=>k112 p3 hu
   let p5:=fun hu=>k408 hu a0 a1 a2 a3
   let p6:=nn (fun hu=>k404 hu a0 a1 a2 a3)
   let p7:=fun hu=>k282 hu p6
   let p8:=fun hu=>k203 hu a2
   let p9:=fun hu=>k365 hu
   let p10:=fun hu=>k316 hu a3
   let p11:=nn (fun hu=>k67 hu p9 p10)
   let p12:=fun hu=>k289 hu p11
   let p13:=fun hu=>k407 hu p7 p8 p12
   let p14:=nn (fun hu=>k51 p5 p13 hu)
   let p15:=fun hu=>k141 hu p14
   let p16:=nn (fun hu=>k15 hu p4 p15)
   let p17:=fun hu=>k380 hu
   let p18:=fun hu=>k385 hu p4 p7 p12
   let p19:=nn (fun hu=>k71 hu p17 p18)
   k108 p16 p19
  have k411:c 35 = 0 → c 30 ≠ 1 → c 26 ≠ 2 → c 7 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a3)
   let p2:=fun hu=>k112 p1 hu
   let p3:=fun hu=>k142 hu a0
   let p4:=nn (fun hu=>k51 p3 a1 hu)
   let p5:=fun hu=>k141 hu p4
   let p6:=nn (fun hu=>k15 hu p2 p5)
   let p7:=fun hu=>k380 hu
   let p8:=fun hu=>k385 hu p2 a2 a4
   let p9:=nn (fun hu=>k71 hu p7 p8)
   k108 p6 p9
  have k412:c 25 = 1 → c 18 ≠ 2 → c 23 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k228 hu a0
   let p1:=nn (fun hu=>k29 hu p0 a1)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k345 a0 hu
   let p4:=nn (fun hu=>k58 a3 p3 hu)
   let p5:=fun hu=>k296 hu p4
   k38 p2 a2 p5
  have k413:c 20 = 1 → c 8 ≠ 0 → c 50 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a3)
   let p2:=fun hu=>k114 p1 hu
   let p3:=fun hu=>k339 hu a0
   let p4:=nn (fun hu=>k14 a1 p3 hu)
   let p5:=fun hu=>k305 p4 hu
   k77 p2 a2 p5
  have k414:c 20 = 0 → c 22 ≠ 1 → c 12 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 a0 hu
   let p1:=nn (fun hu=>k46 p0 hu a3)
   let p2:=fun hu=>k105 hu p1
   let p3:=fun hu=>k91 a0 hu
   let p4:=nn (fun hu=>k37 p3 a1 hu)
   let p5:=fun hu=>k155 hu p4
   k19 a2 p2 p5
  have k415:c 33 = 1 → c 5 ≠ 0 → c 11 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=nn (fun hu=>k65 hu p0 a3)
   let p2:=fun hu=>k159 hu p1
   let p3:=fun hu=>k96 hu a0
   let p4:=nn (fun hu=>k9 a1 p3 hu)
   let p5:=fun hu=>k103 p4 hu
   k18 p2 a2 p5
  have k416:c 15 = 2 → c 49 ≠ 1 → c 43 ≠ 1 → c 11 ≠ 1 → c 33 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=nn (fun hu=>k75 hu a1 p0)
   let p2:=fun hu=>k122 hu p1
   let p3:=fun hu=>k415 hu p2 a3 a5
   let p4:=nn (fun hu=>k55 a4 p3 hu)
   let p5:=fun hu=>k250 p4 hu
   let p6:=nn (fun hu=>k69 hu a2 p5)
   let p7:=fun hu=>k180 hu p6
   let p8:=fun hu=>k97 hu p4
   let p9:=nn (fun hu=>k9 p2 hu p8)
   let p10:=fun hu=>k321 hu p9
   let p11:=fun hu=>k331 hu a0
   k5 p7 p10 p11
  have k417:c 2 = 0 → c 43 ≠ 1 → c 11 ≠ 1 → c 33 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=fun hu=>k415 hu p0 a2 a4
   let p2:=nn (fun hu=>k55 a3 p1 hu)
   let p3:=fun hu=>k180 a0 hu
   let p4:=nn (fun hu=>k69 p3 a1 hu)
   k250 p2 p4
  have k418:c 8 ≠ 0 → c 15 ≠ 2 → c 20 ≠ 0 → c 50 ≠ 1 → c 3 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k413 hu a0 a3 a5
   let p1:=nn (fun hu=>k33 a2 p0 hu)
   let p2:=fun hu=>k273 hu p1
   let p3:=nn (fun hu=>k6 hu a4 p2)
   let p4:=fun hu=>k216 p3 hu
   let p5:=fun hu=>k340 hu p1
   let p6:=nn (fun hu=>k14 a0 hu p5)
   let p7:=fun hu=>k355 p6 hu
   k23 p4 p7 a1
  have k419:c 52 = 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k398 hu a0 a1 a2
   let p1:=nn (fun hu=>k410 hu p0 a1 a2)
   let p2:=fun hu=>k85 hu p1
   let p3:=fun hu=>k337 hu a0
   let p4:=nn (fun hu=>k62 p2 hu p3)
   let p5:=fun hu=>k223 p4 hu
   let p6:=fun hu=>k134 hu p4
   let p7:=fun hu=>k365 hu
   let p8:=fun hu=>k316 hu a2
   let p9:=nn (fun hu=>k67 hu p7 p8)
   let p10:=fun hu=>k254 hu p9
   let p11:=fun hu=>k399 hu p0 p10
   let p12:=fun hu=>k236 hu a2
   let p13:=nn (fun hu=>k50 hu p11 p12)
   let p14:=fun hu=>k198 p13 hu
   let p15:=fun hu=>k90 hu a0
   let p16:=fun hu=>k417 hu p5 p6 p14 p15
   let p17:=fun hu=>k318 p4 hu
   let p18:=fun hu=>k416 hu p17 p5 p6 p14 p15
   let p19:=fun hu=>k157 hu p4
   let p20:=fun hu=>k98 hu p13
   let p21:=fun hu=>k288 hu a0
   let p22:=fun hu=>k414 hu p19 p20 p21
   let p23:=fun hu=>k238 p4 hu
   let p24:=fun hu=>k169 hu p4
   let p25:=nn (fun hu=>k418 hu p18 p22 p23 p24 p21)
   let p26:=fun hu=>k354 p25 hu
   let p27:=nn (fun hu=>k23 p26 hu p18)
   let p28:=fun hu=>k330 hu p27
   let p29:=fun hu=>k297 p25 hu
   let p30:=fun hu=>k137 hu p4
   let p31:=nn (fun hu=>k22 p29 p30 hu)
   let p32:=fun hu=>k353 hu p31
   k5 p16 p28 p32
  have k420:c 51 = 2 → c 47 ≠ 1 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k390 hu a0 a2 a3)
   let p1:=fun hu=>k258 p0 hu
   let p2:=fun hu=>k197 p0 hu
   let p3:=fun hu=>k391 hu p2 p1 a2
   let p4:=fun hu=>k215 hu a2
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=fun hu=>k146 p5 hu
   let p7:=nn (fun hu=>k38 hu p6 p2)
   let p8:=fun hu=>k294 p7 hu
   let p9:=fun hu=>k366 hu
   let p10:=fun hu=>k126 hu a0
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k332 hu p11
   let p13:=fun hu=>k221 hu a2
   let p14:=fun hu=>k382 hu p12 p13
   let p15:=nn (fun hu=>k58 p8 p14 hu)
   let p16:=nn (fun hu=>k381 p15 hu a0)
   let p17:=fun hu=>k151 hu p16
   let p18:=fun hu=>k279 hu a0
   let p19:=nn (fun hu=>k26 hu p17 p18)
   let p20:=fun hu=>k240 p19 hu
   let p21:=fun hu=>k206 hu a3
   let p22:=nn (fun hu=>k401 p0 p1 p20 p17 hu a2 p21)
   let p23:=fun hu=>k326 p22 hu
   let p24:=fun hu=>k175 p16 hu
   let p25:=nn (fun hu=>k73 p20 a1 hu)
   let p26:=fun hu=>k188 hu p25
   k61 p23 p24 p26
  have k421:c 33 ≠ 0 → c 20 ≠ 0 → c 27 ≠ 2 → c 39 ≠ 2 → c 38 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k223 a4 hu
   let p1:=fun hu=>k134 hu a4
   let p2:=fun hu=>k417 hu p0 p1 a0 a3
   let p3:=fun hu=>k318 a4 hu
   let p4:=fun hu=>k416 hu p3 p0 p1 a0 a3
   let p5:=fun hu=>k238 a4 hu
   let p6:=fun hu=>k169 hu a4
   let p7:=nn (fun hu=>k418 hu p4 a1 p5 p6 a2)
   let p8:=fun hu=>k354 p7 hu
   let p9:=nn (fun hu=>k23 p8 hu p4)
   let p10:=fun hu=>k330 hu p9
   let p11:=fun hu=>k297 p7 hu
   let p12:=fun hu=>k137 hu a4
   let p13:=nn (fun hu=>k22 p11 p12 hu)
   let p14:=fun hu=>k353 hu p13
   k5 p2 p10 p14
  have k422:c 39 ≠ 2 → c 33 ≠ 0 → c 12 ≠ 0 → c 39 ≠ 0 → c 38 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k157 hu a4
   let p1:=nn (fun hu=>k65 a3 hu a0)
   let p2:=fun hu=>k311 hu p1
   let p3:=nn (fun hu=>k19 a2 p2 hu)
   let p4:=fun hu=>k106 p3 hu
   let p5:=fun hu=>k414 hu p0 a2 p4
   k421 a1 p5 p4 a0 a4
  have k423:c 8 = 2 → c 15 ≠ 0 → c 2 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 a0 hu
   let p1:=nn (fun hu=>k22 hu a3 p0)
   let p2:=fun hu=>k351 hu p1
   let p3:=fun hu=>k356 a0 hu
   let p4:=nn (fun hu=>k23 a1 hu p3)
   let p5:=fun hu=>k330 hu p4
   k5 p2 p5 a2
  have k424:c 38 = 1 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=fun hu=>k336 a0 hu
   let p2:=fun hu=>k419 hu a1 a2
   let p3:=nn (fun hu=>k81 hu p1 p2)
   let p4:=fun hu=>k286 hu p3
   let p5:=fun hu=>k86 a0 hu
   let p6:=fun hu=>k420 hu p5 a1 a2
   let p7:=fun hu=>k365 hu
   let p8:=fun hu=>k316 hu a2
   let p9:=nn (fun hu=>k67 hu p7 p8)
   let p10:=fun hu=>k254 hu p9
   let p11:=fun hu=>k399 hu p6 p10
   let p12:=fun hu=>k236 hu a2
   let p13:=nn (fun hu=>k50 hu p11 p12)
   let p14:=fun hu=>k98 hu p13
   let p15:=fun hu=>k198 p13 hu
   let p16:=fun hu=>k88 hu p3
   let p17:=nn (fun hu=>k422 hu p15 p14 p16 a0)
   let p18:=fun hu=>k312 hu p17
   let p19:=nn (fun hu=>k19 p14 hu p18)
   let p20:=fun hu=>k105 p19 hu
   let p21:=nn (fun hu=>k46 p4 p20 hu)
   let p22:=fun hu=>k116 p21 hu
   let p23:=nn (fun hu=>k77 hu p0 p22)
   let p24:=fun hu=>k303 hu p23
   let p25:=fun hu=>k318 a0 hu
   let p26:=fun hu=>k134 hu a0
   let p27:=fun hu=>k161 hu p17
   let p28:=nn (fun hu=>k18 hu p26 p27)
   let p29:=fun hu=>k101 hu p28
   let p30:=fun hu=>k212 hu p17
   let p31:=nn (fun hu=>k55 p15 hu p30)
   let p32:=fun hu=>k96 hu p31
   let p33:=nn (fun hu=>k9 p29 p32 hu)
   let p34:=fun hu=>k124 p33 hu
   let p35:=nn (fun hu=>k75 hu p25 p34)
   let p36:=fun hu=>k117 hu p35
   let p37:=fun hu=>k322 hu p33
   let p38:=fun hu=>k137 hu a0
   let p39:=fun hu=>k423 hu p36 p37 p38
   let p40:=nn (fun hu=>k14 p24 hu p39)
   let p41:=fun hu=>k339 p40 hu
   let p42:=fun hu=>k232 hu p21
   let p43:=nn (fun hu=>k33 hu p41 p42)
   let p44:=fun hu=>k271 hu p43
   let p45:=fun hu=>k169 hu a0
   let p46:=fun hu=>k355 p40 hu
   let p47:=nn (fun hu=>k23 p36 p46 hu)
   let p48:=fun hu=>k218 hu p47
   k6 p44 p45 p48
  have k425:c 12 = 1 → c 27 ≠ 0 → c 22 ≠ 2 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=nn (fun hu=>k37 hu p0 a2)
   let p2:=fun hu=>k91 hu p1
   let p3:=fun hu=>k105 a0 hu
   let p4:=nn (fun hu=>k46 a1 p3 hu)
   let p5:=fun hu=>k232 hu p4
   k33 p2 a3 p5
  have k426:c 38 = 2 → c 33 ≠ 2 → c 8 = 1 → c 2 ≠ 2 → c 52 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k298 a2 hu
   let p1:=fun hu=>k138 hu a0
   let p2:=nn (fun hu=>k22 hu p0 p1)
   let p3:=fun hu=>k351 hu p2
   let p4:=nn (fun hu=>k5 p3 hu a3)
   let p5:=fun hu=>k181 p4 hu
   let p6:=fun hu=>k224 a0 hu
   let p7:=nn (fun hu=>k69 hu p5 p6)
   let p8:=fun hu=>k248 hu p7
   let p9:=nn (fun hu=>k55 p8 hu a1)
   let p10:=fun hu=>k211 p9 hu
   let p11:=fun hu=>k199 hu p9
   let p12:=nn (fun hu=>k50 hu p11 a5)
   let p13:=fun hu=>k98 hu p12
   let p14:=fun hu=>k304 a2 hu
   let p15:=fun hu=>k239 a0 hu
   let p16:=nn (fun hu=>k77 hu p14 p15)
   let p17:=fun hu=>k114 hu p16
   let p18:=fun hu=>k158 hu a0
   let p19:=fun hu=>k339 a2 hu
   let p20:=fun hu=>k425 hu p17 p18 p19
   let p21:=nn (fun hu=>k19 p13 p20 hu)
   let p22:=fun hu=>k312 p21 hu
   let p23:=nn (fun hu=>k65 hu p10 p22)
   let p24:=fun hu=>k88 p23 hu
   let p25:=fun hu=>k106 p21 hu
   let p26:=nn (fun hu=>k46 p17 hu p25)
   let p27:=fun hu=>k287 p26 hu
   k81 p24 p27 a4
  have k427:c 5 = 2 → c 8 = 1 → c 2 ≠ 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k424 hu a3 a4
   let p1:=fun hu=>k97 a0 hu
   let p2:=fun hu=>k419 hu a3 a4
   let p3:=fun hu=>k236 hu a4
   let p4:=fun hu=>k426 hu p1 a1 a2 p2 p3
   let p5:=nn (fun hu=>k62 hu p0 p4)
   let p6:=fun hu=>k335 p5 hu
   let p7:=nn (fun hu=>k81 p6 hu p2)
   let p8:=fun hu=>k287 hu p7
   let p9:=fun hu=>k237 p5 hu
   let p10:=fun hu=>k304 a1 hu
   let p11:=nn (fun hu=>k77 p9 p10 hu)
   let p12:=fun hu=>k116 hu p11
   let p13:=nn (fun hu=>k46 hu p8 p12)
   let p14:=fun hu=>k104 hu p13
   let p15:=fun hu=>k85 p5 hu
   let p16:=nn (fun hu=>k410 p15 hu a3 a4)
   let p17:=nn (fun hu=>k390 hu p16 a3 a4)
   let p18:=fun hu=>k365 hu
   let p19:=fun hu=>k316 hu a4
   let p20:=nn (fun hu=>k67 hu p18 p19)
   let p21:=fun hu=>k289 hu p20
   let p22:=fun hu=>k387 hu p16 a3 p21
   let p23:=nn (fun hu=>k420 p16 hu a3 a4)
   let p24:=fun hu=>k241 hu p23
   let p25:=fun hu=>k206 hu a4
   let p26:=nn (fun hu=>k401 p17 p22 p15 p24 hu a3 p25)
   let p27:=fun hu=>k165 hu p26
   let p28:=nn (fun hu=>k50 p27 hu p3)
   let p29:=fun hu=>k99 hu p28
   let p30:=nn (fun hu=>k19 p14 p29 hu)
   let p31:=fun hu=>k199 p28 hu
   let p32:=fun hu=>k133 hu p5
   let p33:=nn (fun hu=>k396 a0 p31 p32 hu)
   k312 p30 p33
  have k428:c 38 = 0 → c 27 ≠ 2 → c 5 ≠ 2 → c 20 ≠ 1 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k400 a3 a2 hu a0 a1)
   let p1:=fun hu=>k199 hu p0
   let p2:=fun hu=>k236 hu a5
   let p3:=nn (fun hu=>k50 hu p1 p2)
   let p4:=fun hu=>k85 a0 hu
   let p5:=nn (fun hu=>k410 p4 hu a4 a5)
   let p6:=nn (fun hu=>k390 hu p5 a4 a5)
   let p7:=fun hu=>k365 hu
   let p8:=fun hu=>k316 hu a5
   let p9:=nn (fun hu=>k67 hu p7 p8)
   let p10:=fun hu=>k289 hu p9
   let p11:=fun hu=>k387 hu p5 a4 p10
   let p12:=nn (fun hu=>k420 p5 hu a4 a5)
   let p13:=fun hu=>k241 hu p12
   let p14:=fun hu=>k206 hu a5
   let p15:=nn (fun hu=>k401 p6 p11 p4 p13 hu a4 p14)
   k165 p3 p15
  have k429:c 27 ≠ 2 → c 8 = 1 → c 2 ≠ 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k298 a1 hu
   let p1:=fun hu=>k427 hu a1 a2 a3 a4
   let p2:=fun hu=>k339 a1 hu
   let p3:=fun hu=>k428 hu a0 p1 p2 a3 a4
   let p4:=fun hu=>k424 hu a3 a4
   let p5:=nn (fun hu=>k62 p3 p4 hu)
   let p6:=fun hu=>k138 hu p5
   let p7:=nn (fun hu=>k22 hu p0 p6)
   let p8:=fun hu=>k351 hu p7
   let p9:=nn (fun hu=>k5 p8 hu a2)
   let p10:=fun hu=>k321 p9 hu
   let p11:=nn (fun hu=>k9 hu p10 p1)
   let p12:=fun hu=>k101 p11 hu
   let p13:=fun hu=>k135 hu p5
   let p14:=nn (fun hu=>k18 p12 hu p13)
   let p15:=fun hu=>k304 a1 hu
   let p16:=fun hu=>k239 p5 hu
   let p17:=nn (fun hu=>k77 hu p15 p16)
   let p18:=fun hu=>k114 hu p17
   let p19:=nn (fun hu=>k46 p18 hu a0)
   let p20:=fun hu=>k287 p19 hu
   let p21:=fun hu=>k419 hu a3 a4
   let p22:=nn (fun hu=>k81 hu p20 p21)
   let p23:=fun hu=>k88 hu p22
   let p24:=fun hu=>k236 hu a4
   let p25:=nn (fun hu=>k426 p5 hu a1 a2 p21 p24)
   let p26:=fun hu=>k212 p25 hu
   let p27:=nn (fun hu=>k65 p23 hu p26)
   k160 p14 p27
  have k430:c 8 = 1 → c 2 ≠ 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k298 a0 hu
   let p1:=fun hu=>k304 a0 hu
   let p2:=nn (fun hu=>k429 hu a0 a1 a2 a3)
   let p3:=fun hu=>k116 p2 hu
   let p4:=nn (fun hu=>k77 hu p1 p3)
   let p5:=fun hu=>k237 hu p4
   let p6:=fun hu=>k424 hu a2 a3
   let p7:=nn (fun hu=>k62 p5 p6 hu)
   let p8:=fun hu=>k138 hu p7
   let p9:=nn (fun hu=>k22 hu p0 p8)
   let p10:=fun hu=>k351 hu p9
   let p11:=nn (fun hu=>k5 p10 hu a1)
   let p12:=fun hu=>k321 p11 hu
   let p13:=fun hu=>k427 hu a0 a1 a2 a3
   let p14:=nn (fun hu=>k9 hu p12 p13)
   let p15:=fun hu=>k47 hu p2
   let p16:=fun hu=>k158 hu p7
   let p17:=fun hu=>k339 a0 hu
   let p18:=fun hu=>k425 hu p15 p16 p17
   let p19:=fun hu=>k106 hu p2
   let p20:=nn (fun hu=>k19 hu p18 p19)
   let p21:=fun hu=>k310 p20 hu
   let p22:=fun hu=>k419 hu a2 a3
   let p23:=fun hu=>k236 hu a3
   let p24:=nn (fun hu=>k426 p7 hu a0 a1 p22 p23)
   let p25:=fun hu=>k212 p24 hu
   let p26:=nn (fun hu=>k65 p21 hu p25)
   let p27:=fun hu=>k160 hu p26
   let p28:=fun hu=>k135 hu p7
   let p29:=nn (fun hu=>k18 hu p27 p28)
   k101 p14 p29
  have k431:c 27 = 2 → c 20 ≠ 0 → c 14 ≠ 0 → c 2 ≠ 2 → c 3 ≠ 2 → c 38 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k232 hu a0
   let p1:=nn (fun hu=>k33 a1 hu p0)
   let p2:=fun hu=>k92 p1 hu
   let p3:=fun hu=>k272 hu p1
   let p4:=nn (fun hu=>k6 hu p3 a4)
   let p5:=fun hu=>k168 p4 hu
   let p6:=nn (fun hu=>k62 p5 a5 hu)
   let p7:=fun hu=>k158 hu p6
   let p8:=nn (fun hu=>k37 hu p2 p7)
   let p9:=fun hu=>k153 hu p8
   let p10:=fun hu=>k106 hu a0
   let p11:=nn (fun hu=>k19 p9 hu p10)
   let p12:=fun hu=>k311 p11 hu
   let p13:=fun hu=>k99 p11 hu
   let p14:=nn (fun hu=>k50 hu p13 a6)
   let p15:=fun hu=>k198 p14 hu
   let p16:=fun hu=>k138 hu p6
   let p17:=nn (fun hu=>k22 a2 hu p16)
   let p18:=fun hu=>k352 hu p17
   let p19:=nn (fun hu=>k5 hu p18 a3)
   let p20:=fun hu=>k180 p19 hu
   let p21:=fun hu=>k224 p6 hu
   let p22:=nn (fun hu=>k69 p20 hu p21)
   let p23:=fun hu=>k249 hu p22
   let p24:=nn (fun hu=>k55 p15 p23 hu)
   let p25:=fun hu=>k212 p24 hu
   let p26:=nn (fun hu=>k65 hu p12 p25)
   let p27:=fun hu=>k159 hu p26
   let p28:=fun hu=>k320 p19 hu
   let p29:=fun hu=>k97 hu p24
   let p30:=nn (fun hu=>k9 p28 hu p29)
   let p31:=fun hu=>k102 p30 hu
   let p32:=fun hu=>k135 hu p6
   k18 p27 p31 p32
  have k432:c 39 = 2 → c 33 ≠ 1 → c 12 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 hu a0
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k312 hu a0
   let p4:=nn (fun hu=>k19 a2 hu p3)
   let p5:=fun hu=>k99 p4 hu
   k50 p2 p5 a3
  have k433:c 38 = 2 → c 27 ≠ 2 → c 50 ≠ 0 → c 14 ≠ 0 → c 2 ≠ 2 → c 52 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k138 hu a0
   let p1:=nn (fun hu=>k22 a3 hu p0)
   let p2:=fun hu=>k352 hu p1
   let p3:=nn (fun hu=>k5 hu p2 a4)
   let p4:=fun hu=>k320 p3 hu
   let p5:=fun hu=>k180 p3 hu
   let p6:=fun hu=>k224 a0 hu
   let p7:=nn (fun hu=>k69 p5 hu p6)
   let p8:=fun hu=>k249 hu p7
   let p9:=fun hu=>k239 a0 hu
   let p10:=nn (fun hu=>k77 a2 hu p9)
   let p11:=fun hu=>k115 hu p10
   let p12:=nn (fun hu=>k46 hu p11 a1)
   let p13:=fun hu=>k286 p12 hu
   let p14:=nn (fun hu=>k81 p13 hu a5)
   let p15:=fun hu=>k89 hu p14
   let p16:=fun hu=>k104 hu p12
   let p17:=fun hu=>k432 hu p8 p16 a6
   let p18:=nn (fun hu=>k65 hu p15 p17)
   let p19:=fun hu=>k159 hu p18
   let p20:=fun hu=>k396 hu p8 p19 p17
   let p21:=nn (fun hu=>k9 p4 hu p20)
   let p22:=fun hu=>k135 hu a0
   let p23:=nn (fun hu=>k18 p19 hu p22)
   k102 p21 p23
  have k434:c 15 = 2 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k424 hu a1 a2
   let p1:=fun hu=>k331 hu a0
   let p2:=fun hu=>k430 hu p1 a1 a2
   let p3:=fun hu=>k356 hu a0
   let p4:=nn (fun hu=>k14 hu p2 p3)
   let p5:=fun hu=>k338 p4 hu
   let p6:=fun hu=>k297 p4 hu
   let p7:=fun hu=>k218 hu a0
   let p8:=fun hu=>k236 hu a2
   let p9:=fun hu=>k431 hu p5 p6 p1 p7 p0 p8
   let p10:=fun hu=>k303 p4 hu
   let p11:=fun hu=>k419 hu a1 a2
   let p12:=fun hu=>k433 hu p9 p10 p6 p1 p11 p8
   let p13:=nn (fun hu=>k62 hu p0 p12)
   let p14:=fun hu=>k168 hu p13
   let p15:=nn (fun hu=>k6 p14 hu p7)
   let p16:=fun hu=>k272 p15 hu
   let p17:=nn (fun hu=>k428 p13 p9 hu p16 a1 a2)
   let p18:=fun hu=>k85 p13 hu
   let p19:=nn (fun hu=>k410 p18 hu a1 a2)
   let p20:=nn (fun hu=>k390 hu p19 a1 a2)
   let p21:=fun hu=>k365 hu
   let p22:=fun hu=>k316 hu a2
   let p23:=nn (fun hu=>k67 hu p21 p22)
   let p24:=fun hu=>k289 hu p23
   let p25:=fun hu=>k387 hu p19 a1 p24
   let p26:=nn (fun hu=>k420 p19 hu a1 a2)
   let p27:=fun hu=>k241 hu p26
   let p28:=fun hu=>k206 hu a2
   let p29:=nn (fun hu=>k401 p20 p25 p18 p27 hu a1 p28)
   let p30:=fun hu=>k165 hu p29
   let p31:=nn (fun hu=>k50 p30 hu p8)
   let p32:=fun hu=>k199 p31 hu
   let p33:=fun hu=>k133 hu p13
   let p34:=nn (fun hu=>k396 p17 p32 p33 hu)
   let p35:=fun hu=>k335 p13 hu
   let p36:=nn (fun hu=>k81 p35 hu p11)
   let p37:=fun hu=>k287 hu p36
   let p38:=nn (fun hu=>k46 hu p37 p9)
   let p39:=fun hu=>k104 hu p38
   k432 p34 p32 p39 p8
  have k435:c 38 = 0 → c 5 ≠ 2 → c 27 ≠ 2 → c 33 ≠ 1 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k85 a0 hu
   let p1:=nn (fun hu=>k410 p0 hu a4 a5)
   let p2:=nn (fun hu=>k390 hu p1 a4 a5)
   let p3:=fun hu=>k365 hu
   let p4:=fun hu=>k316 hu a5
   let p5:=nn (fun hu=>k67 hu p3 p4)
   let p6:=fun hu=>k289 hu p5
   let p7:=fun hu=>k387 hu p1 a4 p6
   let p8:=nn (fun hu=>k420 p1 hu a4 a5)
   let p9:=fun hu=>k241 hu p8
   let p10:=fun hu=>k206 hu a5
   let p11:=nn (fun hu=>k401 p2 p7 p0 p9 hu a4 p10)
   let p12:=fun hu=>k165 hu p11
   let p13:=nn (fun hu=>k400 hu a1 a3 a0 a2)
   let p14:=fun hu=>k156 hu a0
   let p15:=nn (fun hu=>k392 p13 hu p14 a2)
   let p16:=fun hu=>k99 p15 hu
   let p17:=fun hu=>k236 hu a5
   k50 p12 p16 p17
  have k436:c 27 = 0 → c 33 ≠ 1 → c 39 ≠ 2 → c 49 ≠ 1 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=fun hu=>k419 hu a4 a5
   let p2:=nn (fun hu=>k81 p0 hu p1)
   let p3:=fun hu=>k89 hu p2
   let p4:=nn (fun hu=>k65 hu p3 a2)
   let p5:=fun hu=>k159 hu p4
   let p6:=fun hu=>k396 hu a1 p5 a2
   let p7:=fun hu=>k47 a0 hu
   let p8:=fun hu=>k435 hu p6 p7 a1 a4 a5
   let p9:=fun hu=>k424 hu a4 a5
   let p10:=nn (fun hu=>k62 p8 p9 hu)
   let p11:=fun hu=>k319 p10 hu
   let p12:=nn (fun hu=>k75 hu a3 p11)
   let p13:=fun hu=>k122 hu p12
   let p14:=fun hu=>k135 hu p10
   let p15:=nn (fun hu=>k18 p5 hu p14)
   let p16:=fun hu=>k102 hu p15
   k9 p13 p16 p6
  have k437:c 27 ≠ 2 → c 27 ≠ 0 → c 3 ≠ 1 → c 15 ≠ 2 → c 38 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k46 a1 hu a0)
   let p1:=fun hu=>k115 p0 hu
   let p2:=fun hu=>k287 p0 hu
   let p3:=nn (fun hu=>k81 hu p2 a5)
   let p4:=fun hu=>k335 hu p3
   let p5:=nn (fun hu=>k62 p4 a4 hu)
   let p6:=fun hu=>k239 p5 hu
   let p7:=nn (fun hu=>k77 hu p1 p6)
   let p8:=fun hu=>k303 hu p7
   let p9:=fun hu=>k170 hu p5
   let p10:=nn (fun hu=>k6 hu a2 p9)
   let p11:=fun hu=>k271 p10 hu
   k418 p8 a3 p11 p1 a2 a0
  have k438:c 38 = 2 → c 5 ≠ 2 → c 11 ≠ 0 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k319 a0 hu
   let p1:=nn (fun hu=>k75 hu a3 p0)
   let p2:=fun hu=>k122 hu p1
   let p3:=fun hu=>k135 hu a0
   let p4:=nn (fun hu=>k18 a2 hu p3)
   let p5:=fun hu=>k102 hu p4
   k9 p2 p5 a1
  have k439:c 33 ≠ 1 → c 12 ≠ 0 → c 39 ≠ 2 → c 15 = 1 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k424 hu a4 a5
   let p1:=fun hu=>k118 a3 hu
   let p2:=fun hu=>k436 hu a0 a2 p1 a4 a5
   let p3:=fun hu=>k217 hu a3
   let p4:=fun hu=>k25 a3 hu
   let p5:=fun hu=>k419 hu a4 a5
   let p6:=nn (fun hu=>k437 hu p2 p3 p4 p0 p5)
   let p7:=fun hu=>k106 hu p6
   let p8:=nn (fun hu=>k19 a1 hu p7)
   let p9:=fun hu=>k311 p8 hu
   let p10:=nn (fun hu=>k65 hu p9 a2)
   let p11:=fun hu=>k159 hu p10
   let p12:=fun hu=>k396 hu a0 p11 a2
   let p13:=fun hu=>k438 hu p12 p11 p1
   let p14:=nn (fun hu=>k62 hu p0 p13)
   let p15:=fun hu=>k85 p14 hu
   let p16:=nn (fun hu=>k410 p15 hu a4 a5)
   let p17:=nn (fun hu=>k390 hu p16 a4 a5)
   let p18:=fun hu=>k365 hu
   let p19:=fun hu=>k316 hu a5
   let p20:=nn (fun hu=>k67 hu p18 p19)
   let p21:=fun hu=>k289 hu p20
   let p22:=fun hu=>k387 hu p16 a4 p21
   let p23:=nn (fun hu=>k420 p16 hu a4 a5)
   let p24:=fun hu=>k241 hu p23
   let p25:=fun hu=>k99 p8 hu
   let p26:=fun hu=>k236 hu a5
   let p27:=nn (fun hu=>k50 hu p25 p26)
   let p28:=fun hu=>k165 p27 hu
   let p29:=fun hu=>k206 hu a5
   k401 p17 p22 p15 p24 p28 a4 p29
  have k440:c 47 ≠ 0 → c 32 ≠ 0 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k410 a0 hu a2 a3)
   let p1:=nn (fun hu=>k390 hu p0 a2 a3)
   let p2:=fun hu=>k365 hu
   let p3:=fun hu=>k316 hu a3
   let p4:=nn (fun hu=>k67 hu p2 p3)
   let p5:=fun hu=>k289 hu p4
   let p6:=fun hu=>k387 hu p0 a2 p5
   let p7:=nn (fun hu=>k420 p0 hu a2 a3)
   let p8:=fun hu=>k241 hu p7
   let p9:=fun hu=>k206 hu a3
   k401 p1 p6 a0 p8 a1 a2 p9
  have k441:c 33 = 1 → c 39 ≠ 2 → c 15 = 1 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k249 a0 hu
   let p1:=fun hu=>k199 hu a0
   let p2:=fun hu=>k236 hu a4
   let p3:=nn (fun hu=>k50 hu p1 p2)
   let p4:=fun hu=>k165 p3 hu
   let p5:=nn (fun hu=>k440 hu p4 a3 a4)
   let p6:=fun hu=>k85 hu p5
   let p7:=fun hu=>k424 hu a3 a4
   let p8:=nn (fun hu=>k62 p6 p7 hu)
   let p9:=fun hu=>k224 p8 hu
   let p10:=nn (fun hu=>k69 hu p0 p9)
   let p11:=fun hu=>k180 hu p10
   let p12:=fun hu=>k330 hu a2
   let p13:=fun hu=>k211 a0 hu
   let p14:=nn (fun hu=>k65 hu p13 a1)
   let p15:=fun hu=>k159 hu p14
   let p16:=fun hu=>k118 a2 hu
   let p17:=nn (fun hu=>k438 p8 hu p15 p16)
   let p18:=fun hu=>k322 hu p17
   k5 p11 p12 p18
  have k442:c 39 ≠ 2 → c 15 = 1 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k217 hu a1
   let p1:=fun hu=>k441 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k439 p1 hu a0 a1 a2 a3)
   let p3:=fun hu=>k310 p2 hu
   let p4:=nn (fun hu=>k65 p3 hu a0)
   let p5:=fun hu=>k89 p4 hu
   let p6:=fun hu=>k419 hu a2 a3
   let p7:=nn (fun hu=>k81 hu p5 p6)
   let p8:=fun hu=>k335 hu p7
   let p9:=fun hu=>k424 hu a2 a3
   let p10:=nn (fun hu=>k62 p8 p9 hu)
   let p11:=fun hu=>k170 hu p10
   let p12:=nn (fun hu=>k6 hu p0 p11)
   let p13:=fun hu=>k271 p12 hu
   let p14:=fun hu=>k153 p2 hu
   let p15:=fun hu=>k158 hu p10
   let p16:=nn (fun hu=>k37 p14 hu p15)
   let p17:=fun hu=>k92 hu p16
   let p18:=fun hu=>k118 a1 hu
   let p19:=fun hu=>k436 hu p1 a0 p18 a2 a3
   let p20:=fun hu=>k25 a1 hu
   let p21:=nn (fun hu=>k437 hu p19 p0 p20 p9 p6)
   let p22:=fun hu=>k232 hu p21
   k33 p13 p17 p22
  have k443:c 12 = 0 → c 38 = 2 → c 3 ≠ 1 → c 15 ≠ 2 → c 38 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k170 hu a1
   let p1:=nn (fun hu=>k6 hu a2 p0)
   let p2:=fun hu=>k271 p1 hu
   let p3:=fun hu=>k153 a0 hu
   let p4:=fun hu=>k158 hu a1
   let p5:=nn (fun hu=>k37 p3 hu p4)
   let p6:=fun hu=>k92 hu p5
   let p7:=fun hu=>k104 a0 hu
   let p8:=nn (fun hu=>k437 hu p7 a2 a3 a4 a5)
   let p9:=fun hu=>k232 hu p8
   k33 p2 p6 p9
  have k444:c 38 = 2 → c 39 = 2 → c 2 ≠ 1 → c 3 ≠ 1 → c 49 ≠ 1 → c 15 ≠ 2 → c 38 ≠ 1 → c 52 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k443 hu a0 a3 a5 a6 a7
   let p1:=nn (fun hu=>k432 a1 hu p0 a8)
   let p2:=fun hu=>k249 p1 hu
   let p3:=fun hu=>k224 a0 hu
   let p4:=nn (fun hu=>k69 hu p2 p3)
   let p5:=fun hu=>k180 hu p4
   let p6:=fun hu=>k319 a0 hu
   let p7:=nn (fun hu=>k75 hu a4 p6)
   let p8:=fun hu=>k122 hu p7
   let p9:=fun hu=>k96 hu p1
   let p10:=nn (fun hu=>k9 p8 p9 hu)
   let p11:=fun hu=>k322 hu p10
   k5 p5 a2 p11
  have k445:c 15 = 1 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k424 hu a1 a2
   let p1:=nn (fun hu=>k442 hu a0 a1 a2)
   let p2:=fun hu=>k330 hu a0
   let p3:=fun hu=>k217 hu a0
   let p4:=fun hu=>k118 a0 hu
   let p5:=fun hu=>k25 a0 hu
   let p6:=fun hu=>k419 hu a1 a2
   let p7:=fun hu=>k236 hu a2
   let p8:=fun hu=>k444 hu p1 p2 p3 p4 p5 p0 p6 p7
   let p9:=nn (fun hu=>k62 hu p0 p8)
   let p10:=fun hu=>k133 hu p9
   let p11:=fun hu=>k161 hu p1
   let p12:=nn (fun hu=>k18 p10 hu p11)
   let p13:=fun hu=>k102 hu p12
   let p14:=fun hu=>k317 p9 hu
   let p15:=nn (fun hu=>k75 p14 p4 hu)
   let p16:=fun hu=>k124 hu p15
   let p17:=nn (fun hu=>k9 hu p13 p16)
   let p18:=fun hu=>k95 p17 hu
   let p19:=fun hu=>k85 p9 hu
   let p20:=nn (fun hu=>k440 p19 hu a1 a2)
   let p21:=fun hu=>k165 hu p20
   let p22:=nn (fun hu=>k50 p21 hu p7)
   let p23:=fun hu=>k199 p22 hu
   let p24:=fun hu=>k212 hu p1
   k55 p18 p23 p24
  have k446:c 2 ≠ 2 → c 14 ≠ 0 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k445 hu a2 a3
   let p1:=fun hu=>k434 hu a2 a3
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k329 hu p2
   let p4:=nn (fun hu=>k5 p3 hu a0)
   let p5:=fun hu=>k352 p4 hu
   let p6:=fun hu=>k354 hu p2
   let p7:=fun hu=>k430 hu a0 a2 a3
   let p8:=nn (fun hu=>k14 p6 p7 hu)
   let p9:=fun hu=>k299 p8 hu
   k22 a1 p5 p9
  have k447:c 38 = 0 → c 53 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k85 a0 hu
   let p1:=nn (fun hu=>k440 p0 hu a1 a2)
   let p2:=fun hu=>k165 hu p1
   let p3:=fun hu=>k236 hu a2
   let p4:=nn (fun hu=>k50 p2 hu p3)
   let p5:=fun hu=>k199 p4 hu
   let p6:=fun hu=>k99 hu p4
   let p7:=fun hu=>k136 hu a0
   let p8:=nn (fun hu=>k446 hu p7 a1 a2)
   let p9:=fun hu=>k322 p8 hu
   let p10:=nn (fun hu=>k435 a0 p9 hu p5 a1 a2)
   let p11:=fun hu=>k106 hu p10
   let p12:=nn (fun hu=>k19 hu p6 p11)
   let p13:=fun hu=>k310 p12 hu
   let p14:=fun hu=>k335 a0 hu
   let p15:=fun hu=>k419 hu a1 a2
   let p16:=nn (fun hu=>k81 p14 hu p15)
   let p17:=fun hu=>k89 hu p16
   let p18:=nn (fun hu=>k65 p13 p17 hu)
   let p19:=fun hu=>k212 hu p18
   let p20:=nn (fun hu=>k55 hu p5 p19)
   let p21:=fun hu=>k95 hu p20
   let p22:=fun hu=>k133 hu a0
   let p23:=fun hu=>k161 hu p18
   let p24:=nn (fun hu=>k18 p22 hu p23)
   let p25:=fun hu=>k102 hu p24
   k9 p21 p25 p9
  have k448:c 39 = 2 → c 12 ≠ 1 → c 33 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k312 hu a0
   let p1:=nn (fun hu=>k19 hu a1 p0)
   let p2:=fun hu=>k98 p1 hu
   let p3:=fun hu=>k212 hu a0
   let p4:=nn (fun hu=>k55 a2 hu p3)
   let p5:=fun hu=>k199 hu p4
   k50 p2 p5 a3
  have k449:c 27 ≠ 0 → c 39 ≠ 1 → c 33 ≠ 0 → c 20 ≠ 1 → c 22 ≠ 2 → c 52 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k425 hu a0 a4 a3
   let p1:=fun hu=>k448 hu p0 a2 a6
   let p2:=nn (fun hu=>k65 hu a1 p1)
   let p3:=fun hu=>k88 p2 hu
   let p4:=nn (fun hu=>k81 p3 hu a5)
   let p5:=fun hu=>k287 hu p4
   let p6:=fun hu=>k310 hu p2
   let p7:=nn (fun hu=>k19 p6 p0 hu)
   let p8:=fun hu=>k106 p7 hu
   k46 a0 p5 p8
  have k450:c 27 = 0 → c 20 ≠ 1 → c 50 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 a0 hu
   let p1:=nn (fun hu=>k77 p0 hu a2)
   let p2:=fun hu=>k304 hu p1
   let p3:=fun hu=>k230 hu a0
   let p4:=nn (fun hu=>k33 p3 a1 hu)
   let p5:=fun hu=>k340 hu p4
   k14 a3 p2 p5
  have k451:c 33 ≠ 0 → c 27 ≠ 0 → c 5 ≠ 1 → c 20 ≠ 1 → c 22 ≠ 2 → c 11 ≠ 2 → c 52 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k449 a1 hu a0 a3 a4 a6 a7)
   let p1:=fun hu=>k160 hu p0
   let p2:=nn (fun hu=>k18 hu p1 a5)
   let p3:=fun hu=>k101 hu p2
   let p4:=fun hu=>k211 hu p0
   let p5:=nn (fun hu=>k55 a0 p4 hu)
   let p6:=fun hu=>k97 hu p5
   k9 p3 a2 p6
  have k452:c 53 = 2 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k445 hu a0 a1
   let p1:=fun hu=>k434 hu a0 a1
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k329 hu p2
   let p4:=fun hu=>k216 hu p2
   let p5:=fun hu=>k447 hu a0 a1
   let p6:=fun hu=>k424 hu a0 a1
   let p7:=nn (fun hu=>k62 p5 p6 hu)
   let p8:=fun hu=>k170 hu p7
   let p9:=nn (fun hu=>k6 p4 hu p8)
   let p10:=fun hu=>k272 p9 hu
   let p11:=fun hu=>k239 p7 hu
   let p12:=fun hu=>k354 hu p2
   let p13:=fun hu=>k450 hu p10 p11 p12
   let p14:=fun hu=>k117 p2 hu
   let p15:=fun hu=>k319 p7 hu
   let p16:=nn (fun hu=>k75 p14 hu p15)
   let p17:=fun hu=>k123 hu p16
   let p18:=fun hu=>k158 hu p7
   let p19:=fun hu=>k135 hu p7
   let p20:=fun hu=>k419 hu a0 a1
   let p21:=fun hu=>k236 hu a1
   let p22:=nn (fun hu=>k451 hu p13 p17 p10 p18 p19 p20 p21)
   let p23:=fun hu=>k248 p22 hu
   let p24:=fun hu=>k224 p7 hu
   let p25:=nn (fun hu=>k69 p23 hu p24)
   let p26:=fun hu=>k181 hu p25
   let p27:=fun hu=>k95 hu p22
   let p28:=nn (fun hu=>k9 p27 p17 hu)
   let p29:=fun hu=>k322 hu p28
   k5 p3 p26 p29
  have k453:c 2 ≠ 2 → c 8 ≠ 0 → c 15 ≠ 1 → c 2 ≠ 1 → c 38 = 2 → c 52 ≠ 2 → c 33 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k426 a4 a6 hu a0 a5 a7
   let p1:=nn (fun hu=>k14 a1 p0 hu)
   let p2:=nn (fun hu=>k5 hu a3 a0)
   let p3:=fun hu=>k329 p2 hu
   let p4:=nn (fun hu=>k23 p3 a2 hu)
   k356 p1 p4
  have k454:c 2 = 2 → c 15 ≠ 1 → c 49 ≠ 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k331 a0 hu
   let p1:=nn (fun hu=>k23 hu a1 p0)
   let p2:=fun hu=>k117 p1 hu
   let p3:=fun hu=>k322 a0 hu
   let p4:=nn (fun hu=>k9 a3 hu p3)
   let p5:=fun hu=>k123 p4 hu
   k75 p2 p5 a2
  have k455:c 15 ≠ 1 → c 38 = 2 → c 52 ≠ 2 → c 33 = 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 a1 hu
   let p1:=fun hu=>k95 hu a3
   let p2:=fun hu=>k454 hu a0 p0 p1
   let p3:=fun hu=>k248 a3 hu
   let p4:=fun hu=>k224 a1 hu
   let p5:=nn (fun hu=>k69 p3 hu p4)
   let p6:=fun hu=>k181 hu p5
   let p7:=fun hu=>k57 a3 hu
   let p8:=nn (fun hu=>k453 p2 hu a0 p6 a1 a2 p7 a4)
   let p9:=fun hu=>k338 p8 hu
   let p10:=fun hu=>k297 p8 hu
   let p11:=fun hu=>k170 hu a1
   let p12:=fun hu=>k64 hu a1
   let p13:=fun hu=>k431 hu p9 p10 p2 p11 p12 a4
   let p14:=fun hu=>k303 p8 hu
   k433 a1 p13 p14 p10 p2 a2 a4
  have k456:c 38 = 2 → c 52 ≠ 2 → c 27 ≠ 0 → c 33 = 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k455 hu a0 a1 a3 a4)
   let p1:=fun hu=>k217 hu p0
   let p2:=fun hu=>k25 p0 hu
   let p3:=fun hu=>k64 hu a0
   let p4:=fun hu=>k443 hu a0 p1 p2 p3 a1
   let p5:=fun hu=>k198 hu a3
   let p6:=nn (fun hu=>k50 p5 hu a4)
   let p7:=fun hu=>k99 hu p6
   let p8:=nn (fun hu=>k19 p4 p7 hu)
   let p9:=nn (fun hu=>k437 hu a2 p1 p2 p3 a1)
   k106 p8 p9
  have k457:c 38 = 0 → c 49 ≠ 1 → c 52 ≠ 2 → c 33 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 hu a0
   let p1:=fun hu=>k95 hu a3
   let p2:=fun hu=>k317 a0 hu
   let p3:=nn (fun hu=>k75 p2 a1 hu)
   let p4:=fun hu=>k124 hu p3
   let p5:=nn (fun hu=>k9 p1 hu p4)
   let p6:=fun hu=>k102 p5 hu
   let p7:=fun hu=>k210 a3 hu
   let p8:=fun hu=>k335 a0 hu
   let p9:=nn (fun hu=>k81 p8 hu a2)
   let p10:=fun hu=>k89 hu p9
   let p11:=nn (fun hu=>k65 p7 p10 hu)
   let p12:=fun hu=>k161 hu p11
   k18 p0 p6 p12
  have k458:c 18 = 2 → c 46 ≠ 2 → c 9 ≠ 0 → c 26 ≠ 2 → c 34 ≠ 2 → c 25 ≠ 1 → c 17 ≠ 1 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k191 hu a0
   let p1:=nn (fun hu=>k28 hu a6 p0)
   let p2:=fun hu=>k261 p1 hu
   let p3:=nn (fun hu=>k44 p2 hu a3)
   let p4:=fun hu=>k281 p3 hu
   let p5:=nn (fun hu=>k72 hu p4 a1)
   let p6:=fun hu=>k245 hu p5
   let p7:=fun hu=>k358 hu p3
   let p8:=nn (fun hu=>k15 a2 p7 hu)
   let p9:=fun hu=>k113 hu p8
   let p10:=nn (fun hu=>k13 p6 hu p9)
   let p11:=fun hu=>k229 a0 hu
   let p12:=nn (fun hu=>k42 hu a5 p11)
   let p13:=fun hu=>k344 p12 hu
   let p14:=nn (fun hu=>k58 p13 hu a4)
   let p15:=fun hu=>k295 hu p14
   let p16:=fun hu=>k197 a0 hu
   let p17:=nn (fun hu=>k38 hu p15 p16)
   let p18:=fun hu=>k341 p17 hu
   let p19:=nn (fun hu=>k382 p14 a7 hu)
   let p20:=fun hu=>k132 p19 hu
   let p21:=nn (fun hu=>k60 p18 hu p20)
   k275 p10 p21
  have k459:c 23 = 0 → c 35 ≠ 2 → c 18 ≠ 2 → c 46 ≠ 2 → c 24 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k260 a4 hu
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k108 hu p2
   let p4:=fun hu=>k195 hu a0
   let p5:=nn (fun hu=>k29 p4 hu a2)
   let p6:=fun hu=>k257 p5 hu
   let p7:=nn (fun hu=>k72 hu p6 a3)
   let p8:=fun hu=>k280 hu p7
   let p9:=fun hu=>k253 a4 hu
   let p10:=nn (fun hu=>k44 p8 hu p9)
   let p11:=fun hu=>k358 hu p10
   let p12:=fun hu=>k245 hu p7
   let p13:=fun hu=>k341 a0 hu
   let p14:=nn (fun hu=>k60 p13 hu a1)
   let p15:=fun hu=>k275 hu p14
   let p16:=nn (fun hu=>k13 p12 p15 hu)
   let p17:=fun hu=>k113 p16 hu
   k15 p3 p11 p17
  have k460:c 9 = 2 → c 35 = 1 → c 4 ≠ 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 hu a1
   let p1:=fun hu=>k141 a0 hu
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k360 hu p2
   let p4:=nn (fun hu=>k7 p3 hu a2)
   let p5:=fun hu=>k275 hu a1
   let p6:=fun hu=>k113 hu a0
   let p7:=nn (fun hu=>k13 hu p5 p6)
   let p8:=fun hu=>k177 p7 hu
   let p9:=nn (fun hu=>k82 p8 hu a3)
   k214 p4 p9
  have k461:c 35 = 1 → c 4 ≠ 2 → c 46 ≠ 2 → c 24 = 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k260 a3 hu
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k148 hu p2
   let p4:=fun hu=>k108 hu p2
   let p5:=fun hu=>k460 hu a0 a1 a4
   let p6:=nn (fun hu=>k15 p4 hu p5)
   let p7:=fun hu=>k358 p6 hu
   let p8:=fun hu=>k253 a3 hu
   let p9:=nn (fun hu=>k44 hu p7 p8)
   let p10:=fun hu=>k280 p9 hu
   let p11:=nn (fun hu=>k72 p10 hu a2)
   let p12:=fun hu=>k292 hu p11
   let p13:=nn (fun hu=>k7 hu p12 a1)
   let p14:=fun hu=>k213 p13 hu
   let p15:=nn (fun hu=>k82 p14 hu a4)
   let p16:=fun hu=>k202 hu p15
   let p17:=fun hu=>k360 p13 hu
   let p18:=fun hu=>k143 hu a0
   let p19:=nn (fun hu=>k51 p17 p18 hu)
   let p20:=fun hu=>k308 hu p19
   k35 p3 p16 p20
  have k462:c 9 = 1 → c 30 ≠ 0 → c 4 ≠ 2 → c 46 ≠ 2 → c 24 = 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k358 a0 hu
   let p1:=fun hu=>k253 a4 hu
   let p2:=nn (fun hu=>k44 hu p0 p1)
   let p3:=fun hu=>k280 p2 hu
   let p4:=nn (fun hu=>k72 p3 hu a3)
   let p5:=fun hu=>k292 hu p4
   let p6:=nn (fun hu=>k7 hu p5 a2)
   let p7:=fun hu=>k109 a0 hu
   let p8:=fun hu=>k260 a4 hu
   let p9:=nn (fun hu=>k71 hu p7 p8)
   let p10:=fun hu=>k148 hu p9
   let p11:=fun hu=>k140 a0 hu
   let p12:=nn (fun hu=>k51 a1 p11 hu)
   let p13:=fun hu=>k308 hu p12
   let p14:=nn (fun hu=>k35 p10 hu p13)
   let p15:=fun hu=>k202 p14 hu
   let p16:=nn (fun hu=>k82 hu p15 a5)
   k213 p6 p16
  have k463:c 34 = 1 → c 18 ≠ 2 → c 46 ≠ 2 → c 24 = 2 → c 0 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k382 a0 a4 hu)
   let p1:=fun hu=>k132 p0 hu
   let p2:=fun hu=>k459 hu p1 a1 a2 a3
   let p3:=fun hu=>k295 hu a0
   let p4:=nn (fun hu=>k38 p2 p3 hu)
   let p5:=fun hu=>k147 hu p4
   let p6:=fun hu=>k452 hu a5
   let p7:=fun hu=>k461 hu p5 a2 a3 p6
   let p8:=nn (fun hu=>k60 hu p7 p1)
   let p9:=fun hu=>k253 a3 hu
   let p10:=fun hu=>k380 hu
   let p11:=fun hu=>k260 a3 hu
   let p12:=nn (fun hu=>k71 hu p10 p11)
   let p13:=fun hu=>k108 hu p12
   let p14:=fun hu=>k142 hu p8
   let p15:=fun hu=>k462 hu p14 p5 a2 a3 p6
   let p16:=nn (fun hu=>k15 p13 p15 hu)
   let p17:=fun hu=>k113 hu p16
   let p18:=fun hu=>k41 hu a3
   let p19:=nn (fun hu=>k411 p8 hu p9 p17 p18)
   let p20:=fun hu=>k361 hu p19
   let p21:=nn (fun hu=>k7 hu p20 p5)
   let p22:=fun hu=>k274 hu p8
   let p23:=nn (fun hu=>k13 p22 hu p17)
   let p24:=fun hu=>k178 p23 hu
   let p25:=nn (fun hu=>k82 hu p24 p6)
   k213 p21 p25
  have k464:c 23 = 2 → c 46 ≠ 2 → c 24 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k147 hu a0
   let p1:=fun hu=>k452 hu a3
   let p2:=fun hu=>k461 hu p0 a1 a2 p1
   let p3:=fun hu=>k343 a0 hu
   let p4:=nn (fun hu=>k60 hu p2 p3)
   let p5:=fun hu=>k253 a2 hu
   let p6:=fun hu=>k380 hu
   let p7:=fun hu=>k260 a2 hu
   let p8:=nn (fun hu=>k71 hu p6 p7)
   let p9:=fun hu=>k108 hu p8
   let p10:=fun hu=>k142 hu p4
   let p11:=fun hu=>k462 hu p10 p0 a1 a2 p1
   let p12:=nn (fun hu=>k15 p9 p11 hu)
   let p13:=fun hu=>k113 hu p12
   let p14:=fun hu=>k41 hu a2
   let p15:=nn (fun hu=>k411 p4 hu p5 p13 p14)
   let p16:=fun hu=>k361 hu p15
   let p17:=nn (fun hu=>k7 hu p16 p0)
   let p18:=fun hu=>k274 hu p4
   let p19:=nn (fun hu=>k13 p18 hu p13)
   let p20:=fun hu=>k178 p19 hu
   let p21:=nn (fun hu=>k82 hu p20 p1)
   k213 p17 p21
  have k465:c 35 = 0 → c 7 ≠ 1 → c 46 ≠ 2 → c 24 = 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k260 a3 hu
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k108 hu p2
   let p4:=fun hu=>k274 hu a0
   let p5:=nn (fun hu=>k13 p4 a1 hu)
   let p6:=fun hu=>k113 p5 hu
   let p7:=nn (fun hu=>k15 p3 hu p6)
   let p8:=fun hu=>k142 hu a0
   let p9:=nn (fun hu=>k462 p7 p8 hu a2 a3 a4)
   let p10:=fun hu=>k140 p7 hu
   let p11:=nn (fun hu=>k51 p8 p10 hu)
   k362 p9 p11
  have k466:c 46 ≠ 2 → c 34 ≠ 2 → c 24 = 2 → c 25 ≠ 1 → c 17 ≠ 1 → c 0 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k260 a2 hu
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k108 hu p2
   let p4:=fun hu=>k253 a2 hu
   let p5:=fun hu=>k458 hu a0 p3 p4 a1 a3 a4 a5
   let p6:=fun hu=>k463 hu p5 a0 a2 a5 a6
   let p7:=nn (fun hu=>k58 hu p6 a1)
   let p8:=fun hu=>k294 hu p7
   let p9:=fun hu=>k464 hu a0 a2 a6
   let p10:=nn (fun hu=>k38 p8 hu p9)
   let p11:=fun hu=>k196 hu p10
   let p12:=nn (fun hu=>k29 hu p11 p5)
   let p13:=fun hu=>k256 p12 hu
   let p14:=nn (fun hu=>k72 p13 hu a0)
   let p15:=fun hu=>k246 hu p14
   let p16:=fun hu=>k452 hu a6
   let p17:=fun hu=>k465 hu p15 a0 a2 p16
   let p18:=fun hu=>k342 p10 hu
   let p19:=nn (fun hu=>k60 p17 p18 hu)
   let p20:=fun hu=>k276 hu p19
   let p21:=nn (fun hu=>k13 hu p15 p20)
   let p22:=fun hu=>k177 p21 hu
   let p23:=fun hu=>k323 hu p7
   let p24:=fun hu=>k132 hu p19
   let p25:=nn (fun hu=>k48 p23 hu p24)
   let p26:=fun hu=>k220 p25 hu
   k82 p22 p26 p16
  have k467:c 53 = 1 → c 35 ≠ 0 → c 4 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k202 hu a0
   let p2:=nn (fun hu=>k35 a3 p1 hu)
   let p3:=fun hu=>k226 hu p2
   let p4:=nn (fun hu=>k17 hu p0 p3)
   let p5:=fun hu=>k301 p4 hu
   let p6:=fun hu=>k220 hu a0
   let p7:=nn (fun hu=>k48 p5 p6 hu)
   let p8:=fun hu=>k214 hu a0
   let p9:=nn (fun hu=>k7 hu p8 a2)
   let p10:=fun hu=>k360 p9 hu
   let p11:=fun hu=>k308 p2 hu
   let p12:=nn (fun hu=>k51 p10 hu p11)
   let p13:=fun hu=>k143 p12 hu
   let p14:=nn (fun hu=>k60 a1 p13 hu)
   k132 p7 p14
  have k468:c 35 ≠ 0 → c 4 ≠ 2 → c 7 ≠ 2 → c 21 ≠ 0 → c 34 ≠ 2 → c 0 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k467 hu a0 a1 a3
   let p1:=nn (fun hu=>k82 hu p0 a6)
   let p2:=fun hu=>k213 hu p1
   let p3:=nn (fun hu=>k7 p2 hu a1)
   let p4:=fun hu=>k146 p3 hu
   let p5:=fun hu=>k177 hu p1
   let p6:=nn (fun hu=>k13 p5 hu a2)
   let p7:=fun hu=>k275 p6 hu
   let p8:=nn (fun hu=>k60 a0 p7 hu)
   let p9:=fun hu=>k343 hu p8
   let p10:=nn (fun hu=>k38 hu p4 p9)
   let p11:=fun hu=>k132 hu p8
   let p12:=fun hu=>k382 hu a5 p11
   let p13:=nn (fun hu=>k58 hu p12 a4)
   k294 p10 p13
  have k469:c 46 = 2 → c 35 = 0 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k274 hu a1
   let p1:=fun hu=>k247 hu a0
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=fun hu=>k178 p2 hu
   let p4:=fun hu=>k452 hu a2
   let p5:=nn (fun hu=>k82 hu p3 p4)
   let p6:=fun hu=>k213 hu p5
   let p7:=fun hu=>k282 hu a0
   let p8:=fun hu=>k365 hu
   let p9:=fun hu=>k316 hu a2
   let p10:=nn (fun hu=>k67 hu p8 p9)
   let p11:=fun hu=>k289 hu p10
   let p12:=nn (fun hu=>k411 a1 hu p7 p1 p11)
   let p13:=fun hu=>k361 hu p12
   let p14:=fun hu=>k293 hu a0
   k7 p6 p13 p14
  have k470:c 4 = 1 → c 35 = 0 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k316 hu a2
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k289 hu p2
   let p4:=fun hu=>k341 hu a1
   let p5:=fun hu=>k146 a0 hu
   let p6:=nn (fun hu=>k38 p4 p5 hu)
   let p7:=fun hu=>k469 hu a1 a2
   let p8:=fun hu=>k464 p6 p7 hu a2
   let p9:=nn (fun hu=>k40 p3 hu p8)
   let p10:=fun hu=>k269 p9 hu
   let p11:=fun hu=>k206 hu a2
   let p12:=nn (fun hu=>k53 hu p10 p11)
   let p13:=fun hu=>k265 hu p12
   let p14:=fun hu=>k292 a0 hu
   let p15:=nn (fun hu=>k72 hu p14 p7)
   let p16:=fun hu=>k256 hu p15
   let p17:=fun hu=>k197 hu p6
   let p18:=nn (fun hu=>k29 p16 hu p17)
   let p19:=fun hu=>k190 hu p18
   let p20:=fun hu=>k280 hu p15
   let p21:=fun hu=>k252 p9 hu
   let p22:=nn (fun hu=>k44 p20 p21 hu)
   let p23:=fun hu=>k263 hu p22
   k28 p13 p19 p23
  have k471:c 53 = 0 → c 4 ≠ 1 → c 46 ≠ 2 → c 23 ≠ 0 → c 7 ≠ 0 → c 30 ≠ 0 → c 37 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k201 hu a0
   let p2:=fun hu=>k213 hu a0
   let p3:=nn (fun hu=>k7 p2 a1 hu)
   let p4:=fun hu=>k362 p3 hu
   let p5:=nn (fun hu=>k51 a5 hu p4)
   let p6:=fun hu=>k307 hu p5
   let p7:=nn (fun hu=>k35 p1 p6 hu)
   let p8:=fun hu=>k149 p7 hu
   let p9:=nn (fun hu=>k71 hu p0 p8)
   let p10:=fun hu=>k108 hu p9
   let p11:=fun hu=>k140 hu p5
   let p12:=nn (fun hu=>k15 p10 p11 hu)
   let p13:=fun hu=>k113 hu p12
   let p14:=nn (fun hu=>k13 a4 hu p13)
   let p15:=fun hu=>k246 p14 hu
   let p16:=nn (fun hu=>k72 hu p15 a2)
   let p17:=fun hu=>k256 hu p16
   let p18:=fun hu=>k147 p3 hu
   let p19:=nn (fun hu=>k38 a3 hu p18)
   let p20:=fun hu=>k196 hu p19
   let p21:=nn (fun hu=>k29 p17 p20 hu)
   let p22:=fun hu=>k359 p12 hu
   let p23:=fun hu=>k280 hu p16
   let p24:=nn (fun hu=>k44 p23 hu p22)
   let p25:=fun hu=>k262 hu p24
   let p26:=fun hu=>k191 hu p21
   let p27:=nn (fun hu=>k28 hu p25 p26)
   let p28:=fun hu=>k207 p27 hu
   let p29:=nn (fun hu=>k61 p28 hu a6)
   let p30:=fun hu=>k175 hu p29
   let p31:=fun hu=>k381 hu p30 a7
   let p32:=fun hu=>k366 hu
   let p33:=fun hu=>k126 hu a7
   let p34:=nn (fun hu=>k12 hu p32 p33)
   let p35:=fun hu=>k332 hu p34
   k458 p21 a2 p10 p22 p31 p30 p25 p35
  have k472:c 35 = 0 → c 37 ≠ 2 → c 51 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k130 hu a0
   let p3:=fun hu=>k470 hu a0 a3
   let p4:=fun hu=>k469 hu a0 a3
   let p5:=fun hu=>k341 hu a0
   let p6:=fun hu=>k274 hu a0
   let p7:=fun hu=>k142 hu a0
   let p8:=fun hu=>k471 hu p3 p4 p5 p6 p7 a1 a2
   let p9:=fun hu=>k452 hu a3
   let p10:=nn (fun hu=>k82 p8 hu p9)
   let p11:=fun hu=>k220 hu p10
   let p12:=nn (fun hu=>k48 p2 p11 hu)
   let p13:=fun hu=>k302 hu p12
   let p14:=nn (fun hu=>k17 hu p1 p13)
   let p15:=fun hu=>k225 p14 hu
   let p16:=fun hu=>k202 hu p10
   let p17:=nn (fun hu=>k35 p15 p16 hu)
   let p18:=fun hu=>k149 p17 hu
   let p19:=nn (fun hu=>k71 hu p0 p18)
   let p20:=fun hu=>k108 hu p19
   let p21:=fun hu=>k308 p17 hu
   let p22:=nn (fun hu=>k51 p7 hu p21)
   let p23:=fun hu=>k140 hu p22
   let p24:=fun hu=>k178 hu p10
   let p25:=nn (fun hu=>k13 p6 p24 hu)
   let p26:=fun hu=>k113 p25 hu
   k15 p20 p23 p26
  have k473:c 23 = 2 → c 53 = 1 → c 35 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 hu a1
   let p1:=fun hu=>k147 hu a0
   let p2:=nn (fun hu=>k467 a1 a2 p1 hu)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k363 hu
   let p5:=nn (fun hu=>k17 p3 p4 hu)
   let p6:=fun hu=>k302 p5 hu
   let p7:=nn (fun hu=>k48 hu p0 p6)
   let p8:=fun hu=>k382 hu a3 p6
   let p9:=fun hu=>k296 a0 hu
   let p10:=nn (fun hu=>k58 hu p8 p9)
   k323 p7 p10
  have k474:c 53 = 1 → c 23 ≠ 0 → c 35 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k473 hu a0 a2 a3
   let p2:=nn (fun hu=>k38 a1 hu p1)
   let p3:=fun hu=>k342 p2 hu
   let p4:=nn (fun hu=>k60 a2 p3 hu)
   let p5:=fun hu=>k276 hu p4
   let p6:=nn (fun hu=>k13 hu p0 p5)
   let p7:=fun hu=>k111 p6 hu
   let p8:=fun hu=>k202 hu a0
   let p9:=fun hu=>k220 hu a0
   let p10:=fun hu=>k132 hu p4
   let p11:=nn (fun hu=>k48 hu p9 p10)
   let p12:=fun hu=>k301 hu p11
   let p13:=fun hu=>k363 hu
   let p14:=nn (fun hu=>k17 p12 p13 hu)
   let p15:=fun hu=>k226 p14 hu
   let p16:=nn (fun hu=>k35 hu p8 p15)
   let p17:=fun hu=>k306 p16 hu
   let p18:=fun hu=>k144 hu p4
   let p19:=nn (fun hu=>k51 p17 hu p18)
   let p20:=fun hu=>k140 hu p19
   let p21:=fun hu=>k148 p16 hu
   let p22:=fun hu=>k380 hu
   let p23:=nn (fun hu=>k71 p21 p22 hu)
   let p24:=fun hu=>k110 hu p23
   k15 p7 p20 p24
  have k475:c 23 ≠ 0 → c 4 ≠ 1 → c 46 ≠ 2 → c 35 ≠ 0 → c 37 ≠ 2 → c 51 = 2 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k126 hu a5
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k332 hu p2
   let p4:=fun hu=>k474 hu a0 a3 p3
   let p5:=nn (fun hu=>k82 hu p4 a6)
   let p6:=fun hu=>k177 hu p5
   let p7:=fun hu=>k213 hu p5
   let p8:=nn (fun hu=>k7 p7 a1 hu)
   let p9:=fun hu=>k147 p8 hu
   let p10:=nn (fun hu=>k38 a0 hu p9)
   let p11:=fun hu=>k342 p10 hu
   let p12:=nn (fun hu=>k60 a3 p11 hu)
   let p13:=fun hu=>k276 hu p12
   let p14:=nn (fun hu=>k13 p6 hu p13)
   let p15:=fun hu=>k246 p14 hu
   let p16:=nn (fun hu=>k72 hu p15 a2)
   let p17:=fun hu=>k256 hu p16
   let p18:=fun hu=>k196 hu p10
   let p19:=nn (fun hu=>k29 p17 p18 hu)
   let p20:=nn (fun hu=>k471 p5 a1 a2 a0 p6 hu a4 a5)
   let p21:=fun hu=>k139 hu p20
   let p22:=fun hu=>k112 p14 hu
   let p23:=nn (fun hu=>k15 p21 p22 hu)
   let p24:=fun hu=>k359 p23 hu
   let p25:=fun hu=>k280 hu p16
   let p26:=nn (fun hu=>k44 p25 hu p24)
   let p27:=fun hu=>k262 hu p26
   let p28:=fun hu=>k191 hu p19
   let p29:=nn (fun hu=>k28 hu p27 p28)
   let p30:=fun hu=>k207 p29 hu
   let p31:=nn (fun hu=>k61 p30 hu a4)
   let p32:=fun hu=>k175 hu p31
   let p33:=fun hu=>k381 hu p32 a5
   k458 p19 a2 p21 p24 p33 p32 p27 p3
  have k476:c 9 = 0 → c 21 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k51 p0 hu a2)
   let p2:=fun hu=>k307 hu p1
   let p3:=fun hu=>k108 a0 hu
   let p4:=fun hu=>k380 hu
   let p5:=nn (fun hu=>k71 p3 p4 hu)
   let p6:=fun hu=>k149 hu p5
   k35 a1 p2 p6
  have k477:c 26 ≠ 2 → c 25 ≠ 1 → c 34 ≠ 2 → c 26 ≠ 1 → c 9 ≠ 0 → c 18 ≠ 0 → c 46 ≠ 2 → c 37 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k44 hu a3 a0)
   let p1:=fun hu=>k280 p0 hu
   let p2:=nn (fun hu=>k72 p1 hu a6)
   let p3:=fun hu=>k257 hu p2
   let p4:=nn (fun hu=>k29 a5 p3 hu)
   let p5:=fun hu=>k229 p4 hu
   let p6:=nn (fun hu=>k42 hu a1 p5)
   let p7:=fun hu=>k174 p6 hu
   let p8:=nn (fun hu=>k458 p4 a6 a4 a0 a2 a1 hu a8)
   let p9:=fun hu=>k208 p8 hu
   k61 p7 p9 a7
  have k478:c 17 = 1 → c 25 ≠ 1 → c 37 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=nn (fun hu=>k61 hu p0 a2)
   let p2:=fun hu=>k174 hu p1
   let p3:=fun hu=>k190 a0 hu
   let p4:=nn (fun hu=>k29 a3 p3 hu)
   let p5:=fun hu=>k229 p4 hu
   k42 p2 a1 p5
  have k479:c 31 = 2 → c 29 ≠ 2 → c 32 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k54 hu a2 p0)
   let p2:=fun hu=>k165 hu p1
   let p3:=nn (fun hu=>k50 p2 hu a1)
   let p4:=fun hu=>k235 p3 hu
   let p5:=fun hu=>k206 a0 hu
   let p6:=nn (fun hu=>k84 hu p4 p5)
   let p7:=fun hu=>k315 hu p6
   let p8:=fun hu=>k365 hu
   let p9:=fun hu=>k185 hu p3
   let p10:=nn (fun hu=>k4 a3 p9 hu)
   let p11:=fun hu=>k255 p10 hu
   k67 p7 p8 p11
  have k480:c 29 ≠ 2 → c 32 ≠ 1 → c 31 ≠ 0 → c 24 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k479 hu a0 a1 a4
   let p1:=nn (fun hu=>k53 a2 hu p0)
   let p2:=fun hu=>k205 p1 hu
   let p3:=fun hu=>k269 hu p1
   let p4:=nn (fun hu=>k40 hu p3 a3)
   let p5:=fun hu=>k289 p4 hu
   let p6:=fun hu=>k365 hu
   let p7:=nn (fun hu=>k67 p5 p6 hu)
   let p8:=fun hu=>k316 p7 hu
   let p9:=nn (fun hu=>k84 hu p2 p8)
   let p10:=fun hu=>k234 hu p9
   let p11:=fun hu=>k255 hu p7
   let p12:=nn (fun hu=>k4 a4 hu p11)
   let p13:=fun hu=>k185 p12 hu
   k50 p10 p13 a0
  have k481:c 15 = 1 → c 52 ≠ 2 → c 33 = 0 → c 38 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=fun hu=>k457 hu p0 a1 a2
   let p2:=nn (fun hu=>k62 p1 hu a3)
   let p3:=fun hu=>k336 p2 hu
   let p4:=nn (fun hu=>k81 hu p3 a1)
   let p5:=fun hu=>k286 hu p4
   let p6:=fun hu=>k355 hu a0
   let p7:=fun hu=>k24 hu a0
   let p8:=fun hu=>k248 a2 hu
   let p9:=fun hu=>k223 p2 hu
   let p10:=nn (fun hu=>k69 p8 p9 hu)
   let p11:=fun hu=>k182 hu p10
   let p12:=fun hu=>k137 hu p2
   let p13:=fun hu=>k423 hu p7 p11 p12
   let p14:=nn (fun hu=>k14 hu p6 p13)
   let p15:=fun hu=>k303 p14 hu
   let p16:=fun hu=>k238 p2 hu
   let p17:=nn (fun hu=>k77 p15 p16 hu)
   let p18:=fun hu=>k116 hu p17
   let p19:=nn (fun hu=>k46 p5 hu p18)
   let p20:=fun hu=>k105 hu p19
   let p21:=nn (fun hu=>k19 hu p20 a4)
   let p22:=fun hu=>k153 p21 hu
   let p23:=fun hu=>k157 hu p2
   let p24:=fun hu=>k338 p14 hu
   let p25:=fun hu=>k231 hu p19
   let p26:=nn (fun hu=>k33 p24 p25 hu)
   let p27:=fun hu=>k93 p26 hu
   k37 p22 p23 p27
  have k482:c 15 = 0 → c 38 = 1 → c 33 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu a0
   let p1:=fun hu=>k117 a0 hu
   let p2:=fun hu=>k318 a1 hu
   let p3:=nn (fun hu=>k75 p1 p2 hu)
   let p4:=fun hu=>k124 hu p3
   let p5:=fun hu=>k56 a2 hu
   let p6:=fun hu=>k248 a2 hu
   let p7:=fun hu=>k393 hu p4 p5 p6
   let p8:=fun hu=>k223 a1 hu
   let p9:=nn (fun hu=>k69 p6 p8 hu)
   let p10:=fun hu=>k182 hu p9
   k5 p0 p7 p10
  have k483:c 27 = 1 → c 20 ≠ 0 → c 22 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a3)
   let p2:=fun hu=>k153 p1 hu
   let p3:=fun hu=>k231 hu a0
   let p4:=nn (fun hu=>k33 a1 p3 hu)
   let p5:=fun hu=>k93 p4 hu
   k37 p2 a2 p5
  have k484:c 38 = 1 → c 15 ≠ 1 → c 52 ≠ 2 → c 33 = 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=fun hu=>k336 a0 hu
   let p2:=nn (fun hu=>k81 hu p1 a2)
   let p3:=fun hu=>k286 hu p2
   let p4:=fun hu=>k169 hu a0
   let p5:=fun hu=>k482 hu a0 a3
   let p6:=nn (fun hu=>k23 p5 a1 hu)
   let p7:=fun hu=>k218 hu p6
   let p8:=nn (fun hu=>k6 hu p4 p7)
   let p9:=fun hu=>k271 p8 hu
   let p10:=fun hu=>k157 hu a0
   let p11:=fun hu=>k483 hu p9 p10 a4
   let p12:=nn (fun hu=>k46 p3 p11 hu)
   let p13:=fun hu=>k116 p12 hu
   let p14:=nn (fun hu=>k77 hu p0 p13)
   let p15:=fun hu=>k303 hu p14
   let p16:=fun hu=>k232 hu p12
   let p17:=nn (fun hu=>k33 p9 hu p16)
   let p18:=fun hu=>k339 hu p17
   let p19:=fun hu=>k356 hu p6
   k14 p15 p18 p19
  have k485:c 15 = 0 → c 8 ≠ 1 → c 2 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a0
   let p1:=nn (fun hu=>k5 p0 hu a2)
   let p2:=fun hu=>k352 p1 hu
   let p3:=fun hu=>k354 hu a0
   let p4:=nn (fun hu=>k14 p3 a1 hu)
   let p5:=fun hu=>k299 p4 hu
   k22 a3 p2 p5
  have k486:c 27 = 2 → c 2 ≠ 2 → c 50 ≠ 0 → c 3 ≠ 0 → c 14 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=nn (fun hu=>k77 a2 hu p0)
   let p2:=fun hu=>k304 hu p1
   let p3:=fun hu=>k485 hu p2 a1 a4
   let p4:=nn (fun hu=>k23 p3 a5 hu)
   let p5:=fun hu=>k356 hu p4
   let p6:=nn (fun hu=>k14 hu p2 p5)
   let p7:=fun hu=>k338 p6 hu
   let p8:=fun hu=>k218 hu p4
   let p9:=nn (fun hu=>k6 a3 hu p8)
   let p10:=fun hu=>k272 p9 hu
   let p11:=fun hu=>k232 hu a0
   k33 p7 p10 p11
  have k487:c 52 ≠ 2 → c 33 = 0 → c 38 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k481 hu a0 a1 a2 a3
   let p1:=fun hu=>k484 hu p0 a0 a1 a3
   let p2:=nn (fun hu=>k62 hu p1 a2)
   let p3:=fun hu=>k168 hu p2
   let p4:=fun hu=>k335 p2 hu
   let p5:=nn (fun hu=>k81 p4 hu a0)
   let p6:=fun hu=>k287 hu p5
   let p7:=nn (fun hu=>k457 p2 hu a0 a1)
   let p8:=fun hu=>k76 p7 hu
   let p9:=fun hu=>k95 hu a1
   let p10:=fun hu=>k454 hu p0 p8 p9
   let p11:=fun hu=>k237 p2 hu
   let p12:=fun hu=>k136 hu p2
   let p13:=fun hu=>k486 hu p10 p11 p3 p12 p0
   let p14:=nn (fun hu=>k46 hu p6 p13)
   let p15:=fun hu=>k230 hu p14
   let p16:=fun hu=>k156 hu p2
   let p17:=fun hu=>k104 hu p14
   let p18:=nn (fun hu=>k19 p17 hu a3)
   let p19:=fun hu=>k154 p18 hu
   let p20:=nn (fun hu=>k37 p16 p19 hu)
   let p21:=fun hu=>k93 hu p20
   let p22:=nn (fun hu=>k33 p15 hu p21)
   let p23:=fun hu=>k272 hu p22
   let p24:=nn (fun hu=>k6 p3 p23 hu)
   let p25:=fun hu=>k339 hu p22
   let p26:=fun hu=>k485 hu p25 p10 p12
   let p27:=nn (fun hu=>k23 p26 p0 hu)
   k218 p24 p27
  have k488:c 38 = 0 → c 20 ≠ 1 → c 27 ≠ 2 → c 39 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k133 hu a0
   let p1:=fun hu=>k396 hu a4 p0 a3
   k400 a1 p1 a4 a0 a2
  have k489:c 33 = 0 → c 38 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=nn (fun hu=>k487 hu a0 a1 a2)
   let p2:=fun hu=>k90 hu p1
   let p3:=nn (fun hu=>k65 p0 hu p2)
   let p4:=fun hu=>k311 hu p3
   let p5:=nn (fun hu=>k19 hu p4 a2)
   let p6:=fun hu=>k153 p5 hu
   let p7:=fun hu=>k288 hu p1
   let p8:=fun hu=>k392 hu p4 p6 p7
   let p9:=fun hu=>k56 a0 hu
   let p10:=fun hu=>k488 hu p8 p7 p2 p9
   let p11:=nn (fun hu=>k62 p10 hu a1)
   let p12:=fun hu=>k482 hu p11 a0
   let p13:=fun hu=>k104 p5 hu
   let p14:=nn (fun hu=>k46 p13 hu p7)
   let p15:=fun hu=>k157 hu p11
   let p16:=nn (fun hu=>k483 p14 hu p15 a2)
   let p17:=fun hu=>k338 hu p16
   let p18:=fun hu=>k248 a0 hu
   let p19:=fun hu=>k223 p11 hu
   let p20:=nn (fun hu=>k69 p18 p19 hu)
   let p21:=fun hu=>k182 hu p20
   let p22:=fun hu=>k137 hu p11
   let p23:=fun hu=>k423 hu p12 p21 p22
   let p24:=nn (fun hu=>k14 p17 hu p23)
   let p25:=fun hu=>k355 p24 hu
   let p26:=fun hu=>k271 hu p16
   let p27:=fun hu=>k169 hu p11
   let p28:=nn (fun hu=>k6 p26 p27 hu)
   let p29:=fun hu=>k218 p28 hu
   k23 p12 p25 p29
  have k490:c 39 ≠ 2 → c 27 ≠ 2 → c 38 = 1 → c 39 ≠ 1 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k157 hu a2
   let p1:=nn (fun hu=>k65 hu a3 a0)
   let p2:=fun hu=>k310 hu p1
   let p3:=fun hu=>k414 hu p0 p2 a1
   k421 a4 p3 a1 a0 a2
  have k491:c 27 ≠ 2 → c 38 = 1 → c 39 ≠ 1 → c 5 ≠ 1 → c 33 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k318 a1 hu
   let p1:=fun hu=>k134 hu a1
   let p2:=nn (fun hu=>k490 hu a0 a1 a2 a4)
   let p3:=fun hu=>k161 hu p2
   let p4:=nn (fun hu=>k18 hu p1 p3)
   let p5:=fun hu=>k101 hu p4
   let p6:=nn (fun hu=>k9 p5 a3 hu)
   let p7:=fun hu=>k124 p6 hu
   let p8:=nn (fun hu=>k75 hu p0 p7)
   let p9:=fun hu=>k117 hu p8
   let p10:=fun hu=>k336 a1 hu
   let p11:=fun hu=>k90 p2 hu
   let p12:=nn (fun hu=>k81 hu p10 p11)
   let p13:=fun hu=>k286 hu p12
   let p14:=nn (fun hu=>k46 p13 hu a0)
   let p15:=fun hu=>k157 hu a1
   let p16:=nn (fun hu=>k483 p14 hu p15 a5)
   let p17:=fun hu=>k338 hu p16
   let p18:=fun hu=>k322 hu p6
   let p19:=fun hu=>k137 hu a1
   let p20:=fun hu=>k423 hu p9 p18 p19
   let p21:=nn (fun hu=>k14 p17 hu p20)
   let p22:=fun hu=>k355 p21 hu
   let p23:=fun hu=>k271 hu p16
   let p24:=fun hu=>k169 hu a1
   let p25:=nn (fun hu=>k6 p23 p24 hu)
   let p26:=fun hu=>k218 p25 hu
   k23 p9 p22 p26
  have k492:c 38 = 1 → c 39 ≠ 1 → c 5 ≠ 1 → c 33 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=nn (fun hu=>k491 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k116 p1 hu
   let p3:=nn (fun hu=>k77 hu p0 p2)
   let p4:=fun hu=>k303 hu p3
   let p5:=fun hu=>k318 a0 hu
   let p6:=fun hu=>k134 hu a0
   let p7:=fun hu=>k336 a0 hu
   let p8:=fun hu=>k288 p1 hu
   let p9:=nn (fun hu=>k81 hu p7 p8)
   let p10:=fun hu=>k88 hu p9
   let p11:=nn (fun hu=>k65 p10 a1 hu)
   let p12:=fun hu=>k161 hu p11
   let p13:=nn (fun hu=>k18 hu p6 p12)
   let p14:=fun hu=>k101 hu p13
   let p15:=nn (fun hu=>k9 p14 a2 hu)
   let p16:=fun hu=>k124 p15 hu
   let p17:=nn (fun hu=>k75 hu p5 p16)
   let p18:=fun hu=>k117 hu p17
   let p19:=fun hu=>k322 hu p15
   let p20:=fun hu=>k137 hu a0
   let p21:=fun hu=>k423 hu p18 p19 p20
   let p22:=nn (fun hu=>k14 p4 hu p21)
   let p23:=fun hu=>k339 p22 hu
   let p24:=fun hu=>k232 hu p1
   let p25:=nn (fun hu=>k33 hu p23 p24)
   let p26:=fun hu=>k271 hu p25
   let p27:=fun hu=>k169 hu a0
   let p28:=fun hu=>k355 p22 hu
   let p29:=nn (fun hu=>k23 p18 p28 hu)
   let p30:=fun hu=>k218 hu p29
   k6 p26 p27 p30
  have k493:c 15 = 1 → c 2 ≠ 2 → c 49 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k330 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a1)
   let p2:=fun hu=>k320 p1 hu
   let p3:=fun hu=>k118 a0 hu
   let p4:=nn (fun hu=>k75 a2 p3 hu)
   let p5:=fun hu=>k124 hu p4
   k9 p2 a3 p5
  have k494:c 27 = 0 → c 20 ≠ 1 → c 22 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k104 hu a0
   let p1:=nn (fun hu=>k19 p0 hu a3)
   let p2:=fun hu=>k154 p1 hu
   let p3:=fun hu=>k230 hu a0
   let p4:=nn (fun hu=>k33 p3 a1 hu)
   let p5:=fun hu=>k93 p4 hu
   k37 a2 p2 p5
  have k495:c 27 = 1 → c 52 ≠ 0 → c 39 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 hu a0
   let p1:=nn (fun hu=>k19 hu p0 a3)
   let p2:=fun hu=>k310 p1 hu
   let p3:=fun hu=>k287 a0 hu
   let p4:=nn (fun hu=>k81 a1 p3 hu)
   let p5:=fun hu=>k90 hu p4
   k65 p2 a2 p5
  have k496:c 38 ≠ 2 → c 29 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k100 hu a1
   let p1:=fun hu=>k489 hu a0 p0
   let p2:=fun hu=>k200 a1 hu
   let p3:=nn (fun hu=>k55 p1 hu p2)
   let p4:=fun hu=>k211 p3 hu
   let p5:=fun hu=>k96 hu p3
   let p6:=fun hu=>k492 hu p4 p5 p1 p0
   let p7:=nn (fun hu=>k62 hu p6 a0)
   let p8:=fun hu=>k168 hu p7
   let p9:=fun hu=>k335 p7 hu
   let p10:=fun hu=>k495 hu p9 p4 p0
   let p11:=fun hu=>k222 p7 hu
   let p12:=fun hu=>k249 p3 hu
   let p13:=nn (fun hu=>k69 p11 p12 hu)
   let p14:=fun hu=>k182 hu p13
   let p15:=fun hu=>k237 p7 hu
   let p16:=fun hu=>k136 hu p7
   let p17:=fun hu=>k317 p7 hu
   let p18:=fun hu=>k493 hu p14 p17 p5
   let p19:=fun hu=>k486 hu p14 p15 p8 p16 p18
   let p20:=nn (fun hu=>k46 hu p10 p19)
   let p21:=fun hu=>k156 hu p7
   let p22:=nn (fun hu=>k494 p20 hu p21 p0)
   let p23:=fun hu=>k272 hu p22
   let p24:=nn (fun hu=>k6 p8 p23 hu)
   let p25:=fun hu=>k339 hu p22
   let p26:=fun hu=>k485 hu p25 p14 p16
   let p27:=nn (fun hu=>k23 p26 p18 hu)
   k218 p24 p27
  have k497:c 26 = 2 → c 17 ≠ 1 → c 1 ≠ 0 → c 51 ≠ 0 → c 16 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k263 hu a0
   let p1:=nn (fun hu=>k28 hu a1 p0)
   let p2:=fun hu=>k207 p1 hu
   let p3:=nn (fun hu=>k61 p2 hu a5)
   let p4:=fun hu=>k187 p3 hu
   let p5:=fun hu=>k327 hu p3
   let p6:=fun hu=>k265 p1 hu
   let p7:=fun hu=>k253 hu a0
   let p8:=nn (fun hu=>k480 hu p5 p6 p7 a2)
   let p9:=nn (fun hu=>k496 hu p8)
   let p10:=fun hu=>k87 p9 hu
   let p11:=nn (fun hu=>k73 hu p4 p10)
   let p12:=fun hu=>k240 hu p11
   let p13:=fun hu=>k173 p8 hu
   let p14:=nn (fun hu=>k79 a3 hu p13)
   let p15:=fun hu=>k278 hu p14
   k26 p12 p15 a4
  have k498:c 34 ≠ 2 → c 0 ≠ 0 → c 37 ≠ 2 → c 23 = 0 → c 26 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k341 a3 hu
   let p1:=fun hu=>k294 a3 hu
   let p2:=nn (fun hu=>k58 p1 hu a0)
   let p3:=fun hu=>k345 hu p2
   let p4:=fun hu=>k195 hu a3
   let p5:=fun hu=>k478 hu p3 a2 p4
   let p6:=fun hu=>k366 hu
   let p7:=fun hu=>k193 hu p2
   let p8:=nn (fun hu=>k2 a1 p7 hu)
   let p9:=fun hu=>k333 p8 hu
   let p10:=nn (fun hu=>k12 hu p6 p9)
   let p11:=fun hu=>k313 hu p10
   let p12:=fun hu=>k125 p10 hu
   let p13:=fun hu=>k349 p8 hu
   let p14:=fun hu=>k497 hu p5 p11 p12 p13 a2
   let p15:=nn (fun hu=>k477 p14 p3 a0 a4 a5 p4 hu a2 a1)
   let p16:=fun hu=>k293 hu p15
   let p17:=fun hu=>k247 hu p15
   let p18:=fun hu=>k363 hu
   let p19:=fun hu=>k163 p8 hu
   let p20:=nn (fun hu=>k17 hu p18 p19)
   let p21:=fun hu=>k225 p20 hu
   let p22:=nn (fun hu=>k382 p2 a1 hu)
   let p23:=fun hu=>k221 p22 hu
   k468 p0 p16 p17 p21 a0 a1 p23
  have k499:c 31 = 1 → c 55 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k84 hu p0 a1)
   let p2:=fun hu=>k315 hu p1
   let p3:=fun hu=>k365 hu
   let p4:=fun hu=>k269 hu a0
   let p5:=nn (fun hu=>k40 a2 p4 hu)
   let p6:=fun hu=>k290 p5 hu
   k67 p2 p3 p6
  have k500:c 15 = 2 → c 50 ≠ 0 → c 27 ≠ 2 → c 38 = 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k331 hu a0
   let p1:=fun hu=>k337 a3 hu
   let p2:=nn (fun hu=>k433 a3 a2 a1 hu p0 p1 a4)
   let p3:=fun hu=>k297 hu p2
   let p4:=fun hu=>k239 a3 hu
   let p5:=nn (fun hu=>k77 a1 hu p4)
   let p6:=fun hu=>k304 hu p5
   let p7:=fun hu=>k356 hu a0
   k14 p3 p6 p7
  have k501:c 15 = 1 → c 2 ≠ 0 → c 5 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a3)
   let p2:=fun hu=>k122 hu p1
   let p3:=fun hu=>k330 hu a0
   let p4:=nn (fun hu=>k5 a1 p3 hu)
   let p5:=fun hu=>k322 p4 hu
   k9 p2 a2 p5
  have k502:c 15 = 0 → c 27 = 0 → c 38 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k216 hu a0
   let p1:=fun hu=>k170 hu a2
   let p2:=nn (fun hu=>k6 p0 hu p1)
   let p3:=fun hu=>k239 a2 hu
   let p4:=fun hu=>k354 hu a0
   let p5:=nn (fun hu=>k450 a1 hu p3 p4)
   k272 p2 p5
  have k503:c 12 = 1 → c 27 ≠ 2 → c 38 = 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a1)
   let p2:=fun hu=>k502 hu p1 a2
   let p3:=fun hu=>k114 p1 hu
   let p4:=fun hu=>k500 hu p3 a1 a2 a3
   let p5:=nn (fun hu=>k23 p2 hu p4)
   let p6:=fun hu=>k311 a0 hu
   let p7:=fun hu=>k330 hu p5
   let p8:=fun hu=>k217 hu p5
   let p9:=fun hu=>k118 p5 hu
   let p10:=fun hu=>k64 hu a2
   let p11:=fun hu=>k337 a2 hu
   let p12:=fun hu=>k444 a2 hu p7 p8 p9 p4 p10 p11 a3
   let p13:=nn (fun hu=>k65 hu p6 p12)
   let p14:=fun hu=>k159 hu p13
   let p15:=nn (fun hu=>k438 a2 hu p14 p9)
   let p16:=fun hu=>k11 hu p15
   let p17:=fun hu=>k319 a2 hu
   let p18:=nn (fun hu=>k501 p5 hu p16 p17)
   let p19:=fun hu=>k322 hu p15
   let p20:=nn (fun hu=>k433 a2 a1 p3 hu p19 p11 a3)
   k351 p18 p20
  have k504:c 15 = 1 → c 39 ≠ 2 → c 27 ≠ 2 → c 38 = 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k217 hu a0
   let p1:=fun hu=>k25 a0 hu
   let p2:=fun hu=>k64 hu a3
   let p3:=fun hu=>k337 a3 hu
   let p4:=nn (fun hu=>k437 a2 hu p0 p1 p2 p3)
   let p5:=fun hu=>k286 p4 hu
   let p6:=nn (fun hu=>k81 p5 hu p3)
   let p7:=fun hu=>k89 hu p6
   let p8:=nn (fun hu=>k65 hu p7 a1)
   let p9:=fun hu=>k159 hu p8
   let p10:=fun hu=>k118 a0 hu
   let p11:=nn (fun hu=>k438 a3 hu p9 p10)
   let p12:=fun hu=>k11 hu p11
   let p13:=fun hu=>k319 a3 hu
   let p14:=nn (fun hu=>k501 a0 hu p12 p13)
   let p15:=fun hu=>k114 p4 hu
   let p16:=fun hu=>k322 hu p11
   let p17:=nn (fun hu=>k433 a3 a2 p15 hu p16 p3 a4)
   k351 p14 p17
  have k505:c 15 = 0 → c 38 = 2 → c 33 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k502 a0 hu a1
   let p1:=fun hu=>k117 a0 hu
   let p2:=fun hu=>k319 a1 hu
   let p3:=nn (fun hu=>k75 p1 hu p2)
   let p4:=fun hu=>k123 hu p3
   let p5:=fun hu=>k216 hu a0
   let p6:=fun hu=>k170 hu a1
   let p7:=nn (fun hu=>k6 p5 hu p6)
   let p8:=fun hu=>k272 p7 hu
   let p9:=fun hu=>k158 hu a1
   let p10:=fun hu=>k135 hu a1
   let p11:=fun hu=>k337 a1 hu
   k451 a2 p0 p4 p8 p9 p10 p11 a3
  have k506:c 27 ≠ 2 → c 38 = 2 → c 33 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k505 hu a1 a2 a3
   let p1:=fun hu=>k503 hu a0 a1 a3
   let p2:=fun hu=>k448 hu p1 a2 a3
   let p3:=fun hu=>k504 hu p2 a0 a1 a3
   let p4:=nn (fun hu=>k23 p0 p3 hu)
   let p5:=nn (fun hu=>k500 p4 hu a0 a1 a3)
   let p6:=fun hu=>k114 hu p5
   let p7:=fun hu=>k303 hu p5
   let p8:=fun hu=>k78 p5 hu
   let p9:=fun hu=>k413 hu p7 p8 a0
   let p10:=fun hu=>k158 hu a1
   let p11:=fun hu=>k135 hu a1
   let p12:=fun hu=>k337 a1 hu
   let p13:=nn (fun hu=>k451 a2 p6 hu p9 p10 p11 p12 a3)
   let p14:=fun hu=>k321 hu p13
   let p15:=fun hu=>k331 hu p4
   let p16:=nn (fun hu=>k5 hu p14 p15)
   let p17:=fun hu=>k356 hu p4
   let p18:=nn (fun hu=>k14 p7 hu p17)
   let p19:=fun hu=>k298 p18 hu
   let p20:=fun hu=>k138 hu a1
   let p21:=nn (fun hu=>k22 hu p19 p20)
   k351 p16 p21
  have k507:c 15 = 2 → c 8 ≠ 1 → c 20 ≠ 0 → c 27 = 2 → c 3 ≠ 2 → c 38 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k356 hu a0
   let p1:=nn (fun hu=>k14 hu a1 p0)
   let p2:=fun hu=>k331 hu a0
   let p3:=nn (fun hu=>k431 a3 a2 hu p2 a4 a5 a6)
   k297 p1 p3
  have k508:c 38 = 2 → c 33 ≠ 0 → c 12 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k505 hu a0 a1 a3
   let p1:=nn (fun hu=>k506 hu a0 a1 a3)
   let p2:=fun hu=>k106 hu p1
   let p3:=nn (fun hu=>k19 a2 hu p2)
   let p4:=fun hu=>k47 hu p1
   let p5:=fun hu=>k158 hu a0
   let p6:=nn (fun hu=>k425 p3 p4 p5 hu)
   let p7:=fun hu=>k339 hu p6
   let p8:=fun hu=>k34 hu p6
   let p9:=fun hu=>k170 hu a0
   let p10:=fun hu=>k64 hu a0
   let p11:=fun hu=>k507 hu p7 p8 p1 p9 p10 a3
   let p12:=nn (fun hu=>k23 p0 hu p11)
   let p13:=fun hu=>k311 p3 hu
   let p14:=fun hu=>k330 hu p12
   let p15:=fun hu=>k272 hu p6
   let p16:=fun hu=>k118 p12 hu
   let p17:=fun hu=>k337 a0 hu
   let p18:=fun hu=>k444 a0 hu p14 p15 p16 p11 p10 p17 a3
   let p19:=nn (fun hu=>k65 hu p13 p18)
   let p20:=fun hu=>k159 hu p19
   let p21:=nn (fun hu=>k438 a0 hu p20 p16)
   let p22:=fun hu=>k11 hu p21
   let p23:=fun hu=>k319 a0 hu
   let p24:=nn (fun hu=>k501 p12 hu p22 p23)
   let p25:=fun hu=>k322 hu p21
   let p26:=nn (fun hu=>k431 p1 p8 hu p25 p9 p10 a3)
   k351 p24 p26
  have k509:c 27 = 2 → c 38 = 1 → c 33 ≠ 0 → c 12 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k106 hu a0
   let p1:=nn (fun hu=>k19 a3 hu p0)
   let p2:=fun hu=>k311 p1 hu
   let p3:=nn (fun hu=>k492 a1 p2 hu a2 p0)
   let p4:=fun hu=>k336 a1 hu
   let p5:=fun hu=>k288 a0 hu
   let p6:=nn (fun hu=>k81 hu p4 p5)
   let p7:=fun hu=>k88 hu p6
   let p8:=nn (fun hu=>k422 hu a2 a3 p7 a1)
   let p9:=nn (fun hu=>k432 p8 hu a3 a4)
   k96 p3 p9
  have k510:c 17 = 2 → c 26 = 0 → c 1 ≠ 0 → c 16 ≠ 1 → c 34 = 2 → c 37 ≠ 2 → c 23 = 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=fun hu=>k39 a6 hu
   let p2:=fun hu=>k59 hu a4
   let p3:=fun hu=>k412 hu p0 p1 p2
   let p4:=fun hu=>k346 hu a4
   let p5:=nn (fun hu=>k42 hu p3 p4)
   let p6:=fun hu=>k174 p5 hu
   let p7:=nn (fun hu=>k61 p6 hu a5)
   let p8:=fun hu=>k187 p7 hu
   let p9:=fun hu=>k150 hu p5
   let p10:=nn (fun hu=>k26 p9 a3 hu)
   let p11:=fun hu=>k242 p10 hu
   let p12:=nn (fun hu=>k73 hu p8 p11)
   let p13:=fun hu=>k85 hu p12
   let p14:=fun hu=>k386 a4 p1 p0 hu
   let p15:=fun hu=>k399 hu p14 a2
   let p16:=fun hu=>k280 a1 hu
   let p17:=fun hu=>k195 hu a6
   let p18:=nn (fun hu=>k29 p17 hu p0)
   let p19:=fun hu=>k257 p18 hu
   let p20:=nn (fun hu=>k72 p16 p19 hu)
   let p21:=fun hu=>k247 hu p20
   let p22:=nn (fun hu=>k13 hu a7 p21)
   let p23:=fun hu=>k177 p22 hu
   let p24:=fun hu=>k145 hu a6
   let p25:=fun hu=>k293 hu p20
   let p26:=nn (fun hu=>k7 p24 hu p25)
   let p27:=fun hu=>k214 p26 hu
   let p28:=nn (fun hu=>k82 p23 p27 hu)
   let p29:=fun hu=>k452 p28 hu
   let p30:=fun hu=>k251 hu a1
   let p31:=fun hu=>k499 hu p29 p30
   let p32:=fun hu=>k267 a0 hu
   let p33:=nn (fun hu=>k53 hu p31 p32)
   let p34:=fun hu=>k127 p33 hu
   let p35:=fun hu=>k327 hu p7
   let p36:=nn (fun hu=>k54 p34 p35 hu)
   let p37:=fun hu=>k167 hu p36
   let p38:=nn (fun hu=>k50 hu p15 p37)
   let p39:=fun hu=>k198 p38 hu
   let p40:=fun hu=>k98 hu p38
   let p41:=fun hu=>k508 hu p39 p40 p37
   let p42:=nn (fun hu=>k62 p13 hu p41)
   let p43:=fun hu=>k157 hu p42
   let p44:=fun hu=>k509 hu p42 p39 p40 p37
   let p45:=fun hu=>k414 hu p43 p40 p44
   let p46:=nn (fun hu=>k421 p39 p45 p44 hu p42)
   let p47:=fun hu=>k66 hu p46
   let p48:=nn (fun hu=>k432 p46 hu p40 p37)
   let p49:=fun hu=>k96 hu p48
   let p50:=nn (fun hu=>k448 p46 hu p39 p37)
   let p51:=fun hu=>k20 p50 hu
   k492 p42 p47 p49 p39 p51
  have k511:c 53 = 1 → c 21 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k220 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a2)
   let p2:=fun hu=>k301 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k202 hu a0
   let p5:=nn (fun hu=>k35 a1 p4 hu)
   let p6:=fun hu=>k226 hu p5
   k17 p2 p3 p6
  have k512:c 53 = 0 → c 28 ≠ 2 → c 35 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k219 hu a0
   let p1:=nn (fun hu=>k48 p0 hu a1)
   let p2:=fun hu=>k131 p1 hu
   let p3:=fun hu=>k177 hu a0
   let p4:=nn (fun hu=>k13 p3 a3 hu)
   let p5:=fun hu=>k276 p4 hu
   k60 a2 p2 p5
  have k513:c 53 = 1 → c 28 ≠ 2 → c 4 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k511 a0 hu a1)
   let p1:=fun hu=>k306 p0 hu
   let p2:=fun hu=>k214 hu a0
   let p3:=nn (fun hu=>k7 a2 p2 hu)
   let p4:=fun hu=>k362 p3 hu
   k51 p1 a3 p4
  have k514:c 0 ≠ 0 → c 37 ≠ 2 → c 23 = 0 → c 9 = 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k358 a3 hu
   let p1:=fun hu=>k112 hu a3
   let p2:=nn (fun hu=>k498 hu a0 a1 a2 p0 a4)
   let p3:=fun hu=>k325 hu p2
   let p4:=fun hu=>k341 a2 hu
   let p5:=fun hu=>k512 hu p3 p4 p1
   let p6:=fun hu=>k145 hu a2
   let p7:=fun hu=>k140 a3 hu
   let p8:=fun hu=>k513 hu p3 p6 p7
   let p9:=nn (fun hu=>k82 p5 p8 hu)
   let p10:=fun hu=>k179 hu p9
   let p11:=nn (fun hu=>k13 hu p1 p10)
   let p12:=fun hu=>k245 p11 hu
   let p13:=fun hu=>k215 hu p9
   let p14:=nn (fun hu=>k7 p6 hu p13)
   let p15:=fun hu=>k292 p14 hu
   let p16:=nn (fun hu=>k72 p12 p15 hu)
   let p17:=fun hu=>k282 hu p16
   let p18:=nn (fun hu=>k44 hu p0 p17)
   let p19:=fun hu=>k261 hu p18
   let p20:=fun hu=>k258 hu p16
   let p21:=fun hu=>k39 a2 hu
   let p22:=fun hu=>k294 a2 hu
   let p23:=fun hu=>k412 hu p20 p21 p22
   let p24:=fun hu=>k195 hu a2
   let p25:=fun hu=>k478 hu p23 a1 p24
   let p26:=nn (fun hu=>k28 p19 p25 hu)
   let p27:=fun hu=>k194 hu p2
   let p28:=nn (fun hu=>k2 a0 hu p27)
   let p29:=fun hu=>k348 p28 hu
   let p30:=nn (fun hu=>k510 p26 p18 hu p29 p2 a1 a2 p1)
   let p31:=fun hu=>k184 p30 hu
   let p32:=fun hu=>k452 p9 hu
   let p33:=fun hu=>k251 hu p18
   let p34:=fun hu=>k499 hu p32 p33
   let p35:=fun hu=>k267 p26 hu
   let p36:=nn (fun hu=>k53 hu p34 p35)
   let p37:=fun hu=>k204 p36 hu
   let p38:=nn (fun hu=>k84 p37 hu p32)
   let p39:=fun hu=>k235 hu p38
   let p40:=fun hu=>k127 p36 hu
   let p41:=fun hu=>k346 hu p2
   let p42:=nn (fun hu=>k42 hu p23 p41)
   let p43:=fun hu=>k174 p42 hu
   let p44:=nn (fun hu=>k61 p43 hu a1)
   let p45:=fun hu=>k327 hu p44
   let p46:=nn (fun hu=>k54 p40 p45 hu)
   let p47:=fun hu=>k167 hu p46
   k50 p31 p39 p47
  have k515:c 29 ≠ 2 → c 29 ≠ 1 → c 32 ≠ 0 → c 31 ≠ 2 → c 25 ≠ 1 → c 18 ≠ 2 → c 51 ≠ 2 → c 28 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k50 hu a1 a0)
   let p1:=fun hu=>k171 p0 hu
   let p2:=nn (fun hu=>k79 p1 hu a6)
   let p3:=fun hu=>k278 hu p2
   let p4:=nn (fun hu=>k406 a4 a8 a5 hu p3 a2 a7 a3)
   let p5:=fun hu=>k85 hu p4
   let p6:=fun hu=>k198 p0 hu
   let p7:=fun hu=>k98 hu p0
   let p8:=fun hu=>k508 hu p6 p7 a0
   let p9:=nn (fun hu=>k62 p5 hu p8)
   let p10:=fun hu=>k157 hu p9
   let p11:=fun hu=>k509 hu p9 p6 p7 a0
   let p12:=fun hu=>k414 hu p10 p7 p11
   let p13:=nn (fun hu=>k421 p6 p12 p11 hu p9)
   let p14:=fun hu=>k66 hu p13
   let p15:=nn (fun hu=>k432 p13 hu p7 a0)
   let p16:=fun hu=>k96 hu p15
   let p17:=nn (fun hu=>k448 p13 hu p6 a0)
   let p18:=fun hu=>k20 p17 hu
   k492 p9 p14 p16 p6 p18
  have k516:c 37 ≠ 2 → c 23 = 0 → c 9 = 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k112 hu a2
   let p1:=nn (fun hu=>k514 hu a0 a1 a2 a3)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k363 hu
   let p4:=nn (fun hu=>k17 p2 p3 hu)
   let p5:=fun hu=>k302 p4 hu
   let p6:=fun hu=>k341 a1 hu
   let p7:=fun hu=>k512 hu p5 p6 p0
   let p8:=fun hu=>k145 hu a1
   let p9:=fun hu=>k140 a2 hu
   let p10:=fun hu=>k513 hu p5 p8 p9
   let p11:=nn (fun hu=>k82 p7 p10 hu)
   let p12:=fun hu=>k179 hu p11
   let p13:=nn (fun hu=>k13 hu p0 p12)
   let p14:=fun hu=>k245 p13 hu
   let p15:=fun hu=>k215 hu p11
   let p16:=nn (fun hu=>k7 p8 hu p15)
   let p17:=fun hu=>k292 p16 hu
   let p18:=nn (fun hu=>k72 p14 p17 hu)
   let p19:=fun hu=>k258 hu p18
   let p20:=fun hu=>k39 a1 hu
   let p21:=fun hu=>k294 a1 hu
   let p22:=fun hu=>k412 hu p19 p20 p21
   let p23:=fun hu=>k452 p11 hu
   let p24:=fun hu=>k358 a2 hu
   let p25:=fun hu=>k282 hu p18
   let p26:=nn (fun hu=>k44 hu p24 p25)
   let p27:=fun hu=>k251 hu p26
   let p28:=fun hu=>k499 hu p23 p27
   let p29:=fun hu=>k261 hu p26
   let p30:=fun hu=>k195 hu a1
   let p31:=fun hu=>k478 hu p22 a0 p30
   let p32:=nn (fun hu=>k28 p29 p31 hu)
   let p33:=fun hu=>k267 p32 hu
   let p34:=nn (fun hu=>k53 hu p28 p33)
   let p35:=fun hu=>k127 p34 hu
   let p36:=fun hu=>k204 p34 hu
   let p37:=nn (fun hu=>k84 p36 hu p23)
   let p38:=fun hu=>k235 hu p37
   let p39:=fun hu=>k332 p1 hu
   let p40:=fun hu=>k366 hu
   let p41:=nn (fun hu=>k12 p39 p40 hu)
   let p42:=fun hu=>k126 p41 hu
   let p43:=nn (fun hu=>k515 hu p38 p35 p33 p22 p19 p42 p5 p21)
   let p44:=fun hu=>k167 p43 hu
   let p45:=nn (fun hu=>k54 p35 hu p44)
   let p46:=fun hu=>k327 p45 hu
   let p47:=nn (fun hu=>k61 hu p46 a0)
   let p48:=fun hu=>k186 p47 hu
   let p49:=nn (fun hu=>k406 p22 p21 p19 p48 hu p35 p5 p33)
   let p50:=nn (fun hu=>k496 hu p43)
   let p51:=fun hu=>k87 p50 hu
   let p52:=nn (fun hu=>k73 p48 hu p51)
   k241 p49 p52
  have k517:c 53 = 2 → c 46 ≠ 2 → c 4 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 hu a0
   let p1:=nn (fun hu=>k13 hu a3 p0)
   let p2:=fun hu=>k245 p1 hu
   let p3:=fun hu=>k215 hu a0
   let p4:=nn (fun hu=>k7 a2 hu p3)
   let p5:=fun hu=>k292 p4 hu
   k72 p2 p5 a1
  have k518:c 0 = 2 → c 16 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k333 a0 hu
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k125 p2 hu
   let p4:=fun hu=>k349 a0 hu
   let p5:=nn (fun hu=>k26 a1 hu p4)
   let p6:=fun hu=>k278 p5 hu
   k79 p3 p6 a2
  have k519:c 28 ≠ 2 → c 53 ≠ 2 → c 23 = 0 → c 9 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k341 a2 hu
   let p1:=fun hu=>k112 hu a3
   let p2:=fun hu=>k512 hu a0 p0 p1
   let p3:=fun hu=>k145 hu a2
   let p4:=fun hu=>k140 a3 hu
   let p5:=fun hu=>k513 hu a0 p3 p4
   k82 p2 p5 a1
  have k520:c 28 = 2 → c 51 ≠ 2 → c 25 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k302 hu a0
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k162 hu p2
   let p4:=fun hu=>k325 a0 hu
   let p5:=nn (fun hu=>k58 a3 hu p4)
   let p6:=fun hu=>k193 hu p5
   let p7:=nn (fun hu=>k2 p3 p6 hu)
   let p8:=fun hu=>k345 hu p5
   let p9:=nn (fun hu=>k42 hu p8 a2)
   let p10:=fun hu=>k150 hu p9
   k518 p7 p10 a1
  have k521:c 46 = 2 → c 17 ≠ 2 → c 18 ≠ 0 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k282 hu a0
   let p1:=nn (fun hu=>k44 hu a3 p0)
   let p2:=fun hu=>k261 hu p1
   let p3:=fun hu=>k258 hu a0
   let p4:=nn (fun hu=>k29 a2 hu p3)
   let p5:=fun hu=>k190 hu p4
   k28 p2 p5 a1
  have k522:c 29 = 0 → c 38 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=fun hu=>k98 hu a0
   let p2:=fun hu=>k508 hu p0 p1 a2
   let p3:=nn (fun hu=>k62 a1 hu p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=fun hu=>k509 hu p3 p0 p1 a2
   let p6:=fun hu=>k414 hu p4 p1 p5
   let p7:=nn (fun hu=>k421 p0 p6 p5 hu p3)
   let p8:=fun hu=>k66 hu p7
   let p9:=nn (fun hu=>k432 p7 hu p1 a2)
   let p10:=fun hu=>k96 hu p9
   let p11:=nn (fun hu=>k448 p7 hu p0 a2)
   let p12:=fun hu=>k20 p11 hu
   k492 p3 p8 p10 p0 p12
  have k523:c 23 = 0 → c 9 = 1 → c 9 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k516 hu a0 a1 a2)
   let p1:=fun hu=>k209 hu p0
   let p2:=fun hu=>k195 hu a0
   let p3:=fun hu=>k358 a1 hu
   let p4:=fun hu=>k521 hu p1 p2 p3
   let p5:=fun hu=>k145 hu a0
   let p6:=fun hu=>k112 hu a1
   let p7:=fun hu=>k517 hu p4 p5 p6
   let p8:=nn (fun hu=>k519 hu p7 a0 a1)
   let p9:=fun hu=>k132 p8 hu
   let p10:=fun hu=>k176 hu p0
   let p11:=fun hu=>k294 a0 hu
   let p12:=nn (fun hu=>k520 p8 hu p10 p11)
   let p13:=fun hu=>k173 hu p12
   let p14:=fun hu=>k325 p8 hu
   let p15:=nn (fun hu=>k58 p11 hu p14)
   let p16:=fun hu=>k345 hu p15
   let p17:=nn (fun hu=>k42 hu p16 p10)
   let p18:=fun hu=>k150 hu p17
   let p19:=fun hu=>k279 hu p12
   let p20:=nn (fun hu=>k26 p18 hu p19)
   let p21:=fun hu=>k241 p20 hu
   let p22:=fun hu=>k188 p0 hu
   let p23:=nn (fun hu=>k73 hu p21 p22)
   let p24:=fun hu=>k85 hu p23
   let p25:=fun hu=>k522 hu p24 p13
   let p26:=nn (fun hu=>k50 p25 hu p13)
   let p27:=fun hu=>k166 p26 hu
   let p28:=fun hu=>k328 hu p0
   let p29:=nn (fun hu=>k54 hu p27 p28)
   let p30:=fun hu=>k127 hu p29
   let p31:=fun hu=>k366 hu
   let p32:=fun hu=>k126 hu p12
   let p33:=nn (fun hu=>k12 hu p31 p32)
   let p34:=fun hu=>k313 hu p33
   let p35:=nn (fun hu=>k480 p13 p27 p30 hu p34)
   let p36:=fun hu=>k253 p35 hu
   let p37:=fun hu=>k479 hu p13 p27 p34
   let p38:=nn (fun hu=>k53 p30 hu p37)
   let p39:=fun hu=>k266 hu p38
   let p40:=fun hu=>k363 hu
   let p41:=fun hu=>k302 hu p8
   let p42:=nn (fun hu=>k17 hu p40 p41)
   let p43:=fun hu=>k162 hu p42
   let p44:=fun hu=>k458 hu p4 a2 p36 p14 p16 p39 p43
   k459 a0 p9 p44 p4 p35
  have k524:c 37 = 2 → c 34 ≠ 2 → c 25 ≠ 1 → c 29 = 1 → c 6 = 0 → c 29 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k166 a3 hu
   let p1:=fun hu=>k328 hu a0
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k313 hu a4
   let p5:=fun hu=>k479 hu a5 p0 p4
   let p6:=nn (fun hu=>k53 p3 hu p5)
   let p7:=fun hu=>k209 hu a0
   let p8:=fun hu=>k176 hu a0
   let p9:=nn (fun hu=>k42 hu a2 p8)
   let p10:=fun hu=>k227 hu p9
   let p11:=fun hu=>k521 hu p7 p10 a6
   let p12:=nn (fun hu=>k480 a5 p0 p3 hu p4)
   let p13:=fun hu=>k266 hu p6
   let p14:=fun hu=>k332 hu a4
   let p15:=fun hu=>k466 p11 a1 p12 a2 p13 p14 hu
   let p16:=fun hu=>k41 hu p12
   k499 p6 p15 p16
  have k525:c 37 ≠ 2 → c 29 = 1 → c 51 = 2 → c 29 ≠ 2 → c 23 ≠ 0 → c 26 ≠ 1 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k366 hu
   let p2:=fun hu=>k126 hu a2
   let p3:=nn (fun hu=>k12 hu p1 p2)
   let p4:=fun hu=>k313 hu p3
   let p5:=fun hu=>k185 hu a1
   let p6:=nn (fun hu=>k4 p4 p5 hu)
   let p7:=fun hu=>k255 p6 hu
   let p8:=nn (fun hu=>k67 hu p0 p7)
   let p9:=fun hu=>k315 p8 hu
   let p10:=fun hu=>k235 a1 hu
   let p11:=nn (fun hu=>k84 p9 p10 hu)
   let p12:=fun hu=>k472 hu a0 a2 p11
   let p13:=fun hu=>k332 hu p3
   let p14:=fun hu=>k474 hu a4 p12 p13
   let p15:=fun hu=>k452 hu p11
   let p16:=nn (fun hu=>k82 hu p14 p15)
   let p17:=fun hu=>k177 hu p16
   let p18:=nn (fun hu=>k13 p17 a6 hu)
   let p19:=fun hu=>k247 p18 hu
   let p20:=nn (fun hu=>k475 a4 hu p19 p12 a0 a2 p15)
   let p21:=fun hu=>k292 p20 hu
   let p22:=nn (fun hu=>k72 hu p21 p19)
   let p23:=fun hu=>k280 hu p22
   let p24:=nn (fun hu=>k44 p23 a5 hu)
   let p25:=fun hu=>k256 hu p22
   let p26:=fun hu=>k146 p20 hu
   let p27:=nn (fun hu=>k38 a4 p26 hu)
   let p28:=fun hu=>k197 hu p27
   let p29:=nn (fun hu=>k29 p25 hu p28)
   let p30:=fun hu=>k190 hu p29
   let p31:=fun hu=>k80 hu a2
   let p32:=fun hu=>k279 hu a2
   k497 p24 p30 p4 p31 p32 a0
  have k526:c 29 = 1 → c 51 = 2 → c 29 ≠ 2 → c 23 ≠ 0 → c 26 ≠ 1 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=nn (fun hu=>k525 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k328 hu p1
   let p3:=nn (fun hu=>k54 hu p0 p2)
   let p4:=fun hu=>k127 hu p3
   let p5:=fun hu=>k366 hu
   let p6:=fun hu=>k126 hu a1
   let p7:=nn (fun hu=>k12 hu p5 p6)
   let p8:=fun hu=>k313 hu p7
   let p9:=fun hu=>k479 hu a2 p0 p8
   let p10:=nn (fun hu=>k53 p4 hu p9)
   let p11:=fun hu=>k266 hu p10
   let p12:=fun hu=>k209 hu p1
   let p13:=nn (fun hu=>k28 hu p11 p12)
   let p14:=nn (fun hu=>k480 a2 p0 p4 hu p8)
   let p15:=fun hu=>k253 p14 hu
   let p16:=nn (fun hu=>k44 hu a4 p15)
   k261 p13 p16
  have k527:c 53 = 0 → c 23 = 1 → c 9 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k140 a2 hu
   let p1:=fun hu=>k213 hu a0
   let p2:=fun hu=>k146 hu a1
   let p3:=nn (fun hu=>k7 p1 p2 hu)
   let p4:=fun hu=>k362 p3 hu
   let p5:=nn (fun hu=>k51 hu p0 p4)
   let p6:=fun hu=>k342 a1 hu
   let p7:=fun hu=>k177 hu a0
   let p8:=fun hu=>k112 hu a2
   let p9:=nn (fun hu=>k13 p7 p8 hu)
   let p10:=fun hu=>k276 p9 hu
   let p11:=nn (fun hu=>k60 hu p6 p10)
   k142 p5 p11
  have k528:c 53 = 1 → c 0 ≠ 0 → c 23 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=nn (fun hu=>k474 a0 a2 hu a1)
   let p2:=fun hu=>k130 hu p1
   let p3:=fun hu=>k220 hu a0
   let p4:=nn (fun hu=>k48 p2 p3 hu)
   let p5:=fun hu=>k302 hu p4
   let p6:=nn (fun hu=>k17 hu p0 p5)
   let p7:=fun hu=>k202 hu a0
   let p8:=fun hu=>k142 hu p1
   let p9:=nn (fun hu=>k51 p8 a3 hu)
   let p10:=fun hu=>k308 hu p9
   let p11:=nn (fun hu=>k35 hu p7 p10)
   k225 p6 p11
  have k529:c 18 ≠ 0 → c 18 ≠ 1 → c 17 ≠ 2 → c 53 ≠ 1 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k29 a0 a1 hu)
   let p1:=fun hu=>k197 p0 hu
   let p2:=nn (fun hu=>k38 a4 hu p1)
   let p3:=fun hu=>k527 hu p2 a5
   let p4:=nn (fun hu=>k82 p3 a3 hu)
   let p5:=fun hu=>k258 p0 hu
   let p6:=fun hu=>k391 hu p1 p5 p4
   let p7:=fun hu=>k112 hu a5
   k517 p4 p5 p6 p7
  have k530:c 18 = 0 → c 51 = 2 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k126 hu a1
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k332 hu p2
   let p4:=fun hu=>k140 a3 hu
   let p5:=fun hu=>k528 hu p3 a2 p4
   let p6:=fun hu=>k30 a0 hu
   let p7:=fun hu=>k384 a3 p6 a1 hu
   let p8:=nn (fun hu=>k82 hu p5 p7)
   let p9:=fun hu=>k213 hu p8
   let p10:=fun hu=>k527 p8 hu a3
   let p11:=nn (fun hu=>k38 a2 p10 hu)
   let p12:=fun hu=>k147 hu p11
   let p13:=nn (fun hu=>k7 p9 hu p12)
   let p14:=fun hu=>k256 a0 hu
   let p15:=fun hu=>k177 hu p8
   let p16:=fun hu=>k112 hu a3
   let p17:=nn (fun hu=>k13 p15 p16 hu)
   let p18:=fun hu=>k247 p17 hu
   let p19:=nn (fun hu=>k72 p14 hu p18)
   k292 p13 p19
  have k531:c 53 = 0 → c 18 ≠ 0 → c 47 ≠ 0 → c 1 ≠ 0 → c 16 ≠ 2 → c 51 ≠ 0 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k527 a0 hu a7
   let p1:=nn (fun hu=>k38 a6 p0 hu)
   let p2:=fun hu=>k197 hu p1
   let p3:=nn (fun hu=>k29 a1 hu p2)
   let p4:=fun hu=>k228 p3 hu
   let p5:=fun hu=>k257 p3 hu
   let p6:=fun hu=>k177 hu a0
   let p7:=fun hu=>k112 hu a7
   let p8:=nn (fun hu=>k13 p6 p7 hu)
   let p9:=fun hu=>k247 p8 hu
   let p10:=nn (fun hu=>k72 hu p5 p9)
   let p11:=fun hu=>k280 hu p10
   let p12:=fun hu=>k358 a7 hu
   let p13:=nn (fun hu=>k44 p11 p12 hu)
   let p14:=fun hu=>k190 hu p3
   let p15:=nn (fun hu=>k497 p13 p14 a3 a5 a4 hu)
   let p16:=fun hu=>k176 hu p15
   let p17:=nn (fun hu=>k42 hu p4 p16)
   let p18:=fun hu=>k150 hu p17
   let p19:=fun hu=>k188 p15 hu
   let p20:=nn (fun hu=>k73 a2 hu p19)
   let p21:=fun hu=>k241 hu p20
   k26 p18 p21 a4
  have k532:c 51 = 2 → c 29 ≠ 2 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k530 hu a0 a2 a3
   let p1:=fun hu=>k358 a3 hu
   let p2:=fun hu=>k112 hu a3
   let p3:=fun hu=>k526 hu a0 a1 a2 p1 p2
   let p4:=nn (fun hu=>k50 hu p3 a1)
   let p5:=nn (fun hu=>k522 p4 hu a1)
   let p6:=fun hu=>k85 p5 hu
   let p7:=fun hu=>k184 hu p4
   let p8:=fun hu=>k279 hu a0
   let p9:=fun hu=>k80 hu a0
   let p10:=fun hu=>k531 hu p0 p6 p7 p8 p9 a2 a3
   let p11:=fun hu=>k366 hu
   let p12:=fun hu=>k126 hu a0
   let p13:=nn (fun hu=>k12 hu p11 p12)
   let p14:=fun hu=>k332 hu p13
   let p15:=fun hu=>k140 a3 hu
   let p16:=fun hu=>k528 hu p14 a2 p15
   let p17:=nn (fun hu=>k82 p10 p16 hu)
   let p18:=nn (fun hu=>k384 a3 hu a0 p17)
   let p19:=fun hu=>k258 p18 hu
   let p20:=fun hu=>k197 p18 hu
   let p21:=fun hu=>k391 hu p20 p19 p17
   k517 p17 p19 p21 p2
  have k533:c 18 = 2 → c 18 ≠ 0 → c 51 ≠ 2 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k31 hu a0
   let p1:=fun hu=>k191 hu a0
   let p2:=nn (fun hu=>k529 a1 p0 p1 hu a3 a4)
   let p3:=fun hu=>k229 a0 hu
   let p4:=fun hu=>k140 a4 hu
   let p5:=nn (fun hu=>k528 p2 hu a3 p4)
   let p6:=fun hu=>k192 p5 hu
   let p7:=fun hu=>k520 hu a2 p3 p6
   let p8:=nn (fun hu=>k511 p2 hu p7)
   let p9:=fun hu=>k306 p8 hu
   let p10:=fun hu=>k220 hu p2
   let p11:=nn (fun hu=>k48 hu p10 p7)
   let p12:=fun hu=>k130 p11 hu
   let p13:=fun hu=>k197 a0 hu
   let p14:=nn (fun hu=>k38 a3 hu p13)
   let p15:=fun hu=>k342 p14 hu
   let p16:=nn (fun hu=>k60 p12 p15 hu)
   let p17:=fun hu=>k144 hu p16
   k51 p9 p4 p17
  have k534:c 53 = 1 → c 18 ≠ 2 → c 18 ≠ 0 → c 51 ≠ 2 → c 29 ≠ 2 → c 23 ≠ 0 → c 26 ≠ 1 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k214 hu a0
   let p1:=nn (fun hu=>k29 a2 hu a1)
   let p2:=fun hu=>k196 p1 hu
   let p3:=nn (fun hu=>k38 a5 p2 hu)
   let p4:=fun hu=>k147 hu p3
   let p5:=nn (fun hu=>k7 hu p0 p4)
   let p6:=fun hu=>k291 p5 hu
   let p7:=fun hu=>k257 p1 hu
   let p8:=nn (fun hu=>k72 p6 p7 hu)
   let p9:=fun hu=>k282 hu p8
   let p10:=nn (fun hu=>k44 hu a6 p9)
   let p11:=fun hu=>k251 hu p10
   let p12:=nn (fun hu=>k528 a0 hu a5 a7)
   let p13:=fun hu=>k162 p12 hu
   let p14:=fun hu=>k363 hu
   let p15:=nn (fun hu=>k17 p13 p14 hu)
   let p16:=fun hu=>k302 p15 hu
   let p17:=nn (fun hu=>k511 a0 hu p16)
   let p18:=fun hu=>k148 p17 hu
   let p19:=fun hu=>k380 hu
   let p20:=nn (fun hu=>k71 p18 p19 hu)
   let p21:=fun hu=>k260 hu p20
   let p22:=nn (fun hu=>k40 p11 hu p21)
   let p23:=fun hu=>k269 p22 hu
   let p24:=nn (fun hu=>k521 p8 hu a2 a6)
   let p25:=fun hu=>k267 p24 hu
   let p26:=nn (fun hu=>k53 hu p23 p25)
   let p27:=fun hu=>k127 p26 hu
   let p28:=fun hu=>k228 p1 hu
   let p29:=fun hu=>k192 p12 hu
   let p30:=nn (fun hu=>k515 a4 hu p27 p25 p28 a1 a3 p16 p29)
   let p31:=nn (fun hu=>k399 p30 a3 hu)
   let p32:=fun hu=>k254 p31 hu
   let p33:=fun hu=>k365 hu
   let p34:=fun hu=>k204 p26 hu
   let p35:=fun hu=>k235 p30 hu
   let p36:=nn (fun hu=>k84 p34 p35 hu)
   let p37:=fun hu=>k316 hu p36
   k67 p32 p33 p37
  have k535:c 18 ≠ 0 → c 53 ≠ 0 → c 29 ≠ 2 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k532 hu a2 a3 a4
   let p1:=fun hu=>k533 hu a0 p0 a3 a4
   let p2:=fun hu=>k358 a4 hu
   let p3:=fun hu=>k140 a4 hu
   let p4:=fun hu=>k534 hu p1 a0 p0 a2 a3 p2 p3
   let p5:=nn (fun hu=>k82 a1 p4 hu)
   let p6:=fun hu=>k452 p5 hu
   let p7:=fun hu=>k112 hu a4
   let p8:=fun hu=>k179 hu p5
   let p9:=nn (fun hu=>k13 hu p7 p8)
   let p10:=fun hu=>k245 p9 hu
   let p11:=nn (fun hu=>k29 a0 hu p1)
   let p12:=fun hu=>k257 p11 hu
   let p13:=nn (fun hu=>k72 p10 p12 hu)
   let p14:=fun hu=>k282 hu p13
   let p15:=nn (fun hu=>k44 hu p2 p14)
   let p16:=fun hu=>k251 hu p15
   let p17:=fun hu=>k499 hu p6 p16
   let p18:=nn (fun hu=>k521 p13 hu a0 p2)
   let p19:=fun hu=>k267 p18 hu
   let p20:=nn (fun hu=>k53 hu p17 p19)
   let p21:=fun hu=>k127 p20 hu
   let p22:=fun hu=>k228 p11 hu
   let p23:=fun hu=>k221 hu p5
   let p24:=fun hu=>k383 hu a4 p5
   let p25:=nn (fun hu=>k515 a2 hu p21 p19 p22 p1 p0 p23 p24)
   let p26:=fun hu=>k204 p20 hu
   let p27:=nn (fun hu=>k84 p26 hu p6)
   k235 p25 p27
  have k536:c 23 = 1 → c 35 ≠ 0 → c 4 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k146 hu a0
   let p1:=nn (fun hu=>k7 hu p0 a2)
   let p2:=fun hu=>k360 p1 hu
   let p3:=fun hu=>k342 a0 hu
   let p4:=nn (fun hu=>k60 a1 p3 hu)
   let p5:=fun hu=>k144 hu p4
   k51 p2 a3 p5
  have k537:c 17 = 2 → c 31 ≠ 0 → c 55 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=nn (fun hu=>k53 a1 hu p0)
   let p2:=fun hu=>k263 a0 hu
   let p3:=nn (fun hu=>k44 hu a3 p2)
   let p4:=fun hu=>k251 hu p3
   k499 p1 a2 p4
  have k538:c 53 = 2 → c 18 = 0 → c 51 ≠ 2 → c 29 ≠ 2 → c 9 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k189 hu a1
   let p1:=fun hu=>k383 hu a4 a0
   let p2:=fun hu=>k30 a1 hu
   let p3:=fun hu=>k112 hu a4
   let p4:=fun hu=>k179 hu a0
   let p5:=nn (fun hu=>k13 hu p3 p4)
   let p6:=fun hu=>k274 p5 hu
   let p7:=fun hu=>k215 hu a0
   let p8:=fun hu=>k140 a4 hu
   let p9:=fun hu=>k536 hu p6 p7 p8
   let p10:=fun hu=>k412 hu p2 p9 p1
   let p11:=fun hu=>k221 hu a0
   let p12:=fun hu=>k402 hu p1 p10 p11
   let p13:=fun hu=>k227 a1 hu
   let p14:=nn (fun hu=>k42 p13 p10 hu)
   let p15:=fun hu=>k152 hu p14
   let p16:=nn (fun hu=>k26 p12 hu p15)
   let p17:=fun hu=>k278 p16 hu
   let p18:=nn (fun hu=>k79 hu p17 a2)
   let p19:=fun hu=>k171 hu p18
   let p20:=nn (fun hu=>k50 p19 hu a3)
   let p21:=fun hu=>k235 p20 hu
   let p22:=fun hu=>k452 a0 hu
   let p23:=nn (fun hu=>k84 hu p21 p22)
   let p24:=fun hu=>k204 hu p23
   let p25:=fun hu=>k358 a4 hu
   let p26:=fun hu=>k537 hu p24 p22 p25
   let p27:=nn (fun hu=>k28 p0 hu p26)
   let p28:=fun hu=>k208 p27 hu
   let p29:=fun hu=>k176 p14 hu
   let p30:=nn (fun hu=>k61 hu p28 p29)
   let p31:=fun hu=>k326 hu p30
   let p32:=fun hu=>k166 p20 hu
   let p33:=fun hu=>k266 p27 hu
   let p34:=nn (fun hu=>k53 p24 p33 hu)
   let p35:=fun hu=>k129 p34 hu
   k54 p31 p32 p35
  have k539:c 53 ≠ 0 → c 29 ≠ 2 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k535 hu a0 a1 a2 a3)
   let p1:=fun hu=>k189 hu p0
   let p2:=fun hu=>k532 hu a1 a2 a3
   let p3:=fun hu=>k538 hu p0 p2 a1 a3
   let p4:=nn (fun hu=>k82 a0 hu p3)
   let p5:=fun hu=>k140 a3 hu
   let p6:=nn (fun hu=>k528 p4 hu a2 p5)
   let p7:=fun hu=>k347 p6 hu
   let p8:=fun hu=>k227 p0 hu
   let p9:=fun hu=>k30 p0 hu
   let p10:=fun hu=>k220 hu p4
   let p11:=fun hu=>k162 p6 hu
   let p12:=fun hu=>k363 hu
   let p13:=nn (fun hu=>k17 p11 p12 hu)
   let p14:=fun hu=>k302 p13 hu
   let p15:=nn (fun hu=>k48 hu p10 p14)
   let p16:=fun hu=>k130 p15 hu
   let p17:=nn (fun hu=>k513 p4 p14 hu p5)
   let p18:=fun hu=>k8 p17 hu
   let p19:=fun hu=>k536 hu p16 p18 p5
   let p20:=fun hu=>k192 p6 hu
   let p21:=fun hu=>k412 hu p9 p19 p20
   let p22:=nn (fun hu=>k42 p8 p21 hu)
   let p23:=fun hu=>k152 hu p22
   let p24:=nn (fun hu=>k26 p7 hu p23)
   let p25:=fun hu=>k278 p24 hu
   let p26:=nn (fun hu=>k79 hu p25 p2)
   let p27:=fun hu=>k171 hu p26
   let p28:=nn (fun hu=>k50 p27 hu a1)
   let p29:=fun hu=>k235 p28 hu
   let p30:=nn (fun hu=>k399 p28 p2 hu)
   let p31:=fun hu=>k254 p30 hu
   let p32:=fun hu=>k365 hu
   let p33:=nn (fun hu=>k67 p31 p32 hu)
   let p34:=fun hu=>k316 p33 hu
   let p35:=nn (fun hu=>k84 hu p29 p34)
   let p36:=fun hu=>k204 hu p35
   let p37:=fun hu=>k358 a3 hu
   let p38:=fun hu=>k537 hu p36 p34 p37
   let p39:=nn (fun hu=>k28 p1 hu p38)
   let p40:=fun hu=>k208 p39 hu
   let p41:=fun hu=>k176 p22 hu
   let p42:=nn (fun hu=>k61 hu p40 p41)
   let p43:=fun hu=>k326 hu p42
   let p44:=fun hu=>k166 p28 hu
   let p45:=fun hu=>k266 p39 hu
   let p46:=nn (fun hu=>k53 p36 p45 hu)
   let p47:=fun hu=>k129 p46 hu
   k54 p43 p44 p47
  have k540:c 34 = 1 → c 0 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k193 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a1)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k324 hu a0
   let p5:=nn (fun hu=>k48 a2 p4 hu)
   let p6:=fun hu=>k302 hu p5
   k17 p2 p3 p6
  have k541:c 16 ≠ 0 → c 25 ≠ 1 → c 34 ≠ 2 → c 28 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k518 hu a0 a4
   let p1:=fun hu=>k540 hu p0 a3
   let p2:=nn (fun hu=>k58 hu p1 a2)
   let p3:=fun hu=>k192 hu p2
   let p4:=nn (fun hu=>k2 p3 hu p0)
   let p5:=fun hu=>k348 p4 hu
   let p6:=fun hu=>k344 hu p2
   let p7:=nn (fun hu=>k42 p6 a1 hu)
   let p8:=fun hu=>k152 hu p7
   k26 a0 p5 p8
  have k542:c 29 ≠ 2 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k539 hu a0 a1 a2)
   let p1:=fun hu=>k213 hu p0
   let p2:=fun hu=>k527 p0 hu a2
   let p3:=nn (fun hu=>k38 a1 p2 hu)
   let p4:=fun hu=>k147 hu p3
   let p5:=nn (fun hu=>k7 p1 hu p4)
   let p6:=fun hu=>k292 p5 hu
   let p7:=fun hu=>k177 hu p0
   let p8:=fun hu=>k112 hu a2
   let p9:=nn (fun hu=>k13 p7 p8 hu)
   let p10:=fun hu=>k247 p9 hu
   let p11:=nn (fun hu=>k72 hu p6 p10)
   let p12:=fun hu=>k256 hu p11
   let p13:=fun hu=>k197 hu p3
   let p14:=nn (fun hu=>k29 p12 hu p13)
   let p15:=fun hu=>k228 p14 hu
   let p16:=fun hu=>k296 p3 hu
   let p17:=fun hu=>k219 hu p0
   let p18:=fun hu=>k532 hu a0 a1 a2
   let p19:=nn (fun hu=>k541 hu p15 p16 p17 p18)
   let p20:=fun hu=>k240 p19 hu
   let p21:=fun hu=>k27 p19 hu
   let p22:=fun hu=>k277 p19 hu
   let p23:=nn (fun hu=>k531 p0 p12 p20 hu p21 p22 a1 a2)
   let p24:=fun hu=>k184 p23 hu
   let p25:=nn (fun hu=>k79 p22 hu p18)
   let p26:=fun hu=>k172 hu p25
   k50 p24 p26 a0
  have k543:c 53 = 0 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k213 hu a0
   let p1:=fun hu=>k527 a0 hu a2
   let p2:=nn (fun hu=>k38 a1 p1 hu)
   let p3:=fun hu=>k147 hu p2
   let p4:=nn (fun hu=>k7 p0 hu p3)
   let p5:=fun hu=>k292 p4 hu
   let p6:=fun hu=>k177 hu a0
   let p7:=fun hu=>k112 hu a2
   let p8:=nn (fun hu=>k13 p6 p7 hu)
   let p9:=fun hu=>k247 p8 hu
   let p10:=nn (fun hu=>k72 hu p5 p9)
   let p11:=fun hu=>k256 hu p10
   let p12:=fun hu=>k197 hu p2
   let p13:=nn (fun hu=>k29 p11 hu p12)
   let p14:=fun hu=>k190 hu p13
   let p15:=fun hu=>k280 hu p10
   let p16:=fun hu=>k358 a2 hu
   let p17:=nn (fun hu=>k44 p15 p16 hu)
   let p18:=fun hu=>k263 hu p17
   let p19:=nn (fun hu=>k28 hu p14 p18)
   let p20:=fun hu=>k207 p19 hu
   let p21:=fun hu=>k228 p13 hu
   let p22:=fun hu=>k296 p2 hu
   let p23:=fun hu=>k219 hu a0
   let p24:=nn (fun hu=>k542 hu a1 a2)
   let p25:=fun hu=>k173 p24 hu
   let p26:=nn (fun hu=>k541 hu p21 p22 p23 p25)
   let p27:=fun hu=>k240 p26 hu
   let p28:=nn (fun hu=>k496 hu p24)
   let p29:=fun hu=>k87 p28 hu
   let p30:=nn (fun hu=>k73 p27 hu p29)
   let p31:=fun hu=>k187 hu p30
   let p32:=fun hu=>k150 p26 hu
   let p33:=nn (fun hu=>k42 p32 p21 hu)
   let p34:=fun hu=>k176 p33 hu
   k61 p20 p31 p34
  have k544:c 0 ≠ 0 → c 23 ≠ 0 → c 9 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k112 hu a2
   let p1:=fun hu=>k543 hu a1 a2
   let p2:=fun hu=>k140 a2 hu
   let p3:=fun hu=>k528 hu a0 a1 p2
   let p4:=nn (fun hu=>k82 p1 p3 hu)
   let p5:=fun hu=>k179 hu p4
   let p6:=nn (fun hu=>k13 hu p0 p5)
   let p7:=fun hu=>k274 p6 hu
   let p8:=fun hu=>k215 hu p4
   let p9:=fun hu=>k536 hu p7 p8 p2
   let p10:=fun hu=>k383 hu a2 p4
   let p11:=fun hu=>k221 hu p4
   let p12:=fun hu=>k382 hu a0 p11
   let p13:=nn (fun hu=>k58 p10 p12 hu)
   let p14:=fun hu=>k296 hu p13
   k38 a1 p9 p14
  have k545:c 35 = 0 → c 28 ≠ 2 → c 53 ≠ 0 → c 7 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k130 hu a0
   let p1:=nn (fun hu=>k48 p0 hu a1)
   let p2:=fun hu=>k220 p1 hu
   let p3:=fun hu=>k274 hu a0
   let p4:=nn (fun hu=>k13 p3 a3 hu)
   let p5:=fun hu=>k179 p4 hu
   k82 a2 p2 p5
  have k546:c 4 = 2 → c 28 ≠ 2 → c 53 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k8 hu a0
   let p1:=fun hu=>k513 hu a1 p0 a3
   let p2:=fun hu=>k215 a0 hu
   k82 a2 p1 p2
  have k547:c 18 = 0 → c 25 ≠ 1 → c 16 ≠ 0 → c 47 ≠ 2 → c 55 ≠ 2 → c 32 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k189 hu a0
   let p1:=fun hu=>k227 a0 hu
   let p2:=nn (fun hu=>k42 p1 a1 hu)
   let p3:=fun hu=>k152 hu p2
   let p4:=nn (fun hu=>k26 a2 hu p3)
   let p5:=fun hu=>k241 p4 hu
   let p6:=nn (fun hu=>k73 hu p5 a3)
   let p7:=fun hu=>k186 hu p6
   let p8:=fun hu=>k176 p2 hu
   let p9:=nn (fun hu=>k61 p7 hu p8)
   let p10:=fun hu=>k208 hu p9
   let p11:=nn (fun hu=>k28 p0 p10 hu)
   let p12:=fun hu=>k327 hu p9
   let p13:=nn (fun hu=>k54 hu p12 a5)
   let p14:=fun hu=>k127 hu p13
   k537 p11 p14 a4 a6
  have k548:c 17 = 2 → c 25 ≠ 1 → c 18 ≠ 2 → c 28 ≠ 2 → c 34 ≠ 0 → c 47 ≠ 2 → c 55 ≠ 2 → c 32 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k537 a0 hu a6 a8)
   let p1:=fun hu=>k127 p0 hu
   let p2:=nn (fun hu=>k54 p1 hu a7)
   let p3:=fun hu=>k327 p2 hu
   let p4:=fun hu=>k209 a0 hu
   let p5:=nn (fun hu=>k61 hu p3 p4)
   let p6:=fun hu=>k186 p5 hu
   let p7:=fun hu=>k267 a0 hu
   let p8:=nn (fun hu=>k406 a1 a4 a2 p6 hu p1 a3 p7)
   let p9:=nn (fun hu=>k73 p6 hu a5)
   k241 p8 p9
  have k549:c 9 = 1 → c 9 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k523 hu a0 a1
   let p1:=fun hu=>k543 hu p0 a0
   let p2:=nn (fun hu=>k544 hu p0 a0)
   let p3:=fun hu=>k162 p2 hu
   let p4:=fun hu=>k363 hu
   let p5:=nn (fun hu=>k17 p3 p4 hu)
   let p6:=fun hu=>k302 p5 hu
   let p7:=fun hu=>k112 hu a0
   let p8:=fun hu=>k545 hu p6 p1 p7
   let p9:=fun hu=>k140 a0 hu
   let p10:=fun hu=>k546 hu p6 p1 p9
   let p11:=fun hu=>k536 hu p8 p10 p9
   let p12:=nn (fun hu=>k38 p0 p11 hu)
   let p13:=fun hu=>k197 hu p12
   let p14:=fun hu=>k192 p2 hu
   let p15:=fun hu=>k412 hu p13 p11 p14
   let p16:=fun hu=>k347 p2 hu
   let p17:=nn (fun hu=>k542 hu p0 a0)
   let p18:=nn (fun hu=>k496 hu p17)
   let p19:=fun hu=>k87 p18 hu
   let p20:=fun hu=>k236 p17 hu
   let p21:=fun hu=>k167 p17 hu
   let p22:=fun hu=>k358 a0 hu
   let p23:=fun hu=>k547 hu p15 p16 p19 p20 p21 p22
   let p24:=nn (fun hu=>k29 p23 hu p13)
   let p25:=fun hu=>k257 p24 hu
   let p26:=fun hu=>k548 hu p15 p13 p6 p14 p19 p20 p21 p22
   let p27:=fun hu=>k521 hu p26 p23 p22
   let p28:=nn (fun hu=>k72 hu p25 p27)
   let p29:=fun hu=>k291 hu p28
   let p30:=fun hu=>k513 hu p6 p29 p9
   let p31:=fun hu=>k517 hu p27 p29 p7
   k82 p1 p30 p31
  have k550:c 29 ≠ 2 → c 31 ≠ 2 → c 25 ≠ 1 → c 28 ≠ 2 → c 34 ≠ 0 → c 18 ≠ 2 → c 51 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k50 hu a7 a0)
   let p1:=fun hu=>k165 p0 hu
   k515 a0 a7 p1 a1 a2 a5 a6 a3 a4
  have k551:c 17 = 0 → c 18 ≠ 2 → c 25 ≠ 1 → c 0 = 0 → c 34 ≠ 0 → c 9 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k110 a5 hu
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k259 hu p2
   let p4:=fun hu=>k261 a0 hu
   let p5:=fun hu=>k359 a5 hu
   let p6:=nn (fun hu=>k44 p4 hu p5)
   let p7:=fun hu=>k252 hu p6
   let p8:=nn (fun hu=>k40 p3 p7 hu)
   let p9:=fun hu=>k270 p8 hu
   let p10:=fun hu=>k162 a3 hu
   let p11:=fun hu=>k363 hu
   let p12:=nn (fun hu=>k17 p10 p11 hu)
   let p13:=fun hu=>k302 p12 hu
   let p14:=fun hu=>k332 a3 hu
   let p15:=fun hu=>k366 hu
   let p16:=nn (fun hu=>k12 p14 p15 hu)
   let p17:=fun hu=>k126 p16 hu
   let p18:=fun hu=>k365 hu
   let p19:=fun hu=>k290 p8 hu
   let p20:=nn (fun hu=>k67 hu p18 p19)
   let p21:=fun hu=>k254 hu p20
   let p22:=fun hu=>k399 hu p17 p21
   let p23:=nn (fun hu=>k550 hu p9 a2 p13 a4 a1 p17 p22)
   let p24:=fun hu=>k265 a0 hu
   let p25:=nn (fun hu=>k53 p24 hu p9)
   let p26:=nn (fun hu=>k499 p25 hu p3)
   k236 p23 p26
  have k552:c 29 = 1 → c 31 ≠ 2 → c 51 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k399 a0 a2 hu)
   let p1:=fun hu=>k254 p0 hu
   let p2:=fun hu=>k365 hu
   let p3:=nn (fun hu=>k67 p1 p2 hu)
   let p4:=fun hu=>k316 p3 hu
   let p5:=fun hu=>k499 hu p4 a3
   let p6:=nn (fun hu=>k53 hu p5 a1)
   let p7:=fun hu=>k235 a0 hu
   let p8:=nn (fun hu=>k84 hu p7 p4)
   k204 p6 p8
  have k553:c 17 = 2 → c 18 ≠ 2 → c 25 ≠ 1 → c 0 = 0 → c 34 ≠ 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=fun hu=>k162 a3 hu
   let p2:=fun hu=>k363 hu
   let p3:=nn (fun hu=>k17 p1 p2 hu)
   let p4:=fun hu=>k302 p3 hu
   let p5:=fun hu=>k332 a3 hu
   let p6:=fun hu=>k366 hu
   let p7:=nn (fun hu=>k12 p5 p6 hu)
   let p8:=fun hu=>k126 p7 hu
   let p9:=fun hu=>k552 hu p0 p8 a5
   let p10:=nn (fun hu=>k550 hu p0 a2 p4 a4 a1 p8 p9)
   let p11:=fun hu=>k236 p10 hu
   let p12:=fun hu=>k499 hu p11 a5
   let p13:=nn (fun hu=>k53 hu p12 p0)
   let p14:=fun hu=>k127 p13 hu
   let p15:=fun hu=>k167 p10 hu
   let p16:=nn (fun hu=>k54 p14 hu p15)
   let p17:=fun hu=>k327 p16 hu
   let p18:=fun hu=>k209 a0 hu
   let p19:=nn (fun hu=>k61 hu p17 p18)
   let p20:=fun hu=>k186 p19 hu
   let p21:=nn (fun hu=>k406 a2 a4 a1 p20 hu p14 p4 p0)
   let p22:=nn (fun hu=>k496 hu p10)
   let p23:=fun hu=>k87 p22 hu
   let p24:=nn (fun hu=>k73 p20 hu p23)
   k241 p21 p24
  have k554:c 18 ≠ 2 → c 25 ≠ 1 → c 0 = 0 → c 34 ≠ 0 → c 9 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k347 a2 hu
   let p1:=fun hu=>k551 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k380 hu
   let p3:=fun hu=>k110 a4 hu
   let p4:=nn (fun hu=>k71 hu p2 p3)
   let p5:=fun hu=>k259 hu p4
   let p6:=fun hu=>k553 hu a0 a1 a2 a3 p5
   let p7:=nn (fun hu=>k28 p1 hu p6)
   let p8:=fun hu=>k190 p7 hu
   let p9:=nn (fun hu=>k29 hu p8 a0)
   let p10:=fun hu=>k227 p9 hu
   let p11:=nn (fun hu=>k42 p10 a1 hu)
   let p12:=fun hu=>k152 hu p11
   let p13:=nn (fun hu=>k26 p0 hu p12)
   let p14:=fun hu=>k278 p13 hu
   let p15:=fun hu=>k332 a2 hu
   let p16:=fun hu=>k366 hu
   let p17:=nn (fun hu=>k12 p15 p16 hu)
   let p18:=fun hu=>k126 p17 hu
   let p19:=nn (fun hu=>k79 hu p14 p18)
   let p20:=fun hu=>k171 hu p19
   let p21:=fun hu=>k208 p7 hu
   let p22:=fun hu=>k176 p11 hu
   let p23:=nn (fun hu=>k61 hu p21 p22)
   let p24:=fun hu=>k186 p23 hu
   let p25:=fun hu=>k241 p13 hu
   let p26:=nn (fun hu=>k73 p24 p25 hu)
   let p27:=fun hu=>k87 hu p26
   let p28:=fun hu=>k496 p27 hu
   let p29:=nn (fun hu=>k50 p20 hu p28)
   let p30:=nn (fun hu=>k552 p29 hu p18 p5)
   let p31:=fun hu=>k326 hu p23
   let p32:=fun hu=>k166 p29 hu
   let p33:=nn (fun hu=>k54 p31 p32 hu)
   k129 p30 p33
  have k555:c 46 = 1 → c 4 ≠ 0 → c 35 ≠ 0 → c 30 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k292 hu a0
   let p1:=fun hu=>k246 hu a0
   let p2:=fun hu=>k512 hu a4 a2 p1
   let p3:=fun hu=>k546 hu a4 p2 a3
   k7 a1 p0 p3
  have k556:c 25 ≠ 1 → c 0 = 0 → c 34 ≠ 0 → c 9 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k380 hu
   let p1:=fun hu=>k110 a3 hu
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k259 hu p2
   let p4:=fun hu=>k359 a3 hu
   let p5:=fun hu=>k162 a1 hu
   let p6:=fun hu=>k363 hu
   let p7:=nn (fun hu=>k17 p5 p6 hu)
   let p8:=fun hu=>k226 p7 hu
   let p9:=fun hu=>k407 hu p4 p8 p3
   let p10:=fun hu=>k141 a3 hu
   let p11:=nn (fun hu=>k51 hu p9 p10)
   let p12:=fun hu=>k360 hu p11
   let p13:=fun hu=>k113 hu a3
   let p14:=fun hu=>k411 hu p9 p4 p13 p3
   let p15:=fun hu=>k302 p7 hu
   let p16:=fun hu=>k555 hu p12 p14 p9 p15
   let p17:=nn (fun hu=>k554 hu a0 a1 a2 a3)
   let p18:=fun hu=>k258 p17 hu
   let p19:=nn (fun hu=>k72 hu p16 p18)
   let p20:=fun hu=>k280 hu p19
   let p21:=nn (fun hu=>k44 p20 hu p4)
   let p22:=fun hu=>k252 hu p21
   let p23:=nn (fun hu=>k40 p3 p22 hu)
   let p24:=fun hu=>k270 p23 hu
   let p25:=fun hu=>k332 a1 hu
   let p26:=fun hu=>k366 hu
   let p27:=nn (fun hu=>k12 p25 p26 hu)
   let p28:=fun hu=>k126 p27 hu
   let p29:=fun hu=>k552 hu p24 p28 p3
   let p30:=fun hu=>k262 hu p21
   let p31:=fun hu=>k191 hu p17
   let p32:=nn (fun hu=>k28 hu p30 p31)
   let p33:=fun hu=>k265 p32 hu
   let p34:=nn (fun hu=>k53 p33 hu p24)
   let p35:=nn (fun hu=>k499 p34 hu p3)
   let p36:=fun hu=>k236 hu p35
   let p37:=nn (fun hu=>k50 hu p29 p36)
   let p38:=nn (fun hu=>k522 p37 hu p36)
   let p39:=fun hu=>k85 p38 hu
   let p40:=fun hu=>k229 p17 hu
   let p41:=nn (fun hu=>k42 hu a0 p40)
   let p42:=fun hu=>k174 p41 hu
   let p43:=fun hu=>k165 p37 hu
   let p44:=fun hu=>k128 p34 hu
   let p45:=nn (fun hu=>k54 p43 p44 hu)
   let p46:=fun hu=>k328 p45 hu
   let p47:=nn (fun hu=>k61 p42 hu p46)
   let p48:=fun hu=>k187 p47 hu
   let p49:=fun hu=>k347 a1 hu
   let p50:=fun hu=>k171 p37 hu
   let p51:=nn (fun hu=>k79 p50 hu p28)
   let p52:=fun hu=>k278 hu p51
   let p53:=nn (fun hu=>k26 p49 p52 hu)
   let p54:=fun hu=>k242 p53 hu
   k73 p39 p48 p54
  have k557:c 0 = 0 → c 34 ≠ 0 → c 23 ≠ 1 → c 9 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 a3 hu
   let p1:=fun hu=>k162 a0 hu
   let p2:=fun hu=>k363 hu
   let p3:=nn (fun hu=>k17 p1 p2 hu)
   let p4:=fun hu=>k226 p3 hu
   let p5:=fun hu=>k380 hu
   let p6:=fun hu=>k110 a3 hu
   let p7:=nn (fun hu=>k71 hu p5 p6)
   let p8:=fun hu=>k259 hu p7
   let p9:=fun hu=>k407 hu p0 p4 p8
   let p10:=fun hu=>k141 a3 hu
   let p11:=nn (fun hu=>k51 hu p9 p10)
   let p12:=fun hu=>k360 hu p11
   let p13:=fun hu=>k113 hu a3
   let p14:=fun hu=>k411 hu p9 p0 p13 p8
   let p15:=fun hu=>k302 p3 hu
   let p16:=fun hu=>k555 hu p12 p14 p9 p15
   let p17:=nn (fun hu=>k556 hu a0 a1 a3)
   let p18:=nn (fun hu=>k412 p17 hu a2 a1)
   let p19:=fun hu=>k258 p18 hu
   let p20:=nn (fun hu=>k72 hu p16 p19)
   let p21:=fun hu=>k280 hu p20
   let p22:=nn (fun hu=>k44 p21 hu p0)
   let p23:=fun hu=>k262 hu p22
   let p24:=fun hu=>k191 hu p18
   let p25:=nn (fun hu=>k28 hu p23 p24)
   let p26:=fun hu=>k265 p25 hu
   let p27:=fun hu=>k252 hu p22
   let p28:=nn (fun hu=>k40 p8 p27 hu)
   let p29:=fun hu=>k270 p28 hu
   let p30:=nn (fun hu=>k53 p26 hu p29)
   let p31:=fun hu=>k128 p30 hu
   let p32:=fun hu=>k207 p25 hu
   let p33:=fun hu=>k175 p17 hu
   let p34:=nn (fun hu=>k61 p32 p33 hu)
   let p35:=fun hu=>k328 hu p34
   let p36:=nn (fun hu=>k54 hu p31 p35)
   let p37:=fun hu=>k165 hu p36
   let p38:=fun hu=>k332 a0 hu
   let p39:=fun hu=>k366 hu
   let p40:=nn (fun hu=>k12 p38 p39 hu)
   let p41:=fun hu=>k126 p40 hu
   let p42:=fun hu=>k552 hu p29 p41 p8
   let p43:=nn (fun hu=>k499 p30 hu p8)
   let p44:=fun hu=>k236 hu p43
   k50 p37 p42 p44
  have k558:c 27 ≠ 2 → c 39 ≠ 2 → c 38 = 0 → c 29 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k99 hu a3
   let p1:=fun hu=>k156 hu a2
   let p2:=fun hu=>k392 hu p0 p1 a0
   let p3:=fun hu=>k199 a3 hu
   let p4:=fun hu=>k133 hu a2
   let p5:=fun hu=>k396 hu p3 p4 a1
   k400 p2 p5 p3 a2 a0
  have k559:c 39 ≠ 2 → c 38 = 0 → c 29 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k99 hu a2
   let p1:=nn (fun hu=>k558 hu a0 a1 a2)
   let p2:=fun hu=>k106 hu p1
   let p3:=nn (fun hu=>k19 hu p0 p2)
   let p4:=fun hu=>k310 p3 hu
   let p5:=fun hu=>k335 a1 hu
   let p6:=fun hu=>k288 p1 hu
   let p7:=nn (fun hu=>k81 p5 hu p6)
   let p8:=fun hu=>k89 hu p7
   k65 p4 p8 a0
  have k560:c 38 = 0 → c 29 = 1 → c 29 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k559 hu a0 a1)
   let p1:=fun hu=>k99 hu a1
   let p2:=nn (fun hu=>k448 p0 p1 hu a2)
   let p3:=fun hu=>k63 a0 hu
   let p4:=fun hu=>k312 hu p0
   k489 p2 p3 p4
  have k561:c 33 = 0 → c 38 = 2 → c 38 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k337 a1 hu
   let p1:=nn (fun hu=>k455 hu a1 p0 a0 a3)
   let p2:=fun hu=>k56 a0 hu
   let p3:=nn (fun hu=>k456 a1 p0 hu a0 a3)
   let p4:=fun hu=>k104 hu p3
   let p5:=fun hu=>k432 hu p2 p4 a3
   let p6:=fun hu=>k47 p3 hu
   k504 p1 p5 p6 a1 a3
  have k562:c 25 = 1 → c 26 = 1 → c 34 ≠ 0 → c 23 ≠ 1 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k262 hu a1
   let p1:=nn (fun hu=>k412 a0 hu a3 a2)
   let p2:=fun hu=>k191 hu p1
   let p3:=nn (fun hu=>k28 hu p0 p2)
   let p4:=fun hu=>k265 p3 hu
   let p5:=fun hu=>k252 hu a1
   let p6:=nn (fun hu=>k40 a4 p5 hu)
   let p7:=fun hu=>k270 p6 hu
   let p8:=nn (fun hu=>k53 p4 hu p7)
   let p9:=fun hu=>k128 p8 hu
   let p10:=fun hu=>k207 p3 hu
   let p11:=fun hu=>k175 a0 hu
   let p12:=nn (fun hu=>k61 p10 p11 hu)
   let p13:=fun hu=>k328 hu p12
   let p14:=nn (fun hu=>k54 hu p9 p13)
   let p15:=fun hu=>k165 hu p14
   let p16:=nn (fun hu=>k499 p8 hu a4)
   let p17:=fun hu=>k236 hu p16
   let p18:=nn (fun hu=>k50 p15 hu p17)
   let p19:=fun hu=>k560 hu p18 p17
   let p20:=fun hu=>k151 hu a0
   let p21:=fun hu=>k365 hu
   let p22:=fun hu=>k290 p6 hu
   let p23:=nn (fun hu=>k67 hu p21 p22)
   let p24:=fun hu=>k254 hu p23
   let p25:=nn (fun hu=>k399 p18 hu p24)
   let p26:=fun hu=>k279 hu p25
   let p27:=nn (fun hu=>k26 hu p20 p26)
   let p28:=fun hu=>k240 p27 hu
   let p29:=fun hu=>k188 p12 hu
   let p30:=nn (fun hu=>k73 p28 hu p29)
   let p31:=fun hu=>k86 hu p30
   let p32:=nn (fun hu=>k62 p19 p31 hu)
   let p33:=fun hu=>k561 hu p32 p31 p17
   let p34:=nn (fun hu=>k508 p32 p33 hu p17)
   let p35:=fun hu=>k153 p34 hu
   let p36:=fun hu=>k158 hu p32
   let p37:=nn (fun hu=>k37 p35 hu p36)
   let p38:=fun hu=>k92 hu p37
   let p39:=nn (fun hu=>k506 hu p32 p33 p17)
   let p40:=fun hu=>k232 hu p39
   let p41:=nn (fun hu=>k33 hu p38 p40)
   let p42:=fun hu=>k338 hu p41
   let p43:=fun hu=>k505 hu p32 p33 p17
   let p44:=fun hu=>k271 hu p41
   let p45:=fun hu=>k170 hu p32
   let p46:=nn (fun hu=>k6 p44 hu p45)
   let p47:=fun hu=>k217 p46 hu
   let p48:=nn (fun hu=>k23 p43 p47 hu)
   let p49:=fun hu=>k356 hu p48
   let p50:=nn (fun hu=>k14 p42 hu p49)
   let p51:=fun hu=>k47 hu p39
   let p52:=fun hu=>k135 hu p32
   let p53:=fun hu=>k337 p32 hu
   let p54:=nn (fun hu=>k451 p33 p51 hu p38 p36 p52 p53 p17)
   let p55:=fun hu=>k321 hu p54
   let p56:=fun hu=>k319 p32 hu
   let p57:=fun hu=>k10 hu p54
   let p58:=fun hu=>k454 hu p47 p56 p57
   let p59:=nn (fun hu=>k5 hu p55 p58)
   let p60:=fun hu=>k351 p59 hu
   let p61:=fun hu=>k138 hu p32
   let p62:=nn (fun hu=>k22 p60 hu p61)
   k298 p50 p62
  have k563:c 29 = 1 → c 25 ≠ 1 → c 24 = 2 → c 17 ≠ 1 → c 46 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k290 a2 hu
   let p2:=nn (fun hu=>k67 hu p0 p1)
   let p3:=fun hu=>k315 p2 hu
   let p4:=fun hu=>k235 a0 hu
   let p5:=fun hu=>k270 a2 hu
   let p6:=fun hu=>k41 hu a2
   let p7:=nn (fun hu=>k552 a0 p5 hu p6)
   let p8:=fun hu=>k381 hu a1 p7
   let p9:=fun hu=>k466 a4 p8 a2 a1 a3 a5 hu
   k84 p3 p4 p9
  have k564:c 34 = 2 → c 29 ≠ 2 → c 29 ≠ 1 → c 25 ≠ 1 → c 31 ≠ 2 → c 17 ≠ 1 → c 0 ≠ 0 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k50 hu a2 a1)
   let p1:=fun hu=>k165 p0 hu
   let p2:=fun hu=>k325 hu a0
   let p3:=fun hu=>k381 a0 a3 hu
   let p4:=nn (fun hu=>k550 a1 a4 a3 p2 a7 hu p3 a2)
   let p5:=fun hu=>k191 hu p4
   let p6:=nn (fun hu=>k28 hu a5 p5)
   let p7:=fun hu=>k265 p6 hu
   let p8:=nn (fun hu=>k53 p7 hu a4)
   let p9:=fun hu=>k128 p8 hu
   let p10:=nn (fun hu=>k54 p1 p9 hu)
   let p11:=fun hu=>k346 hu a0
   let p12:=nn (fun hu=>k42 hu a3 p11)
   let p13:=fun hu=>k174 p12 hu
   let p14:=nn (fun hu=>k522 p0 hu a1)
   let p15:=fun hu=>k85 p14 hu
   let p16:=fun hu=>k402 hu a7 a3 p2
   let p17:=fun hu=>k171 p0 hu
   let p18:=nn (fun hu=>k79 p17 hu p3)
   let p19:=fun hu=>k278 hu p18
   let p20:=nn (fun hu=>k26 p16 p19 hu)
   let p21:=fun hu=>k242 p20 hu
   let p22:=nn (fun hu=>k73 p15 hu p21)
   let p23:=fun hu=>k187 hu p22
   let p24:=nn (fun hu=>k61 p13 p23 hu)
   k328 p10 p24
  have k565:c 34 ≠ 2 → c 46 = 0 → c 46 ≠ 2 → c 34 ≠ 0 → c 23 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k291 hu a1
   let p1:=nn (fun hu=>k58 a3 hu a0)
   let p2:=fun hu=>k345 hu p1
   let p3:=fun hu=>k549 hu a5
   let p4:=nn (fun hu=>k15 a5 p3 hu)
   let p5:=fun hu=>k556 p2 hu a3 p4
   let p6:=nn (fun hu=>k382 p1 p5 hu)
   let p7:=fun hu=>k132 p6 hu
   let p8:=fun hu=>k359 p4 hu
   let p9:=fun hu=>k280 hu a1
   let p10:=nn (fun hu=>k44 p9 hu p8)
   let p11:=fun hu=>k262 hu p10
   let p12:=fun hu=>k458 hu a2 a5 p8 a0 p2 p11 p5
   let p13:=fun hu=>k380 hu
   let p14:=fun hu=>k110 p4 hu
   let p15:=nn (fun hu=>k71 hu p13 p14)
   let p16:=fun hu=>k259 hu p15
   let p17:=fun hu=>k252 hu p10
   let p18:=nn (fun hu=>k40 p16 p17 hu)
   let p19:=fun hu=>k459 hu p7 p12 a2 p18
   let p20:=nn (fun hu=>k38 p19 a4 hu)
   let p21:=fun hu=>k147 hu p20
   let p22:=nn (fun hu=>k7 p0 hu p21)
   let p23:=fun hu=>k245 hu a1
   let p24:=fun hu=>k113 hu p4
   let p25:=nn (fun hu=>k13 p23 hu p24)
   let p26:=fun hu=>k275 p25 hu
   let p27:=nn (fun hu=>k60 hu p26 p7)
   let p28:=nn (fun hu=>k411 p27 hu p8 p24 p16)
   k361 p22 p28
  have k566:c 46 = 0 → c 46 ≠ 2 → c 34 ≠ 0 → c 23 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k280 hu a0
   let p1:=fun hu=>k549 hu a4
   let p2:=nn (fun hu=>k15 a4 p1 hu)
   let p3:=fun hu=>k359 p2 hu
   let p4:=nn (fun hu=>k44 p0 hu p3)
   let p5:=fun hu=>k380 hu
   let p6:=fun hu=>k110 p2 hu
   let p7:=nn (fun hu=>k71 hu p5 p6)
   let p8:=fun hu=>k259 hu p7
   let p9:=fun hu=>k562 hu p4 a2 a3 p8
   let p10:=nn (fun hu=>k565 hu a0 a1 a2 a3 a4)
   let p11:=fun hu=>k346 hu p10
   let p12:=nn (fun hu=>k42 hu p9 p11)
   let p13:=fun hu=>k174 p12 hu
   let p14:=fun hu=>k252 hu p4
   let p15:=nn (fun hu=>k40 p8 p14 hu)
   let p16:=fun hu=>k270 p15 hu
   let p17:=fun hu=>k381 p10 p9 hu
   let p18:=fun hu=>k552 hu p16 p17 p8
   let p19:=fun hu=>k262 hu p4
   let p20:=fun hu=>k557 hu a2 a3 p2
   let p21:=nn (fun hu=>k564 p10 hu p18 p9 p16 p19 p20 a2)
   let p22:=fun hu=>k236 p21 hu
   let p23:=fun hu=>k499 hu p22 p8
   let p24:=nn (fun hu=>k53 hu p23 p16)
   let p25:=fun hu=>k127 p24 hu
   let p26:=fun hu=>k167 p21 hu
   let p27:=nn (fun hu=>k54 p25 hu p26)
   let p28:=fun hu=>k327 p27 hu
   let p29:=fun hu=>k265 hu p24
   let p30:=nn (fun hu=>k28 p29 p19 hu)
   let p31:=fun hu=>k209 p30 hu
   k61 p13 p28 p31
  have k567:c 18 = 0 → c 25 ≠ 1 → c 29 = 2 → c 35 ≠ 0 → c 53 ≠ 0 → c 26 ≠ 1 → c 0 ≠ 0 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=fun hu=>k474 hu p0 a3 a6
   let p2:=nn (fun hu=>k82 a4 p1 hu)
   let p3:=fun hu=>k221 hu p2
   let p4:=fun hu=>k402 hu a7 a1 p3
   let p5:=nn (fun hu=>k496 hu a2)
   let p6:=fun hu=>k87 p5 hu
   let p7:=fun hu=>k236 a2 hu
   let p8:=fun hu=>k167 a2 hu
   k547 a0 a1 p4 p6 p7 p8 a5
  have k568:c 18 = 2 → c 51 ≠ 2 → c 53 ≠ 0 → c 7 ≠ 1 → c 46 ≠ 2 → c 34 ≠ 0 → c 23 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=fun hu=>k520 hu a1 p0 a5
   let p2:=fun hu=>k511 hu a7 p1
   let p3:=fun hu=>k197 a0 hu
   let p4:=nn (fun hu=>k38 hu a6 p3)
   let p5:=fun hu=>k145 hu p4
   let p6:=fun hu=>k517 hu a4 p5 a3
   k82 a2 p2 p6
  have k569:c 29 = 2 → c 35 ≠ 0 → c 53 ≠ 0 → c 26 ≠ 1 → c 18 ≠ 1 → c 7 ≠ 1 → c 46 ≠ 2 → c 0 ≠ 0 → c 34 ≠ 0 → c 23 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=fun hu=>k568 hu p0 a2 a5 a6 a8 a9 a10
   let p2:=nn (fun hu=>k29 hu a4 p1)
   let p3:=fun hu=>k412 hu p1 a9 a8
   k567 p2 p3 a0 a1 a2 a3 a7 a8
  have k570:c 23 ≠ 0 → c 7 = 0 → c 0 ≠ 0 → c 34 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k38 a0 a4 hu)
   let p1:=fun hu=>k296 p0 hu
   let p2:=nn (fun hu=>k58 a3 hu p1)
   let p3:=fun hu=>k177 a1 hu
   let p4:=fun hu=>k274 a1 hu
   let p5:=fun hu=>k473 p0 hu p4 a2
   let p6:=nn (fun hu=>k82 p3 p5 hu)
   let p7:=fun hu=>k221 hu p6
   k382 p2 a2 p7
  have k571:c 46 ≠ 2 → c 34 ≠ 0 → c 23 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k566 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k72 p0 hu a0)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k549 hu a3
   let p4:=nn (fun hu=>k15 a3 p3 hu)
   let p5:=fun hu=>k113 hu p4
   let p6:=nn (fun hu=>k13 hu p2 p5)
   let p7:=fun hu=>k177 p6 hu
   let p8:=fun hu=>k557 hu a1 a2 p4
   let p9:=nn (fun hu=>k570 hu p6 p8 a1 a2)
   let p10:=fun hu=>k145 hu p9
   let p11:=fun hu=>k517 hu a0 p10 p2
   let p12:=nn (fun hu=>k82 p7 hu p11)
   let p13:=fun hu=>k380 hu
   let p14:=fun hu=>k110 p4 hu
   let p15:=nn (fun hu=>k71 hu p13 p14)
   let p16:=fun hu=>k148 hu p15
   let p17:=nn (fun hu=>k511 p12 p16 hu)
   let p18:=fun hu=>k325 p17 hu
   let p19:=fun hu=>k281 hu p1
   let p20:=nn (fun hu=>k498 p18 p8 hu p9 p19 a3)
   let p21:=nn (fun hu=>k58 a1 hu p18)
   let p22:=fun hu=>k345 hu p21
   let p23:=fun hu=>k366 hu
   let p24:=fun hu=>k195 hu p9
   let p25:=fun hu=>k257 hu p1
   let p26:=nn (fun hu=>k29 p24 p25 hu)
   let p27:=fun hu=>k229 p26 hu
   let p28:=nn (fun hu=>k520 p17 hu p27 a1)
   let p29:=fun hu=>k126 hu p28
   let p30:=nn (fun hu=>k12 hu p23 p29)
   let p31:=fun hu=>k274 p6 hu
   let p32:=fun hu=>k569 hu p31 p7 p19 p25 p2 a0 p8 a1 a2 p16
   let p33:=fun hu=>k524 p20 p18 p22 hu p30 p32 p19
   let p34:=nn (fun hu=>k50 hu p33 p32)
   let p35:=nn (fun hu=>k522 p34 hu p32)
   let p36:=fun hu=>k85 p35 hu
   let p37:=nn (fun hu=>k42 hu p22 p27)
   let p38:=fun hu=>k150 hu p37
   let p39:=fun hu=>k279 hu p28
   let p40:=nn (fun hu=>k26 p38 hu p39)
   let p41:=fun hu=>k241 p40 hu
   let p42:=fun hu=>k188 p20 hu
   k73 p36 p41 p42
  have k572:c 31 = 2 → c 18 ≠ 0 → c 46 = 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k40 a3 hu p0)
   let p2:=fun hu=>k267 hu a0
   let p3:=nn (fun hu=>k521 a2 p2 a1 hu)
   k252 p1 p3
  have k573:c 53 = 2 → c 18 ≠ 0 → c 25 ≠ 1 → c 46 = 2 → c 0 ≠ 0 → c 34 ≠ 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k452 a0 hu
   let p1:=fun hu=>k499 hu p0 a6
   let p2:=fun hu=>k572 hu a1 a3 a6
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k127 p3 hu
   let p5:=fun hu=>k221 hu a0
   let p6:=fun hu=>k382 hu a4 p5
   let p7:=nn (fun hu=>k58 a5 p6 hu)
   let p8:=fun hu=>k387 a3 hu a0 a6
   let p9:=fun hu=>k552 hu p2 p8 a6
   let p10:=fun hu=>k258 hu a3
   let p11:=nn (fun hu=>k29 a1 hu p10)
   let p12:=fun hu=>k190 hu p11
   let p13:=nn (fun hu=>k564 p7 hu p9 a2 p2 p12 a4 a5)
   let p14:=fun hu=>k167 p13 hu
   let p15:=nn (fun hu=>k54 p4 hu p14)
   let p16:=fun hu=>k346 hu p7
   let p17:=nn (fun hu=>k42 hu a2 p16)
   let p18:=fun hu=>k174 p17 hu
   let p19:=fun hu=>k265 hu p3
   let p20:=nn (fun hu=>k28 p19 p12 hu)
   let p21:=fun hu=>k209 p20 hu
   let p22:=nn (fun hu=>k61 p18 hu p21)
   k327 p15 p22
  have k574:c 53 = 1 → c 4 ≠ 2 → c 9 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k113 hu a2
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k274 p2 hu
   let p4:=fun hu=>k380 hu
   let p5:=fun hu=>k110 a2 hu
   let p6:=nn (fun hu=>k71 hu p4 p5)
   let p7:=fun hu=>k148 hu p6
   k467 a0 p3 a1 p7
  have k575:c 53 = 2 → c 25 ≠ 1 → c 46 = 2 → c 0 ≠ 0 → c 34 ≠ 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k573 a0 hu a1 a2 a3 a4 a5)
   let p1:=fun hu=>k195 p0 hu
   let p2:=fun hu=>k282 hu a2
   let p3:=fun hu=>k203 hu a0
   let p4:=fun hu=>k407 hu p2 p3 a5
   let p5:=fun hu=>k179 hu a0
   let p6:=fun hu=>k411 hu p4 p2 p5 a5
   let p7:=fun hu=>k215 hu a0
   let p8:=fun hu=>k536 hu p6 p7 p4
   let p9:=fun hu=>k221 hu a0
   let p10:=fun hu=>k382 hu a3 p9
   let p11:=nn (fun hu=>k58 a4 p10 hu)
   let p12:=fun hu=>k296 hu p11
   k38 p1 p8 p12
  have k576:c 34 ≠ 0 → c 23 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k571 hu a0 a1 a2)
   let p1:=fun hu=>k258 hu p0
   let p2:=fun hu=>k412 hu p1 a1 a0
   let p3:=fun hu=>k293 hu p0
   let p4:=fun hu=>k549 hu a2
   let p5:=nn (fun hu=>k15 a2 p4 hu)
   let p6:=fun hu=>k574 hu p3 p5
   let p7:=fun hu=>k556 p2 hu a0 p5
   let p8:=fun hu=>k380 hu
   let p9:=fun hu=>k110 p5 hu
   let p10:=nn (fun hu=>k71 hu p8 p9)
   let p11:=fun hu=>k259 hu p10
   let p12:=fun hu=>k575 hu p2 p0 p7 a0 p11
   let p13:=nn (fun hu=>k82 hu p6 p12)
   let p14:=fun hu=>k213 hu p13
   let p15:=nn (fun hu=>k7 p14 hu p3)
   let p16:=fun hu=>k361 p15 hu
   let p17:=fun hu=>k282 hu p0
   let p18:=fun hu=>k113 hu p5
   let p19:=fun hu=>k411 hu p16 p17 p18 p11
   let p20:=fun hu=>k148 hu p10
   let p21:=nn (fun hu=>k468 p19 p3 p18 p20 hu p7 p12)
   let p22:=fun hu=>k346 hu p21
   let p23:=nn (fun hu=>k42 hu p2 p22)
   let p24:=fun hu=>k174 p23 hu
   let p25:=fun hu=>k296 hu p21
   let p26:=nn (fun hu=>k38 hu a1 p25)
   let p27:=fun hu=>k195 hu p26
   let p28:=fun hu=>k572 hu p27 p0 p11
   let p29:=fun hu=>k381 p21 p2 hu
   let p30:=fun hu=>k552 hu p28 p29 p11
   let p31:=nn (fun hu=>k29 p27 hu p1)
   let p32:=fun hu=>k190 hu p31
   let p33:=nn (fun hu=>k564 p21 hu p30 p2 p28 p32 p7 a0)
   let p34:=fun hu=>k236 p33 hu
   let p35:=fun hu=>k499 hu p34 p11
   let p36:=nn (fun hu=>k53 hu p35 p28)
   let p37:=fun hu=>k127 p36 hu
   let p38:=fun hu=>k167 p33 hu
   let p39:=nn (fun hu=>k54 p37 hu p38)
   let p40:=fun hu=>k327 p39 hu
   let p41:=fun hu=>k265 hu p36
   let p42:=nn (fun hu=>k28 p41 p32 hu)
   let p43:=fun hu=>k209 p42 hu
   k61 p24 p40 p43
  have k577:c 53 ≠ 2 → c 4 ≠ 2 → c 0 ≠ 0 → c 34 ≠ 2 → c 9 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k113 hu a4
   let p1:=fun hu=>k380 hu
   let p2:=fun hu=>k110 a4 hu
   let p3:=nn (fun hu=>k71 hu p1 p2)
   let p4:=fun hu=>k148 hu p3
   let p5:=nn (fun hu=>k468 hu a1 p0 p4 a3 a2 a0)
   let p6:=fun hu=>k574 hu a1 a4
   let p7:=nn (fun hu=>k82 hu p6 a0)
   let p8:=fun hu=>k213 hu p7
   let p9:=nn (fun hu=>k7 p8 hu a1)
   let p10:=fun hu=>k361 p9 hu
   let p11:=fun hu=>k359 a4 hu
   let p12:=fun hu=>k259 hu p3
   k411 p5 p10 p11 p0 p12
  have k578:c 23 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k576 hu a0 a1)
   let p1:=fun hu=>k549 hu a1
   let p2:=nn (fun hu=>k15 a1 p1 hu)
   let p3:=fun hu=>k359 p2 hu
   let p4:=fun hu=>k294 hu p0
   let p5:=nn (fun hu=>k38 p4 a0 hu)
   let p6:=fun hu=>k147 hu p5
   let p7:=fun hu=>k192 hu p0
   let p8:=fun hu=>k59 p0 hu
   let p9:=nn (fun hu=>k577 hu p6 p7 p8 p2)
   let p10:=fun hu=>k380 hu
   let p11:=fun hu=>k110 p2 hu
   let p12:=nn (fun hu=>k71 hu p10 p11)
   let p13:=fun hu=>k259 hu p12
   let p14:=nn (fun hu=>k405 p0 hu p3 p9 p13)
   let p15:=fun hu=>k203 hu p9
   let p16:=fun hu=>k407 hu p3 p15 p13
   let p17:=fun hu=>k113 hu p2
   k411 p14 p16 p3 p17 p13
  have k579:c 53 = 2 → c 9 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k578 hu a1)
   let p1:=fun hu=>k549 hu a1
   let p2:=nn (fun hu=>k15 a1 p1 hu)
   let p3:=fun hu=>k359 p2 hu
   let p4:=fun hu=>k203 hu a0
   let p5:=fun hu=>k380 hu
   let p6:=fun hu=>k110 p2 hu
   let p7:=nn (fun hu=>k71 hu p5 p6)
   let p8:=fun hu=>k259 hu p7
   let p9:=fun hu=>k407 hu p3 p4 p8
   let p10:=fun hu=>k179 hu a0
   let p11:=fun hu=>k411 hu p9 p3 p10 p8
   let p12:=fun hu=>k215 hu a0
   k536 p0 p11 p12 p9
  have k580:c 25 = 1 → c 29 ≠ 2 → c 1 ≠ 0 → c 32 ≠ 1 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k175 a0 hu
   let p1:=nn (fun hu=>k61 a4 p0 hu)
   let p2:=fun hu=>k328 hu p1
   let p3:=nn (fun hu=>k54 hu a3 p2)
   let p4:=fun hu=>k165 hu p3
   let p5:=nn (fun hu=>k50 p4 hu a1)
   let p6:=fun hu=>k560 hu p5 a1
   let p7:=fun hu=>k151 hu a0
   let p8:=nn (fun hu=>k399 p5 hu a2)
   let p9:=fun hu=>k279 hu p8
   let p10:=nn (fun hu=>k26 hu p7 p9)
   let p11:=fun hu=>k240 p10 hu
   let p12:=fun hu=>k188 p1 hu
   let p13:=nn (fun hu=>k73 p11 hu p12)
   let p14:=fun hu=>k86 hu p13
   let p15:=nn (fun hu=>k62 p6 p14 hu)
   let p16:=fun hu=>k561 hu p15 p14 a1
   let p17:=nn (fun hu=>k508 p15 p16 hu a1)
   let p18:=fun hu=>k153 p17 hu
   let p19:=fun hu=>k158 hu p15
   let p20:=nn (fun hu=>k37 p18 hu p19)
   let p21:=fun hu=>k92 hu p20
   let p22:=nn (fun hu=>k506 hu p15 p16 a1)
   let p23:=fun hu=>k232 hu p22
   let p24:=nn (fun hu=>k33 hu p21 p23)
   let p25:=fun hu=>k338 hu p24
   let p26:=fun hu=>k505 hu p15 p16 a1
   let p27:=fun hu=>k271 hu p24
   let p28:=fun hu=>k170 hu p15
   let p29:=nn (fun hu=>k6 p27 hu p28)
   let p30:=fun hu=>k217 p29 hu
   let p31:=nn (fun hu=>k23 p26 p30 hu)
   let p32:=fun hu=>k356 hu p31
   let p33:=nn (fun hu=>k14 p25 hu p32)
   let p34:=fun hu=>k47 hu p22
   let p35:=fun hu=>k135 hu p15
   let p36:=fun hu=>k337 p15 hu
   let p37:=nn (fun hu=>k451 p16 p34 hu p21 p19 p35 p36 a1)
   let p38:=fun hu=>k321 hu p37
   let p39:=fun hu=>k319 p15 hu
   let p40:=fun hu=>k10 hu p37
   let p41:=fun hu=>k454 hu p30 p39 p40
   let p42:=nn (fun hu=>k5 hu p38 p41)
   let p43:=fun hu=>k351 p42 hu
   let p44:=fun hu=>k138 hu p15
   let p45:=nn (fun hu=>k22 p43 hu p44)
   k298 p33 p45
  have k581:c 35 = 0 → c 9 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k274 hu a0
   let p1:=fun hu=>k549 hu a1
   let p2:=nn (fun hu=>k15 a1 p1 hu)
   let p3:=fun hu=>k113 hu p2
   let p4:=nn (fun hu=>k13 p0 hu p3)
   let p5:=fun hu=>k246 p4 hu
   let p6:=fun hu=>k178 p4 hu
   let p7:=fun hu=>k579 hu a1
   let p8:=nn (fun hu=>k82 hu p6 p7)
   let p9:=fun hu=>k213 hu p8
   let p10:=nn (fun hu=>k578 hu a1)
   let p11:=fun hu=>k146 hu p10
   let p12:=nn (fun hu=>k7 p9 p11 hu)
   let p13:=fun hu=>k293 p12 hu
   let p14:=nn (fun hu=>k72 hu p5 p13)
   let p15:=fun hu=>k256 hu p14
   let p16:=fun hu=>k196 hu p10
   let p17:=nn (fun hu=>k29 p15 p16 hu)
   let p18:=fun hu=>k359 p2 hu
   let p19:=fun hu=>k280 hu p14
   let p20:=nn (fun hu=>k44 p19 hu p18)
   let p21:=fun hu=>k262 hu p20
   let p22:=fun hu=>k191 hu p17
   let p23:=nn (fun hu=>k28 hu p21 p22)
   let p24:=fun hu=>k265 p23 hu
   let p25:=fun hu=>k380 hu
   let p26:=fun hu=>k110 p2 hu
   let p27:=nn (fun hu=>k71 hu p25 p26)
   let p28:=fun hu=>k259 hu p27
   let p29:=fun hu=>k252 hu p20
   let p30:=nn (fun hu=>k40 p28 p29 hu)
   let p31:=fun hu=>k270 p30 hu
   let p32:=nn (fun hu=>k53 p24 hu p31)
   let p33:=nn (fun hu=>k499 p32 hu p28)
   let p34:=fun hu=>k236 hu p33
   let p35:=fun hu=>k365 hu
   let p36:=fun hu=>k290 p30 hu
   let p37:=nn (fun hu=>k67 hu p35 p36)
   let p38:=fun hu=>k254 hu p37
   let p39:=fun hu=>k128 p32 hu
   let p40:=fun hu=>k207 p23 hu
   let p41:=fun hu=>k580 hu p34 p38 p39 p40
   let p42:=fun hu=>k363 hu
   let p43:=fun hu=>k142 hu a0
   let p44:=fun hu=>k141 p2 hu
   let p45:=nn (fun hu=>k51 p43 hu p44)
   let p46:=nn (fun hu=>k407 p45 p18 hu p28)
   let p47:=fun hu=>k226 hu p46
   let p48:=nn (fun hu=>k17 hu p42 p47)
   let p49:=fun hu=>k162 hu p48
   let p50:=nn (fun hu=>k458 p17 p13 a1 p18 hu p41 p21 p49)
   let p51:=fun hu=>k563 hu p41 p30 p21 p13 p49
   let p52:=fun hu=>k229 p17 hu
   let p53:=nn (fun hu=>k42 hu p41 p52)
   let p54:=fun hu=>k344 p53 hu
   k564 p50 p34 p51 p41 p31 p21 p49 p54
  have k582:c 9 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k380 hu
   let p1:=nn (fun hu=>k15 a1 a0 hu)
   let p2:=fun hu=>k110 p1 hu
   let p3:=nn (fun hu=>k71 hu p0 p2)
   let p4:=fun hu=>k148 hu p3
   let p5:=fun hu=>k581 hu a1
   let p6:=nn (fun hu=>k578 hu a1)
   let p7:=fun hu=>k342 p6 hu
   let p8:=nn (fun hu=>k60 p5 p7 hu)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k511 hu p4 p9
   let p11:=fun hu=>k579 hu a1
   let p12:=nn (fun hu=>k82 hu p10 p11)
   let p13:=nn (fun hu=>k512 p12 p9 p5 hu)
   let p14:=fun hu=>k246 p13 hu
   let p15:=fun hu=>k213 hu p12
   let p16:=fun hu=>k146 hu p6
   let p17:=nn (fun hu=>k7 p15 p16 hu)
   let p18:=fun hu=>k293 p17 hu
   let p19:=nn (fun hu=>k72 hu p14 p18)
   let p20:=fun hu=>k280 hu p19
   let p21:=fun hu=>k359 p1 hu
   let p22:=nn (fun hu=>k44 p20 hu p21)
   let p23:=fun hu=>k262 hu p22
   let p24:=fun hu=>k256 hu p19
   let p25:=fun hu=>k196 hu p6
   let p26:=nn (fun hu=>k29 p24 p25 hu)
   let p27:=fun hu=>k191 hu p26
   let p28:=nn (fun hu=>k28 hu p23 p27)
   let p29:=fun hu=>k265 p28 hu
   let p30:=fun hu=>k259 hu p3
   let p31:=fun hu=>k252 hu p22
   let p32:=nn (fun hu=>k40 p30 p31 hu)
   let p33:=fun hu=>k270 p32 hu
   let p34:=nn (fun hu=>k53 p29 hu p33)
   let p35:=nn (fun hu=>k499 p34 hu p30)
   let p36:=fun hu=>k236 hu p35
   let p37:=fun hu=>k365 hu
   let p38:=fun hu=>k290 p32 hu
   let p39:=nn (fun hu=>k67 hu p37 p38)
   let p40:=fun hu=>k254 hu p39
   let p41:=fun hu=>k128 p34 hu
   let p42:=fun hu=>k207 p28 hu
   let p43:=fun hu=>k580 hu p36 p40 p41 p42
   let p44:=fun hu=>k229 p26 hu
   let p45:=nn (fun hu=>k42 hu p43 p44)
   let p46:=fun hu=>k344 p45 hu
   let p47:=fun hu=>k295 p6 hu
   let p48:=fun hu=>k556 p43 hu p46 p1
   let p49:=fun hu=>k563 hu p43 p32 p23 p18 p48
   let p50:=fun hu=>k564 hu p36 p49 p43 p33 p23 p48 p46
   k58 p46 p47 p50
  have k583:c 9 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k549 hu a0
   k582 p0 a0
  have k584:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k16 hu a0
   k549 a0 p0
  have k585:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k108 hu a0
   let p1:=fun hu=>k549 hu p0
   k582 p1 p0
  have k586:c 7 = 0 → False :=fun a0=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=fun hu=>k549 hu p0
   k582 p1 p0
  have k587:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k139 hu a0
   let p1:=fun hu=>k549 hu p0
   k582 p1 p0
  have k588:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k357 hu a0
   let p1:=fun hu=>k549 hu p0
   k582 p1 p0
  have k589:c 45 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k585 hu
   let p1:=fun hu=>k380 hu
   k71 p0 p1 a0
  have k590:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k36 hu a0
   let p1:=fun hu=>k308 a0 hu
   let p2:=fun hu=>k476 hu p0 p1
   let p3:=fun hu=>k549 hu p2
   k582 p3 p2
  have k591:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k260 a0 hu
   k589 p0
  have k592:c 30 ≠ 2 → c 35 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k586 hu
   let p1:=fun hu=>k587 hu
   let p2:=nn (fun hu=>k51 p1 hu a0)
   let p3:=fun hu=>k143 p2 hu
   let p4:=nn (fun hu=>k60 a1 p3 hu)
   let p5:=fun hu=>k276 hu p4
   let p6:=nn (fun hu=>k13 p0 hu p5)
   let p7:=nn (fun hu=>k583 hu)
   let p8:=nn (fun hu=>k476 p7 hu a0)
   let p9:=fun hu=>k201 p8 hu
   let p10:=nn (fun hu=>k82 p9 hu a2)
   k178 p6 p10
  have k593:c 35 ≠ 0 → c 53 ≠ 2 → c 4 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k592 hu a0 a1)
   let p1:=fun hu=>k52 hu p0
   let p2:=fun hu=>k513 hu a3 a2 p1
   let p3:=nn (fun hu=>k82 hu p2 a1)
   let p4:=fun hu=>k144 p0 hu
   let p5:=nn (fun hu=>k60 a0 hu p4)
   let p6:=fun hu=>k275 hu p5
   k512 p3 a3 a0 p6
  have k594:c 53 ≠ 2 → c 4 ≠ 0 → c 34 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k583 hu)
   let p1:=fun hu=>k325 hu a2
   let p2:=nn (fun hu=>k593 hu a0 a1 p1)
   let p3:=fun hu=>k130 hu p2
   let p4:=nn (fun hu=>k48 p3 hu p1)
   let p5:=fun hu=>k220 p4 hu
   let p6:=nn (fun hu=>k82 hu p5 a0)
   let p7:=fun hu=>k201 hu p6
   let p8:=fun hu=>k341 hu p2
   let p9:=fun hu=>k296 hu a2
   let p10:=nn (fun hu=>k38 p8 hu p9)
   let p11:=fun hu=>k146 hu p10
   let p12:=nn (fun hu=>k7 a1 p11 hu)
   let p13:=fun hu=>k362 p12 hu
   k476 p0 p7 p13
  have k595:c 46 ≠ 2 → c 34 = 2 → c 46 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k72 hu a2 a0)
   let p1:=fun hu=>k291 hu p0
   let p2:=nn (fun hu=>k594 hu p1 a1)
   let p3:=fun hu=>k215 hu p2
   let p4:=nn (fun hu=>k7 p1 hu p3)
   let p5:=fun hu=>k146 p4 hu
   let p6:=fun hu=>k296 hu a1
   let p7:=nn (fun hu=>k38 hu p5 p6)
   let p8:=fun hu=>k341 p7 hu
   let p9:=nn (fun hu=>k517 p2 a0 p1 hu)
   let p10:=fun hu=>k275 p9 hu
   let p11:=fun hu=>k587 hu
   let p12:=fun hu=>k361 p4 hu
   let p13:=nn (fun hu=>k51 p11 p12 hu)
   let p14:=fun hu=>k144 p13 hu
   k60 p8 p10 p14
  have k596:c 18 = 0 → c 16 ≠ 1 → c 25 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k589 hu)
   let p1:=fun hu=>k584 hu
   let p2:=nn (fun hu=>k385 p0 p1 a3 hu)
   let p3:=fun hu=>k268 p2 hu
   let p4:=fun hu=>k189 hu a0
   let p5:=fun hu=>k588 hu
   let p6:=nn (fun hu=>k44 p5 hu a3)
   let p7:=fun hu=>k262 hu p6
   let p8:=nn (fun hu=>k28 p4 p7 hu)
   let p9:=fun hu=>k267 p8 hu
   let p10:=nn (fun hu=>k53 p3 hu p9)
   let p11:=fun hu=>k205 p10 hu
   let p12:=fun hu=>k289 p2 hu
   let p13:=fun hu=>k365 hu
   let p14:=nn (fun hu=>k67 p12 p13 hu)
   let p15:=fun hu=>k316 p14 hu
   let p16:=nn (fun hu=>k84 hu p11 p15)
   let p17:=fun hu=>k234 hu p16
   let p18:=fun hu=>k227 a0 hu
   let p19:=nn (fun hu=>k42 p18 hu a2)
   let p20:=fun hu=>k175 p19 hu
   let p21:=fun hu=>k209 p8 hu
   let p22:=nn (fun hu=>k61 hu p20 p21)
   let p23:=fun hu=>k326 hu p22
   let p24:=fun hu=>k128 p10 hu
   let p25:=nn (fun hu=>k54 p23 p24 hu)
   let p26:=fun hu=>k167 hu p25
   let p27:=nn (fun hu=>k50 p17 hu p26)
   let p28:=fun hu=>k560 hu p27 p26
   let p29:=fun hu=>k186 p22 hu
   let p30:=fun hu=>k172 p27 hu
   let p31:=fun hu=>k591 hu
   let p32:=nn (fun hu=>k480 p26 p24 p3 p31 hu)
   let p33:=fun hu=>k313 p32 hu
   let p34:=fun hu=>k366 hu
   let p35:=nn (fun hu=>k12 p33 p34 hu)
   let p36:=fun hu=>k126 p35 hu
   let p37:=nn (fun hu=>k79 hu p30 p36)
   let p38:=fun hu=>k277 hu p37
   let p39:=nn (fun hu=>k26 p38 a1 hu)
   let p40:=fun hu=>k242 p39 hu
   let p41:=nn (fun hu=>k73 p29 hu p40)
   let p42:=fun hu=>k86 hu p41
   let p43:=nn (fun hu=>k62 p28 p42 hu)
   let p44:=fun hu=>k561 hu p43 p42 p26
   let p45:=nn (fun hu=>k508 p43 p44 hu p26)
   let p46:=fun hu=>k153 p45 hu
   let p47:=fun hu=>k158 hu p43
   let p48:=nn (fun hu=>k37 p46 hu p47)
   let p49:=fun hu=>k92 hu p48
   let p50:=nn (fun hu=>k506 hu p43 p44 p26)
   let p51:=fun hu=>k232 hu p50
   let p52:=nn (fun hu=>k33 hu p49 p51)
   let p53:=fun hu=>k338 hu p52
   let p54:=fun hu=>k505 hu p43 p44 p26
   let p55:=fun hu=>k271 hu p52
   let p56:=fun hu=>k170 hu p43
   let p57:=nn (fun hu=>k6 p55 hu p56)
   let p58:=fun hu=>k217 p57 hu
   let p59:=nn (fun hu=>k23 p54 p58 hu)
   let p60:=fun hu=>k356 hu p59
   let p61:=nn (fun hu=>k14 p53 hu p60)
   let p62:=fun hu=>k47 hu p50
   let p63:=fun hu=>k135 hu p43
   let p64:=fun hu=>k337 p43 hu
   let p65:=nn (fun hu=>k451 p44 p62 hu p49 p47 p63 p64 p26)
   let p66:=fun hu=>k321 hu p65
   let p67:=fun hu=>k319 p43 hu
   let p68:=fun hu=>k10 hu p65
   let p69:=fun hu=>k454 hu p58 p67 p68
   let p70:=nn (fun hu=>k5 hu p66 p69)
   let p71:=fun hu=>k351 p70 hu
   let p72:=fun hu=>k138 hu p43
   let p73:=nn (fun hu=>k22 p71 hu p72)
   k298 p61 p73
  have k597:c 34 = 2 → c 0 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k587 hu
   let p1:=fun hu=>k194 hu a0
   let p2:=nn (fun hu=>k2 a1 hu p1)
   let p3:=fun hu=>k348 p2 hu
   let p4:=fun hu=>k346 hu a0
   let p5:=fun hu=>k596 hu p3 p4 a2
   let p6:=fun hu=>k588 hu
   let p7:=nn (fun hu=>k44 p6 hu a2)
   let p8:=fun hu=>k281 p7 hu
   let p9:=nn (fun hu=>k595 hu a0 p8)
   let p10:=fun hu=>k258 hu p9
   let p11:=nn (fun hu=>k29 p5 hu p10)
   let p12:=fun hu=>k196 p11 hu
   let p13:=fun hu=>k296 hu a0
   let p14:=nn (fun hu=>k38 hu p12 p13)
   let p15:=fun hu=>k145 hu p14
   let p16:=fun hu=>k293 hu p9
   let p17:=nn (fun hu=>k7 p15 hu p16)
   let p18:=fun hu=>k361 p17 hu
   let p19:=fun hu=>k341 p14 hu
   let p20:=fun hu=>k586 hu
   let p21:=fun hu=>k247 hu p9
   let p22:=nn (fun hu=>k13 p20 hu p21)
   let p23:=fun hu=>k275 p22 hu
   let p24:=nn (fun hu=>k60 p19 p23 hu)
   let p25:=fun hu=>k144 hu p24
   k51 p0 p18 p25
  have k598:c 25 ≠ 2 → c 25 ≠ 1 → c 34 ≠ 2 → c 0 ≠ 0 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k42 hu a1 a0)
   let p1:=fun hu=>k344 p0 hu
   let p2:=nn (fun hu=>k58 p1 hu a2)
   let p3:=nn (fun hu=>k382 p2 a3 hu)
   let p4:=nn (fun hu=>k520 p3 hu a0 p1)
   let p5:=fun hu=>k173 hu p4
   let p6:=fun hu=>k591 hu
   let p7:=fun hu=>k366 hu
   let p8:=fun hu=>k126 hu p4
   let p9:=nn (fun hu=>k12 hu p7 p8)
   let p10:=fun hu=>k313 hu p9
   let p11:=nn (fun hu=>k480 p5 hu a4 p6 p10)
   let p12:=fun hu=>k166 hu p11
   let p13:=nn (fun hu=>k50 hu p12 p5)
   let p14:=nn (fun hu=>k522 p13 hu p5)
   let p15:=fun hu=>k150 hu p0
   let p16:=fun hu=>k279 hu p4
   let p17:=nn (fun hu=>k26 p15 hu p16)
   let p18:=fun hu=>k241 p17 hu
   let p19:=fun hu=>k174 p0 hu
   let p20:=fun hu=>k327 p11 hu
   let p21:=nn (fun hu=>k61 p19 p20 hu)
   let p22:=fun hu=>k188 p21 hu
   let p23:=nn (fun hu=>k73 hu p18 p22)
   k85 p14 p23
  have k599:c 32 = 1 → c 37 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k589 hu)
   let p1:=fun hu=>k584 hu
   let p2:=nn (fun hu=>k385 p0 p1 a2 hu)
   let p3:=fun hu=>k268 p2 hu
   let p4:=fun hu=>k128 hu a0
   let p5:=fun hu=>k327 a0 hu
   let p6:=nn (fun hu=>k61 hu p5 a1)
   let p7:=fun hu=>k207 hu p6
   let p8:=fun hu=>k588 hu
   let p9:=nn (fun hu=>k44 p8 hu a2)
   let p10:=fun hu=>k262 hu p9
   let p11:=nn (fun hu=>k28 p7 p10 hu)
   let p12:=fun hu=>k267 p11 hu
   k53 p3 p4 p12
  have k600:c 29 ≠ 2 → c 32 ≠ 1 → c 16 ≠ 2 → c 0 ≠ 0 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k591 hu
   let p1:=nn (fun hu=>k480 a0 a1 a4 p0 hu)
   let p2:=fun hu=>k184 p1 hu
   let p3:=nn (fun hu=>k50 p2 hu a0)
   let p4:=fun hu=>k172 p3 hu
   let p5:=fun hu=>k313 p1 hu
   let p6:=fun hu=>k366 hu
   let p7:=nn (fun hu=>k12 p5 p6 hu)
   let p8:=fun hu=>k126 p7 hu
   let p9:=nn (fun hu=>k79 hu p4 p8)
   let p10:=fun hu=>k277 hu p9
   let p11:=fun hu=>k333 hu p7
   let p12:=nn (fun hu=>k2 a3 hu p11)
   let p13:=fun hu=>k348 p12 hu
   k26 p10 p13 a2
  have k601:c 25 = 2 → c 0 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=fun hu=>k599 hu p0 a2
   let p2:=fun hu=>k152 hu a0
   let p3:=nn (fun hu=>k589 hu)
   let p4:=fun hu=>k584 hu
   let p5:=nn (fun hu=>k385 p3 p4 a2 hu)
   let p6:=fun hu=>k268 p5 hu
   let p7:=nn (fun hu=>k600 hu p1 p2 a1 p6)
   let p8:=fun hu=>k167 p7 hu
   let p9:=nn (fun hu=>k54 hu p1 p8)
   let p10:=fun hu=>k326 p9 hu
   let p11:=nn (fun hu=>k61 p10 hu p0)
   let p12:=fun hu=>k187 p11 hu
   let p13:=nn (fun hu=>k496 hu p7)
   let p14:=fun hu=>k87 p13 hu
   let p15:=nn (fun hu=>k73 hu p12 p14)
   let p16:=fun hu=>k240 hu p15
   let p17:=fun hu=>k173 p7 hu
   let p18:=fun hu=>k518 hu p16 p17
   let p19:=nn (fun hu=>k2 a1 hu p18)
   let p20:=nn (fun hu=>k26 p16 hu p2)
   k348 p19 p20
  have k602:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=fun hu=>k215 a0 hu
   let p2:=nn (fun hu=>k592 p0 hu p1)
   let p3:=nn (fun hu=>k583 hu)
   let p4:=nn (fun hu=>k476 p3 hu p0)
   let p5:=fun hu=>k225 hu p4
   let p6:=fun hu=>k363 hu
   let p7:=nn (fun hu=>k17 p5 p6 hu)
   let p8:=fun hu=>k302 p7 hu
   let p9:=fun hu=>k201 p4 hu
   let p10:=nn (fun hu=>k82 p9 hu p1)
   let p11:=fun hu=>k178 hu p10
   k545 p2 p8 p9 p11
  have k603:c 0 ≠ 0 → c 18 ≠ 0 → c 25 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k588 hu
   let p1:=nn (fun hu=>k44 p0 hu a3)
   let p2:=fun hu=>k281 p1 hu
   let p3:=fun hu=>k597 hu a0 a3
   let p4:=nn (fun hu=>k589 hu)
   let p5:=fun hu=>k584 hu
   let p6:=nn (fun hu=>k385 p4 p5 a3 hu)
   let p7:=fun hu=>k268 p6 hu
   let p8:=nn (fun hu=>k598 a2 hu p3 a0 p7)
   let p9:=fun hu=>k228 hu p8
   let p10:=nn (fun hu=>k29 a1 p9 hu)
   let p11:=fun hu=>k258 p10 hu
   let p12:=nn (fun hu=>k72 hu p2 p11)
   let p13:=fun hu=>k291 hu p12
   let p14:=fun hu=>k345 p8 hu
   let p15:=nn (fun hu=>k58 hu p14 p3)
   let p16:=fun hu=>k294 hu p15
   let p17:=fun hu=>k197 p10 hu
   let p18:=nn (fun hu=>k38 p16 hu p17)
   let p19:=fun hu=>k146 hu p18
   let p20:=fun hu=>k602 hu
   k7 p13 p19 p20
  have k604:c 18 = 2 → c 35 ≠ 0 → c 23 ≠ 1 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=nn (fun hu=>k38 hu a2 p0)
   let p2:=fun hu=>k145 hu p1
   let p3:=nn (fun hu=>k593 a1 hu p2 a3)
   let p4:=fun hu=>k258 a0 hu
   let p5:=nn (fun hu=>k517 p3 p4 p2 hu)
   let p6:=fun hu=>k275 p5 hu
   let p7:=fun hu=>k587 hu
   let p8:=fun hu=>k602 hu
   let p9:=nn (fun hu=>k7 p2 hu p8)
   let p10:=fun hu=>k361 p9 hu
   let p11:=nn (fun hu=>k51 p7 p10 hu)
   let p12:=fun hu=>k144 p11 hu
   k60 a1 p6 p12
  have k605:c 4 ≠ 0 → c 35 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k586 hu
   let p1:=nn (fun hu=>k593 a1 hu a0 a2)
   let p2:=fun hu=>k179 hu p1
   let p3:=nn (fun hu=>k13 p0 hu p2)
   let p4:=fun hu=>k275 p3 hu
   let p5:=fun hu=>k587 hu
   let p6:=fun hu=>k602 hu
   let p7:=nn (fun hu=>k7 a0 hu p6)
   let p8:=fun hu=>k361 p7 hu
   let p9:=nn (fun hu=>k51 p5 p8 hu)
   let p10:=fun hu=>k144 p9 hu
   k60 a1 p4 p10
  have k606:c 34 = 1 → c 28 ≠ 2 → c 0 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k586 hu
   let p1:=nn (fun hu=>k540 a0 a2 hu)
   let p2:=fun hu=>k130 p1 hu
   let p3:=nn (fun hu=>k605 hu p2 a1)
   let p4:=fun hu=>k291 p3 hu
   let p5:=nn (fun hu=>k72 p4 a3 hu)
   let p6:=fun hu=>k247 hu p5
   let p7:=nn (fun hu=>k13 p0 hu p6)
   let p8:=fun hu=>k145 p3 hu
   let p9:=fun hu=>k295 hu a0
   let p10:=nn (fun hu=>k38 p8 p9 hu)
   let p11:=fun hu=>k343 p10 hu
   let p12:=nn (fun hu=>k60 p2 hu p11)
   k275 p7 p12
  have k607:c 18 ≠ 0 → c 51 ≠ 2 → c 25 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k603 hu a0 a2 a3)
   let p1:=fun hu=>k192 p0 hu
   let p2:=fun hu=>k520 hu a1 a2 p1
   let p3:=fun hu=>k3 p0 hu
   let p4:=fun hu=>k588 hu
   let p5:=nn (fun hu=>k44 p4 hu a3)
   let p6:=fun hu=>k281 p5 hu
   let p7:=fun hu=>k606 hu p2 p3 p6
   let p8:=nn (fun hu=>k58 p1 p7 hu)
   let p9:=nn (fun hu=>k595 hu p8 p6)
   let p10:=fun hu=>k258 hu p9
   let p11:=nn (fun hu=>k29 a0 hu p10)
   let p12:=fun hu=>k196 p11 hu
   let p13:=fun hu=>k296 hu p8
   let p14:=nn (fun hu=>k38 hu p12 p13)
   let p15:=fun hu=>k145 hu p14
   let p16:=fun hu=>k341 p14 hu
   k605 p15 p16 p2
  have k608:c 18 = 0 → c 25 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k596 a0 hu a1 a2)
   let p1:=fun hu=>k227 a0 hu
   let p2:=nn (fun hu=>k42 p1 hu a1)
   k151 p0 p2
  have k609:c 18 ≠ 0 → c 25 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k603 hu a0 a1 a2)
   let p1:=fun hu=>k332 p0 hu
   let p2:=fun hu=>k366 hu
   let p3:=nn (fun hu=>k607 a0 hu a1 a2)
   let p4:=fun hu=>k126 hu p3
   k12 p1 p2 p4
  have k610:c 25 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k608 hu a0 a1
   k609 p0 a0 a1
  have k611:c 26 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k610 hu a0)
   let p1:=nn (fun hu=>k601 p0 hu a0)
   let p2:=fun hu=>k192 p1 hu
   let p3:=fun hu=>k346 p0 hu
   let p4:=nn (fun hu=>k58 p2 hu p3)
   let p5:=fun hu=>k162 p1 hu
   let p6:=fun hu=>k363 hu
   let p7:=nn (fun hu=>k17 p5 p6 hu)
   let p8:=fun hu=>k302 p7 hu
   let p9:=fun hu=>k3 p1 hu
   let p10:=fun hu=>k588 hu
   let p11:=nn (fun hu=>k44 p10 hu a0)
   let p12:=fun hu=>k281 p11 hu
   k606 p4 p8 p9 p12
  have k612:c 26 = 1 → False :=fun a0=>
   let p0:=fun hu=>k45 a0 hu
   k611 p0
  have k613:c 17 = 2 → False :=fun a0=>
   let p0:=fun hu=>k263 a0 hu
   k611 p0
  have k614:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k282 hu a0
   k611 p0
  have k615:c 51 = 2 → c 17 ≠ 1 → c 25 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k611 hu)
   let p1:=fun hu=>k366 hu
   let p2:=fun hu=>k126 hu a0
   let p3:=nn (fun hu=>k12 hu p1 p2)
   let p4:=fun hu=>k313 hu p3
   let p5:=fun hu=>k80 hu a0
   let p6:=fun hu=>k152 hu a2
   let p7:=fun hu=>k176 a2 hu
   k497 p0 a1 p4 p5 p6 p7
  have k616:c 6 = 0 → c 17 ≠ 1 → c 25 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k332 hu a0
   let p1:=fun hu=>k313 hu a0
   let p2:=fun hu=>k125 a0 hu
   let p3:=fun hu=>k152 hu a2
   let p4:=fun hu=>k176 a2 hu
   let p5:=fun hu=>k497 hu a1 p1 p2 p3 p4
   k601 a2 p0 p5
  have k617:c 28 = 0 → c 4 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=fun hu=>k49 a0 hu
   k605 a1 p0 p1
  have k618:c 18 ≠ 0 → c 25 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k43 hu a1
   let p1:=fun hu=>k346 a1 hu
   let p2:=fun hu=>k229 hu a1
   let p3:=nn (fun hu=>k29 a0 hu p2)
   let p4:=fun hu=>k257 p3 hu
   let p5:=fun hu=>k614 hu
   let p6:=nn (fun hu=>k72 hu p4 p5)
   let p7:=fun hu=>k291 hu p6
   let p8:=fun hu=>k617 hu p7
   let p9:=fun hu=>k176 a1 hu
   let p10:=fun hu=>k478 hu p0 p9 a0
   let p11:=fun hu=>k615 hu p10 a1
   let p12:=nn (fun hu=>k541 hu p0 p1 p8 p11)
   let p13:=fun hu=>k240 p12 hu
   let p14:=fun hu=>k613 hu
   let p15:=nn (fun hu=>k28 hu p10 p14)
   let p16:=fun hu=>k207 p15 hu
   let p17:=nn (fun hu=>k61 p16 hu p9)
   let p18:=fun hu=>k187 p17 hu
   let p19:=nn (fun hu=>k73 p13 p18 hu)
   let p20:=fun hu=>k87 hu p19
   let p21:=fun hu=>k327 hu p17
   let p22:=fun hu=>k152 hu a1
   let p23:=fun hu=>k616 hu p10 a1
   let p24:=fun hu=>k366 hu
   let p25:=nn (fun hu=>k12 p23 p24 hu)
   let p26:=fun hu=>k333 hu p25
   let p27:=fun hu=>k540 hu p26 p8
   let p28:=nn (fun hu=>k58 hu p27 p1)
   let p29:=fun hu=>k192 hu p28
   let p30:=fun hu=>k265 p15 hu
   let p31:=nn (fun hu=>k600 hu p21 p22 p29 p30)
   k496 p20 p31
  have k619:c 25 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k618 hu a0)
   let p1:=fun hu=>k256 p0 hu
   let p2:=fun hu=>k614 hu
   let p3:=nn (fun hu=>k72 p1 hu p2)
   let p4:=fun hu=>k292 hu p3
   let p5:=fun hu=>k602 hu
   let p6:=nn (fun hu=>k7 hu p4 p5)
   let p7:=fun hu=>k213 p6 hu
   let p8:=fun hu=>k586 hu
   let p9:=fun hu=>k246 hu p3
   let p10:=nn (fun hu=>k13 p8 p9 hu)
   let p11:=fun hu=>k179 p10 hu
   let p12:=nn (fun hu=>k82 p7 hu p11)
   let p13:=fun hu=>k220 hu p12
   let p14:=fun hu=>k202 hu p12
   let p15:=fun hu=>k590 hu
   let p16:=nn (fun hu=>k35 hu p14 p15)
   let p17:=fun hu=>k225 hu p16
   let p18:=fun hu=>k363 hu
   let p19:=nn (fun hu=>k17 p17 p18 hu)
   let p20:=fun hu=>k302 p19 hu
   let p21:=nn (fun hu=>k48 hu p13 p20)
   let p22:=fun hu=>k323 p21 hu
   let p23:=fun hu=>k43 hu a0
   let p24:=fun hu=>k402 hu p22 p23 p20
   let p25:=fun hu=>k152 hu a0
   let p26:=nn (fun hu=>k26 p24 hu p25)
   let p27:=fun hu=>k278 p26 hu
   let p28:=fun hu=>k195 p0 hu
   let p29:=fun hu=>k545 hu p20 p7 p9
   let p30:=fun hu=>k176 a0 hu
   let p31:=fun hu=>k475 p28 p4 p2 p29 p30 hu p11
   let p32:=nn (fun hu=>k79 hu p27 p31)
   let p33:=fun hu=>k171 hu p32
   let p34:=fun hu=>k189 hu p0
   let p35:=fun hu=>k613 hu
   let p36:=nn (fun hu=>k28 p34 hu p35)
   let p37:=fun hu=>k208 p36 hu
   let p38:=nn (fun hu=>k61 hu p37 p30)
   let p39:=fun hu=>k186 p38 hu
   let p40:=fun hu=>k241 p26 hu
   let p41:=nn (fun hu=>k73 p39 p40 hu)
   let p42:=fun hu=>k87 hu p41
   let p43:=fun hu=>k496 p42 hu
   let p44:=nn (fun hu=>k50 p33 hu p43)
   let p45:=fun hu=>k326 hu p38
   let p46:=fun hu=>k166 p44 hu
   let p47:=nn (fun hu=>k54 p45 p46 hu)
   let p48:=fun hu=>k129 hu p47
   let p49:=nn (fun hu=>k552 p44 p48 p31 hu)
   let p50:=fun hu=>k266 p36 hu
   let p51:=nn (fun hu=>k53 hu p50 p48)
   k268 p49 p51
  have k620:c 4 = 0 → c 28 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=fun hu=>k614 hu
   let p2:=nn (fun hu=>k72 p0 hu p1)
   let p3:=fun hu=>k257 hu p2
   let p4:=nn (fun hu=>k29 a2 p3 hu)
   let p5:=fun hu=>k213 a0 hu
   let p6:=fun hu=>k246 hu p2
   let p7:=fun hu=>k545 hu a1 p5 p6
   let p8:=nn (fun hu=>k604 p4 p7 hu a1)
   let p9:=fun hu=>k586 hu
   let p10:=nn (fun hu=>k13 p9 p6 hu)
   let p11:=fun hu=>k276 p10 hu
   let p12:=nn (fun hu=>k60 p7 hu p11)
   k342 p8 p12
  have k621:c 51 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k619 hu
   let p1:=nn (fun hu=>k42 hu a1 p0)
   let p2:=fun hu=>k344 p1 hu
   let p3:=fun hu=>k520 hu a0 p0 p2
   let p4:=fun hu=>k150 hu p1
   let p5:=fun hu=>k518 hu p4 a0
   let p6:=fun hu=>k227 hu p1
   let p7:=fun hu=>k620 hu p3 p6
   let p8:=fun hu=>k602 hu
   let p9:=nn (fun hu=>k7 p7 hu p8)
   let p10:=fun hu=>k292 p9 hu
   let p11:=fun hu=>k606 hu p3 p5 p10
   let p12:=fun hu=>k614 hu
   let p13:=fun hu=>k595 p12 hu p10
   k58 p2 p11 p13
  have k622:c 25 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k619 hu
   let p1:=nn (fun hu=>k621 hu a0)
   let p2:=fun hu=>k381 hu a0 p1
   let p3:=fun hu=>k366 hu
   let p4:=fun hu=>k126 hu p1
   let p5:=nn (fun hu=>k12 hu p3 p4)
   let p6:=fun hu=>k332 hu p5
   let p7:=nn (fun hu=>k598 p0 a0 p2 p6 hu)
   let p8:=fun hu=>k265 hu p7
   let p9:=fun hu=>k613 hu
   let p10:=nn (fun hu=>k28 p8 hu p9)
   let p11:=nn (fun hu=>k42 hu a0 p0)
   let p12:=fun hu=>k227 hu p11
   let p13:=nn (fun hu=>k478 p10 a0 hu p12)
   let p14:=fun hu=>k173 hu p1
   let p15:=fun hu=>k612 hu
   let p16:=fun hu=>k524 p13 p2 a0 hu p5 p14 p15
   let p17:=nn (fun hu=>k50 hu p16 p14)
   let p18:=nn (fun hu=>k522 p17 hu p14)
   let p19:=fun hu=>k150 hu p11
   let p20:=fun hu=>k279 hu p1
   let p21:=nn (fun hu=>k26 p19 hu p20)
   let p22:=fun hu=>k241 p21 hu
   let p23:=fun hu=>k188 p13 hu
   let p24:=nn (fun hu=>k73 hu p22 p23)
   k85 p18 p24
  have k623:c 18 = 1 → False :=fun a0=>
   let p0:=fun hu=>k228 a0 hu
   k622 p0
  have k624:c 34 = 1 → False :=fun a0=>
   let p0:=fun hu=>k345 hu a0
   k622 p0
  have k625:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k624 hu
   let p1:=fun hu=>k614 hu
   let p2:=fun hu=>k292 a0 hu
   let p3:=fun hu=>k595 p1 hu p2
   let p4:=nn (fun hu=>k58 hu p0 p3)
   let p5:=fun hu=>k294 hu p4
   let p6:=fun hu=>k146 a0 hu
   let p7:=nn (fun hu=>k72 hu p2 p1)
   let p8:=fun hu=>k256 hu p7
   let p9:=fun hu=>k623 hu
   let p10:=nn (fun hu=>k29 p8 p9 hu)
   let p11:=fun hu=>k197 p10 hu
   k38 p5 p6 p11
  have k626:c 4 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k625 hu
   let p1:=fun hu=>k602 hu
   k7 a0 p0 p1
  have k627:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k145 hu a0
   k626 p0
  have k628:c 53 = 0 → False :=fun a0=>
   let p0:=fun hu=>k213 hu a0
   k626 p0
  have k629:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k291 hu a0
   k626 p0
  have k630:c 46 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k629 hu
   let p1:=fun hu=>k614 hu
   k72 p0 a0 p1
  have k631:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k246 a0 hu
   k630 p0
  have k632:c 7 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k586 hu
   let p1:=fun hu=>k631 hu
   k13 p0 p1 a0
  have k633:c 53 = 2 → False :=fun a0=>
   let p0:=fun hu=>k179 hu a0
   k632 p0
  have k634:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k276 hu a0
   k632 p0
  have k635:c 53 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k628 hu
   let p1:=fun hu=>k633 hu
   k82 p0 a0 p1
  have k636:c 21 = 1 → False :=fun a0=>
   let p0:=fun hu=>k202 a0 hu
   k635 p0
  have k637:c 28 = 1 → False :=fun a0=>
   let p0:=fun hu=>k220 a0 hu
   k635 p0
  have k638:c 21 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k636 hu
   let p1:=fun hu=>k590 hu
   k35 a0 p0 p1
  have k639:c 10 = 0 → False :=fun a0=>
   let p0:=fun hu=>k225 a0 hu
   k638 p0
  have k640:c 10 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k639 hu
   let p1:=fun hu=>k363 hu
   k17 p0 p1 a0
  have k641:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k302 hu a0
   k640 p0
  have k642:c 28 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k637 hu
   let p1:=fun hu=>k641 hu
   k48 a0 p0 p1
  have k643:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k130 hu a0
   k642 p0
  have k644:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k323 hu a0
   k642 p0
  have k645:c 35 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k643 hu
   let p1:=fun hu=>k634 hu
   k60 p0 a0 p1
  have k646:c 23 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k627 hu
   let p1:=nn (fun hu=>k38 p0 a0 hu)
   let p2:=fun hu=>k644 hu
   let p3:=fun hu=>k624 hu
   let p4:=nn (fun hu=>k58 p2 p3 hu)
   k296 p1 p4
  have k647:False :=
   let p0:=nn (fun hu=>k646 hu)
   let p1:=nn (fun hu=>k645 hu)
   k342 p0 p1
  exact k647
