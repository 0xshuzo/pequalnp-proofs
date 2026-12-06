import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27808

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

end PEqualNP.Outside.L_lib_27808

open PEqualNP.Outside.L_lib_27808 in
theorem PEqualNP.Outside.L_lib_27808 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 23), (0, 27), (0, 49), (1, 2), (1, 27), (1, 37), (2, 22), (2, 32), (2, 40), (3, 9), (3, 51), (3, 53), (4, 5), (4, 8), (4, 9), (4, 34), (5, 24), (5, 44), (5, 50), (6, 10), (6, 13), (6, 31), (6, 55), (7, 44), (7, 50), (7, 53), (8, 11), (8, 50), (8, 52), (9, 21), (9, 24), (10, 23), (10, 47), (10, 49), (11, 34), (11, 48), (11, 54), (12, 29), (12, 43), (12, 45), (12, 48), (13, 32), (13, 40), (13, 47), (14, 16), (14, 18), (14, 24), (14, 26), (14, 45), (14, 55), (15, 18), (15, 31), (15, 39), (15, 42), (16, 19), (16, 35), (16, 38), (17, 19), (17, 20), (17, 25), (17, 35), (18, 37), (18, 38), (19, 46), (19, 55), (20, 23), (20, 27), (21, 34), (21, 53), (22, 27), (22, 46), (23, 35), (24, 51), (25, 27), (25, 46), (26, 30), (26, 33), (26, 36), (27, 39), (27, 42), (28, 34), (28, 53), (28, 54), (29, 52), (29, 53), (30, 53), (30, 54), (31, 44), (31, 49), (32, 46), (32, 55), (33, 45), (33, 48), (33, 54), (35, 47), (36, 44), (36, 53), (37, 39), (37, 40), (38, 40), (38, 47), (41, 50), (41, 52), (41, 53), (42, 49), (43, 51), (43, 53), (45, 51), (48, 52)] →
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
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 41) (col0 53) (col0 n)
  have h : ∀ e ∈ [(0, 23), (0, 27), (0, 49), (1, 2), (1, 27), (1, 37), (2, 22), (2, 32), (2, 40), (3, 9), (3, 51), (3, 53), (4, 5), (4, 8), (4, 9), (4, 34), (5, 24), (5, 44), (5, 50), (6, 10), (6, 13), (6, 31), (6, 55), (7, 44), (7, 50), (7, 53), (8, 11), (8, 50), (8, 52), (9, 21), (9, 24), (10, 23), (10, 47), (10, 49), (11, 34), (11, 48), (11, 54), (12, 29), (12, 43), (12, 45), (12, 48), (13, 32), (13, 40), (13, 47), (14, 16), (14, 18), (14, 24), (14, 26), (14, 45), (14, 55), (15, 18), (15, 31), (15, 39), (15, 42), (16, 19), (16, 35), (16, 38), (17, 19), (17, 20), (17, 25), (17, 35), (18, 37), (18, 38), (19, 46), (19, 55), (20, 23), (20, 27), (21, 34), (21, 53), (22, 27), (22, 46), (23, 35), (24, 51), (25, 27), (25, 46), (26, 30), (26, 33), (26, 36), (27, 39), (27, 42), (28, 34), (28, 53), (28, 54), (29, 52), (29, 53), (30, 53), (30, 54), (31, 44), (31, 49), (32, 46), (32, 55), (33, 45), (33, 48), (33, 54), (35, 47), (36, 44), (36, 53), (37, 39), (37, 40), (38, 40), (38, 47), (41, 50), (41, 52), (41, 53), (42, 49), (43, 51), (43, 53), (45, 51), (48, 52)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 41) (col0 53) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 41 = 0 := perm_left (col0 41) (col0 53)
  have cv0 : c 53 = 1 := perm_right (col0 41) (col0 53) h_uv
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
  have ⟨e100, h⟩ := peel h
  have ⟨e101, h⟩ := peel h
  have ⟨e102, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e104, h⟩ := peel h
  have ⟨e105, h⟩ := peel h
  have ⟨e106, h⟩ := peel h
  have ⟨e107, h⟩ := peel h
  have e108 := (peel h).1
  have k0 : c 41 ≠ 0 → False := fun h => h cu0
  have k1 : c 53 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k6 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k7 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k12 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k13 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k14 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k15 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k16 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k17 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k18 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k19 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k20 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k21 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k22 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k23 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k24 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k25 : c 13 = 0 → c 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k27 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k28 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k29 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k30 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k33 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k35 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k36 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k37 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k38 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k40 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k41 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k42 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k43 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k45 : c 23 = 0 → c 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k47 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k48 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k49 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k50 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k51 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k52 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k53 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k54 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k56 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k57 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k58 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k59 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k61 : c 32 = 1 → c 32 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k63 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k64 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k65 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k66 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k67 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k68 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k69 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k71 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k73 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k74 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k75 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k76 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k77 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k78 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k79 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k80 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k81 : c 46 = 0 → c 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k82 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k83 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k84 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k85 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k86 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k87 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k88 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k89 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k90 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k91 : c 33 = 0 → c 45 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k92 : c 33 = 1 → c 45 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k93 : c 33 = 2 → c 45 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k94 : c 45 = 0 → c 51 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k95 : c 45 = 1 → c 51 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k96 : c 45 = 2 → c 51 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k97 : c 13 = 0 → c 40 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k98 : c 13 = 1 → c 40 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k99 : c 13 = 2 → c 40 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k100 : c 17 = 0 → c 19 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k101 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k102 : c 17 = 2 → c 19 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k103 : c 10 = 0 → c 47 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k104 : c 10 = 1 → c 47 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k105 : c 10 = 2 → c 47 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k106 : c 31 = 0 → c 49 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k107 : c 31 = 1 → c 49 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k108 : c 31 = 2 → c 49 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k109 : c 21 = 0 → c 34 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k110 : c 21 = 2 → c 34 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k111 : c 30 = 1 → c 53 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k112 : c 10 = 0 → c 23 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k113 : c 10 = 1 → c 23 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k114 : c 10 = 2 → c 23 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k115 : c 11 = 0 → c 48 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k116 : c 11 = 1 → c 48 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k117 : c 11 = 2 → c 48 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k118 : c 32 = 0 → c 46 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k119 : c 32 = 1 → c 46 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k120 : c 32 = 2 → c 46 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k121 : c 12 = 0 → c 29 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k122 : c 5 = 1 → c 50 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k123 : c 5 = 2 → c 50 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k124 : c 26 = 0 → c 33 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k125 : c 26 = 1 → c 33 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k126 : c 26 = 2 → c 33 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k127 : c 28 = 0 → c 34 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k128 : c 28 = 2 → c 34 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k129 : c 41 = 0 → c 52 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k130 : c 48 = 1 → c 52 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k131 : c 48 = 2 → c 52 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k132 : c 42 = 0 → c 49 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k133 : c 42 = 1 → c 49 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k134 : c 42 = 2 → c 49 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k135 : c 43 = 0 → c 51 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k136 : c 43 = 2 → c 51 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k137 : c 11 = 0 → c 54 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k138 : c 11 = 1 → c 54 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k139 : c 11 = 2 → c 54 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k140 : c 7 = 1 → c 53 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k141 : c 30 = 0 → c 54 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k142 : c 30 = 2 → c 54 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k143 : c 9 = 0 → c 21 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k144 : c 9 = 2 → c 21 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k145 : c 19 = 0 → c 55 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k146 : c 19 = 1 → c 55 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k147 : c 19 = 2 → c 55 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k148 : c 6 = 0 → c 10 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k149 : c 6 = 1 → c 10 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k150 : c 6 = 2 → c 10 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k151 : c 15 = 0 → c 39 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k152 : c 15 = 1 → c 39 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k153 : c 15 = 2 → c 39 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k154 : c 3 = 1 → c 53 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k155 : c 19 = 0 → c 46 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k156 : c 19 = 1 → c 46 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k157 : c 19 = 2 → c 46 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k158 : c 22 = 0 → c 46 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k159 : c 22 = 1 → c 46 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k160 : c 22 = 2 → c 46 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k161 : c 14 = 0 → c 24 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k162 : c 14 = 1 → c 24 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k163 : c 14 = 2 → c 24 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k164 : c 4 = 0 → c 8 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k165 : c 4 = 1 → c 8 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k166 : c 4 = 2 → c 8 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k167 : c 2 = 0 → c 32 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k168 : c 2 = 1 → c 32 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k169 : c 2 = 2 → c 32 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k170 : c 29 = 1 → c 53 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k171 : c 2 = 0 → c 40 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k172 : c 2 = 1 → c 40 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k173 : c 2 = 2 → c 40 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k174 : c 12 = 1 → c 45 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k175 : c 12 = 2 → c 45 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k176 : c 3 = 0 → c 9 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k177 : c 3 = 2 → c 9 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k178 : c 12 = 0 → c 48 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k179 : c 12 = 1 → c 48 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k180 : c 12 = 2 → c 48 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k181 : c 4 = 0 → c 5 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k182 : c 4 = 1 → c 5 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k183 : c 4 = 2 → c 5 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k184 : c 4 = 0 → c 34 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k185 : c 4 = 1 → c 34 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k186 : c 4 = 2 → c 34 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k187 : c 41 = 0 → c 50 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k188 : c 0 = 0 → c 49 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k189 : c 0 = 1 → c 49 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k190 : c 0 = 2 → c 49 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k191 : c 14 = 0 → c 16 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k192 : c 14 = 1 → c 16 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k193 : c 14 = 2 → c 16 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k194 : c 1 = 0 → c 27 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k195 : c 1 = 1 → c 27 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k196 : c 1 = 2 → c 27 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k197 : c 20 = 0 → c 23 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k198 : c 20 = 1 → c 23 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k199 : c 20 = 2 → c 23 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k200 : c 4 = 0 → c 9 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k201 : c 4 = 1 → c 9 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k202 : c 4 = 2 → c 9 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k203 : c 6 = 0 → c 55 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k204 : c 6 = 1 → c 55 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k205 : c 6 = 2 → c 55 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k206 : c 25 = 0 → c 46 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k207 : c 25 = 1 → c 46 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k208 : c 25 = 2 → c 46 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k209 : c 32 = 0 → c 55 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k210 : c 32 = 1 → c 55 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k211 : c 32 = 2 → c 55 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k212 : c 14 = 0 → c 26 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k213 : c 14 = 1 → c 26 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k214 : c 14 = 2 → c 26 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k215 : c 0 = 0 → c 27 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k216 : c 0 = 1 → c 27 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k217 : c 0 = 2 → c 27 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k218 : c 9 = 0 → c 24 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k219 : c 9 = 1 → c 24 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k220 : c 9 = 2 → c 24 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k221 : c 1 = 0 → c 37 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k222 : c 1 = 1 → c 37 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k223 : c 1 = 2 → c 37 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k224 : c 28 = 1 → c 53 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k225 : c 8 = 0 → c 11 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k226 : c 8 = 1 → c 11 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k227 : c 8 = 2 → c 11 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k228 : c 38 = 0 → c 40 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k229 : c 38 = 1 → c 40 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k230 : c 38 = 2 → c 40 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k231 : c 17 = 0 → c 35 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k232 : c 17 = 1 → c 35 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k233 : c 17 = 2 → c 35 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k234 : c 23 = 0 → c 35 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k235 : c 23 = 1 → c 35 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k236 : c 23 = 2 → c 35 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k237 : c 7 = 2 → c 50 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k238 : c 16 = 0 → c 38 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k239 : c 16 = 1 → c 38 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k240 : c 16 = 2 → c 38 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k241 : c 20 = 0 → c 27 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k242 : c 20 = 1 → c 27 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k243 : c 20 = 2 → c 27 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k244 : c 29 = 2 → c 52 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k245 : c 6 = 0 → c 13 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k246 : c 6 = 1 → c 13 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k247 : c 6 = 2 → c 13 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k248 : c 17 = 0 → c 20 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k249 : c 17 = 1 → c 20 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k250 : c 17 = 2 → c 20 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k251 : c 8 = 1 → c 50 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k252 : c 8 = 2 → c 50 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k253 : c 13 = 0 → c 32 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k254 : c 13 = 1 → c 32 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k255 : c 13 = 2 → c 32 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k256 : c 43 = 1 → c 53 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k257 : c 10 = 0 → c 49 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k258 : c 10 = 1 → c 49 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k259 : c 10 = 2 → c 49 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k260 : c 2 = 0 → c 22 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k261 : c 2 = 1 → c 22 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k262 : c 2 = 2 → c 22 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k263 : c 7 = 0 → c 44 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k264 : c 28 = 0 → c 54 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k265 : c 28 = 2 → c 54 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k266 : c 5 = 0 → c 44 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k267 : c 5 = 1 → c 44 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k268 : c 5 = 2 → c 44 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k269 : c 16 = 0 → c 19 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k270 : c 16 = 1 → c 19 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k271 : c 16 = 2 → c 19 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k272 : c 3 = 0 → c 51 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k273 : c 3 = 2 → c 51 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k274 : c 27 = 0 → c 39 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k275 : c 27 = 1 → c 39 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k276 : c 27 = 2 → c 39 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k277 : c 24 = 0 → c 51 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k278 : c 24 = 1 → c 51 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k279 : c 24 = 2 → c 51 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k280 : c 26 = 0 → c 30 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k281 : c 26 = 2 → c 30 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k282 : c 15 = 0 → c 18 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k283 : c 15 = 1 → c 18 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k284 : c 15 = 2 → c 18 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k285 : c 31 = 1 → c 44 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k286 : c 31 = 2 → c 44 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k287 : c 37 = 0 → c 40 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k288 : c 37 = 1 → c 40 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k289 : c 37 = 2 → c 40 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k290 : c 27 = 0 → c 42 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k291 : c 27 = 1 → c 42 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k292 : c 27 = 2 → c 42 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k293 : c 5 = 0 → c 24 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k294 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k295 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k296 : c 17 = 0 → c 25 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k297 : c 17 = 1 → c 25 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k298 : c 17 = 2 → c 25 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k299 : c 6 = 0 → c 31 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k300 : c 6 = 1 → c 31 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k301 : c 6 = 2 → c 31 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k302 : c 15 = 0 → c 31 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k303 : c 15 = 1 → c 31 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k304 : c 15 = 2 → c 31 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k305 : c 13 = 0 → c 47 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k306 : c 13 = 1 → c 47 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k307 : c 13 = 2 → c 47 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k308 : c 38 = 0 → c 47 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k309 : c 38 = 1 → c 47 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k310 : c 38 = 2 → c 47 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k311 : c 1 = 0 → c 2 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k312 : c 1 = 1 → c 2 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k313 : c 1 = 2 → c 2 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k314 : c 33 = 0 → c 48 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k315 : c 33 = 1 → c 48 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k316 : c 33 = 2 → c 48 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k317 : c 16 = 0 → c 35 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k318 : c 16 = 1 → c 35 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k319 : c 16 = 2 → c 35 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k320 : c 11 = 0 → c 34 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k321 : c 11 = 1 → c 34 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k322 : c 11 = 2 → c 34 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k323 : c 33 = 0 → c 54 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k324 : c 33 = 1 → c 54 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k325 : c 33 = 2 → c 54 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k326 : c 18 = 0 → c 38 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k327 : c 18 = 1 → c 38 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k328 : c 18 = 2 → c 38 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k329 : c 8 = 1 → c 52 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k330 : c 8 = 2 → c 52 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k331 : c 26 = 0 → c 36 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k332 : c 26 = 2 → c 36 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k333 : c 22 = 0 → c 27 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k334 : c 22 = 1 → c 27 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k335 : c 22 = 2 → c 27 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k336 : c 35 = 0 → c 47 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k337 : c 35 = 1 → c 47 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k338 : c 35 = 2 → c 47 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k339 : c 36 = 0 → c 44 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k340 : c 36 = 2 → c 44 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k341 : c 21 = 1 → c 53 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k342 : c 15 = 0 → c 42 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k343 : c 15 = 1 → c 42 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k344 : c 15 = 2 → c 42 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k345 : c 14 = 0 → c 55 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k346 : c 14 = 1 → c 55 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k347 : c 14 = 2 → c 55 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k348 : c 36 = 1 → c 53 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k349 : c 12 = 0 → c 43 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k350 : c 12 = 2 → c 43 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k351 : c 14 = 0 → c 18 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k352 : c 14 = 1 → c 18 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k353 : c 14 = 2 → c 18 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k354 : c 0 = 0 → c 23 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k355 : c 0 = 1 → c 23 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k356 : c 0 = 2 → c 23 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k357 : c 18 = 0 → c 37 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k358 : c 18 = 1 → c 37 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k359 : c 18 = 2 → c 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k360 : c 14 = 0 → c 45 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k361 : c 14 = 1 → c 45 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k362 : c 14 = 2 → c 45 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k363 : c 25 = 0 → c 27 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k364 : c 25 = 1 → c 27 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k365 : c 25 = 2 → c 27 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k366 : c 37 = 0 → c 39 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k367 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k368 : c 37 = 2 → c 39 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k369:c 30 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k111 a0 p0
  have k370:c 52 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k129 p0 a0
  have k371:c 7 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k140 a0 p0
  have k372:c 3 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k154 a0 p0
  have k373:c 29 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k170 a0 p0
  have k374:c 50 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k187 p0 a0
  have k375:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k224 a0 p0
  have k376:c 43 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k256 a0 p0
  have k377:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k341 a0 p0
  have k378:c 36 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k348 a0 p0
  have k379:c 48 = 1 → c 5 ≠ 2 → c 51 = 2 → c 8 ≠ 2 → c 54 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k315 hu a0
   let p1:=fun hu=>k325 hu a4
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k91 p2 hu
   let p4:=fun hu=>k96 hu a2
   let p5:=nn (fun hu=>k78 p3 hu p4)
   let p6:=fun hu=>k361 hu p5
   let p7:=nn (fun hu=>k26 hu p6 a5)
   let p8:=fun hu=>k161 p7 hu
   let p9:=fun hu=>k279 hu a2
   let p10:=nn (fun hu=>k46 p8 hu p9)
   let p11:=fun hu=>k294 hu p10
   let p12:=nn (fun hu=>k11 hu p11 a1)
   let p13:=fun hu=>k181 hu p12
   let p14:=fun hu=>k116 hu a0
   let p15:=fun hu=>k139 hu a4
   let p16:=nn (fun hu=>k22 hu p14 p15)
   let p17:=fun hu=>k225 hu p16
   let p18:=nn (fun hu=>k17 p17 hu a3)
   let p19:=fun hu=>k165 hu p18
   let p20:=fun hu=>k372 hu
   let p21:=fun hu=>k273 hu a2
   let p22:=nn (fun hu=>k8 hu p20 p21)
   let p23:=fun hu=>k176 p22 hu
   let p24:=fun hu=>k219 hu p10
   let p25:=nn (fun hu=>k18 p23 p24 hu)
   let p26:=fun hu=>k202 hu p25
   k9 p13 p19 p26
  have k380:c 5 ≠ 2 → c 51 = 2 → c 52 = 2 → c 54 = 2 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k330 hu a2
   let p1:=fun hu=>k379 hu a0 a1 p0 a3 a4
   let p2:=fun hu=>k131 hu a2
   let p3:=nn (fun hu=>k84 hu p1 p2)
   let p4:=fun hu=>k115 hu p3
   let p5:=fun hu=>k139 hu a3
   let p6:=nn (fun hu=>k22 p4 hu p5)
   let p7:=fun hu=>k226 hu p6
   let p8:=nn (fun hu=>k17 hu p7 p0)
   let p9:=fun hu=>k164 hu p8
   let p10:=fun hu=>k375 hu
   let p11:=fun hu=>k265 hu a3
   let p12:=nn (fun hu=>k55 hu p10 p11)
   let p13:=fun hu=>k127 p12 hu
   let p14:=fun hu=>k321 p6 hu
   let p15:=nn (fun hu=>k64 p13 p14 hu)
   let p16:=fun hu=>k186 hu p15
   let p17:=nn (fun hu=>k9 p9 hu p16)
   let p18:=fun hu=>k182 p17 hu
   let p19:=nn (fun hu=>k11 hu p18 a0)
   let p20:=fun hu=>k314 hu p3
   let p21:=fun hu=>k325 hu a3
   let p22:=nn (fun hu=>k62 p20 hu p21)
   let p23:=fun hu=>k92 p22 hu
   let p24:=fun hu=>k96 hu a1
   let p25:=nn (fun hu=>k78 hu p23 p24)
   let p26:=fun hu=>k360 hu p25
   let p27:=nn (fun hu=>k26 p26 hu a4)
   let p28:=fun hu=>k162 p27 hu
   let p29:=fun hu=>k279 hu a1
   let p30:=nn (fun hu=>k46 hu p28 p29)
   k293 p19 p30
  have k381:c 42 = 1 → c 2 ≠ 1 → c 40 ≠ 0 → c 38 ≠ 2 → c 15 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k343 hu a0
   let p1:=nn (fun hu=>k28 a4 p0 hu)
   let p2:=fun hu=>k284 p1 hu
   let p3:=nn (fun hu=>k35 hu a5 p2)
   let p4:=fun hu=>k357 p3 hu
   let p5:=fun hu=>k326 p3 hu
   let p6:=nn (fun hu=>k68 p5 hu a3)
   let p7:=fun hu=>k229 p6 hu
   let p8:=nn (fun hu=>k73 a2 p7 hu)
   let p9:=fun hu=>k289 hu p8
   let p10:=nn (fun hu=>k67 p4 hu p9)
   let p11:=fun hu=>k367 p10 hu
   let p12:=fun hu=>k153 p1 hu
   let p13:=nn (fun hu=>k72 hu p11 p12)
   let p14:=fun hu=>k274 hu p13
   let p15:=fun hu=>k291 hu a0
   let p16:=fun hu=>k173 hu p8
   let p17:=nn (fun hu=>k4 hu a1 p16)
   let p18:=fun hu=>k311 hu p17
   let p19:=fun hu=>k222 hu p10
   let p20:=nn (fun hu=>k3 p18 p19 hu)
   let p21:=fun hu=>k196 p20 hu
   k51 p14 p15 p21
  have k382:c 40 = 2 → c 22 ≠ 2 → c 27 ≠ 0 → c 2 ≠ 1 → c 15 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k4 hu a3 p0)
   let p2:=fun hu=>k311 hu p1
   let p3:=fun hu=>k260 p1 hu
   let p4:=nn (fun hu=>k42 p3 hu a1)
   let p5:=fun hu=>k334 p4 hu
   let p6:=nn (fun hu=>k51 a2 p5 hu)
   let p7:=fun hu=>k196 hu p6
   let p8:=nn (fun hu=>k3 p2 hu p7)
   let p9:=fun hu=>k222 p8 hu
   let p10:=fun hu=>k289 hu a0
   let p11:=nn (fun hu=>k67 hu p9 p10)
   let p12:=fun hu=>k366 p11 hu
   let p13:=fun hu=>k276 p6 hu
   let p14:=nn (fun hu=>k72 p12 hu p13)
   let p15:=fun hu=>k152 hu p14
   let p16:=fun hu=>k357 hu p11
   let p17:=nn (fun hu=>k35 p16 a5 hu)
   let p18:=fun hu=>k284 hu p17
   k28 a4 p15 p18
  have k383:c 22 ≠ 2 → c 27 ≠ 0 → c 2 ≠ 1 → c 40 ≠ 0 → c 38 ≠ 2 → c 15 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k382 hu a0 a1 a2 a5 a6
   let p1:=nn (fun hu=>k73 a3 hu p0)
   let p2:=fun hu=>k288 hu p1
   let p3:=fun hu=>k229 hu p1
   let p4:=nn (fun hu=>k68 hu p3 a4)
   let p5:=fun hu=>k326 hu p4
   let p6:=nn (fun hu=>k35 p5 a6 hu)
   let p7:=fun hu=>k359 p6 hu
   let p8:=nn (fun hu=>k67 hu p2 p7)
   let p9:=fun hu=>k366 p8 hu
   let p10:=fun hu=>k284 hu p6
   let p11:=nn (fun hu=>k28 a5 hu p10)
   let p12:=fun hu=>k152 p11 hu
   let p13:=nn (fun hu=>k72 p9 p12 hu)
   let p14:=fun hu=>k276 hu p13
   let p15:=nn (fun hu=>k51 a1 hu p14)
   let p16:=fun hu=>k334 hu p15
   let p17:=nn (fun hu=>k42 hu p16 a0)
   let p18:=fun hu=>k260 hu p17
   let p19:=fun hu=>k221 hu p8
   let p20:=fun hu=>k195 hu p15
   let p21:=nn (fun hu=>k3 p19 p20 hu)
   let p22:=fun hu=>k313 p21 hu
   k4 p18 a2 p22
  have k384:c 47 = 2 → c 23 ≠ 0 → c 13 ≠ 1 → c 15 ≠ 0 → c 42 ≠ 2 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k24 hu a2 p0)
   let p2:=fun hu=>k253 p1 hu
   let p3:=fun hu=>k211 hu a6
   let p4:=nn (fun hu=>k60 p2 hu p3)
   let p5:=fun hu=>k119 p4 hu
   let p6:=fun hu=>k168 hu p4
   let p7:=fun hu=>k97 p1 hu
   let p8:=fun hu=>k310 hu a0
   let p9:=fun hu=>k381 hu p6 p7 p8 a3 a5
   let p10:=nn (fun hu=>k75 hu p9 a4)
   let p11:=fun hu=>k290 hu p10
   let p12:=nn (fun hu=>k383 hu p11 p6 p7 p8 a3 a5)
   let p13:=fun hu=>k160 p12 hu
   let p14:=nn (fun hu=>k80 hu p5 p13)
   let p15:=fun hu=>k155 hu p14
   let p16:=fun hu=>k147 hu a6
   let p17:=nn (fun hu=>k37 p15 hu p16)
   let p18:=fun hu=>k101 hu p17
   let p19:=fun hu=>k206 hu p14
   let p20:=fun hu=>k335 p12 hu
   let p21:=nn (fun hu=>k51 p11 hu p20)
   let p22:=fun hu=>k364 hu p21
   let p23:=nn (fun hu=>k47 p19 p22 hu)
   let p24:=fun hu=>k298 hu p23
   let p25:=nn (fun hu=>k32 hu p18 p24)
   let p26:=fun hu=>k231 p25 hu
   let p27:=fun hu=>k338 hu a0
   let p28:=nn (fun hu=>k65 p26 hu p27)
   let p29:=fun hu=>k235 hu p28
   let p30:=fun hu=>k248 p25 hu
   let p31:=fun hu=>k242 hu p21
   let p32:=nn (fun hu=>k39 p30 p31 hu)
   let p33:=fun hu=>k199 p32 hu
   k44 a1 p29 p33
  have k385:c 46 = 0 → c 27 = 1 → c 2 ≠ 1 → c 47 = 1 → c 14 = 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k352 a4 hu
   let p1:=fun hu=>k192 a4 hu
   let p2:=fun hu=>k155 hu a0
   let p3:=nn (fun hu=>k37 p2 hu a5)
   let p4:=fun hu=>k101 hu p3
   let p5:=fun hu=>k206 hu a0
   let p6:=fun hu=>k364 hu a1
   let p7:=nn (fun hu=>k47 p5 p6 hu)
   let p8:=fun hu=>k298 hu p7
   let p9:=nn (fun hu=>k32 hu p4 p8)
   let p10:=fun hu=>k231 p9 hu
   let p11:=fun hu=>k337 hu a3
   let p12:=nn (fun hu=>k65 p10 p11 hu)
   let p13:=fun hu=>k319 hu p12
   let p14:=nn (fun hu=>k29 hu p1 p13)
   let p15:=fun hu=>k238 p14 hu
   let p16:=fun hu=>k309 hu a3
   let p17:=nn (fun hu=>k68 p15 p16 hu)
   let p18:=fun hu=>k328 hu p17
   let p19:=nn (fun hu=>k35 hu p0 p18)
   let p20:=fun hu=>k357 p19 hu
   let p21:=fun hu=>k158 hu a0
   let p22:=fun hu=>k334 hu a1
   let p23:=nn (fun hu=>k42 p21 p22 hu)
   let p24:=fun hu=>k262 hu p23
   let p25:=nn (fun hu=>k4 hu a2 p24)
   let p26:=fun hu=>k171 p25 hu
   let p27:=fun hu=>k230 p17 hu
   let p28:=nn (fun hu=>k73 p26 hu p27)
   let p29:=fun hu=>k288 hu p28
   let p30:=fun hu=>k311 hu p25
   let p31:=fun hu=>k195 hu a1
   let p32:=nn (fun hu=>k3 p30 p31 hu)
   let p33:=fun hu=>k223 p32 hu
   k67 p20 p29 p33
  have k386:c 16 = 0 → c 17 ≠ 0 → c 35 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=nn (fun hu=>k37 p0 hu a3)
   let p2:=fun hu=>k101 hu p1
   let p3:=fun hu=>k317 a0 hu
   let p4:=nn (fun hu=>k65 p3 a2 hu)
   let p5:=fun hu=>k233 hu p4
   k32 a1 p2 p5
  have k387:c 27 = 1 → c 32 = 1 → c 47 = 1 → c 15 ≠ 0 → c 14 = 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k309 hu a2
   let p1:=fun hu=>k364 hu a0
   let p2:=fun hu=>k168 hu a1
   let p3:=fun hu=>k385 hu a0 p2 a2 a4 a5
   let p4:=fun hu=>k119 a1 hu
   let p5:=nn (fun hu=>k80 p3 p4 hu)
   let p6:=fun hu=>k208 hu p5
   let p7:=nn (fun hu=>k47 hu p1 p6)
   let p8:=fun hu=>k296 hu p7
   let p9:=fun hu=>k337 hu a2
   let p10:=fun hu=>k386 hu p8 p9 a5
   let p11:=fun hu=>k192 a4 hu
   let p12:=nn (fun hu=>k29 p10 p11 hu)
   let p13:=fun hu=>k240 p12 hu
   let p14:=nn (fun hu=>k68 hu p0 p13)
   let p15:=fun hu=>k160 hu p5
   let p16:=fun hu=>k52 hu a0
   let p17:=fun hu=>k352 a4 hu
   let p18:=nn (fun hu=>k383 p15 p16 p2 hu p13 a3 p17)
   k228 p14 p18
  have k388:c 27 = 0 → c 35 ≠ 1 → c 38 ≠ 1 → c 23 ≠ 0 → c 15 ≠ 0 → c 0 ≠ 2 → c 42 ≠ 2 → c 14 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k215 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a5)
   let p2:=fun hu=>k355 p1 hu
   let p3:=nn (fun hu=>k44 a3 p2 hu)
   let p4:=fun hu=>k236 p3 hu
   let p5:=nn (fun hu=>k65 hu a1 p4)
   let p6:=fun hu=>k317 hu p5
   let p7:=fun hu=>k192 a7 hu
   let p8:=nn (fun hu=>k29 p6 p7 hu)
   let p9:=fun hu=>k352 a7 hu
   let p10:=fun hu=>k290 a0 hu
   let p11:=nn (fun hu=>k75 p10 hu a6)
   let p12:=fun hu=>k343 hu p11
   let p13:=nn (fun hu=>k28 a4 p12 hu)
   let p14:=fun hu=>k284 p13 hu
   let p15:=nn (fun hu=>k35 hu p9 p14)
   let p16:=fun hu=>k326 p15 hu
   let p17:=nn (fun hu=>k68 p16 a2 hu)
   k240 p8 p17
  have k389:c 38 ≠ 2 → c 22 ≠ 2 → c 2 ≠ 1 → c 27 ≠ 0 → c 38 ≠ 1 → c 15 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k68 hu a4 a0)
   let p1:=fun hu=>k228 p0 hu
   k383 a1 a3 a2 p1 a0 a5 a6
  have k390:c 32 = 1 → c 27 ≠ 0 → c 47 = 1 → c 23 ≠ 0 → c 15 ≠ 0 → c 14 = 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k192 a5 hu
   let p1:=fun hu=>k387 hu a0 a2 a4 a5 a6
   let p2:=nn (fun hu=>k51 a1 p1 hu)
   let p3:=fun hu=>k335 hu p2
   let p4:=fun hu=>k168 hu a0
   let p5:=fun hu=>k309 hu a2
   let p6:=fun hu=>k352 a5 hu
   let p7:=nn (fun hu=>k389 hu p3 p4 a1 p5 a4 p6)
   let p8:=fun hu=>k240 hu p7
   let p9:=nn (fun hu=>k29 hu p0 p8)
   let p10:=fun hu=>k337 hu a2
   let p11:=nn (fun hu=>k386 p9 hu p10 a6)
   let p12:=fun hu=>k248 p11 hu
   let p13:=fun hu=>k243 hu p2
   let p14:=nn (fun hu=>k39 p12 hu p13)
   let p15:=fun hu=>k317 p9 hu
   let p16:=nn (fun hu=>k65 p15 p10 hu)
   let p17:=fun hu=>k236 hu p16
   let p18:=nn (fun hu=>k44 a3 hu p17)
   k198 p14 p18
  have k391:c 16 = 0 → c 46 ≠ 0 → c 27 ≠ 0 → c 35 ≠ 1 → c 23 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k386 a0 hu a3 a5)
   let p1:=fun hu=>k296 p0 hu
   let p2:=fun hu=>k269 a0 hu
   let p3:=nn (fun hu=>k37 p2 hu a5)
   let p4:=fun hu=>k156 p3 hu
   let p5:=nn (fun hu=>k80 a1 p4 hu)
   let p6:=fun hu=>k208 hu p5
   let p7:=nn (fun hu=>k47 p1 hu p6)
   let p8:=fun hu=>k364 p7 hu
   let p9:=fun hu=>k248 p0 hu
   let p10:=fun hu=>k317 a0 hu
   let p11:=nn (fun hu=>k65 p10 a3 hu)
   let p12:=fun hu=>k236 hu p11
   let p13:=nn (fun hu=>k44 a4 hu p12)
   let p14:=fun hu=>k198 hu p13
   let p15:=nn (fun hu=>k39 p9 p14 hu)
   let p16:=fun hu=>k243 p15 hu
   k51 a2 p8 p16
  have k392:c 49 = 2 → c 31 ≠ 1 → c 14 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 hu a0
   let p1:=nn (fun hu=>k58 hu a1 p0)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k205 hu a3
   let p4:=nn (fun hu=>k15 p2 hu p3)
   let p5:=fun hu=>k149 p4 hu
   let p6:=fun hu=>k259 hu a0
   let p7:=nn (fun hu=>k19 hu p5 p6)
   let p8:=fun hu=>k103 p7 hu
   let p9:=fun hu=>k112 p7 hu
   let p10:=fun hu=>k246 p4 hu
   let p11:=fun hu=>k302 hu p1
   let p12:=fun hu=>k134 hu a0
   let p13:=fun hu=>k352 a2 hu
   let p14:=fun hu=>k384 hu p9 p10 p11 p12 p13 a3
   let p15:=nn (fun hu=>k82 p8 hu p14)
   let p16:=fun hu=>k337 hu p15
   let p17:=fun hu=>k309 hu p15
   let p18:=fun hu=>k190 hu a0
   let p19:=fun hu=>k388 hu p16 p17 p9 p11 p18 p12 a2
   let p20:=fun hu=>k147 hu a3
   let p21:=fun hu=>k390 hu p19 p15 p9 p11 a2 p20
   let p22:=fun hu=>k211 hu a3
   let p23:=nn (fun hu=>k60 hu p21 p22)
   let p24:=fun hu=>k167 hu p23
   let p25:=fun hu=>k118 p23 hu
   let p26:=fun hu=>k391 hu p25 p19 p16 p9 p20
   let p27:=fun hu=>k192 a2 hu
   let p28:=nn (fun hu=>k29 p26 p27 hu)
   let p29:=fun hu=>k240 p28 hu
   let p30:=nn (fun hu=>k68 hu p17 p29)
   let p31:=fun hu=>k228 p30 hu
   let p32:=fun hu=>k253 hu p23
   let p33:=nn (fun hu=>k24 p32 p10 hu)
   let p34:=fun hu=>k99 p33 hu
   let p35:=nn (fun hu=>k73 p31 hu p34)
   let p36:=fun hu=>k172 hu p35
   let p37:=nn (fun hu=>k4 p24 p36 hu)
   let p38:=nn (fun hu=>k383 hu p19 p36 p31 p29 p11 p13)
   k262 p37 p38
  have k393:c 15 ≠ 0 → c 27 ≠ 0 → c 23 ≠ 0 → c 38 ≠ 2 → c 47 = 1 → c 14 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k147 hu a6
   let p1:=fun hu=>k390 hu a1 a4 a2 a0 a5 p0
   let p2:=fun hu=>k211 hu a6
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k167 hu p3
   let p5:=fun hu=>k309 hu a4
   let p6:=nn (fun hu=>k68 hu p5 a3)
   let p7:=fun hu=>k228 p6 hu
   let p8:=fun hu=>k253 hu p3
   let p9:=fun hu=>k306 hu a4
   let p10:=nn (fun hu=>k24 p8 p9 hu)
   let p11:=fun hu=>k99 p10 hu
   let p12:=nn (fun hu=>k73 p7 hu p11)
   let p13:=fun hu=>k172 hu p12
   let p14:=nn (fun hu=>k4 p4 p13 hu)
   let p15:=fun hu=>k352 a5 hu
   let p16:=nn (fun hu=>k383 hu a1 p13 p7 a3 a0 p15)
   k262 p14 p16
  have k394:c 27 = 2 → c 42 ≠ 0 → c 23 ≠ 0 → c 10 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=nn (fun hu=>k75 a1 hu p0)
   let p2:=fun hu=>k133 p1 hu
   let p3:=nn (fun hu=>k85 hu p2 a4)
   let p4:=fun hu=>k188 hu p3
   let p5:=fun hu=>k217 hu a0
   let p6:=nn (fun hu=>k2 p4 hu p5)
   let p7:=fun hu=>k355 p6 hu
   let p8:=fun hu=>k257 hu p3
   let p9:=nn (fun hu=>k19 p8 a3 hu)
   let p10:=fun hu=>k114 p9 hu
   k44 a2 p7 p10
  have k395:c 32 = 0 → c 1 ≠ 1 → c 37 ≠ 2 → c 40 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k253 hu a0
   let p1:=nn (fun hu=>k24 p0 a4 hu)
   let p2:=fun hu=>k99 p1 hu
   let p3:=nn (fun hu=>k73 a3 hu p2)
   let p4:=fun hu=>k288 hu p3
   let p5:=nn (fun hu=>k67 hu p4 a2)
   let p6:=fun hu=>k221 hu p5
   let p7:=fun hu=>k167 hu a0
   let p8:=fun hu=>k172 hu p3
   let p9:=nn (fun hu=>k4 p7 p8 hu)
   let p10:=fun hu=>k313 hu p9
   k3 p6 a1 p10
  have k396:c 27 = 1 → c 38 = 0 → c 47 = 1 → c 14 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k195 hu a0
   let p1:=fun hu=>k334 hu a0
   let p2:=fun hu=>k326 hu a1
   let p3:=fun hu=>k352 a3 hu
   let p4:=nn (fun hu=>k35 p2 p3 hu)
   let p5:=fun hu=>k359 p4 hu
   let p6:=fun hu=>k228 a1 hu
   let p7:=fun hu=>k306 hu a2
   let p8:=fun hu=>k395 hu p0 p5 p6 p7
   let p9:=fun hu=>k211 hu a4
   let p10:=nn (fun hu=>k60 p8 hu p9)
   let p11:=fun hu=>k168 hu p10
   let p12:=fun hu=>k147 hu a4
   let p13:=fun hu=>k385 hu a0 p11 a2 a3 p12
   let p14:=fun hu=>k119 p10 hu
   let p15:=nn (fun hu=>k80 p13 p14 hu)
   let p16:=fun hu=>k160 hu p15
   let p17:=nn (fun hu=>k42 hu p1 p16)
   let p18:=fun hu=>k260 hu p17
   let p19:=nn (fun hu=>k4 p18 p11 hu)
   let p20:=fun hu=>k313 hu p19
   let p21:=nn (fun hu=>k3 hu p0 p20)
   let p22:=fun hu=>k221 p21 hu
   let p23:=fun hu=>k173 p19 hu
   let p24:=nn (fun hu=>k73 p6 hu p23)
   let p25:=fun hu=>k288 hu p24
   k67 p22 p25 p5
  have k397:c 27 ≠ 0 → c 23 ≠ 0 → c 38 ≠ 2 → c 47 = 1 → c 49 ≠ 2 → c 14 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k309 hu a3
   let p1:=nn (fun hu=>k68 hu p0 a2)
   let p2:=fun hu=>k396 hu p1 a3 a5 a6
   let p3:=nn (fun hu=>k393 hu a0 a1 a2 a3 a5 a6)
   let p4:=fun hu=>k342 p3 hu
   let p5:=fun hu=>k104 hu a3
   let p6:=fun hu=>k394 hu p4 a1 p5 a4
   k51 a0 p2 p6
  have k398:c 23 = 2 → c 0 ≠ 0 → c 10 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 hu a0
   let p1:=nn (fun hu=>k19 hu a2 p0)
   let p2:=fun hu=>k257 p1 hu
   let p3:=fun hu=>k356 hu a0
   let p4:=nn (fun hu=>k2 a1 hu p3)
   let p5:=fun hu=>k189 p4 hu
   k85 p2 p5 a3
  have k399:c 16 = 2 → c 47 = 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 14 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k319 a0 hu
   let p1:=nn (fun hu=>k65 hu a2 p0)
   let p2:=fun hu=>k231 hu p1
   let p3:=fun hu=>k234 hu p1
   let p4:=fun hu=>k240 a0 hu
   let p5:=nn (fun hu=>k397 hu p3 p4 a1 a3 a4 a5)
   let p6:=fun hu=>k241 hu p5
   let p7:=fun hu=>k215 hu p5
   let p8:=fun hu=>k104 hu a1
   let p9:=fun hu=>k398 hu p7 p8 a3
   let p10:=nn (fun hu=>k44 p3 hu p9)
   let p11:=fun hu=>k198 hu p10
   let p12:=nn (fun hu=>k39 p6 p11 hu)
   let p13:=fun hu=>k250 hu p12
   let p14:=nn (fun hu=>k32 p2 hu p13)
   let p15:=fun hu=>k101 p14 hu
   let p16:=fun hu=>k147 hu a5
   let p17:=nn (fun hu=>k37 hu p15 p16)
   let p18:=fun hu=>k155 p17 hu
   let p19:=fun hu=>k363 hu p5
   let p20:=fun hu=>k297 p14 hu
   let p21:=nn (fun hu=>k47 p19 p20 hu)
   let p22:=fun hu=>k208 p21 hu
   let p23:=nn (fun hu=>k80 p18 hu p22)
   let p24:=fun hu=>k119 hu p23
   let p25:=fun hu=>k211 hu a5
   let p26:=nn (fun hu=>k60 hu p24 p25)
   let p27:=fun hu=>k309 hu a1
   let p28:=nn (fun hu=>k68 hu p27 p4)
   let p29:=fun hu=>k326 hu p28
   let p30:=fun hu=>k352 a4 hu
   let p31:=nn (fun hu=>k35 p29 p30 hu)
   let p32:=fun hu=>k359 p31 hu
   let p33:=fun hu=>k228 p28 hu
   let p34:=fun hu=>k306 hu a1
   let p35:=nn (fun hu=>k395 p26 hu p32 p33 p34)
   let p36:=fun hu=>k167 hu p26
   let p37:=fun hu=>k333 hu p5
   let p38:=fun hu=>k159 hu p23
   let p39:=nn (fun hu=>k42 p37 p38 hu)
   let p40:=fun hu=>k262 hu p39
   let p41:=nn (fun hu=>k4 p36 hu p40)
   k312 p35 p41
  have k400:c 15 = 2 → c 42 ≠ 0 → c 49 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k304 a0 hu
   let p1:=nn (fun hu=>k58 hu a3 p0)
   let p2:=fun hu=>k106 p1 hu
   let p3:=fun hu=>k344 a0 hu
   let p4:=nn (fun hu=>k75 a1 hu p3)
   let p5:=fun hu=>k133 p4 hu
   k85 p2 p5 a2
  have k401:c 27 = 0 → c 37 ≠ 0 → c 15 ≠ 0 → c 46 ≠ 1 → c 40 ≠ 2 → c 49 ≠ 2 → c 31 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=fun hu=>k290 a0 hu
   let p2:=fun hu=>k400 hu p1 a5 a6
   let p3:=nn (fun hu=>k28 a2 hu p2)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k72 p0 p4 hu)
   let p6:=fun hu=>k368 hu p5
   let p7:=nn (fun hu=>k67 a1 hu p6)
   let p8:=fun hu=>k288 p7 hu
   let p9:=nn (fun hu=>k73 hu p8 a4)
   let p10:=fun hu=>k171 hu p9
   let p11:=fun hu=>k194 hu a0
   let p12:=fun hu=>k222 hu p7
   let p13:=nn (fun hu=>k3 p11 p12 hu)
   let p14:=fun hu=>k313 p13 hu
   let p15:=nn (fun hu=>k4 p10 hu p14)
   let p16:=fun hu=>k168 p15 hu
   let p17:=nn (fun hu=>k60 hu p16 a7)
   let p18:=fun hu=>k118 p17 hu
   let p19:=fun hu=>k333 hu a0
   let p20:=fun hu=>k261 p15 hu
   let p21:=nn (fun hu=>k42 p19 p20 hu)
   let p22:=fun hu=>k160 p21 hu
   k80 p18 a3 p22
  have k402:c 27 = 1 → c 15 ≠ 0 → c 46 ≠ 1 → c 25 ≠ 0 → c 47 = 1 → c 14 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k147 hu a6
   let p1:=fun hu=>k387 a0 hu a4 a1 a5 p0
   let p2:=fun hu=>k211 hu a6
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k118 p3 hu
   let p5:=fun hu=>k364 hu a0
   let p6:=nn (fun hu=>k47 a3 p5 hu)
   let p7:=fun hu=>k208 p6 hu
   k80 p4 a2 p7
  have k403:c 47 = 1 → c 35 ≠ 1 → c 31 ≠ 1 → c 14 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k352 a3 hu
   let p1:=fun hu=>k192 a3 hu
   let p2:=fun hu=>k392 hu a2 a3 a4
   let p3:=fun hu=>k399 hu a0 a1 p2 a3 a4
   let p4:=nn (fun hu=>k29 hu p1 p3)
   let p5:=fun hu=>k238 p4 hu
   let p6:=fun hu=>k309 hu a0
   let p7:=nn (fun hu=>k68 p5 p6 hu)
   let p8:=fun hu=>k328 hu p7
   let p9:=nn (fun hu=>k35 hu p0 p8)
   let p10:=fun hu=>k282 hu p9
   let p11:=fun hu=>k147 hu a4
   let p12:=nn (fun hu=>k386 p4 hu a1 p11)
   let p13:=fun hu=>k248 p12 hu
   let p14:=fun hu=>k357 p9 hu
   let p15:=fun hu=>k269 p4 hu
   let p16:=nn (fun hu=>k37 p15 hu p11)
   let p17:=fun hu=>k156 p16 hu
   let p18:=fun hu=>k230 p7 hu
   let p19:=fun hu=>k211 hu a4
   let p20:=fun hu=>k401 hu p14 p10 p17 p18 p2 a2 p19
   let p21:=fun hu=>k296 p12 hu
   let p22:=fun hu=>k402 hu p10 p17 p21 a0 a3 a4
   let p23:=nn (fun hu=>k51 p20 p22 hu)
   let p24:=fun hu=>k243 hu p23
   let p25:=nn (fun hu=>k39 p13 hu p24)
   let p26:=fun hu=>k198 p25 hu
   let p27:=fun hu=>k317 p4 hu
   let p28:=nn (fun hu=>k65 p27 a1 hu)
   let p29:=fun hu=>k236 hu p28
   let p30:=nn (fun hu=>k44 hu p26 p29)
   let p31:=fun hu=>k354 hu p30
   let p32:=fun hu=>k217 hu p23
   let p33:=nn (fun hu=>k2 p31 hu p32)
   let p34:=fun hu=>k189 p33 hu
   let p35:=nn (fun hu=>k85 hu p34 p2)
   let p36:=fun hu=>k132 hu p35
   let p37:=fun hu=>k400 hu p36 p2 a2
   let p38:=nn (fun hu=>k28 p10 hu p37)
   let p39:=fun hu=>k292 p23 hu
   let p40:=nn (fun hu=>k75 p36 hu p39)
   k343 p38 p40
  have k404:c 27 = 2 → c 23 ≠ 2 → c 20 ≠ 0 → c 15 ≠ 0 → c 49 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k243 hu a0
   let p1:=nn (fun hu=>k39 a2 hu p0)
   let p2:=fun hu=>k198 p1 hu
   let p3:=nn (fun hu=>k44 hu p2 a1)
   let p4:=fun hu=>k354 hu p3
   let p5:=fun hu=>k217 hu a0
   let p6:=nn (fun hu=>k2 p4 hu p5)
   let p7:=fun hu=>k189 p6 hu
   let p8:=nn (fun hu=>k85 hu p7 a4)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k400 hu p9 a4 a5
   let p11:=nn (fun hu=>k28 a3 hu p10)
   let p12:=fun hu=>k292 a0 hu
   let p13:=nn (fun hu=>k75 p9 hu p12)
   k343 p11 p13
  have k405:c 17 = 0 → c 37 ≠ 0 → c 46 ≠ 1 → c 15 ≠ 0 → c 27 ≠ 0 → c 47 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k296 a0 hu
   let p1:=fun hu=>k231 a0 hu
   let p2:=nn (fun hu=>k65 p1 a6 hu)
   let p3:=fun hu=>k236 hu p2
   let p4:=fun hu=>k248 a0 hu
   let p5:=fun hu=>k404 hu p3 p4 a3 a7 a8
   let p6:=nn (fun hu=>k51 a4 hu p5)
   let p7:=fun hu=>k364 hu p6
   let p8:=nn (fun hu=>k47 p0 p7 hu)
   let p9:=fun hu=>k208 p8 hu
   let p10:=nn (fun hu=>k80 hu a2 p9)
   let p11:=fun hu=>k118 hu p10
   let p12:=nn (fun hu=>k60 p11 hu a9)
   let p13:=fun hu=>k168 hu p12
   let p14:=fun hu=>k158 hu p10
   let p15:=fun hu=>k334 hu p6
   let p16:=nn (fun hu=>k42 p14 p15 hu)
   let p17:=fun hu=>k262 hu p16
   let p18:=nn (fun hu=>k4 hu p13 p17)
   let p19:=fun hu=>k171 p18 hu
   let p20:=fun hu=>k338 p2 hu
   let p21:=nn (fun hu=>k82 hu a5 p20)
   let p22:=fun hu=>k305 hu p21
   let p23:=fun hu=>k254 hu p12
   let p24:=nn (fun hu=>k24 p22 p23 hu)
   let p25:=fun hu=>k99 p24 hu
   let p26:=nn (fun hu=>k73 p19 hu p25)
   let p27:=fun hu=>k288 hu p26
   let p28:=fun hu=>k311 hu p18
   let p29:=fun hu=>k195 hu p6
   let p30:=nn (fun hu=>k3 p28 p29 hu)
   let p31:=fun hu=>k223 p30 hu
   k67 a1 p27 p31
  have k406:c 13 = 0 → c 22 ≠ 2 → c 38 ≠ 2 → c 15 ≠ 0 → c 27 ≠ 0 → c 18 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=nn (fun hu=>k383 a1 a4 hu p0 a2 a3 a5)
   let p2:=fun hu=>k253 a0 hu
   let p3:=nn (fun hu=>k60 p2 hu a6)
   k168 p1 p3
  have k407:c 27 = 1 → c 13 ≠ 2 → c 10 ≠ 2 → c 23 ≠ 0 → c 38 ≠ 2 → c 25 ≠ 2 → c 46 ≠ 1 → c 15 ≠ 0 → c 27 ≠ 0 → c 49 ≠ 2 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k364 hu a0
   let p1:=nn (fun hu=>k47 hu p0 a5)
   let p2:=fun hu=>k206 p1 hu
   let p3:=nn (fun hu=>k80 p2 a6 hu)
   let p4:=fun hu=>k160 hu p3
   let p5:=fun hu=>k211 hu a11
   let p6:=fun hu=>k406 hu p4 a4 a7 a8 a10 p5
   let p7:=nn (fun hu=>k24 p6 hu a1)
   let p8:=fun hu=>k246 hu p7
   let p9:=fun hu=>k205 hu a11
   let p10:=nn (fun hu=>k15 hu p8 p9)
   let p11:=fun hu=>k148 p10 hu
   let p12:=nn (fun hu=>k19 p11 hu a2)
   let p13:=fun hu=>k258 p12 hu
   let p14:=nn (fun hu=>k85 hu p13 a9)
   let p15:=fun hu=>k188 hu p14
   let p16:=fun hu=>k216 hu a0
   let p17:=fun hu=>k113 p12 hu
   let p18:=nn (fun hu=>k44 a3 p17 hu)
   let p19:=fun hu=>k356 hu p18
   k2 p15 p16 p19
  have k408:c 17 ≠ 0 → c 17 ≠ 1 → c 46 ≠ 1 → c 15 ≠ 0 → c 27 ≠ 0 → c 47 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 16 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k32 a0 a1 hu)
   let p1:=fun hu=>k233 p0 hu
   let p2:=nn (fun hu=>k65 hu a6 p1)
   let p3:=fun hu=>k336 p2 hu
   let p4:=nn (fun hu=>k82 p3 a5 hu)
   let p5:=fun hu=>k234 hu p2
   let p6:=fun hu=>k307 hu p4
   let p7:=fun hu=>k105 hu p4
   let p8:=fun hu=>k102 p0 hu
   let p9:=fun hu=>k386 hu a0 a6 p8
   let p10:=nn (fun hu=>k29 p9 a10 hu)
   let p11:=fun hu=>k240 p10 hu
   let p12:=fun hu=>k298 p0 hu
   let p13:=fun hu=>k407 hu p6 p7 p5 p11 p12 a2 a3 a4 a7 a9 a11
   let p14:=nn (fun hu=>k51 a4 p13 hu)
   let p15:=fun hu=>k292 p14 hu
   let p16:=nn (fun hu=>k384 p4 p5 hu a3 p15 a9 a11)
   let p17:=fun hu=>k246 hu p16
   let p18:=fun hu=>k205 hu a11
   let p19:=nn (fun hu=>k15 hu p17 p18)
   let p20:=fun hu=>k148 p19 hu
   let p21:=nn (fun hu=>k19 p20 hu p7)
   let p22:=fun hu=>k258 p21 hu
   let p23:=nn (fun hu=>k85 hu p22 a7)
   let p24:=fun hu=>k132 hu p23
   let p25:=fun hu=>k299 p19 hu
   let p26:=nn (fun hu=>k58 p25 a8 hu)
   let p27:=fun hu=>k304 hu p26
   let p28:=nn (fun hu=>k28 a3 hu p27)
   let p29:=fun hu=>k343 p28 hu
   k75 p24 p29 p15
  have k409:c 17 = 0 → c 46 ≠ 1 → c 15 ≠ 0 → c 27 ≠ 0 → c 47 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 16 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k65 p0 a5 hu)
   let p2:=fun hu=>k338 p1 hu
   let p3:=nn (fun hu=>k82 hu a4 p2)
   let p4:=fun hu=>k305 hu p3
   let p5:=nn (fun hu=>k405 a0 hu a1 a2 a3 a4 a5 a6 a7 a10)
   let p6:=fun hu=>k287 p5 hu
   let p7:=fun hu=>k319 hu p1
   let p8:=nn (fun hu=>k29 hu a9 p7)
   let p9:=fun hu=>k238 p8 hu
   let p10:=fun hu=>k357 hu p5
   let p11:=nn (fun hu=>k35 p10 a8 hu)
   let p12:=fun hu=>k328 p11 hu
   let p13:=nn (fun hu=>k68 p9 hu p12)
   let p14:=fun hu=>k229 p13 hu
   let p15:=nn (fun hu=>k73 p6 p14 hu)
   let p16:=fun hu=>k99 hu p15
   let p17:=nn (fun hu=>k24 p4 hu p16)
   let p18:=fun hu=>k296 a0 hu
   let p19:=fun hu=>k236 hu p1
   let p20:=fun hu=>k248 a0 hu
   let p21:=fun hu=>k404 hu p19 p20 a2 a6 a7
   let p22:=nn (fun hu=>k51 a3 hu p21)
   let p23:=fun hu=>k364 hu p22
   let p24:=nn (fun hu=>k47 p18 p23 hu)
   let p25:=fun hu=>k208 p24 hu
   let p26:=nn (fun hu=>k80 hu a1 p25)
   let p27:=fun hu=>k118 hu p26
   let p28:=nn (fun hu=>k60 p27 hu a10)
   k254 p17 p28
  have k410:c 46 ≠ 1 → c 15 ≠ 0 → c 27 ≠ 0 → c 47 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 16 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k211 hu a9
   let p1:=fun hu=>k409 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 p0
   let p2:=nn (fun hu=>k408 p1 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p3:=fun hu=>k101 p2 hu
   let p4:=fun hu=>k147 hu a9
   let p5:=nn (fun hu=>k37 hu p3 p4)
   let p6:=fun hu=>k155 p5 hu
   let p7:=nn (fun hu=>k80 p6 a0 hu)
   let p8:=fun hu=>k160 hu p7
   let p9:=fun hu=>k386 hu p1 a4 p4
   let p10:=nn (fun hu=>k29 p9 a8 hu)
   let p11:=fun hu=>k240 p10 hu
   let p12:=fun hu=>k406 hu p8 p11 a1 a2 a7 p0
   let p13:=fun hu=>k319 p10 hu
   let p14:=nn (fun hu=>k65 hu a4 p13)
   let p15:=fun hu=>k336 p14 hu
   let p16:=nn (fun hu=>k82 p15 a3 hu)
   let p17:=fun hu=>k307 hu p16
   let p18:=nn (fun hu=>k24 p12 hu p17)
   let p19:=fun hu=>k246 hu p18
   let p20:=fun hu=>k205 hu a9
   let p21:=nn (fun hu=>k15 hu p19 p20)
   let p22:=fun hu=>k148 p21 hu
   let p23:=fun hu=>k105 hu p16
   let p24:=nn (fun hu=>k19 p22 hu p23)
   let p25:=fun hu=>k258 p24 hu
   let p26:=nn (fun hu=>k85 hu p25 a5)
   let p27:=fun hu=>k132 hu p26
   let p28:=fun hu=>k299 p21 hu
   let p29:=nn (fun hu=>k58 p28 a6 hu)
   let p30:=fun hu=>k304 hu p29
   let p31:=nn (fun hu=>k28 a1 hu p30)
   let p32:=fun hu=>k343 p31 hu
   let p33:=fun hu=>k234 hu p14
   let p34:=fun hu=>k208 hu p7
   let p35:=fun hu=>k407 hu p17 p23 p33 p11 p34 a0 a1 a2 a5 a7 a9
   let p36:=nn (fun hu=>k51 a2 p35 hu)
   let p37:=fun hu=>k292 p36 hu
   k75 p27 p32 p37
  have k411:c 15 ≠ 0 → c 27 ≠ 0 → c 47 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 16 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k410 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k119 hu p0
   let p2:=fun hu=>k211 hu a8
   let p3:=nn (fun hu=>k60 hu p1 p2)
   let p4:=fun hu=>k253 hu p3
   let p5:=fun hu=>k156 hu p0
   let p6:=fun hu=>k147 hu a8
   let p7:=nn (fun hu=>k37 hu p5 p6)
   let p8:=fun hu=>k269 hu p7
   let p9:=nn (fun hu=>k29 p8 a7 hu)
   let p10:=fun hu=>k319 p9 hu
   let p11:=nn (fun hu=>k65 hu a3 p10)
   let p12:=fun hu=>k336 p11 hu
   let p13:=nn (fun hu=>k82 p12 a2 hu)
   let p14:=fun hu=>k307 hu p13
   let p15:=nn (fun hu=>k24 p4 hu p14)
   let p16:=fun hu=>k246 hu p15
   let p17:=fun hu=>k205 hu a8
   let p18:=nn (fun hu=>k15 hu p16 p17)
   let p19:=fun hu=>k148 p18 hu
   let p20:=fun hu=>k105 hu p13
   let p21:=nn (fun hu=>k19 p19 hu p20)
   let p22:=fun hu=>k258 p21 hu
   let p23:=nn (fun hu=>k85 hu p22 a4)
   let p24:=fun hu=>k188 hu p23
   let p25:=fun hu=>k234 hu p11
   let p26:=fun hu=>k113 p21 hu
   let p27:=nn (fun hu=>k44 p25 p26 hu)
   let p28:=fun hu=>k356 hu p27
   let p29:=nn (fun hu=>k2 p24 hu p28)
   let p30:=fun hu=>k216 p29 hu
   let p31:=fun hu=>k132 hu p23
   let p32:=fun hu=>k299 p18 hu
   let p33:=nn (fun hu=>k58 p32 a5 hu)
   let p34:=fun hu=>k304 hu p33
   let p35:=nn (fun hu=>k28 a0 hu p34)
   let p36:=fun hu=>k343 p35 hu
   let p37:=nn (fun hu=>k75 p31 p36 hu)
   let p38:=fun hu=>k292 hu p37
   k51 a1 p30 p38
  have k412:c 27 = 2 → c 2 ≠ 0 → c 40 ≠ 1 → c 37 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k276 a0 hu
   let p1:=nn (fun hu=>k72 a4 hu p0)
   let p2:=fun hu=>k367 hu p1
   let p3:=nn (fun hu=>k67 hu p2 a3)
   let p4:=fun hu=>k221 hu p3
   let p5:=fun hu=>k196 hu a0
   let p6:=nn (fun hu=>k3 p4 hu p5)
   let p7:=fun hu=>k312 p6 hu
   let p8:=fun hu=>k287 p3 hu
   let p9:=nn (fun hu=>k73 p8 a2 hu)
   let p10:=fun hu=>k173 hu p9
   k4 a1 p7 p10
  have k413:c 35 = 0 → c 0 ≠ 1 → c 10 ≠ 0 → c 47 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k336 a0 hu
   let p1:=nn (fun hu=>k82 p0 a3 hu)
   let p2:=fun hu=>k105 hu p1
   let p3:=nn (fun hu=>k19 a2 hu p2)
   let p4:=fun hu=>k258 p3 hu
   let p5:=nn (fun hu=>k85 hu p4 a4)
   let p6:=fun hu=>k188 hu p5
   let p7:=fun hu=>k234 hu a0
   let p8:=fun hu=>k113 p3 hu
   let p9:=nn (fun hu=>k44 p7 p8 hu)
   let p10:=fun hu=>k356 hu p9
   k2 p6 a1 p10
  have k414:c 13 = 1 → c 37 ≠ 2 → c 39 ≠ 0 → c 27 ≠ 0 → c 47 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 16 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=fun hu=>k211 hu a8
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k167 hu p2
   let p4:=fun hu=>k98 a0 hu
   let p5:=fun hu=>k412 hu p3 p4 a1 a2
   let p6:=nn (fun hu=>k51 a3 hu p5)
   let p7:=fun hu=>k216 hu p6
   let p8:=fun hu=>k246 hu a0
   let p9:=fun hu=>k205 hu a8
   let p10:=nn (fun hu=>k15 hu p8 p9)
   let p11:=fun hu=>k148 p10 hu
   let p12:=fun hu=>k413 hu p7 p11 a4 a6
   let p13:=nn (fun hu=>k65 p12 a5 hu)
   let p14:=fun hu=>k319 hu p13
   let p15:=nn (fun hu=>k29 hu a7 p14)
   let p16:=fun hu=>k147 hu a8
   let p17:=nn (fun hu=>k386 p15 hu a5 p16)
   let p18:=fun hu=>k296 p17 hu
   let p19:=fun hu=>k364 hu p6
   let p20:=nn (fun hu=>k47 p18 p19 hu)
   let p21:=fun hu=>k118 p2 hu
   let p22:=fun hu=>k269 p15 hu
   let p23:=nn (fun hu=>k37 p22 hu p16)
   let p24:=fun hu=>k156 p23 hu
   let p25:=nn (fun hu=>k80 p21 p24 hu)
   k208 p20 p25
  have k415:c 35 = 2 → c 27 = 1 → c 13 ≠ 1 → c 38 ≠ 2 → c 47 ≠ 1 → c 35 ≠ 1 → c 16 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k319 hu a0
   let p1:=nn (fun hu=>k29 hu a6 p0)
   let p2:=fun hu=>k238 p1 hu
   let p3:=nn (fun hu=>k68 p2 hu a3)
   let p4:=fun hu=>k229 p3 hu
   let p5:=fun hu=>k338 a0 hu
   let p6:=nn (fun hu=>k82 hu a4 p5)
   let p7:=fun hu=>k305 hu p6
   let p8:=nn (fun hu=>k24 p7 a2 hu)
   let p9:=fun hu=>k99 p8 hu
   let p10:=nn (fun hu=>k73 hu p4 p9)
   let p11:=fun hu=>k171 hu p10
   let p12:=fun hu=>k269 p1 hu
   let p13:=fun hu=>k147 hu a7
   let p14:=nn (fun hu=>k37 p12 hu p13)
   let p15:=fun hu=>k156 p14 hu
   let p16:=nn (fun hu=>k386 p1 hu a5 p13)
   let p17:=fun hu=>k296 p16 hu
   let p18:=fun hu=>k364 hu a1
   let p19:=nn (fun hu=>k47 p17 p18 hu)
   let p20:=fun hu=>k208 p19 hu
   let p21:=nn (fun hu=>k80 hu p15 p20)
   let p22:=fun hu=>k118 hu p21
   let p23:=fun hu=>k211 hu a7
   let p24:=nn (fun hu=>k60 p22 hu p23)
   let p25:=fun hu=>k168 hu p24
   let p26:=fun hu=>k158 hu p21
   let p27:=fun hu=>k334 hu a1
   let p28:=nn (fun hu=>k42 p26 p27 hu)
   let p29:=fun hu=>k262 hu p28
   k4 p11 p25 p29
  have k416:c 46 = 0 → c 17 ≠ 0 → c 25 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k37 p0 hu a3)
   let p2:=fun hu=>k101 hu p1
   let p3:=fun hu=>k206 hu a0
   let p4:=nn (fun hu=>k47 p3 a2 hu)
   let p5:=fun hu=>k298 hu p4
   k32 a1 p2 p5
  have k417:c 27 = 1 → c 13 ≠ 1 → c 37 ≠ 2 → c 38 ≠ 2 → c 47 ≠ 1 → c 35 ≠ 1 → c 16 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k195 hu a0
   let p1:=fun hu=>k334 hu a0
   let p2:=fun hu=>k415 hu a0 a1 a3 a4 a5 a6 a7
   let p3:=nn (fun hu=>k65 hu a5 p2)
   let p4:=fun hu=>k231 hu p3
   let p5:=fun hu=>k364 hu a0
   let p6:=fun hu=>k147 hu a7
   let p7:=fun hu=>k416 hu p4 p5 p6
   let p8:=fun hu=>k336 p3 hu
   let p9:=nn (fun hu=>k82 p8 a4 hu)
   let p10:=fun hu=>k307 hu p9
   let p11:=nn (fun hu=>k24 hu a1 p10)
   let p12:=fun hu=>k253 p11 hu
   let p13:=fun hu=>k211 hu a7
   let p14:=nn (fun hu=>k60 p12 hu p13)
   let p15:=fun hu=>k119 p14 hu
   let p16:=nn (fun hu=>k80 p7 p15 hu)
   let p17:=fun hu=>k160 hu p16
   let p18:=nn (fun hu=>k42 hu p1 p17)
   let p19:=fun hu=>k260 hu p18
   let p20:=fun hu=>k168 hu p14
   let p21:=nn (fun hu=>k4 p19 p20 hu)
   let p22:=fun hu=>k313 hu p21
   let p23:=nn (fun hu=>k3 hu p0 p22)
   let p24:=fun hu=>k221 p23 hu
   let p25:=fun hu=>k97 p11 hu
   let p26:=fun hu=>k173 p21 hu
   let p27:=nn (fun hu=>k73 p25 hu p26)
   let p28:=fun hu=>k288 hu p27
   k67 p24 p28 a2
  have k418:c 35 = 0 → c 27 = 2 → c 13 ≠ 1 → c 42 ≠ 0 → c 47 ≠ 1 → c 49 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k234 hu a0
   let p1:=nn (fun hu=>k394 a1 a3 p0 hu a5)
   let p2:=fun hu=>k149 hu p1
   let p3:=nn (fun hu=>k15 hu p2 a6)
   let p4:=fun hu=>k336 a0 hu
   let p5:=nn (fun hu=>k82 p4 a4 hu)
   let p6:=fun hu=>k307 hu p5
   let p7:=nn (fun hu=>k24 hu a2 p6)
   k245 p3 p7
  have k419:c 27 ≠ 0 → c 47 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 16 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k411 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k151 p0 hu
   let p2:=fun hu=>k282 p0 hu
   let p3:=nn (fun hu=>k35 p2 a5 hu)
   let p4:=fun hu=>k359 p3 hu
   let p5:=fun hu=>k414 hu p4 p1 a0 a1 a2 a3 a6 a7
   let p6:=fun hu=>k328 p3 hu
   let p7:=fun hu=>k417 hu p5 p4 p6 a1 a2 a6 a7
   let p8:=nn (fun hu=>k51 a0 p7 hu)
   let p9:=fun hu=>k276 p8 hu
   let p10:=nn (fun hu=>k72 p1 hu p9)
   let p11:=fun hu=>k367 hu p10
   let p12:=nn (fun hu=>k67 hu p11 p4)
   let p13:=fun hu=>k287 p12 hu
   let p14:=fun hu=>k342 p0 hu
   let p15:=fun hu=>k205 hu a7
   let p16:=fun hu=>k418 hu p8 p5 p14 a1 a3 p15
   let p17:=nn (fun hu=>k65 p16 a2 hu)
   let p18:=fun hu=>k319 hu p17
   let p19:=nn (fun hu=>k29 hu a6 p18)
   let p20:=fun hu=>k238 p19 hu
   let p21:=nn (fun hu=>k68 p20 hu p6)
   let p22:=fun hu=>k229 p21 hu
   let p23:=fun hu=>k338 p17 hu
   let p24:=nn (fun hu=>k82 hu a1 p23)
   let p25:=fun hu=>k305 hu p24
   let p26:=nn (fun hu=>k24 p25 p5 hu)
   let p27:=fun hu=>k99 p26 hu
   k73 p13 p22 p27
  have k420:c 2 = 1 → c 46 ≠ 1 → c 22 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k60 hu p0 a3)
   let p2:=fun hu=>k118 p1 hu
   let p3:=fun hu=>k261 a0 hu
   let p4:=nn (fun hu=>k42 a2 p3 hu)
   let p5:=fun hu=>k160 p4 hu
   k80 p2 a1 p5
  have k421:c 37 = 0 → c 40 ≠ 2 → c 38 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 a0 hu
   let p1:=nn (fun hu=>k73 p0 hu a1)
   let p2:=fun hu=>k229 hu p1
   let p3:=fun hu=>k357 hu a0
   let p4:=nn (fun hu=>k35 p3 a3 hu)
   let p5:=fun hu=>k328 p4 hu
   k68 a2 p2 p5
  have k422:c 37 = 1 → c 40 ≠ 2 → c 2 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k288 a0 hu
   let p1:=nn (fun hu=>k73 hu p0 a1)
   let p2:=fun hu=>k171 hu p1
   let p3:=fun hu=>k222 hu a0
   let p4:=nn (fun hu=>k3 a3 p3 hu)
   let p5:=fun hu=>k313 p4 hu
   k4 p2 a2 p5
  have k423:c 40 ≠ 2 → c 46 ≠ 1 → c 38 ≠ 0 → c 27 = 0 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k421 hu a0 a2 a6
   let p1:=nn (fun hu=>k401 a3 p0 hu a1 a0 a4 a5 a7)
   let p2:=fun hu=>k333 hu a3
   let p3:=fun hu=>k420 hu a1 p2 a7
   let p4:=fun hu=>k194 hu a3
   let p5:=fun hu=>k422 hu a0 p3 p4
   let p6:=nn (fun hu=>k67 p0 p5 hu)
   let p7:=fun hu=>k359 hu p6
   let p8:=nn (fun hu=>k35 hu a6 p7)
   k282 p1 p8
  have k424:c 35 = 2 → c 27 = 0 → c 47 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 16 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k319 hu a0
   let p1:=nn (fun hu=>k29 hu a6 p0)
   let p2:=fun hu=>k269 p1 hu
   let p3:=fun hu=>k147 hu a7
   let p4:=nn (fun hu=>k37 p2 hu p3)
   let p5:=fun hu=>k156 p4 hu
   let p6:=fun hu=>k333 hu a1
   let p7:=fun hu=>k211 hu a7
   let p8:=fun hu=>k420 hu p5 p6 p7
   let p9:=fun hu=>k238 p1 hu
   let p10:=nn (fun hu=>k423 hu p5 p9 a1 a3 a4 a5 p7)
   let p11:=fun hu=>k173 hu p10
   let p12:=nn (fun hu=>k4 hu p8 p11)
   let p13:=fun hu=>k167 p12 hu
   let p14:=fun hu=>k338 a0 hu
   let p15:=nn (fun hu=>k82 hu a2 p14)
   let p16:=fun hu=>k305 hu p15
   let p17:=fun hu=>k99 hu p10
   let p18:=nn (fun hu=>k24 p16 hu p17)
   let p19:=fun hu=>k254 p18 hu
   k60 p13 p19 p7
  have k425:c 46 ≠ 1 → c 2 ≠ 2 → c 13 ≠ 2 → c 23 ≠ 0 → c 17 ≠ 0 → c 25 ≠ 0 → c 22 ≠ 0 → c 20 ≠ 0 → c 0 ≠ 0 → c 49 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k211 hu a10
   let p1:=fun hu=>k420 hu a0 a6 p0
   let p2:=nn (fun hu=>k4 hu p1 a1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=nn (fun hu=>k60 p3 hu p0)
   let p5:=fun hu=>k254 hu p4
   let p6:=nn (fun hu=>k24 hu p5 a2)
   let p7:=fun hu=>k245 hu p6
   let p8:=fun hu=>k205 hu a10
   let p9:=nn (fun hu=>k15 p7 hu p8)
   let p10:=fun hu=>k149 p9 hu
   let p11:=fun hu=>k398 hu a8 p10 a9
   let p12:=nn (fun hu=>k44 a3 hu p11)
   let p13:=fun hu=>k198 hu p12
   let p14:=nn (fun hu=>k39 a7 p13 hu)
   let p15:=fun hu=>k250 hu p14
   let p16:=nn (fun hu=>k32 a4 hu p15)
   let p17:=fun hu=>k297 p16 hu
   let p18:=nn (fun hu=>k47 a5 p17 hu)
   let p19:=fun hu=>k147 hu a10
   let p20:=fun hu=>k416 hu a4 p17 p19
   let p21:=nn (fun hu=>k80 p20 a0 hu)
   k208 p18 p21
  have k426:c 46 = 1 → c 35 = 0 → c 25 ≠ 0 → c 20 ≠ 0 → c 47 ≠ 1 → c 49 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k119 hu a0
   let p1:=fun hu=>k211 hu a6
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k253 hu p2
   let p4:=fun hu=>k336 a1 hu
   let p5:=nn (fun hu=>k82 p4 a4 hu)
   let p6:=fun hu=>k307 hu p5
   let p7:=nn (fun hu=>k24 p3 hu p6)
   let p8:=fun hu=>k246 hu p7
   let p9:=fun hu=>k205 hu a6
   let p10:=nn (fun hu=>k15 hu p8 p9)
   let p11:=fun hu=>k148 p10 hu
   let p12:=fun hu=>k105 hu p5
   let p13:=nn (fun hu=>k19 p11 hu p12)
   let p14:=fun hu=>k234 hu a1
   let p15:=fun hu=>k231 hu a1
   let p16:=fun hu=>k207 hu a0
   let p17:=nn (fun hu=>k47 a2 p16 hu)
   let p18:=fun hu=>k298 hu p17
   let p19:=nn (fun hu=>k32 p15 hu p18)
   let p20:=fun hu=>k249 p19 hu
   let p21:=nn (fun hu=>k39 a3 p20 hu)
   let p22:=fun hu=>k199 p21 hu
   let p23:=nn (fun hu=>k44 p14 hu p22)
   k113 p13 p23
  have k427:c 35 ≠ 1 → c 31 ≠ 1 → c 14 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k403 hu a0 a1 a2 a3
   let p1:=fun hu=>k392 hu a1 a2 a3
   let p2:=fun hu=>k352 a2 hu
   let p3:=fun hu=>k192 a2 hu
   let p4:=nn (fun hu=>k419 hu p0 a0 p1 a1 p2 p3 a3)
   let p5:=fun hu=>k363 hu p4
   let p6:=fun hu=>k424 hu p4 p0 p1 a1 p2 p3 a3
   let p7:=nn (fun hu=>k65 hu a0 p6)
   let p8:=fun hu=>k231 hu p7
   let p9:=fun hu=>k241 hu p4
   let p10:=fun hu=>k234 hu p7
   let p11:=fun hu=>k215 hu p4
   let p12:=fun hu=>k426 hu p7 p5 p9 p0 p1 a3
   let p13:=fun hu=>k336 p7 hu
   let p14:=nn (fun hu=>k82 p13 p0 hu)
   let p15:=fun hu=>k307 hu p14
   let p16:=fun hu=>k333 hu p4
   let p17:=nn (fun hu=>k425 p12 hu p15 p10 p8 p5 p16 p9 p11 p1 a3)
   let p18:=fun hu=>k173 p17 hu
   let p19:=fun hu=>k211 hu a3
   let p20:=nn (fun hu=>k423 p18 p12 hu p4 p1 a1 p2 p19)
   let p21:=fun hu=>k228 p20 hu
   let p22:=nn (fun hu=>k73 p21 hu p18)
   let p23:=fun hu=>k98 hu p22
   let p24:=nn (fun hu=>k24 hu p23 p15)
   let p25:=fun hu=>k245 hu p24
   let p26:=fun hu=>k205 hu a3
   let p27:=nn (fun hu=>k15 p25 hu p26)
   let p28:=fun hu=>k149 p27 hu
   let p29:=fun hu=>k398 hu p11 p28 p1
   let p30:=nn (fun hu=>k44 p10 hu p29)
   let p31:=fun hu=>k198 hu p30
   let p32:=nn (fun hu=>k39 p9 p31 hu)
   let p33:=fun hu=>k250 hu p32
   let p34:=nn (fun hu=>k32 p8 hu p33)
   let p35:=fun hu=>k297 p34 hu
   let p36:=nn (fun hu=>k47 p5 p35 hu)
   let p37:=fun hu=>k147 hu a3
   let p38:=fun hu=>k416 hu p8 p35 p37
   let p39:=nn (fun hu=>k80 p38 p12 hu)
   k208 p36 p39
  have k428:c 40 ≠ 2 → c 46 ≠ 1 → c 27 = 0 → c 13 ≠ 2 → c 47 ≠ 1 → c 23 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k211 hu a9
   let p1:=nn (fun hu=>k423 a0 a1 hu a2 a6 a7 a8 p0)
   let p2:=fun hu=>k228 p1 hu
   let p3:=nn (fun hu=>k73 p2 hu a0)
   let p4:=fun hu=>k98 hu p3
   let p5:=nn (fun hu=>k24 hu p4 a3)
   let p6:=fun hu=>k245 hu p5
   let p7:=fun hu=>k205 hu a9
   let p8:=nn (fun hu=>k15 p6 hu p7)
   let p9:=fun hu=>k149 p8 hu
   let p10:=fun hu=>k308 p1 hu
   let p11:=nn (fun hu=>k82 p10 a4 hu)
   let p12:=fun hu=>k105 hu p11
   let p13:=nn (fun hu=>k19 hu p9 p12)
   let p14:=fun hu=>k215 hu a2
   let p15:=fun hu=>k398 hu p14 p9 a6
   let p16:=nn (fun hu=>k44 hu a5 p15)
   k112 p13 p16
  have k429:c 13 = 0 → c 0 ≠ 0 → c 47 ≠ 1 → c 23 ≠ 1 → c 49 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k245 hu a0
   let p1:=nn (fun hu=>k15 p0 hu a5)
   let p2:=fun hu=>k149 p1 hu
   let p3:=fun hu=>k305 a0 hu
   let p4:=nn (fun hu=>k82 p3 a2 hu)
   let p5:=fun hu=>k105 hu p4
   let p6:=nn (fun hu=>k19 hu p2 p5)
   let p7:=fun hu=>k398 hu a1 p2 a4
   let p8:=nn (fun hu=>k44 hu a3 p7)
   k112 p6 p8
  have k430:c 46 ≠ 1 → c 27 = 0 → c 13 ≠ 2 → c 47 ≠ 1 → c 23 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k333 hu a1
   let p1:=fun hu=>k211 hu a8
   let p2:=fun hu=>k420 hu a0 p0 p1
   let p3:=nn (fun hu=>k428 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p4:=fun hu=>k173 hu p3
   let p5:=nn (fun hu=>k4 hu p2 p4)
   let p6:=fun hu=>k215 hu a1
   let p7:=fun hu=>k205 hu a8
   let p8:=fun hu=>k429 hu p6 a3 a4 a5 p7
   let p9:=nn (fun hu=>k24 p8 hu a2)
   let p10:=fun hu=>k254 p9 hu
   let p11:=nn (fun hu=>k60 hu p10 p1)
   k167 p5 p11
  have k431:c 27 = 0 → c 13 ≠ 2 → c 47 ≠ 1 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k430 hu a0 a1 a2 a3 a5 a6 a7 a8)
   let p1:=fun hu=>k156 hu p0
   let p2:=fun hu=>k147 hu a8
   let p3:=nn (fun hu=>k37 hu p1 p2)
   let p4:=fun hu=>k100 hu p3
   let p5:=fun hu=>k363 hu a0
   let p6:=fun hu=>k207 hu p0
   let p7:=nn (fun hu=>k47 p5 p6 hu)
   let p8:=fun hu=>k298 hu p7
   k32 p4 a4 p8
  have k432:c 27 = 1 → c 10 ≠ 0 → c 20 ≠ 2 → c 23 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k216 hu a0
   let p1:=fun hu=>k242 hu a0
   let p2:=nn (fun hu=>k39 hu p1 a2)
   let p3:=fun hu=>k197 p2 hu
   let p4:=nn (fun hu=>k44 p3 a3 hu)
   let p5:=fun hu=>k356 hu p4
   let p6:=nn (fun hu=>k2 hu p0 p5)
   let p7:=fun hu=>k188 p6 hu
   let p8:=fun hu=>k114 hu p4
   let p9:=nn (fun hu=>k19 a1 hu p8)
   let p10:=fun hu=>k258 p9 hu
   k85 p7 p10 a4
  have k433:c 49 = 1 → c 0 ≠ 2 → c 10 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k189 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a1)
   let p2:=fun hu=>k354 p1 hu
   let p3:=fun hu=>k258 hu a0
   let p4:=nn (fun hu=>k19 a2 p3 hu)
   let p5:=fun hu=>k114 p4 hu
   k44 p2 a3 p5
  have k434:c 46 = 1 → c 27 ≠ 0 → c 13 ≠ 2 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k119 hu a0
   let p1:=fun hu=>k211 hu a8
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k253 hu p2
   let p4:=nn (fun hu=>k24 p3 hu a2)
   let p5:=fun hu=>k246 hu p4
   let p6:=fun hu=>k205 hu a8
   let p7:=nn (fun hu=>k15 hu p5 p6)
   let p8:=fun hu=>k148 p7 hu
   let p9:=fun hu=>k156 hu a0
   let p10:=fun hu=>k147 hu a8
   let p11:=nn (fun hu=>k37 hu p9 p10)
   let p12:=fun hu=>k100 hu p11
   let p13:=nn (fun hu=>k32 p12 a4 hu)
   let p14:=fun hu=>k250 p13 hu
   let p15:=fun hu=>k432 hu p8 p14 a3 a5
   let p16:=nn (fun hu=>k51 a1 p15 hu)
   let p17:=fun hu=>k217 hu p16
   let p18:=fun hu=>k433 hu p17 p8 a3
   let p19:=nn (fun hu=>k85 hu p18 a5)
   let p20:=fun hu=>k132 hu p19
   let p21:=fun hu=>k292 p16 hu
   let p22:=nn (fun hu=>k75 p20 hu p21)
   let p23:=fun hu=>k343 hu p22
   let p24:=fun hu=>k299 p7 hu
   let p25:=nn (fun hu=>k58 p24 a6 hu)
   let p26:=fun hu=>k304 hu p25
   let p27:=nn (fun hu=>k28 hu p23 p26)
   let p28:=fun hu=>k282 p27 hu
   let p29:=nn (fun hu=>k35 p28 a7 hu)
   let p30:=fun hu=>k167 hu p2
   let p31:=fun hu=>k98 p4 hu
   let p32:=fun hu=>k151 p27 hu
   let p33:=nn (fun hu=>k412 p16 p30 p31 hu p32)
   k359 p29 p33
  have k435:c 27 = 2 → c 2 ≠ 0 → c 15 ≠ 2 → c 40 ≠ 1 → c 10 ≠ 0 → c 23 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k217 hu a0
   let p1:=fun hu=>k433 hu p0 a4 a5
   let p2:=nn (fun hu=>k85 hu p1 a6)
   let p3:=fun hu=>k132 hu p2
   let p4:=fun hu=>k292 a0 hu
   let p5:=nn (fun hu=>k75 p3 hu p4)
   let p6:=fun hu=>k343 hu p5
   let p7:=nn (fun hu=>k28 hu p6 a2)
   let p8:=fun hu=>k282 p7 hu
   let p9:=nn (fun hu=>k35 p8 a7 hu)
   let p10:=fun hu=>k151 p7 hu
   let p11:=nn (fun hu=>k412 a0 a1 a3 hu p10)
   k359 p9 p11
  have k436:c 6 = 0 → c 46 ≠ 1 → c 27 ≠ 0 → c 13 ≠ 2 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=nn (fun hu=>k24 p0 hu a3)
   let p2:=fun hu=>k254 p1 hu
   let p3:=nn (fun hu=>k60 hu p2 a9)
   let p4:=fun hu=>k167 hu p3
   let p5:=fun hu=>k299 a0 hu
   let p6:=nn (fun hu=>k58 p5 a7 hu)
   let p7:=fun hu=>k304 hu p6
   let p8:=fun hu=>k98 p1 hu
   let p9:=fun hu=>k148 a0 hu
   let p10:=fun hu=>k435 hu p4 p7 p8 p9 a4 a6 a8
   let p11:=nn (fun hu=>k51 a2 hu p10)
   let p12:=fun hu=>k364 hu p11
   let p13:=fun hu=>k118 p3 hu
   let p14:=nn (fun hu=>k80 p13 a1 hu)
   let p15:=fun hu=>k208 hu p14
   let p16:=nn (fun hu=>k47 hu p12 p15)
   let p17:=fun hu=>k296 hu p16
   let p18:=nn (fun hu=>k432 p11 p9 hu a4 a6)
   let p19:=fun hu=>k250 hu p18
   k32 p17 a5 p19
  have k437:c 27 = 1 → c 20 ≠ 2 → c 38 ≠ 2 → c 10 ≠ 2 → c 2 ≠ 1 → c 23 ≠ 0 → c 40 ≠ 0 → c 46 ≠ 1 → c 27 ≠ 0 → c 13 ≠ 2 → c 17 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k195 hu a0
   let p1:=fun hu=>k334 hu a0
   let p2:=fun hu=>k242 hu a0
   let p3:=nn (fun hu=>k39 hu p2 a1)
   let p4:=fun hu=>k248 hu p3
   let p5:=fun hu=>k364 hu a0
   let p6:=fun hu=>k147 hu a13
   let p7:=fun hu=>k416 hu p4 p5 p6
   let p8:=nn (fun hu=>k80 p7 a7 hu)
   let p9:=fun hu=>k160 hu p8
   let p10:=nn (fun hu=>k42 hu p1 p9)
   let p11:=fun hu=>k260 hu p10
   let p12:=nn (fun hu=>k4 p11 a4 hu)
   let p13:=fun hu=>k313 hu p12
   let p14:=nn (fun hu=>k3 hu p0 p13)
   let p15:=fun hu=>k221 p14 hu
   let p16:=fun hu=>k173 p12 hu
   let p17:=nn (fun hu=>k73 a6 hu p16)
   let p18:=fun hu=>k288 hu p17
   let p19:=nn (fun hu=>k383 p9 a8 a4 a6 a2 hu a12)
   let p20:=fun hu=>k282 p19 hu
   let p21:=nn (fun hu=>k35 p20 a12 hu)
   let p22:=fun hu=>k359 p21 hu
   k67 p15 p18 p22
  have k438:c 13 ≠ 2 → c 47 ≠ 1 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k431 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p1:=fun hu=>k434 hu p0 a0 a2 a3 a4 a5 a6 a7
   let p2:=fun hu=>k211 hu a7
   let p3:=fun hu=>k436 hu p1 p0 a0 a2 a3 a4 a5 a6 p2
   let p4:=fun hu=>k205 hu a7
   let p5:=nn (fun hu=>k15 p3 hu p4)
   let p6:=fun hu=>k246 p5 hu
   let p7:=nn (fun hu=>k24 hu p6 a0)
   let p8:=nn (fun hu=>k429 p7 hu a1 a2 a4 p4)
   let p9:=fun hu=>k354 p8 hu
   let p10:=nn (fun hu=>k44 p9 a2 hu)
   let p11:=fun hu=>k199 hu p10
   let p12:=fun hu=>k305 p7 hu
   let p13:=nn (fun hu=>k82 p12 a1 hu)
   let p14:=fun hu=>k310 hu p13
   let p15:=fun hu=>k105 hu p13
   let p16:=fun hu=>k253 p7 hu
   let p17:=nn (fun hu=>k60 p16 hu p2)
   let p18:=fun hu=>k168 hu p17
   let p19:=fun hu=>k97 p7 hu
   let p20:=fun hu=>k437 hu p11 p14 p15 p18 p9 p19 p1 p0 a0 a3 a4 a6 a7
   let p21:=nn (fun hu=>k51 p0 p20 hu)
   let p22:=fun hu=>k335 hu p21
   let p23:=nn (fun hu=>k383 p22 p0 p18 p19 p14 hu a6)
   let p24:=fun hu=>k149 p5 hu
   let p25:=nn (fun hu=>k394 p21 hu p9 p24 a4)
   k342 p23 p25
  have k439:c 27 = 2 → c 37 ≠ 0 → c 10 ≠ 0 → c 23 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k217 hu a0
   let p1:=fun hu=>k433 hu p0 a2 a3
   let p2:=nn (fun hu=>k85 hu p1 a4)
   let p3:=fun hu=>k132 hu p2
   let p4:=fun hu=>k292 a0 hu
   let p5:=nn (fun hu=>k75 p3 hu p4)
   let p6:=fun hu=>k343 hu p5
   let p7:=fun hu=>k400 hu p3 a4 a5
   let p8:=nn (fun hu=>k28 hu p6 p7)
   let p9:=fun hu=>k151 p8 hu
   let p10:=fun hu=>k276 a0 hu
   let p11:=nn (fun hu=>k72 p9 hu p10)
   let p12:=fun hu=>k367 hu p11
   let p13:=fun hu=>k282 p8 hu
   let p14:=nn (fun hu=>k35 p13 a6 hu)
   let p15:=fun hu=>k359 p14 hu
   k67 a1 p12 p15
  have k440:c 27 = 0 → c 38 ≠ 0 → c 40 ≠ 2 → c 17 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k211 hu a7
   let p1:=nn (fun hu=>k423 a2 hu a1 a0 a4 a5 a6 p0)
   let p2:=fun hu=>k156 hu p1
   let p3:=fun hu=>k147 hu a7
   let p4:=nn (fun hu=>k37 hu p2 p3)
   let p5:=fun hu=>k100 hu p4
   let p6:=fun hu=>k363 hu a0
   let p7:=fun hu=>k207 hu p1
   let p8:=nn (fun hu=>k47 p6 p7 hu)
   let p9:=fun hu=>k298 hu p8
   k32 p5 a3 p9
  have k441:c 51 = 2 → c 52 = 2 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k369 hu
   let p2:=fun hu=>k142 hu a2
   let p3:=nn (fun hu=>k57 hu p1 p2)
   let p4:=fun hu=>k280 hu p3
   let p5:=fun hu=>k374 hu
   let p6:=fun hu=>k347 hu a3
   let p7:=nn (fun hu=>k380 hu a0 a1 a2 p6)
   let p8:=fun hu=>k123 p7 hu
   let p9:=nn (fun hu=>k86 p5 hu p8)
   let p10:=fun hu=>k251 hu p9
   let p11:=fun hu=>k330 hu a1
   let p12:=nn (fun hu=>k17 hu p10 p11)
   let p13:=fun hu=>k225 p12 hu
   let p14:=fun hu=>k139 hu a2
   let p15:=nn (fun hu=>k22 p13 hu p14)
   let p16:=fun hu=>k116 p15 hu
   let p17:=fun hu=>k131 hu a1
   let p18:=nn (fun hu=>k84 hu p16 p17)
   let p19:=fun hu=>k314 hu p18
   let p20:=fun hu=>k325 hu a2
   let p21:=nn (fun hu=>k62 p19 hu p20)
   let p22:=fun hu=>k125 hu p21
   let p23:=nn (fun hu=>k49 p4 p22 hu)
   let p24:=fun hu=>k332 p23 hu
   let p25:=nn (fun hu=>k66 hu p0 p24)
   let p26:=fun hu=>k339 p25 hu
   let p27:=fun hu=>k268 p7 hu
   let p28:=nn (fun hu=>k77 p26 hu p27)
   let p29:=fun hu=>k285 hu p28
   let p30:=fun hu=>k92 p21 hu
   let p31:=fun hu=>k96 hu a0
   let p32:=nn (fun hu=>k78 hu p30 p31)
   let p33:=fun hu=>k360 hu p32
   let p34:=nn (fun hu=>k26 p33 hu p6)
   let p35:=nn (fun hu=>k427 hu p29 p34 a3)
   let p36:=fun hu=>k232 hu p35
   let p37:=fun hu=>k337 p35 hu
   let p38:=fun hu=>k235 hu p35
   let p39:=fun hu=>k392 hu p29 p34 a3
   let p40:=fun hu=>k352 p34 hu
   let p41:=nn (fun hu=>k438 hu p37 p38 p36 p39 p29 p40 a3)
   let p42:=fun hu=>k307 p41 hu
   let p43:=nn (fun hu=>k82 hu p37 p42)
   let p44:=fun hu=>k308 hu p43
   let p45:=fun hu=>k99 p41 hu
   let p46:=fun hu=>k440 hu p44 p45 p36 p39 p29 p40 a3
   let p47:=fun hu=>k421 hu p45 p44 p40
   let p48:=fun hu=>k103 hu p43
   let p49:=fun hu=>k439 hu p47 p48 p38 p39 p29 p40
   let p50:=nn (fun hu=>k51 p46 hu p49)
   let p51:=nn (fun hu=>k432 p50 p48 hu p38 p39)
   let p52:=fun hu=>k250 hu p51
   let p53:=nn (fun hu=>k32 hu p36 p52)
   let p54:=fun hu=>k100 p53 hu
   let p55:=fun hu=>k147 hu a3
   let p56:=nn (fun hu=>k37 p54 hu p55)
   let p57:=fun hu=>k156 p56 hu
   let p58:=fun hu=>k296 p53 hu
   let p59:=fun hu=>k364 hu p50
   let p60:=nn (fun hu=>k47 p58 p59 hu)
   let p61:=fun hu=>k208 p60 hu
   let p62:=nn (fun hu=>k80 hu p57 p61)
   let p63:=fun hu=>k158 hu p62
   let p64:=fun hu=>k211 hu a3
   let p65:=fun hu=>k420 hu p57 p63 p64
   let p66:=fun hu=>k334 hu p50
   let p67:=nn (fun hu=>k42 p63 p66 hu)
   let p68:=fun hu=>k262 hu p67
   let p69:=nn (fun hu=>k4 hu p65 p68)
   let p70:=fun hu=>k311 hu p69
   let p71:=fun hu=>k195 hu p50
   let p72:=nn (fun hu=>k3 p70 p71 hu)
   let p73:=fun hu=>k422 hu p45 p65 p70
   let p74:=nn (fun hu=>k67 p47 p73 hu)
   k223 p72 p74
  have k442:c 31 ≠ 1 → c 18 ≠ 1 → c 27 ≠ 2 → c 35 = 1 → c 49 ≠ 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k232 hu a3
   let p1:=fun hu=>k337 a3 hu
   let p2:=fun hu=>k235 hu a3
   let p3:=nn (fun hu=>k438 hu p1 p2 p0 a4 a0 a1 a5)
   let p4:=fun hu=>k307 p3 hu
   let p5:=nn (fun hu=>k82 hu p1 p4)
   let p6:=fun hu=>k308 hu p5
   let p7:=fun hu=>k99 p3 hu
   let p8:=fun hu=>k440 hu p6 p7 p0 a4 a0 a1 a5
   let p9:=nn (fun hu=>k51 p8 hu a2)
   let p10:=fun hu=>k103 hu p5
   let p11:=nn (fun hu=>k432 p9 p10 hu p2 a4)
   let p12:=fun hu=>k250 hu p11
   let p13:=nn (fun hu=>k32 hu p0 p12)
   let p14:=fun hu=>k100 p13 hu
   let p15:=fun hu=>k147 hu a5
   let p16:=nn (fun hu=>k37 p14 hu p15)
   let p17:=fun hu=>k156 p16 hu
   let p18:=fun hu=>k296 p13 hu
   let p19:=fun hu=>k364 hu p9
   let p20:=nn (fun hu=>k47 p18 p19 hu)
   let p21:=fun hu=>k208 p20 hu
   let p22:=nn (fun hu=>k80 hu p17 p21)
   let p23:=fun hu=>k158 hu p22
   let p24:=fun hu=>k211 hu a5
   let p25:=fun hu=>k420 hu p17 p23 p24
   let p26:=fun hu=>k334 hu p9
   let p27:=nn (fun hu=>k42 p23 p26 hu)
   let p28:=fun hu=>k262 hu p27
   let p29:=nn (fun hu=>k4 hu p25 p28)
   let p30:=fun hu=>k311 hu p29
   let p31:=fun hu=>k195 hu p9
   let p32:=nn (fun hu=>k3 p30 p31 hu)
   let p33:=fun hu=>k421 hu p7 p6 a1
   let p34:=fun hu=>k422 hu p7 p25 p30
   let p35:=nn (fun hu=>k67 p33 p34 hu)
   k223 p32 p35
  have k443:c 11 = 1 → c 5 ≠ 2 → c 24 ≠ 1 → c 8 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k226 hu a0
   let p1:=nn (fun hu=>k17 hu p0 a3)
   let p2:=fun hu=>k164 hu p1
   let p3:=fun hu=>k321 a0 hu
   let p4:=nn (fun hu=>k64 a4 p3 hu)
   let p5:=fun hu=>k186 hu p4
   let p6:=nn (fun hu=>k9 p2 hu p5)
   let p7:=fun hu=>k182 p6 hu
   let p8:=nn (fun hu=>k11 hu p7 a1)
   let p9:=fun hu=>k293 p8 hu
   let p10:=fun hu=>k377 hu
   let p11:=fun hu=>k110 hu p4
   let p12:=nn (fun hu=>k41 hu p10 p11)
   let p13:=fun hu=>k143 hu p12
   let p14:=fun hu=>k201 p6 hu
   let p15:=nn (fun hu=>k18 p13 p14 hu)
   let p16:=fun hu=>k220 p15 hu
   k46 p9 a2 p16
  have k444:c 12 = 2 → c 45 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k350 a0 hu
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k135 p2 hu
   let p4:=fun hu=>k175 a0 hu
   let p5:=nn (fun hu=>k78 a1 hu p4)
   let p6:=fun hu=>k95 p5 hu
   k87 p3 p6 a2
  have k445:c 14 = 0 → c 51 ≠ 2 → c 12 ≠ 0 → c 8 ≠ 2 → c 48 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k372 hu
   let p1:=fun hu=>k377 hu
   let p2:=fun hu=>k375 hu
   let p3:=fun hu=>k265 hu a5
   let p4:=nn (fun hu=>k55 hu p2 p3)
   let p5:=fun hu=>k127 p4 hu
   let p6:=fun hu=>k360 a0 hu
   let p7:=fun hu=>k444 hu p6 a1
   let p8:=nn (fun hu=>k23 a2 hu p7)
   let p9:=fun hu=>k179 p8 hu
   let p10:=nn (fun hu=>k84 hu p9 a4)
   let p11:=fun hu=>k115 hu p10
   let p12:=fun hu=>k139 hu a5
   let p13:=nn (fun hu=>k22 p11 hu p12)
   let p14:=fun hu=>k321 p13 hu
   let p15:=nn (fun hu=>k64 p5 p14 hu)
   let p16:=fun hu=>k110 hu p15
   let p17:=nn (fun hu=>k41 hu p1 p16)
   let p18:=fun hu=>k143 hu p17
   let p19:=fun hu=>k226 hu p13
   let p20:=nn (fun hu=>k17 hu p19 a3)
   let p21:=fun hu=>k164 hu p20
   let p22:=fun hu=>k186 hu p15
   let p23:=nn (fun hu=>k9 p21 hu p22)
   let p24:=fun hu=>k201 p23 hu
   let p25:=nn (fun hu=>k18 p18 p24 hu)
   let p26:=fun hu=>k177 hu p25
   let p27:=nn (fun hu=>k8 hu p0 p26)
   let p28:=fun hu=>k272 p27 hu
   let p29:=fun hu=>k161 a0 hu
   let p30:=fun hu=>k220 p25 hu
   let p31:=nn (fun hu=>k46 p29 hu p30)
   let p32:=fun hu=>k278 p31 hu
   k87 p28 p32 a1
  have k446:c 31 ≠ 1 → c 27 = 2 → c 47 ≠ 1 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k438 hu a2 a3 a4 a5 a0 a6 a7)
   let p1:=fun hu=>k99 p0 hu
   let p2:=fun hu=>k307 p0 hu
   let p3:=nn (fun hu=>k82 hu a2 p2)
   let p4:=fun hu=>k308 hu p3
   let p5:=fun hu=>k421 hu p1 p4 a6
   let p6:=fun hu=>k103 hu p3
   k439 a1 p5 p6 a3 a5 a0 a6
  have k447:c 48 = 1 → c 51 ≠ 2 → c 12 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 hu a0
   let p1:=nn (fun hu=>k23 a2 p0 hu)
   let p2:=fun hu=>k315 hu a0
   let p3:=nn (fun hu=>k62 hu p2 a3)
   let p4:=fun hu=>k91 p3 hu
   k444 p1 p4 a1
  have k448:c 49 ≠ 2 → c 35 = 1 → c 31 ≠ 1 → c 18 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k442 a2 a3 hu a1 a0 a4)
   let p1:=fun hu=>k337 a1 hu
   let p2:=fun hu=>k235 hu a1
   let p3:=fun hu=>k232 hu a1
   k446 a2 p0 p1 p2 p3 a0 a3 a4
  have k449:c 52 = 2 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k369 hu
   let p2:=fun hu=>k142 hu a1
   let p3:=nn (fun hu=>k57 hu p1 p2)
   let p4:=fun hu=>k280 hu p3
   let p5:=fun hu=>k441 hu a0 a1 a2
   let p6:=fun hu=>k373 hu
   let p7:=fun hu=>k244 hu a0
   let p8:=nn (fun hu=>k56 hu p6 p7)
   let p9:=fun hu=>k121 hu p8
   let p10:=fun hu=>k330 hu a0
   let p11:=fun hu=>k131 hu a0
   let p12:=fun hu=>k445 hu p5 p9 p10 p11 a1
   let p13:=fun hu=>k347 hu a2
   let p14:=nn (fun hu=>k26 p12 hu p13)
   let p15:=fun hu=>k213 p14 hu
   let p16:=nn (fun hu=>k49 p4 p15 hu)
   let p17:=fun hu=>k332 p16 hu
   let p18:=nn (fun hu=>k66 hu p0 p17)
   let p19:=fun hu=>k339 p18 hu
   let p20:=fun hu=>k325 hu a1
   let p21:=fun hu=>k447 hu p5 p9 p20
   let p22:=nn (fun hu=>k84 hu p21 p11)
   let p23:=fun hu=>k115 hu p22
   let p24:=fun hu=>k139 hu a1
   let p25:=nn (fun hu=>k22 p23 hu p24)
   let p26:=fun hu=>k162 p14 hu
   let p27:=fun hu=>k375 hu
   let p28:=fun hu=>k265 hu a1
   let p29:=nn (fun hu=>k55 hu p27 p28)
   let p30:=fun hu=>k127 p29 hu
   let p31:=nn (fun hu=>k443 p25 hu p26 p10 p30)
   let p32:=fun hu=>k268 p31 hu
   let p33:=nn (fun hu=>k77 p19 hu p32)
   let p34:=fun hu=>k285 hu p33
   let p35:=fun hu=>k392 hu p34 p14 a2
   let p36:=nn (fun hu=>k427 hu p34 p14 a2)
   let p37:=fun hu=>k352 p14 hu
   k448 p35 p36 p34 p37 a2
  have k450:c 11 = 1 → c 5 ≠ 2 → c 24 ≠ 1 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k321 a0 hu
   let p2:=nn (fun hu=>k64 a3 p1 hu)
   let p3:=fun hu=>k110 hu p2
   let p4:=nn (fun hu=>k41 hu p0 p3)
   let p5:=fun hu=>k143 hu p4
   let p6:=fun hu=>k374 hu
   let p7:=nn (fun hu=>k443 a0 a1 a2 hu a3)
   let p8:=fun hu=>k252 p7 hu
   let p9:=nn (fun hu=>k86 p6 hu p8)
   let p10:=fun hu=>k122 hu p9
   let p11:=nn (fun hu=>k11 hu p10 a1)
   let p12:=fun hu=>k181 hu p11
   let p13:=fun hu=>k166 hu p7
   let p14:=nn (fun hu=>k9 p12 hu p13)
   let p15:=fun hu=>k201 p14 hu
   let p16:=fun hu=>k293 p11 hu
   let p17:=nn (fun hu=>k46 p16 a2 hu)
   let p18:=fun hu=>k220 hu p17
   k18 p5 p15 p18
  have k451:c 5 ≠ 2 → c 24 ≠ 1 → c 8 ≠ 1 → c 34 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k374 hu
   let p1:=fun hu=>k450 hu a0 a1 a3
   let p2:=nn (fun hu=>k22 hu p1 a4)
   let p3:=fun hu=>k225 hu p2
   let p4:=nn (fun hu=>k17 p3 a2 hu)
   let p5:=fun hu=>k252 p4 hu
   let p6:=nn (fun hu=>k86 p0 hu p5)
   let p7:=fun hu=>k122 hu p6
   let p8:=nn (fun hu=>k11 hu p7 a0)
   let p9:=fun hu=>k181 hu p8
   let p10:=fun hu=>k166 hu p4
   let p11:=nn (fun hu=>k9 p9 hu p10)
   let p12:=fun hu=>k201 p11 hu
   let p13:=fun hu=>k293 p8 hu
   let p14:=nn (fun hu=>k46 p13 a1 hu)
   let p15:=fun hu=>k220 hu p14
   let p16:=nn (fun hu=>k18 hu p12 p15)
   let p17:=fun hu=>k143 p16 hu
   let p18:=fun hu=>k377 hu
   let p19:=fun hu=>k185 p11 hu
   let p20:=nn (fun hu=>k64 a3 p19 hu)
   let p21:=fun hu=>k110 hu p20
   k41 p17 p18 p21
  have k452:c 14 = 1 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k369 hu
   let p2:=fun hu=>k142 hu a1
   let p3:=nn (fun hu=>k57 hu p1 p2)
   let p4:=fun hu=>k280 hu p3
   let p5:=fun hu=>k213 a0 hu
   let p6:=nn (fun hu=>k49 p4 p5 hu)
   let p7:=fun hu=>k332 p6 hu
   let p8:=nn (fun hu=>k66 hu p0 p7)
   let p9:=fun hu=>k339 p8 hu
   let p10:=fun hu=>k162 a0 hu
   let p11:=fun hu=>k370 hu
   let p12:=fun hu=>k449 hu a1 a2
   let p13:=nn (fun hu=>k88 p11 hu p12)
   let p14:=fun hu=>k329 hu p13
   let p15:=fun hu=>k375 hu
   let p16:=fun hu=>k265 hu a1
   let p17:=nn (fun hu=>k55 hu p15 p16)
   let p18:=fun hu=>k127 p17 hu
   let p19:=fun hu=>k139 hu a1
   let p20:=nn (fun hu=>k451 hu p10 p14 p18 p19)
   let p21:=fun hu=>k268 p20 hu
   let p22:=nn (fun hu=>k77 p9 hu p21)
   let p23:=fun hu=>k285 hu p22
   let p24:=fun hu=>k392 hu p23 a0 a2
   let p25:=nn (fun hu=>k427 hu p23 a0 a2)
   let p26:=fun hu=>k352 a0 hu
   k448 p24 p25 p23 p26 a2
  have k453:c 24 ≠ 1 → c 24 ≠ 0 → c 8 ≠ 1 → c 34 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k46 a1 a0 hu)
   let p1:=fun hu=>k295 hu p0
   k451 p1 a0 a2 a3 a4
  have k454:c 51 = 2 → c 12 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k136 hu a0
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k349 hu p2
   let p4:=fun hu=>k96 hu a0
   let p5:=nn (fun hu=>k78 a2 hu p4)
   let p6:=fun hu=>k174 hu p5
   k23 p3 p6 a1
  have k455:c 9 = 0 → c 4 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a1)
   let p2:=fun hu=>k185 p1 hu
   let p3:=fun hu=>k143 a0 hu
   let p4:=fun hu=>k377 hu
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k110 p5 hu
   k64 a2 p2 p6
  have k456:c 51 = 2 → c 45 ≠ 0 → c 48 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 hu a0
   let p1:=nn (fun hu=>k78 a1 hu p0)
   let p2:=fun hu=>k92 hu p1
   let p3:=nn (fun hu=>k62 hu p2 a3)
   let p4:=nn (fun hu=>k454 a0 hu a1)
   let p5:=fun hu=>k180 p4 hu
   let p6:=nn (fun hu=>k84 hu a2 p5)
   k314 p3 p6
  have k457:c 54 = 2 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k449 hu a0 a1
   let p2:=nn (fun hu=>k88 p0 hu p1)
   let p3:=fun hu=>k329 hu p2
   let p4:=fun hu=>k452 hu a0 a1
   let p5:=fun hu=>k347 hu a1
   let p6:=nn (fun hu=>k26 hu p4 p5)
   let p7:=fun hu=>k161 p6 hu
   let p8:=fun hu=>k375 hu
   let p9:=fun hu=>k265 hu a0
   let p10:=nn (fun hu=>k55 hu p8 p9)
   let p11:=fun hu=>k127 p10 hu
   let p12:=fun hu=>k139 hu a0
   let p13:=nn (fun hu=>k453 hu p7 p3 p11 p12)
   let p14:=fun hu=>k219 hu p13
   let p15:=fun hu=>k278 p13 hu
   let p16:=fun hu=>k360 p6 hu
   let p17:=fun hu=>k130 hu p2
   let p18:=fun hu=>k325 hu a0
   let p19:=fun hu=>k456 hu p16 p17 p18
   let p20:=nn (fun hu=>k87 hu p15 p19)
   let p21:=fun hu=>k272 hu p20
   let p22:=fun hu=>k372 hu
   let p23:=nn (fun hu=>k8 p21 p22 hu)
   let p24:=fun hu=>k177 p23 hu
   let p25:=nn (fun hu=>k18 hu p14 p24)
   let p26:=nn (fun hu=>k455 p25 hu p11)
   let p27:=fun hu=>k166 p26 hu
   let p28:=nn (fun hu=>k17 hu p3 p27)
   let p29:=fun hu=>k225 p28 hu
   let p30:=fun hu=>k143 p25 hu
   let p31:=fun hu=>k377 hu
   let p32:=nn (fun hu=>k41 p30 p31 hu)
   let p33:=fun hu=>k110 p32 hu
   let p34:=nn (fun hu=>k64 p11 hu p33)
   let p35:=fun hu=>k321 hu p34
   k22 p29 p35 p12
  have k458:c 54 = 1 → c 34 ≠ 0 → c 33 ≠ 2 → c 52 = 1 → c 9 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k329 hu a3
   let p1:=fun hu=>k324 hu a0
   let p2:=nn (fun hu=>k62 hu p1 a2)
   let p3:=fun hu=>k314 p2 hu
   let p4:=fun hu=>k130 hu a3
   let p5:=nn (fun hu=>k84 p3 p4 hu)
   let p6:=fun hu=>k117 hu p5
   let p7:=nn (fun hu=>k453 hu a5 p0 a1 p6)
   let p8:=fun hu=>k219 hu p7
   let p9:=nn (fun hu=>k18 hu p8 a4)
   let p10:=fun hu=>k138 hu a0
   let p11:=nn (fun hu=>k22 hu p10 p6)
   let p12:=fun hu=>k225 hu p11
   let p13:=nn (fun hu=>k17 p12 p0 hu)
   let p14:=fun hu=>k166 hu p13
   k455 p9 p14 a1
  have k459:c 54 = 0 → c 33 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k323 hu a0
   let p1:=nn (fun hu=>k62 p0 hu a1)
   let p2:=fun hu=>k125 hu p1
   let p3:=fun hu=>k141 hu a0
   let p4:=fun hu=>k369 hu
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k281 hu p5
   k49 a2 p2 p6
  have k460:c 33 ≠ 2 → c 52 = 1 → c 9 ≠ 2 → c 14 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k212 a3 hu
   let p1:=fun hu=>k459 hu a0 p0
   let p2:=nn (fun hu=>k89 p1 hu a4)
   let p3:=fun hu=>k161 a3 hu
   let p4:=nn (fun hu=>k458 p2 hu a0 a1 a2 p3)
   let p5:=fun hu=>k320 hu p4
   let p6:=fun hu=>k138 hu p2
   let p7:=nn (fun hu=>k22 p5 p6 hu)
   let p8:=fun hu=>k324 hu p2
   let p9:=nn (fun hu=>k62 hu p8 a0)
   let p10:=fun hu=>k314 p9 hu
   let p11:=fun hu=>k130 hu a1
   let p12:=nn (fun hu=>k84 p10 p11 hu)
   k117 p7 p12
  have k461:c 52 = 1 → c 9 ≠ 2 → c 12 ≠ 2 → c 14 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k130 hu a0
   let p1:=nn (fun hu=>k460 hu a0 a1 a3 a4)
   let p2:=fun hu=>k316 p1 hu
   let p3:=nn (fun hu=>k84 hu p0 p2)
   let p4:=fun hu=>k178 hu p3
   let p5:=fun hu=>k360 a3 hu
   let p6:=fun hu=>k93 p1 hu
   let p7:=nn (fun hu=>k78 p5 hu p6)
   let p8:=fun hu=>k174 hu p7
   k23 p4 p8 a2
  have k462:c 52 = 2 → c 12 ≠ 2 → c 14 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k244 hu a0
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=nn (fun hu=>k23 p3 hu a1)
   let p5:=fun hu=>k179 p4 hu
   let p6:=fun hu=>k131 hu a0
   let p7:=nn (fun hu=>k84 hu p5 p6)
   let p8:=fun hu=>k314 hu p7
   let p9:=fun hu=>k360 a2 hu
   let p10:=fun hu=>k174 p4 hu
   let p11:=nn (fun hu=>k78 p9 p10 hu)
   let p12:=fun hu=>k93 hu p11
   let p13:=nn (fun hu=>k62 p8 hu p12)
   let p14:=fun hu=>k212 a2 hu
   let p15:=fun hu=>k459 hu p12 p14
   let p16:=nn (fun hu=>k89 p15 hu a3)
   k324 p13 p16
  have k463:c 51 ≠ 2 → c 14 = 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k372 hu
   let p1:=fun hu=>k370 hu
   let p2:=fun hu=>k360 a1 hu
   let p3:=fun hu=>k444 hu p2 a0
   let p4:=fun hu=>k462 hu p3 a1 a2
   let p5:=nn (fun hu=>k88 p1 hu p4)
   let p6:=nn (fun hu=>k461 p5 hu p3 a1 a2)
   let p7:=fun hu=>k177 hu p6
   let p8:=nn (fun hu=>k8 hu p0 p7)
   let p9:=fun hu=>k272 p8 hu
   let p10:=fun hu=>k161 a1 hu
   let p11:=fun hu=>k220 p6 hu
   let p12:=nn (fun hu=>k46 p10 hu p11)
   let p13:=fun hu=>k278 p12 hu
   k87 p9 p13 a0
  have k464:c 11 = 2 → c 8 ≠ 1 → c 9 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 hu a0
   let p1:=nn (fun hu=>k17 hu a1 p0)
   let p2:=fun hu=>k164 hu p1
   let p3:=fun hu=>k202 hu a2
   let p4:=nn (fun hu=>k9 p2 hu p3)
   let p5:=fun hu=>k377 hu
   let p6:=fun hu=>k144 a2 hu
   let p7:=nn (fun hu=>k41 hu p5 p6)
   let p8:=fun hu=>k109 p7 hu
   let p9:=fun hu=>k322 a0 hu
   let p10:=nn (fun hu=>k64 p8 hu p9)
   k185 p4 p10
  have k465:c 11 = 1 → c 34 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=nn (fun hu=>k89 hu p0 a2)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k375 hu
   let p4:=fun hu=>k321 a0 hu
   let p5:=nn (fun hu=>k64 a1 p4 hu)
   let p6:=fun hu=>k128 hu p5
   k55 p2 p3 p6
  have k466:c 8 = 1 → c 4 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 hu a0
   let p1:=nn (fun hu=>k9 hu p0 a1)
   let p2:=fun hu=>k181 p1 hu
   let p3:=fun hu=>k374 hu
   let p4:=fun hu=>k251 a0 hu
   let p5:=nn (fun hu=>k86 p3 p4 hu)
   let p6:=fun hu=>k123 hu p5
   k11 p2 a2 p6
  have k467:c 14 = 0 → c 54 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k377 hu
   let p2:=fun hu=>k372 hu
   let p3:=nn (fun hu=>k463 hu a0 a1)
   let p4:=fun hu=>k273 hu p3
   let p5:=nn (fun hu=>k8 hu p2 p4)
   let p6:=fun hu=>k176 p5 hu
   let p7:=fun hu=>k161 a0 hu
   let p8:=fun hu=>k279 hu p3
   let p9:=nn (fun hu=>k46 p7 hu p8)
   let p10:=fun hu=>k219 hu p9
   let p11:=nn (fun hu=>k18 p6 p10 hu)
   let p12:=fun hu=>k144 p11 hu
   let p13:=nn (fun hu=>k41 hu p1 p12)
   let p14:=fun hu=>k109 p13 hu
   let p15:=fun hu=>k465 hu p14 a1
   let p16:=fun hu=>k202 hu p11
   let p17:=fun hu=>k294 hu p9
   let p18:=fun hu=>k466 hu p16 p17
   let p19:=fun hu=>k464 hu p18 p11
   let p20:=nn (fun hu=>k22 hu p15 p19)
   let p21:=fun hu=>k115 p20 hu
   let p22:=fun hu=>k360 a0 hu
   let p23:=nn (fun hu=>k454 p3 hu p22)
   let p24:=fun hu=>k180 p23 hu
   let p25:=nn (fun hu=>k84 p21 hu p24)
   let p26:=fun hu=>k130 p25 hu
   let p27:=fun hu=>k225 hu p20
   let p28:=nn (fun hu=>k17 p27 p18 hu)
   let p29:=fun hu=>k330 p28 hu
   k88 p0 p26 p29
  have k468:c 31 ≠ 1 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k457 hu a1
   let p1:=fun hu=>k467 hu p0
   let p2:=fun hu=>k347 hu a1
   let p3:=nn (fun hu=>k26 p1 hu p2)
   let p4:=fun hu=>k392 hu a0 p3 a1
   let p5:=nn (fun hu=>k427 hu a0 p3 a1)
   let p6:=fun hu=>k352 p3 hu
   k448 p4 p5 a0 p6 a1
  have k469:c 8 ≠ 1 → c 9 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k457 hu a2
   let p1:=fun hu=>k467 hu p0
   let p2:=fun hu=>k347 hu a2
   let p3:=nn (fun hu=>k26 p1 hu p2)
   let p4:=fun hu=>k213 p3 hu
   let p5:=nn (fun hu=>k468 hu a2)
   let p6:=fun hu=>k285 p5 hu
   let p7:=fun hu=>k162 p3 hu
   let p8:=fun hu=>k377 hu
   let p9:=fun hu=>k144 a1 hu
   let p10:=nn (fun hu=>k41 hu p8 p9)
   let p11:=fun hu=>k109 p10 hu
   let p12:=fun hu=>k464 hu a0 a1
   let p13:=nn (fun hu=>k451 hu p7 a0 p11 p12)
   let p14:=fun hu=>k268 p13 hu
   let p15:=nn (fun hu=>k77 hu p6 p14)
   let p16:=fun hu=>k339 hu p15
   let p17:=fun hu=>k378 hu
   let p18:=nn (fun hu=>k66 p16 p17 hu)
   let p19:=fun hu=>k332 hu p18
   let p20:=nn (fun hu=>k49 hu p4 p19)
   let p21:=fun hu=>k124 p20 hu
   let p22:=fun hu=>k465 hu p11 p0
   let p23:=nn (fun hu=>k22 hu p22 p12)
   let p24:=fun hu=>k137 p23 hu
   let p25:=nn (fun hu=>k89 p24 hu p0)
   let p26:=fun hu=>k324 hu p25
   let p27:=fun hu=>k115 p23 hu
   let p28:=fun hu=>k370 hu
   let p29:=fun hu=>k225 hu p23
   let p30:=nn (fun hu=>k17 p29 a0 hu)
   let p31:=fun hu=>k330 p30 hu
   let p32:=nn (fun hu=>k88 p28 hu p31)
   let p33:=fun hu=>k130 hu p32
   let p34:=nn (fun hu=>k84 p27 p33 hu)
   let p35:=fun hu=>k316 hu p34
   k62 p21 p26 p35
  have k470:c 8 = 1 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k371 hu
   let p2:=fun hu=>k374 hu
   let p3:=fun hu=>k251 a0 hu
   let p4:=nn (fun hu=>k86 p2 p3 hu)
   let p5:=fun hu=>k237 hu p4
   let p6:=nn (fun hu=>k16 hu p1 p5)
   let p7:=fun hu=>k263 p6 hu
   let p8:=nn (fun hu=>k468 hu a1)
   let p9:=fun hu=>k285 p8 hu
   let p10:=nn (fun hu=>k77 p7 p9 hu)
   let p11:=fun hu=>k340 hu p10
   let p12:=nn (fun hu=>k66 hu p0 p11)
   let p13:=fun hu=>k331 hu p12
   let p14:=fun hu=>k457 hu a1
   let p15:=fun hu=>k467 hu p14
   let p16:=fun hu=>k347 hu a1
   let p17:=nn (fun hu=>k26 p15 hu p16)
   let p18:=fun hu=>k213 p17 hu
   let p19:=nn (fun hu=>k49 p13 p18 hu)
   let p20:=fun hu=>k126 p19 hu
   let p21:=fun hu=>k459 hu p20 p13
   let p22:=nn (fun hu=>k89 p21 hu p14)
   let p23:=fun hu=>k324 hu p22
   let p24:=nn (fun hu=>k62 hu p23 p20)
   let p25:=fun hu=>k314 p24 hu
   let p26:=fun hu=>k370 hu
   let p27:=fun hu=>k329 a0 hu
   let p28:=nn (fun hu=>k88 p26 p27 hu)
   let p29:=fun hu=>k131 hu p28
   let p30:=nn (fun hu=>k84 p25 hu p29)
   let p31:=fun hu=>k91 p24 hu
   let p32:=fun hu=>k361 p17 hu
   let p33:=nn (fun hu=>k78 p31 p32 hu)
   let p34:=fun hu=>k96 p33 hu
   let p35:=fun hu=>k373 hu
   let p36:=fun hu=>k244 hu p28
   let p37:=nn (fun hu=>k56 hu p35 p36)
   let p38:=fun hu=>k121 hu p37
   k447 p30 p34 p38 p20
  have k471:c 5 = 2 → c 4 ≠ 0 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k183 hu a0
   let p1:=nn (fun hu=>k9 a1 hu p0)
   let p2:=fun hu=>k201 p1 hu
   let p3:=fun hu=>k14 hu a0
   let p4:=fun hu=>k466 hu p0 p3
   let p5:=fun hu=>k469 p4 hu a2
   let p6:=nn (fun hu=>k18 hu p2 p5)
   let p7:=fun hu=>k457 hu a2
   let p8:=fun hu=>k467 hu p7
   let p9:=fun hu=>k347 hu a2
   let p10:=nn (fun hu=>k26 p8 hu p9)
   let p11:=fun hu=>k162 p10 hu
   let p12:=fun hu=>k295 a0 hu
   let p13:=nn (fun hu=>k46 hu p11 p12)
   k218 p6 p13
  have k472:c 5 = 0 → c 52 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=fun hu=>k457 hu a2
   let p2:=fun hu=>k467 hu p1
   let p3:=fun hu=>k347 hu a2
   let p4:=nn (fun hu=>k26 p2 hu p3)
   let p5:=fun hu=>k162 p4 hu
   let p6:=nn (fun hu=>k46 p0 p5 hu)
   let p7:=fun hu=>k279 p6 hu
   let p8:=fun hu=>k373 hu
   let p9:=fun hu=>k244 hu a1
   let p10:=nn (fun hu=>k56 hu p8 p9)
   let p11:=fun hu=>k121 hu p10
   let p12:=fun hu=>k378 hu
   let p13:=fun hu=>k266 a0 hu
   let p14:=nn (fun hu=>k468 hu a2)
   let p15:=fun hu=>k285 p14 hu
   let p16:=nn (fun hu=>k77 p13 p15 hu)
   let p17:=fun hu=>k340 hu p16
   let p18:=nn (fun hu=>k66 hu p12 p17)
   let p19:=fun hu=>k331 hu p18
   let p20:=fun hu=>k213 p4 hu
   let p21:=nn (fun hu=>k49 p19 p20 hu)
   let p22:=fun hu=>k126 p21 hu
   let p23:=fun hu=>k447 hu p7 p11 p22
   let p24:=fun hu=>k131 hu a1
   let p25:=nn (fun hu=>k84 hu p23 p24)
   let p26:=fun hu=>k314 hu p25
   let p27:=fun hu=>k459 hu p22 p19
   let p28:=nn (fun hu=>k89 p27 hu p1)
   let p29:=fun hu=>k324 hu p28
   k62 p26 p29 p22
  have k473:c 52 = 2 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k371 hu
   let p2:=fun hu=>k374 hu
   let p3:=fun hu=>k472 hu a0 a1
   let p4:=fun hu=>k470 hu a1
   let p5:=fun hu=>k330 hu a0
   let p6:=nn (fun hu=>k17 hu p4 p5)
   let p7:=fun hu=>k164 hu p6
   let p8:=fun hu=>k471 hu p7 a1
   let p9:=nn (fun hu=>k11 p3 hu p8)
   let p10:=fun hu=>k122 p9 hu
   let p11:=nn (fun hu=>k86 p2 p10 hu)
   let p12:=fun hu=>k237 hu p11
   let p13:=nn (fun hu=>k16 hu p1 p12)
   let p14:=fun hu=>k263 p13 hu
   let p15:=nn (fun hu=>k468 hu a1)
   let p16:=fun hu=>k285 p15 hu
   let p17:=nn (fun hu=>k77 p14 p16 hu)
   let p18:=fun hu=>k340 hu p17
   let p19:=nn (fun hu=>k66 hu p0 p18)
   let p20:=fun hu=>k331 hu p19
   let p21:=fun hu=>k457 hu a1
   let p22:=fun hu=>k467 hu p21
   let p23:=fun hu=>k347 hu a1
   let p24:=nn (fun hu=>k26 p22 hu p23)
   let p25:=fun hu=>k213 p24 hu
   let p26:=nn (fun hu=>k49 p20 p25 hu)
   let p27:=fun hu=>k126 p26 hu
   let p28:=fun hu=>k459 hu p27 p20
   let p29:=nn (fun hu=>k89 p28 hu p21)
   let p30:=fun hu=>k324 hu p29
   let p31:=nn (fun hu=>k62 hu p30 p27)
   let p32:=fun hu=>k314 p31 hu
   let p33:=fun hu=>k131 hu a0
   let p34:=nn (fun hu=>k84 p32 hu p33)
   let p35:=fun hu=>k91 p31 hu
   let p36:=fun hu=>k361 p24 hu
   let p37:=nn (fun hu=>k78 p35 p36 hu)
   let p38:=fun hu=>k96 p37 hu
   let p39:=fun hu=>k373 hu
   let p40:=fun hu=>k244 hu a0
   let p41:=nn (fun hu=>k56 hu p39 p40)
   let p42:=fun hu=>k121 hu p41
   k447 p34 p38 p42 p27
  have k474:c 50 = 2 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k371 hu
   let p2:=fun hu=>k237 hu a0
   let p3:=nn (fun hu=>k16 hu p1 p2)
   let p4:=fun hu=>k263 p3 hu
   let p5:=nn (fun hu=>k468 hu a1)
   let p6:=fun hu=>k285 p5 hu
   let p7:=nn (fun hu=>k77 p4 p6 hu)
   let p8:=fun hu=>k340 hu p7
   let p9:=nn (fun hu=>k66 hu p0 p8)
   let p10:=fun hu=>k331 hu p9
   let p11:=fun hu=>k457 hu a1
   let p12:=fun hu=>k467 hu p11
   let p13:=fun hu=>k347 hu a1
   let p14:=nn (fun hu=>k26 p12 hu p13)
   let p15:=fun hu=>k213 p14 hu
   let p16:=nn (fun hu=>k49 p10 p15 hu)
   let p17:=fun hu=>k126 p16 hu
   let p18:=fun hu=>k459 hu p17 p10
   let p19:=nn (fun hu=>k89 p18 hu p11)
   let p20:=fun hu=>k324 hu p19
   let p21:=nn (fun hu=>k62 hu p20 p17)
   let p22:=fun hu=>k314 p21 hu
   let p23:=fun hu=>k370 hu
   let p24:=fun hu=>k473 hu a1
   let p25:=nn (fun hu=>k88 p23 hu p24)
   let p26:=fun hu=>k130 hu p25
   let p27:=fun hu=>k470 hu a1
   let p28:=fun hu=>k252 hu a0
   let p29:=nn (fun hu=>k17 hu p27 p28)
   let p30:=fun hu=>k225 p29 hu
   let p31:=fun hu=>k138 hu p19
   let p32:=nn (fun hu=>k22 p30 p31 hu)
   let p33:=fun hu=>k117 p32 hu
   k84 p22 p26 p33
  have k475:c 5 = 0 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k266 a0 hu
   let p2:=nn (fun hu=>k468 hu a1)
   let p3:=fun hu=>k285 p2 hu
   let p4:=nn (fun hu=>k77 p1 p3 hu)
   let p5:=fun hu=>k340 hu p4
   let p6:=nn (fun hu=>k66 hu p0 p5)
   let p7:=fun hu=>k331 hu p6
   let p8:=fun hu=>k457 hu a1
   let p9:=fun hu=>k467 hu p8
   let p10:=fun hu=>k347 hu a1
   let p11:=nn (fun hu=>k26 p9 hu p10)
   let p12:=fun hu=>k213 p11 hu
   let p13:=nn (fun hu=>k49 p7 p12 hu)
   let p14:=fun hu=>k126 p13 hu
   let p15:=fun hu=>k459 hu p14 p7
   let p16:=nn (fun hu=>k89 p15 hu p8)
   let p17:=fun hu=>k370 hu
   let p18:=fun hu=>k473 hu a1
   let p19:=nn (fun hu=>k88 p17 hu p18)
   let p20:=fun hu=>k470 hu a1
   let p21:=fun hu=>k469 p20 hu a1
   let p22:=fun hu=>k293 a0 hu
   let p23:=nn (fun hu=>k458 p16 hu p14 p19 p21 p22)
   let p24:=fun hu=>k320 hu p23
   let p25:=fun hu=>k138 hu p16
   let p26:=nn (fun hu=>k22 p24 p25 hu)
   let p27:=fun hu=>k324 hu p16
   let p28:=nn (fun hu=>k62 hu p27 p14)
   let p29:=fun hu=>k314 p28 hu
   let p30:=fun hu=>k130 hu p19
   let p31:=nn (fun hu=>k84 p29 p30 hu)
   k117 p26 p31
  have k476:c 55 = 2 → False :=fun a0=>
   let p0:=fun hu=>k457 hu a0
   let p1:=fun hu=>k467 hu p0
   let p2:=fun hu=>k347 hu a0
   let p3:=nn (fun hu=>k26 p1 hu p2)
   let p4:=fun hu=>k213 p3 hu
   let p5:=nn (fun hu=>k468 hu a0)
   let p6:=fun hu=>k285 p5 hu
   let p7:=fun hu=>k475 hu a0
   let p8:=fun hu=>k374 hu
   let p9:=fun hu=>k474 hu a0
   let p10:=nn (fun hu=>k86 p8 hu p9)
   let p11:=fun hu=>k122 hu p10
   let p12:=nn (fun hu=>k11 p7 p11 hu)
   let p13:=fun hu=>k268 p12 hu
   let p14:=nn (fun hu=>k77 hu p6 p13)
   let p15:=fun hu=>k339 hu p14
   let p16:=fun hu=>k378 hu
   let p17:=nn (fun hu=>k66 p15 p16 hu)
   let p18:=fun hu=>k332 hu p17
   let p19:=nn (fun hu=>k49 hu p4 p18)
   let p20:=fun hu=>k124 p19 hu
   let p21:=nn (fun hu=>k471 p12 hu a0)
   let p22:=fun hu=>k184 p21 hu
   let p23:=fun hu=>k465 hu p22 p0
   let p24:=fun hu=>k164 p21 hu
   let p25:=fun hu=>k470 hu a0
   let p26:=nn (fun hu=>k17 p24 p25 hu)
   let p27:=fun hu=>k227 p26 hu
   let p28:=nn (fun hu=>k22 hu p23 p27)
   let p29:=fun hu=>k137 p28 hu
   let p30:=nn (fun hu=>k89 p29 hu p0)
   let p31:=fun hu=>k324 hu p30
   let p32:=fun hu=>k115 p28 hu
   let p33:=fun hu=>k370 hu
   let p34:=fun hu=>k473 hu a0
   let p35:=nn (fun hu=>k88 p33 hu p34)
   let p36:=fun hu=>k130 hu p35
   let p37:=nn (fun hu=>k84 p32 p36 hu)
   let p38:=fun hu=>k316 hu p37
   k62 p20 p31 p38
  have k477:c 51 = 0 → c 54 = 1 → c 48 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k138 hu a1
   let p1:=fun hu=>k117 hu a2
   let p2:=nn (fun hu=>k22 hu p0 p1)
   let p3:=fun hu=>k320 p2 hu
   let p4:=fun hu=>k316 hu a2
   let p5:=fun hu=>k370 hu
   let p6:=fun hu=>k131 a2 hu
   let p7:=nn (fun hu=>k88 p5 hu p6)
   let p8:=fun hu=>k272 hu a0
   let p9:=fun hu=>k372 hu
   let p10:=nn (fun hu=>k8 p8 p9 hu)
   let p11:=fun hu=>k177 p10 hu
   let p12:=fun hu=>k277 hu a0
   k458 a1 p3 p4 p7 p11 p12
  have k478:c 54 = 1 → c 48 = 2 → c 48 ≠ 1 → c 14 ≠ 0 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k324 hu a0
   let p1:=fun hu=>k316 hu a1
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k124 hu p2
   let p4:=fun hu=>k91 p2 hu
   let p5:=fun hu=>k477 hu a0 a1
   let p6:=fun hu=>k180 hu a1
   let p7:=fun hu=>k454 hu p6 p4
   let p8:=nn (fun hu=>k87 p5 hu p7)
   let p9:=fun hu=>k95 hu p8
   let p10:=nn (fun hu=>k78 p4 p9 hu)
   let p11:=fun hu=>k362 hu p10
   let p12:=nn (fun hu=>k26 a3 hu p11)
   let p13:=fun hu=>k213 p12 hu
   let p14:=nn (fun hu=>k49 p3 p13 hu)
   let p15:=fun hu=>k278 hu p8
   let p16:=fun hu=>k370 hu
   let p17:=fun hu=>k131 a1 hu
   let p18:=nn (fun hu=>k88 p16 hu p17)
   let p19:=fun hu=>k329 hu p18
   let p20:=fun hu=>k138 hu a0
   let p21:=fun hu=>k117 hu a1
   let p22:=nn (fun hu=>k22 hu p20 p21)
   let p23:=fun hu=>k320 p22 hu
   let p24:=nn (fun hu=>k451 hu p15 p19 p23 p21)
   let p25:=fun hu=>k268 p24 hu
   let p26:=nn (fun hu=>k77 hu a4 p25)
   let p27:=fun hu=>k339 hu p26
   let p28:=fun hu=>k378 hu
   let p29:=nn (fun hu=>k66 p27 p28 hu)
   k332 p14 p29
  have k479:c 48 = 2 → c 48 ≠ 1 → c 54 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k467 hu a2
   let p1:=fun hu=>k478 hu a0 a1 p0 a3
   let p2:=nn (fun hu=>k89 hu p1 a2)
   let p3:=fun hu=>k137 hu p2
   let p4:=fun hu=>k117 hu a0
   let p5:=nn (fun hu=>k22 p3 hu p4)
   let p6:=nn (fun hu=>k465 p5 hu a2)
   let p7:=fun hu=>k184 hu p6
   let p8:=fun hu=>k316 hu a0
   let p9:=nn (fun hu=>k459 p2 p8 hu)
   let p10:=fun hu=>k331 p9 hu
   let p11:=fun hu=>k378 hu
   let p12:=nn (fun hu=>k66 p10 p11 hu)
   let p13:=fun hu=>k340 p12 hu
   let p14:=nn (fun hu=>k77 hu a3 p13)
   let p15:=fun hu=>k266 hu p14
   let p16:=fun hu=>k374 hu
   let p17:=fun hu=>k263 hu p14
   let p18:=fun hu=>k371 hu
   let p19:=nn (fun hu=>k16 p17 p18 hu)
   let p20:=fun hu=>k237 p19 hu
   let p21:=nn (fun hu=>k86 p16 hu p20)
   let p22:=fun hu=>k122 hu p21
   let p23:=nn (fun hu=>k11 p15 p22 hu)
   let p24:=fun hu=>k183 hu p23
   let p25:=nn (fun hu=>k9 p7 hu p24)
   let p26:=fun hu=>k201 p25 hu
   let p27:=fun hu=>k109 hu p6
   let p28:=fun hu=>k377 hu
   let p29:=nn (fun hu=>k41 p27 p28 hu)
   let p30:=fun hu=>k144 hu p29
   let p31:=nn (fun hu=>k18 hu p26 p30)
   let p32:=fun hu=>k218 p31 hu
   let p33:=fun hu=>k295 p23 hu
   let p34:=nn (fun hu=>k46 p32 hu p33)
   let p35:=fun hu=>k278 p34 hu
   let p36:=fun hu=>k176 hu p31
   let p37:=fun hu=>k372 hu
   let p38:=nn (fun hu=>k8 p36 p37 hu)
   let p39:=fun hu=>k273 p38 hu
   let p40:=nn (fun hu=>k87 hu p35 p39)
   let p41:=fun hu=>k94 hu p40
   let p42:=fun hu=>k323 hu p2
   let p43:=nn (fun hu=>k62 p42 hu p8)
   let p44:=fun hu=>k92 p43 hu
   let p45:=fun hu=>k162 hu p34
   let p46:=nn (fun hu=>k26 p0 p45 hu)
   let p47:=fun hu=>k362 p46 hu
   k78 p41 p44 p47
  have k480:c 9 = 0 → c 24 ≠ 2 → c 45 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 a0 hu
   let p1:=nn (fun hu=>k46 p0 hu a1)
   let p2:=fun hu=>k278 p1 hu
   let p3:=fun hu=>k176 hu a0
   let p4:=fun hu=>k372 hu
   let p5:=nn (fun hu=>k8 p3 p4 hu)
   let p6:=fun hu=>k273 p5 hu
   let p7:=nn (fun hu=>k87 hu p2 p6)
   let p8:=fun hu=>k94 hu p7
   let p9:=fun hu=>k162 hu p1
   let p10:=nn (fun hu=>k26 a3 p9 hu)
   let p11:=fun hu=>k362 p10 hu
   k78 p8 a2 p11
  have k481:c 51 = 0 → c 24 ≠ 2 → c 45 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k480 hu a1 a2 a3
   let p1:=fun hu=>k277 hu a0
   let p2:=nn (fun hu=>k46 p1 hu a1)
   let p3:=fun hu=>k219 hu p2
   let p4:=fun hu=>k272 hu a0
   let p5:=fun hu=>k372 hu
   let p6:=nn (fun hu=>k8 p4 p5 hu)
   let p7:=fun hu=>k177 p6 hu
   k18 p0 p3 p7
  have k482:c 4 = 0 → c 8 ≠ 1 → c 11 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=nn (fun hu=>k17 p0 a1 hu)
   let p2:=fun hu=>k184 a0 hu
   let p3:=fun hu=>k465 hu p2 a3
   let p4:=nn (fun hu=>k22 a2 p3 hu)
   k227 p1 p4
  have k483:c 45 = 1 → c 51 ≠ 2 → c 12 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k174 hu a0
   let p1:=fun hu=>k79 hu a0
   let p2:=fun hu=>k444 hu p1 a1
   k23 a2 p0 p2
  have k484:c 24 = 2 → c 5 ≠ 1 → c 26 ≠ 2 → c 14 ≠ 0 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k163 hu a0
   let p1:=nn (fun hu=>k26 a3 hu p0)
   let p2:=fun hu=>k213 p1 hu
   let p3:=nn (fun hu=>k49 hu p2 a2)
   let p4:=fun hu=>k331 p3 hu
   let p5:=fun hu=>k378 hu
   let p6:=fun hu=>k295 hu a0
   let p7:=nn (fun hu=>k11 hu a1 p6)
   let p8:=fun hu=>k266 p7 hu
   let p9:=nn (fun hu=>k77 p8 a4 hu)
   let p10:=fun hu=>k340 hu p9
   k66 p4 p5 p10
  have k485:c 9 = 1 → c 24 ≠ 2 → c 5 ≠ 1 → c 4 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k219 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a1)
   let p2:=fun hu=>k293 hu p1
   let p3:=fun hu=>k201 hu a0
   let p4:=nn (fun hu=>k9 a3 p3 hu)
   let p5:=fun hu=>k183 p4 hu
   k11 p2 a2 p5
  have k486:c 5 ≠ 1 → c 34 = 0 → c 26 ≠ 2 → c 12 ≠ 0 → c 14 ≠ 0 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k484 hu a0 a2 a4 a5
   let p1:=fun hu=>k184 hu a1
   let p2:=fun hu=>k485 hu p0 a0 p1
   let p3:=fun hu=>k109 hu a1
   let p4:=fun hu=>k377 hu
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k144 hu p5
   let p7:=nn (fun hu=>k18 hu p2 p6)
   let p8:=fun hu=>k176 hu p7
   let p9:=fun hu=>k372 hu
   let p10:=nn (fun hu=>k8 p8 p9 hu)
   let p11:=nn (fun hu=>k480 p7 p0 hu a4)
   let p12:=nn (fun hu=>k483 p11 hu a3)
   k273 p10 p12
  have k487:c 32 = 0 → c 46 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=fun hu=>k476 hu
   let p2:=nn (fun hu=>k90 p0 hu p1)
   let p3:=fun hu=>k146 hu p2
   let p4:=fun hu=>k118 a0 hu
   let p5:=nn (fun hu=>k80 p4 a1 hu)
   let p6:=fun hu=>k157 hu p5
   k37 a2 p3 p6
  have k488:c 46 ≠ 1 → c 32 ≠ 1 → c 2 ≠ 0 → c 22 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k487 hu a0 a4
   let p1:=nn (fun hu=>k60 p0 a1 hu)
   let p2:=fun hu=>k120 p1 hu
   let p3:=nn (fun hu=>k80 hu a0 p2)
   let p4:=fun hu=>k158 hu p3
   let p5:=fun hu=>k169 hu p1
   let p6:=nn (fun hu=>k4 a2 hu p5)
   let p7:=fun hu=>k261 p6 hu
   k42 p4 p7 a3
  have k489:c 46 = 1 → c 25 ≠ 2 → c 19 ≠ 0 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 hu a0
   let p1:=nn (fun hu=>k47 hu p0 a1)
   let p2:=fun hu=>k296 hu p1
   let p3:=fun hu=>k156 hu a0
   let p4:=nn (fun hu=>k37 a2 p3 hu)
   let p5:=fun hu=>k102 hu p4
   k32 p2 a3 p5
  have k490:c 32 ≠ 1 → c 40 ≠ 2 → c 46 ≠ 1 → c 22 ≠ 2 → c 42 = 1 → c 15 ≠ 0 → c 18 ≠ 1 → c 19 ≠ 0 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k488 a2 a0 hu a3 a7)
   let p1:=fun hu=>k171 p0 hu
   let p2:=nn (fun hu=>k73 p1 hu a1)
   let p3:=fun hu=>k98 hu p2
   let p4:=fun hu=>k487 hu a2 a7
   let p5:=nn (fun hu=>k60 p4 a0 hu)
   let p6:=fun hu=>k255 hu p5
   let p7:=nn (fun hu=>k24 hu p3 p6)
   let p8:=fun hu=>k5 p0 hu
   let p9:=nn (fun hu=>k381 a4 p8 p1 hu a5 a6)
   let p10:=fun hu=>k310 p9 hu
   let p11:=nn (fun hu=>k82 hu a8 p10)
   k305 p7 p11
  have k491:c 32 = 1 → c 27 = 2 → c 15 ≠ 0 → c 18 ≠ 1 → c 6 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k335 hu a1
   let p1:=fun hu=>k53 hu a1
   let p2:=fun hu=>k168 hu a0
   let p3:=fun hu=>k254 hu a0
   let p4:=fun hu=>k210 a0 hu
   let p5:=fun hu=>k476 hu
   let p6:=nn (fun hu=>k90 hu p4 p5)
   let p7:=fun hu=>k203 hu p6
   let p8:=nn (fun hu=>k15 p7 a4 hu)
   let p9:=fun hu=>k247 p8 hu
   let p10:=nn (fun hu=>k24 hu p3 p9)
   let p11:=fun hu=>k97 p10 hu
   let p12:=nn (fun hu=>k383 p0 p1 p2 p11 hu a2 a3)
   let p13:=fun hu=>k305 p10 hu
   let p14:=nn (fun hu=>k82 p13 a5 hu)
   k310 p12 p14
  have k492:c 27 = 2 → c 42 = 1 → c 15 ≠ 0 → c 18 ≠ 1 → c 6 ≠ 1 → c 19 ≠ 0 → c 47 ≠ 1 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k365 hu a0
   let p1:=fun hu=>k489 hu p0 a5 a7
   let p2:=fun hu=>k491 hu a0 a2 a3 a4 a6
   let p3:=fun hu=>k335 hu a0
   let p4:=nn (fun hu=>k488 p1 p2 hu p3 a5)
   let p5:=fun hu=>k5 p4 hu
   let p6:=nn (fun hu=>k490 p2 hu p1 p3 a1 a2 a3 a5 a6)
   let p7:=fun hu=>k74 hu p6
   let p8:=fun hu=>k230 hu p6
   k381 a1 p5 p7 p8 a2 a3
  have k493:c 32 = 2 → c 2 ≠ 1 → c 40 ≠ 2 → c 42 = 1 → c 15 ≠ 0 → c 18 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k169 hu a0
   let p1:=nn (fun hu=>k4 hu a1 p0)
   let p2:=fun hu=>k171 p1 hu
   let p3:=nn (fun hu=>k73 p2 hu a2)
   let p4:=fun hu=>k98 hu p3
   let p5:=fun hu=>k255 hu a0
   let p6:=nn (fun hu=>k24 hu p4 p5)
   let p7:=nn (fun hu=>k381 a3 a1 p2 hu a4 a5)
   let p8:=fun hu=>k310 p7 hu
   let p9:=nn (fun hu=>k82 hu a6 p8)
   k305 p6 p9
  have k494:c 13 = 0 → c 2 ≠ 1 → c 42 = 1 → c 15 ≠ 0 → c 18 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=nn (fun hu=>k381 a2 a1 p0 hu a3 a4)
   let p2:=fun hu=>k305 a0 hu
   let p3:=nn (fun hu=>k82 p2 a5 hu)
   k310 p1 p3
  have k495:c 32 = 0 → c 2 ≠ 1 → c 22 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k487 a0 hu a3)
   let p1:=fun hu=>k159 hu p0
   let p2:=fun hu=>k167 hu a0
   let p3:=nn (fun hu=>k4 p2 a1 hu)
   let p4:=fun hu=>k262 p3 hu
   k42 a2 p1 p4
  have k496:c 18 ≠ 1 → c 42 ≠ 0 → c 15 ≠ 1 → c 6 ≠ 1 → c 19 ≠ 0 → c 47 ≠ 1 → c 17 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k35 hu a0 a7)
   let p1:=fun hu=>k282 hu p0
   let p2:=nn (fun hu=>k28 p1 a2 hu)
   let p3:=fun hu=>k344 p2 hu
   let p4:=nn (fun hu=>k75 a1 hu p3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k492 hu p4 p1 a0 a3 a4 a5 a6
   let p7:=nn (fun hu=>k51 hu p5 p6)
   let p8:=fun hu=>k194 hu p7
   let p9:=fun hu=>k357 p0 hu
   let p10:=fun hu=>k274 p7 hu
   let p11:=fun hu=>k153 p2 hu
   let p12:=nn (fun hu=>k72 p10 hu p11)
   let p13:=fun hu=>k367 hu p12
   let p14:=nn (fun hu=>k67 p9 p13 hu)
   let p15:=fun hu=>k223 hu p14
   let p16:=nn (fun hu=>k3 p8 hu p15)
   let p17:=fun hu=>k312 p16 hu
   let p18:=fun hu=>k333 hu p7
   let p19:=fun hu=>k495 hu p17 p18 a4
   let p20:=fun hu=>k289 p14 hu
   let p21:=fun hu=>k493 hu p17 p20 p4 p1 a0 a5
   let p22:=nn (fun hu=>k60 p19 hu p21)
   let p23:=fun hu=>k210 p22 hu
   let p24:=fun hu=>k476 hu
   let p25:=nn (fun hu=>k90 hu p23 p24)
   let p26:=fun hu=>k203 hu p25
   let p27:=fun hu=>k494 hu p17 p4 p1 a0 a5
   let p28:=fun hu=>k254 hu p22
   let p29:=nn (fun hu=>k24 p27 p28 hu)
   let p30:=fun hu=>k247 hu p29
   k15 p26 a3 p30
  have k497:c 32 = 1 → c 13 ≠ 0 → c 6 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=fun hu=>k476 hu
   let p2:=nn (fun hu=>k90 hu p0 p1)
   let p3:=fun hu=>k203 hu p2
   let p4:=fun hu=>k254 hu a0
   let p5:=nn (fun hu=>k24 a1 p4 hu)
   let p6:=fun hu=>k247 hu p5
   k15 p3 a2 p6
  have k498:c 32 = 0 → c 27 ≠ 1 → c 2 ≠ 1 → c 19 ≠ 0 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k495 a0 a2 hu a3)
   let p1:=fun hu=>k333 p0 hu
   let p2:=nn (fun hu=>k487 a0 hu a3)
   let p3:=nn (fun hu=>k489 p2 hu a3 a4)
   let p4:=fun hu=>k365 p3 hu
   k51 p1 a1 p4
  have k499:c 32 = 2 → c 2 ≠ 1 → c 13 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k169 hu a0
   let p1:=nn (fun hu=>k4 hu a1 p0)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k255 hu a0
   let p4:=nn (fun hu=>k24 a2 hu p3)
   let p5:=fun hu=>k98 p4 hu
   k73 p2 p5 a3
  have k500:c 2 ≠ 1 → c 32 ≠ 1 → c 13 ≠ 0 → c 40 ≠ 2 → c 37 ≠ 1 → c 42 ≠ 0 → c 15 ≠ 1 → c 19 ≠ 0 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k499 hu a0 a2 a3
   let p1:=nn (fun hu=>k60 hu a1 p0)
   let p2:=nn (fun hu=>k498 p1 hu a0 a7 a8)
   let p3:=fun hu=>k291 p2 hu
   let p4:=nn (fun hu=>k75 a5 p3 hu)
   let p5:=fun hu=>k344 hu p4
   let p6:=nn (fun hu=>k28 hu a6 p5)
   let p7:=fun hu=>k151 p6 hu
   let p8:=fun hu=>k275 p2 hu
   let p9:=fun hu=>k195 hu p2
   let p10:=fun hu=>k167 hu p1
   let p11:=nn (fun hu=>k4 p10 a0 hu)
   let p12:=fun hu=>k313 hu p11
   let p13:=nn (fun hu=>k3 hu p9 p12)
   let p14:=fun hu=>k221 p13 hu
   let p15:=nn (fun hu=>k67 p14 a4 hu)
   let p16:=fun hu=>k368 p15 hu
   k72 p7 p8 p16
  have k501:c 27 = 1 → c 39 ≠ 2 → c 42 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=nn (fun hu=>k72 hu p0 a1)
   let p2:=fun hu=>k151 hu p1
   let p3:=fun hu=>k291 a0 hu
   let p4:=nn (fun hu=>k75 a2 p3 hu)
   let p5:=fun hu=>k344 hu p4
   k28 p2 a3 p5
  have k502:c 32 ≠ 1 → c 13 ≠ 0 → c 17 ≠ 1 → c 40 ≠ 2 → c 37 ≠ 1 → c 42 ≠ 0 → c 15 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k500 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p1:=fun hu=>k5 hu p0
   let p2:=fun hu=>k312 hu p0
   let p3:=fun hu=>k172 p0 hu
   let p4:=nn (fun hu=>k73 hu p3 a3)
   let p5:=fun hu=>k287 hu p4
   let p6:=nn (fun hu=>k67 p5 a4 hu)
   let p7:=fun hu=>k223 hu p6
   let p8:=nn (fun hu=>k3 hu p2 p7)
   let p9:=fun hu=>k194 p8 hu
   let p10:=fun hu=>k368 p6 hu
   let p11:=fun hu=>k501 hu p10 a5 a6
   let p12:=nn (fun hu=>k51 p9 p11 hu)
   let p13:=fun hu=>k335 hu p12
   let p14:=nn (fun hu=>k488 hu a0 p1 p13 a7)
   let p15:=fun hu=>k365 hu p12
   k489 p14 p15 a7 a2
  have k503:c 31 = 1 → c 19 ≠ 0 → c 38 ≠ 0 → c 47 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k107 a0 hu
   let p1:=nn (fun hu=>k85 hu p0 a5)
   let p2:=fun hu=>k132 hu p1
   let p3:=fun hu=>k303 hu a0
   let p4:=fun hu=>k300 hu a0
   let p5:=nn (fun hu=>k496 hu p2 p3 p4 a1 a3 a4 a6)
   let p6:=fun hu=>k327 p5 hu
   let p7:=nn (fun hu=>k68 a2 p6 hu)
   let p8:=fun hu=>k310 p7 hu
   let p9:=nn (fun hu=>k82 hu a3 p8)
   let p10:=fun hu=>k305 hu p9
   let p11:=fun hu=>k497 hu p10 p4
   let p12:=fun hu=>k230 p7 hu
   let p13:=fun hu=>k358 p5 hu
   k502 p11 p10 a4 p12 p13 p2 p3 a1
  have k504:c 6 = 1 → c 13 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=fun hu=>k300 a0 hu
   let p2:=fun hu=>k468 p1 hu
   let p3:=nn (fun hu=>k90 hu p0 p2)
   let p4:=fun hu=>k209 hu p3
   let p5:=fun hu=>k246 a0 hu
   let p6:=nn (fun hu=>k24 a1 p5 hu)
   let p7:=fun hu=>k255 p6 hu
   k60 p4 a2 p7
  have k505:c 37 = 2 → c 20 ≠ 2 → c 32 ≠ 1 → c 39 ≠ 1 → c 27 ≠ 2 → c 19 ≠ 0 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k368 a0 hu
   let p1:=nn (fun hu=>k72 hu a3 p0)
   let p2:=fun hu=>k274 hu p1
   let p3:=nn (fun hu=>k51 p2 hu a4)
   let p4:=fun hu=>k242 hu p3
   let p5:=nn (fun hu=>k39 hu p4 a1)
   let p6:=fun hu=>k248 hu p5
   let p7:=nn (fun hu=>k32 p6 a6 hu)
   let p8:=fun hu=>k298 p7 hu
   let p9:=fun hu=>k489 hu p8 a5 a6
   let p10:=fun hu=>k195 hu p3
   let p11:=fun hu=>k223 hu a0
   let p12:=nn (fun hu=>k3 hu p10 p11)
   let p13:=fun hu=>k311 p12 hu
   let p14:=fun hu=>k364 hu p3
   let p15:=fun hu=>k102 p7 hu
   let p16:=fun hu=>k416 hu p6 p14 p15
   let p17:=nn (fun hu=>k80 p16 p9 hu)
   let p18:=fun hu=>k160 hu p17
   k488 p9 a2 p13 p18 a5
  have k506:c 23 = 2 → c 32 ≠ 1 → c 27 ≠ 2 → c 10 ≠ 1 → c 19 ≠ 0 → c 17 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k398 a0 hu a3 a6)
   let p1:=fun hu=>k215 p0 hu
   let p2:=nn (fun hu=>k51 p1 hu a2)
   let p3:=fun hu=>k242 hu p2
   let p4:=fun hu=>k199 hu a0
   let p5:=nn (fun hu=>k39 hu p3 p4)
   let p6:=fun hu=>k248 hu p5
   let p7:=nn (fun hu=>k32 p6 a5 hu)
   let p8:=fun hu=>k298 p7 hu
   let p9:=fun hu=>k489 hu p8 a4 a5
   let p10:=fun hu=>k487 hu p9 a4
   let p11:=fun hu=>k364 hu p2
   let p12:=fun hu=>k102 p7 hu
   let p13:=fun hu=>k416 hu p6 p11 p12
   let p14:=nn (fun hu=>k80 p13 p9 hu)
   let p15:=fun hu=>k120 hu p14
   k60 p10 a1 p15
  have k507:c 32 ≠ 1 → c 27 ≠ 2 → c 10 ≠ 1 → c 6 ≠ 0 → c 19 ≠ 0 → c 47 ≠ 1 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k506 hu a0 a1 a2 a4 a7 a8
   let p1:=nn (fun hu=>k44 hu a6 p0)
   let p2:=fun hu=>k354 hu p1
   let p3:=fun hu=>k112 hu p1
   let p4:=nn (fun hu=>k19 p3 a2 hu)
   let p5:=fun hu=>k150 hu p4
   let p6:=fun hu=>k429 hu p2 a5 a6 a8 p5
   let p7:=fun hu=>k504 hu p6 a0
   k15 a3 p7 p5
  have k508:c 23 = 0 → c 13 ≠ 1 → c 2 ≠ 1 → c 46 ≠ 1 → c 32 ≠ 2 → c 37 ≠ 0 → c 18 ≠ 1 → c 27 ≠ 2 → c 10 ≠ 1 → c 31 ≠ 1 → c 38 ≠ 0 → c 47 ≠ 1 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
   let p0:=fun hu=>k354 hu a0
   let p1:=fun hu=>k112 hu a0
   let p2:=nn (fun hu=>k19 p1 a8 hu)
   let p3:=fun hu=>k150 hu p2
   let p4:=fun hu=>k429 hu p0 a11 a12 a14 p3
   let p5:=nn (fun hu=>k24 p4 a1 hu)
   let p6:=fun hu=>k99 p5 hu
   let p7:=fun hu=>k423 p6 a3 a10 hu a14 a9 a6 a4
   let p8:=nn (fun hu=>k51 p7 hu a7)
   let p9:=nn (fun hu=>k432 p8 p1 hu a12 a14)
   let p10:=fun hu=>k250 hu p9
   let p11:=nn (fun hu=>k32 hu a13 p10)
   let p12:=fun hu=>k296 p11 hu
   let p13:=fun hu=>k364 hu p8
   let p14:=nn (fun hu=>k47 p12 p13 hu)
   let p15:=fun hu=>k208 p14 hu
   let p16:=nn (fun hu=>k80 hu a3 p15)
   let p17:=fun hu=>k158 hu p16
   let p18:=fun hu=>k334 hu p8
   let p19:=nn (fun hu=>k42 p17 p18 hu)
   let p20:=fun hu=>k262 hu p19
   let p21:=nn (fun hu=>k4 hu a2 p20)
   let p22:=fun hu=>k311 hu p21
   let p23:=fun hu=>k195 hu p8
   let p24:=nn (fun hu=>k3 p22 p23 hu)
   let p25:=fun hu=>k422 hu p6 a2 p22
   let p26:=nn (fun hu=>k67 a5 p25 hu)
   k223 p24 p26
  have k509:c 42 ≠ 0 → c 10 ≠ 1 → c 42 ≠ 1 → c 15 ≠ 0 → c 6 ≠ 0 → c 19 ≠ 0 → c 38 ≠ 0 → c 47 ≠ 1 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k75 a0 a2 hu)
   let p1:=fun hu=>k292 hu p0
   let p2:=nn (fun hu=>k507 hu p1 a1 a4 a5 a7 a8 a9 a10)
   let p3:=fun hu=>k254 hu p2
   let p4:=fun hu=>k168 hu p2
   let p5:=fun hu=>k119 p2 hu
   let p6:=fun hu=>k61 p2 hu
   let p7:=fun hu=>k344 hu p0
   let p8:=nn (fun hu=>k28 a3 hu p7)
   let p9:=fun hu=>k283 p8 hu
   let p10:=nn (fun hu=>k35 hu p9 a11)
   let p11:=fun hu=>k357 p10 hu
   let p12:=fun hu=>k503 hu a5 a6 a7 a9 a10 a11
   let p13:=fun hu=>k508 hu p3 p4 p5 p6 p11 p9 p1 a1 p12 a6 a7 a8 a9 a10
   let p14:=nn (fun hu=>k44 p13 a8 hu)
   let p15:=nn (fun hu=>k398 p14 hu a1 a10)
   let p16:=fun hu=>k215 p15 hu
   let p17:=nn (fun hu=>k51 p16 hu p1)
   let p18:=fun hu=>k242 hu p17
   let p19:=fun hu=>k199 hu p14
   let p20:=nn (fun hu=>k39 hu p18 p19)
   let p21:=fun hu=>k248 hu p20
   let p22:=fun hu=>k364 hu p17
   let p23:=nn (fun hu=>k32 p21 a9 hu)
   let p24:=fun hu=>k102 p23 hu
   let p25:=fun hu=>k416 hu p21 p22 p24
   let p26:=fun hu=>k114 hu p14
   let p27:=nn (fun hu=>k19 hu a1 p26)
   let p28:=fun hu=>k103 p27 hu
   let p29:=nn (fun hu=>k82 p28 a7 hu)
   let p30:=fun hu=>k307 hu p29
   let p31:=nn (fun hu=>k24 hu p3 p30)
   let p32:=fun hu=>k97 p31 hu
   let p33:=fun hu=>k310 hu p29
   let p34:=nn (fun hu=>k383 hu p16 p4 p32 p33 a3 p9)
   let p35:=fun hu=>k160 p34 hu
   k80 p25 p5 p35
  have k510:c 23 = 2 → c 27 = 1 → c 32 = 1 → c 27 ≠ 0 → c 10 ≠ 1 → c 15 ≠ 0 → c 38 ≠ 0 → c 47 ≠ 1 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k242 hu a1
   let p1:=fun hu=>k199 hu a0
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k248 hu p2
   let p4:=fun hu=>k364 hu a1
   let p5:=nn (fun hu=>k32 p3 a8 hu)
   let p6:=fun hu=>k102 p5 hu
   let p7:=fun hu=>k416 hu p3 p4 p6
   let p8:=fun hu=>k119 a2 hu
   let p9:=nn (fun hu=>k80 p7 p8 hu)
   let p10:=fun hu=>k160 hu p9
   let p11:=fun hu=>k168 hu a2
   let p12:=fun hu=>k254 hu a2
   let p13:=fun hu=>k114 hu a0
   let p14:=nn (fun hu=>k19 hu a4 p13)
   let p15:=fun hu=>k103 p14 hu
   let p16:=nn (fun hu=>k82 p15 a7 hu)
   let p17:=fun hu=>k307 hu p16
   let p18:=nn (fun hu=>k24 hu p12 p17)
   let p19:=fun hu=>k97 p18 hu
   let p20:=fun hu=>k310 hu p16
   let p21:=nn (fun hu=>k68 a6 hu p20)
   let p22:=fun hu=>k327 hu p21
   k383 p10 a3 p11 p19 p20 a5 p22
  have k511:c 27 = 1 → c 32 = 1 → c 27 ≠ 0 → c 10 ≠ 1 → c 15 ≠ 0 → c 38 ≠ 0 → c 47 ≠ 1 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k510 hu a0 a1 a2 a3 a4 a5 a6 a8
   let p1:=nn (fun hu=>k44 hu a7 p0)
   let p2:=fun hu=>k354 hu p1
   let p3:=fun hu=>k112 hu p1
   let p4:=nn (fun hu=>k19 p3 a3 hu)
   let p5:=fun hu=>k150 hu p4
   let p6:=fun hu=>k429 hu p2 a6 a7 a9 p5
   let p7:=fun hu=>k254 hu a1
   let p8:=nn (fun hu=>k24 p6 p7 hu)
   let p9:=fun hu=>k99 p8 hu
   let p10:=fun hu=>k168 hu a1
   let p11:=fun hu=>k119 a1 hu
   let p12:=nn (fun hu=>k432 a0 p3 hu a7 a9)
   let p13:=fun hu=>k250 hu p12
   let p14:=nn (fun hu=>k32 hu a8 p13)
   let p15:=fun hu=>k296 p14 hu
   let p16:=fun hu=>k364 hu a0
   let p17:=nn (fun hu=>k47 p15 p16 hu)
   let p18:=fun hu=>k208 p17 hu
   let p19:=nn (fun hu=>k80 hu p11 p18)
   let p20:=fun hu=>k158 hu p19
   let p21:=fun hu=>k334 hu a0
   let p22:=nn (fun hu=>k42 p20 p21 hu)
   let p23:=fun hu=>k262 hu p22
   let p24:=nn (fun hu=>k4 hu p10 p23)
   let p25:=fun hu=>k311 hu p24
   let p26:=fun hu=>k422 hu p9 p10 p25
   let p27:=fun hu=>k195 hu a0
   let p28:=nn (fun hu=>k3 p25 p27 hu)
   let p29:=fun hu=>k223 p28 hu
   let p30:=nn (fun hu=>k67 hu p26 p29)
   let p31:=nn (fun hu=>k421 p30 p9 a5 hu)
   let p32:=fun hu=>k283 hu p31
   let p33:=fun hu=>k366 p30 hu
   let p34:=fun hu=>k275 a0 hu
   let p35:=nn (fun hu=>k72 p33 p34 hu)
   let p36:=fun hu=>k153 hu p35
   k28 a4 p32 p36
  have k512:c 32 = 1 → c 27 ≠ 0 → c 49 = 1 → c 15 ≠ 0 → c 38 ≠ 0 → c 47 ≠ 1 → c 23 ≠ 1 → c 17 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k258 hu a2
   let p1:=fun hu=>k511 hu a0 a1 p0 a3 a4 a5 a6 a7 a8
   let p2:=nn (fun hu=>k51 a1 p1 hu)
   let p3:=fun hu=>k335 hu p2
   let p4:=fun hu=>k168 hu a0
   let p5:=fun hu=>k254 hu a0
   let p6:=fun hu=>k217 hu p2
   let p7:=nn (fun hu=>k433 a2 p6 hu a6)
   let p8:=fun hu=>k103 p7 hu
   let p9:=nn (fun hu=>k82 p8 a5 hu)
   let p10:=fun hu=>k307 hu p9
   let p11:=nn (fun hu=>k24 hu p5 p10)
   let p12:=fun hu=>k97 p11 hu
   let p13:=fun hu=>k310 hu p9
   let p14:=nn (fun hu=>k68 a4 hu p13)
   let p15:=fun hu=>k327 hu p14
   k383 p3 a1 p4 p12 p13 a3 p15
  have k513:c 35 = 1 → c 49 ≠ 2 → c 18 ≠ 2 → c 16 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k318 hu a0
   let p1:=nn (fun hu=>k29 hu p0 a3)
   let p2:=fun hu=>k269 p1 hu
   let p3:=fun hu=>k238 p1 hu
   let p4:=fun hu=>k337 a0 hu
   let p5:=fun hu=>k232 hu a0
   let p6:=fun hu=>k503 hu p2 p3 p4 p5 a1 a2
   let p7:=nn (fun hu=>k58 hu p6 a4)
   let p8:=fun hu=>k106 p7 hu
   let p9:=nn (fun hu=>k85 p8 hu a1)
   let p10:=fun hu=>k258 hu p9
   let p11:=fun hu=>k133 hu p9
   let p12:=fun hu=>k302 hu p7
   let p13:=fun hu=>k299 hu p7
   let p14:=fun hu=>k235 hu a0
   let p15:=nn (fun hu=>k509 hu p10 p11 p12 p13 p2 p3 p4 p14 p5 a1 a2)
   let p16:=fun hu=>k290 hu p15
   let p17:=fun hu=>k512 hu p16 p9 p12 p3 p4 p14 p5 a1
   let p18:=nn (fun hu=>k507 p17 hu p10 p13 p2 p4 p14 p5 a1)
   let p19:=fun hu=>k335 hu p18
   let p20:=fun hu=>k365 hu p18
   let p21:=fun hu=>k489 hu p20 p2 p5
   let p22:=nn (fun hu=>k488 p21 p17 hu p19 p2)
   let p23:=fun hu=>k5 p22 hu
   let p24:=fun hu=>k171 p22 hu
   let p25:=fun hu=>k217 hu p18
   let p26:=nn (fun hu=>k433 p9 p25 hu p14)
   let p27:=fun hu=>k103 p26 hu
   let p28:=nn (fun hu=>k82 p27 p4 hu)
   let p29:=fun hu=>k310 hu p28
   let p30:=nn (fun hu=>k383 p19 p16 p23 p24 p29 p12 hu)
   let p31:=nn (fun hu=>k68 p3 hu p29)
   k327 p30 p31
  have k514:c 27 = 2 → c 20 ≠ 0 → c 17 ≠ 1 → c 23 ≠ 2 → c 19 ≠ 0 → c 38 ≠ 0 → c 32 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k217 hu a0
   let p1:=fun hu=>k243 hu a0
   let p2:=nn (fun hu=>k39 a1 hu p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=nn (fun hu=>k44 hu p3 a3)
   let p5:=fun hu=>k112 hu p4
   let p6:=fun hu=>k433 hu p0 p5 p3
   let p7:=nn (fun hu=>k85 hu p6 a7)
   let p8:=fun hu=>k106 hu p7
   let p9:=nn (fun hu=>k58 p8 hu a9)
   let p10:=nn (fun hu=>k503 p9 a4 a5 hu a2 a7 a8)
   let p11:=fun hu=>k306 hu p10
   let p12:=fun hu=>k365 hu a0
   let p13:=fun hu=>k489 hu p12 a4 a2
   let p14:=fun hu=>k487 hu p13 a4
   let p15:=nn (fun hu=>k60 p14 a6 hu)
   let p16:=fun hu=>k255 hu p15
   let p17:=nn (fun hu=>k24 hu p11 p16)
   let p18:=fun hu=>k245 hu p17
   let p19:=fun hu=>k300 hu p9
   let p20:=fun hu=>k104 hu p10
   let p21:=nn (fun hu=>k19 p5 p20 hu)
   let p22:=fun hu=>k150 hu p21
   k15 p18 p19 p22
  have k515:c 49 = 0 → c 27 ≠ 2 → c 17 ≠ 1 → c 16 = 0 → c 32 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k106 hu a0
   let p1:=nn (fun hu=>k58 p0 hu a7)
   let p2:=fun hu=>k300 hu p1
   let p3:=fun hu=>k257 hu a0
   let p4:=fun hu=>k269 a3 hu
   let p5:=fun hu=>k238 a3 hu
   let p6:=nn (fun hu=>k503 p1 p4 p5 hu a2 a5 a6)
   let p7:=fun hu=>k104 hu p6
   let p8:=nn (fun hu=>k19 p3 p7 hu)
   let p9:=fun hu=>k150 hu p8
   let p10:=nn (fun hu=>k15 hu p2 p9)
   let p11:=fun hu=>k245 p10 hu
   let p12:=fun hu=>k309 hu p6
   let p13:=nn (fun hu=>k68 p5 p12 hu)
   let p14:=fun hu=>k230 p13 hu
   let p15:=fun hu=>k132 hu a0
   let p16:=fun hu=>k303 hu p1
   let p17:=nn (fun hu=>k502 a4 p11 a2 p14 hu p15 p16 p4)
   let p18:=fun hu=>k358 hu p17
   let p19:=nn (fun hu=>k35 hu p18 a6)
   let p20:=fun hu=>k282 hu p19
   let p21:=nn (fun hu=>k28 p20 p16 hu)
   let p22:=fun hu=>k153 p21 hu
   let p23:=fun hu=>k501 hu p22 p15 p16
   let p24:=nn (fun hu=>k51 hu p23 a1)
   let p25:=fun hu=>k367 p17 hu
   let p26:=nn (fun hu=>k72 hu p25 p22)
   k274 p24 p26
  have k516:c 27 = 0 → c 37 ≠ 1 → c 40 ≠ 2 → c 15 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=fun hu=>k400 hu p0 a6 a4
   let p2:=nn (fun hu=>k28 a3 hu p1)
   let p3:=fun hu=>k283 p2 hu
   let p4:=fun hu=>k421 hu a2 a5 p3
   let p5:=nn (fun hu=>k67 p4 a1 hu)
   let p6:=fun hu=>k274 a0 hu
   let p7:=fun hu=>k152 p2 hu
   let p8:=nn (fun hu=>k72 p6 p7 hu)
   k368 p5 p8
  have k517:c 13 = 0 → c 40 ≠ 2 → c 15 ≠ 0 → c 31 ≠ 1 → c 27 ≠ 2 → c 38 ≠ 0 → c 32 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=nn (fun hu=>k73 p0 hu a1)
   let p2:=fun hu=>k288 hu p1
   let p3:=fun hu=>k172 hu p1
   let p4:=fun hu=>k253 a0 hu
   let p5:=nn (fun hu=>k60 p4 a6 hu)
   let p6:=fun hu=>k169 hu p5
   let p7:=nn (fun hu=>k4 hu p3 p6)
   let p8:=fun hu=>k311 hu p7
   let p9:=fun hu=>k516 hu p2 a1 a2 a3 a5 a7
   let p10:=nn (fun hu=>k51 p9 hu a4)
   let p11:=fun hu=>k195 hu p10
   let p12:=nn (fun hu=>k3 p8 p11 hu)
   let p13:=fun hu=>k223 p12 hu
   let p14:=nn (fun hu=>k67 hu p2 p13)
   let p15:=nn (fun hu=>k421 p14 a1 a5 hu)
   let p16:=fun hu=>k283 hu p15
   let p17:=fun hu=>k366 p14 hu
   let p18:=fun hu=>k275 p10 hu
   let p19:=nn (fun hu=>k72 p17 p18 hu)
   let p20:=fun hu=>k153 hu p19
   k28 a2 p16 p20
  have k518:c 47 = 1 → c 15 ≠ 0 → c 6 ≠ 0 → c 31 ≠ 1 → c 27 ≠ 2 → c 38 ≠ 0 → c 32 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k309 hu a0
   let p1:=nn (fun hu=>k68 a5 p0 hu)
   let p2:=fun hu=>k230 p1 hu
   let p3:=fun hu=>k517 hu p2 a1 a3 a4 a5 a6 a7
   let p4:=fun hu=>k504 hu p3 a6
   let p5:=fun hu=>k306 hu a0
   let p6:=nn (fun hu=>k24 p3 p5 hu)
   let p7:=fun hu=>k247 hu p6
   k15 a2 p4 p7
  have k519:c 17 ≠ 1 → c 47 ≠ 2 → c 23 ≠ 2 → c 17 ≠ 2 → c 16 = 0 → c 32 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k32 hu a0 a3)
   let p1:=fun hu=>k248 p0 hu
   let p2:=fun hu=>k100 p0 hu
   let p3:=fun hu=>k238 a4 hu
   let p4:=fun hu=>k514 hu p1 a0 a2 p2 p3 a5 a6 a7 a8
   let p5:=fun hu=>k515 hu p4 a0 a4 a5 a6 a7 a8
   let p6:=nn (fun hu=>k85 p5 hu a6)
   let p7:=fun hu=>k107 hu p6
   let p8:=nn (fun hu=>k58 hu p7 a8)
   let p9:=fun hu=>k299 hu p8
   let p10:=fun hu=>k302 hu p8
   let p11:=fun hu=>k518 hu p10 p9 p7 p4 p3 a5 a6
   let p12:=nn (fun hu=>k82 hu p11 a1)
   let p13:=fun hu=>k305 hu p12
   let p14:=fun hu=>k504 hu p13 a5
   let p15:=nn (fun hu=>k15 p9 p14 hu)
   let p16:=fun hu=>k103 hu p12
   let p17:=fun hu=>k258 hu p6
   let p18:=nn (fun hu=>k19 p16 p17 hu)
   k150 p15 p18
  have k520:c 47 = 0 → c 6 ≠ 0 → c 10 ≠ 1 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 hu a0
   let p1:=fun hu=>k504 hu p0 a3
   let p2:=nn (fun hu=>k15 a1 p1 hu)
   let p3:=fun hu=>k103 hu a0
   let p4:=nn (fun hu=>k19 p3 a2 hu)
   k150 p2 p4
  have k521:c 13 ≠ 0 → c 13 ≠ 1 → c 6 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k504 hu a0 a3
   let p1:=nn (fun hu=>k24 a0 a1 hu)
   let p2:=fun hu=>k247 hu p1
   k15 a2 p0 p2
  have k522:c 49 = 1 → c 46 ≠ 2 → c 25 ≠ 1 → c 47 ≠ 2 → c 38 ≠ 0 → c 32 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k58 hu p0 a7)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k258 hu a0
   let p4:=fun hu=>k520 hu p2 p3 a5
   let p5:=nn (fun hu=>k82 p4 hu a3)
   let p6:=fun hu=>k306 hu p5
   let p7:=nn (fun hu=>k521 hu p6 p2 a5)
   let p8:=fun hu=>k97 p7 hu
   let p9:=fun hu=>k309 hu p5
   let p10:=nn (fun hu=>k68 a4 p9 hu)
   let p11:=fun hu=>k230 p10 hu
   let p12:=nn (fun hu=>k73 p8 hu p11)
   let p13:=fun hu=>k172 hu p12
   let p14:=fun hu=>k253 p7 hu
   let p15:=nn (fun hu=>k60 p14 a5 hu)
   let p16:=fun hu=>k169 hu p15
   let p17:=nn (fun hu=>k4 hu p13 p16)
   let p18:=fun hu=>k260 p17 hu
   let p19:=fun hu=>k302 hu p1
   let p20:=nn (fun hu=>k518 p5 p19 p2 p0 hu a4 a5 a6)
   let p21:=fun hu=>k365 hu p20
   let p22:=nn (fun hu=>k47 hu a2 p21)
   let p23:=fun hu=>k206 p22 hu
   let p24:=nn (fun hu=>k80 p23 hu a1)
   let p25:=fun hu=>k159 hu p24
   let p26:=fun hu=>k335 hu p20
   k42 p18 p25 p26
  have k523:c 13 = 0 → c 6 ≠ 1 → c 10 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 a0 hu
   let p1:=nn (fun hu=>k82 p0 hu a3)
   let p2:=fun hu=>k104 hu p1
   let p3:=fun hu=>k245 hu a0
   let p4:=nn (fun hu=>k15 p3 a1 hu)
   let p5:=fun hu=>k150 p4 hu
   k19 a2 p2 p5
  have k524:c 27 = 2 → c 10 ≠ 1 → c 42 ≠ 0 → c 20 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k243 hu a0
   let p1:=nn (fun hu=>k39 hu a3 p0)
   let p2:=nn (fun hu=>k394 a0 a2 hu a1 a4)
   k197 p1 p2
  have k525:c 39 ≠ 2 → c 27 ≠ 2 → c 32 = 0 → c 40 ≠ 2 → c 15 ≠ 1 → c 42 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k501 hu a0 a5 a4
   let p1:=nn (fun hu=>k51 hu p0 a1)
   let p2:=fun hu=>k333 hu p1
   let p3:=nn (fun hu=>k495 a2 hu p2 a6)
   let p4:=fun hu=>k172 p3 hu
   let p5:=nn (fun hu=>k73 hu p4 a3)
   let p6:=fun hu=>k287 hu p5
   let p7:=fun hu=>k274 p1 hu
   let p8:=nn (fun hu=>k72 p7 hu a0)
   let p9:=fun hu=>k367 hu p8
   let p10:=fun hu=>k194 hu p1
   let p11:=fun hu=>k312 hu p3
   let p12:=nn (fun hu=>k3 p10 p11 hu)
   let p13:=fun hu=>k223 p12 hu
   k67 p6 p9 p13
  have k526:c 32 = 0 → c 40 ≠ 2 → c 27 ≠ 2 → c 15 ≠ 1 → c 42 ≠ 0 → c 19 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k525 hu a2 a0 a1 a3 a4 a5)
   let p1:=fun hu=>k153 hu p0
   let p2:=nn (fun hu=>k28 hu a3 p1)
   let p3:=fun hu=>k282 p2 hu
   let p4:=nn (fun hu=>k35 p3 hu a6)
   let p5:=fun hu=>k358 p4 hu
   let p6:=fun hu=>k368 hu p0
   let p7:=nn (fun hu=>k67 hu p5 p6)
   let p8:=fun hu=>k287 p7 hu
   let p9:=nn (fun hu=>k73 p8 hu a1)
   let p10:=fun hu=>k172 hu p9
   let p11:=nn (fun hu=>k495 a0 p10 hu a5)
   let p12:=fun hu=>k333 p11 hu
   let p13:=fun hu=>k98 hu p9
   let p14:=nn (fun hu=>k395 a0 hu p6 p8 p13)
   let p15:=fun hu=>k195 p14 hu
   k51 p12 p15 a2
  have k527:c 39 = 2 → c 37 ≠ 0 → c 15 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 hu a0
   let p1:=nn (fun hu=>k28 hu a2 p0)
   let p2:=fun hu=>k282 p1 hu
   let p3:=fun hu=>k368 hu a0
   let p4:=nn (fun hu=>k67 a1 hu p3)
   let p5:=fun hu=>k358 hu p4
   k35 p2 p5 a3
  have k528:c 40 ≠ 2 → c 27 ≠ 2 → c 13 ≠ 0 → c 15 ≠ 1 → c 42 ≠ 0 → c 19 ≠ 0 → c 32 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k526 hu a0 a1 a3 a4 a5 a7
   let p1:=nn (fun hu=>k60 p0 a6 hu)
   let p2:=fun hu=>k255 hu p1
   let p3:=nn (fun hu=>k24 a2 hu p2)
   let p4:=fun hu=>k98 p3 hu
   let p5:=nn (fun hu=>k73 hu p4 a0)
   let p6:=fun hu=>k287 hu p5
   let p7:=fun hu=>k527 hu p6 a3 a7
   let p8:=fun hu=>k501 hu p7 a4 a3
   let p9:=nn (fun hu=>k51 hu p8 a1)
   let p10:=fun hu=>k274 p9 hu
   let p11:=nn (fun hu=>k72 p10 hu p7)
   let p12:=fun hu=>k367 hu p11
   let p13:=fun hu=>k194 hu p9
   let p14:=nn (fun hu=>k499 p1 hu a2 a0)
   let p15:=fun hu=>k312 hu p14
   let p16:=nn (fun hu=>k3 p13 p15 hu)
   let p17:=fun hu=>k223 p16 hu
   k67 p6 p12 p17
  have k529:c 27 ≠ 2 → c 13 ≠ 0 → c 15 ≠ 1 → c 42 ≠ 0 → c 19 ≠ 0 → c 38 ≠ 0 → c 32 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k528 hu a0 a1 a2 a3 a4 a6 a7)
   let p1:=fun hu=>k230 hu p0
   let p2:=nn (fun hu=>k68 a5 hu p1)
   let p3:=fun hu=>k327 hu p2
   let p4:=nn (fun hu=>k35 hu p3 a7)
   let p5:=fun hu=>k357 p4 hu
   let p6:=fun hu=>k527 hu p5 a2 a7
   let p7:=fun hu=>k501 hu p6 a3 a2
   let p8:=nn (fun hu=>k51 hu p7 a0)
   let p9:=fun hu=>k289 hu p0
   let p10:=nn (fun hu=>k67 p5 hu p9)
   let p11:=fun hu=>k367 p10 hu
   let p12:=nn (fun hu=>k72 hu p11 p6)
   k274 p8 p12
  have k530:c 16 = 0 → c 32 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=nn (fun hu=>k65 p0 a2 hu)
   let p2:=fun hu=>k338 p1 hu
   let p3:=fun hu=>k236 hu p1
   let p4:=fun hu=>k233 hu p1
   let p5:=nn (fun hu=>k519 hu p2 p3 p4 a0 a1 a3 a4 a5)
   let p6:=fun hu=>k249 p5 hu
   let p7:=fun hu=>k33 hu p5
   let p8:=nn (fun hu=>k386 a0 p7 a2 hu)
   let p9:=fun hu=>k157 p8 hu
   let p10:=fun hu=>k297 p5 hu
   let p11:=fun hu=>k238 a0 hu
   let p12:=fun hu=>k522 hu p9 p10 p2 p11 a1 a3 a5
   let p13:=nn (fun hu=>k85 hu p12 a3)
   let p14:=fun hu=>k106 hu p13
   let p15:=nn (fun hu=>k58 p14 hu a5)
   let p16:=fun hu=>k300 hu p15
   let p17:=fun hu=>k257 hu p13
   let p18:=fun hu=>k523 hu p16 p17 p2
   let p19:=fun hu=>k303 hu p15
   let p20:=fun hu=>k132 hu p13
   let p21:=fun hu=>k269 a0 hu
   let p22:=nn (fun hu=>k529 hu p18 p19 p20 p21 p11 a1 a4)
   let p23:=fun hu=>k243 hu p22
   let p24:=nn (fun hu=>k39 hu p6 p23)
   let p25:=fun hu=>k197 p24 hu
   let p26:=nn (fun hu=>k524 p22 hu p20 p6 a3)
   let p27:=fun hu=>k113 p26 hu
   k44 p25 p27 p3
  have k531:c 40 ≠ 1 → c 2 ≠ 0 → c 37 ≠ 1 → c 40 ≠ 0 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k73 a3 a0 hu)
   let p1:=fun hu=>k289 hu p0
   let p2:=nn (fun hu=>k67 hu a2 p1)
   let p3:=nn (fun hu=>k412 a4 a1 a0 p1 hu)
   k366 p2 p3
  have k532:c 2 ≠ 0 → c 37 ≠ 1 → c 40 ≠ 0 → c 13 ≠ 2 → c 27 = 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k531 hu a0 a1 a2 a4)
   let p1:=fun hu=>k98 hu p0
   let p2:=nn (fun hu=>k24 hu p1 a3)
   let p3:=fun hu=>k253 p2 hu
   let p4:=fun hu=>k172 hu p0
   let p5:=nn (fun hu=>k4 a0 p4 hu)
   let p6:=fun hu=>k169 p5 hu
   k60 p3 a5 p6
  have k533:c 20 = 0 → c 27 = 2 → c 10 = 1 → c 19 ≠ 1 → c 38 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k248 hu a0
   let p1:=fun hu=>k197 a0 hu
   let p2:=fun hu=>k113 a2 hu
   let p3:=nn (fun hu=>k44 p1 p2 hu)
   let p4:=fun hu=>k236 p3 hu
   let p5:=nn (fun hu=>k65 hu a6 p4)
   let p6:=fun hu=>k336 p5 hu
   let p7:=fun hu=>k104 a2 hu
   let p8:=nn (fun hu=>k82 p6 p7 hu)
   let p9:=fun hu=>k310 hu p8
   let p10:=nn (fun hu=>k68 hu a4 p9)
   let p11:=fun hu=>k326 hu p10
   let p12:=nn (fun hu=>k35 p11 hu a7)
   let p13:=fun hu=>k358 p12 hu
   let p14:=fun hu=>k228 p10 hu
   let p15:=fun hu=>k307 hu p8
   let p16:=nn (fun hu=>k532 hu p13 p14 p15 a1 a5)
   let p17:=fun hu=>k260 p16 hu
   let p18:=fun hu=>k335 hu a1
   let p19:=nn (fun hu=>k42 p17 hu p18)
   let p20:=fun hu=>k159 p19 hu
   let p21:=fun hu=>k167 p16 hu
   let p22:=nn (fun hu=>k60 p21 a5 hu)
   let p23:=fun hu=>k120 p22 hu
   let p24:=nn (fun hu=>k80 hu p20 p23)
   let p25:=fun hu=>k206 hu p24
   let p26:=fun hu=>k365 hu a1
   let p27:=nn (fun hu=>k47 p25 hu p26)
   let p28:=fun hu=>k297 hu p27
   let p29:=fun hu=>k155 hu p24
   let p30:=nn (fun hu=>k37 p29 a3 hu)
   let p31:=fun hu=>k102 hu p30
   k32 p0 p28 p31
  have k534:c 38 = 0 → c 17 ≠ 1 → c 27 = 2 → c 47 ≠ 1 → c 19 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k308 a0 hu
   let p1:=nn (fun hu=>k82 p0 a3 hu)
   let p2:=fun hu=>k338 hu p1
   let p3:=nn (fun hu=>k65 hu a6 p2)
   let p4:=fun hu=>k231 hu p3
   let p5:=nn (fun hu=>k32 p4 a1 hu)
   let p6:=fun hu=>k102 p5 hu
   let p7:=nn (fun hu=>k37 hu a4 p6)
   let p8:=fun hu=>k326 hu a0
   let p9:=nn (fun hu=>k35 p8 hu a7)
   let p10:=fun hu=>k358 p9 hu
   let p11:=fun hu=>k228 a0 hu
   let p12:=fun hu=>k307 hu p1
   let p13:=nn (fun hu=>k532 hu p10 p11 p12 a2 a5)
   let p14:=fun hu=>k260 p13 hu
   let p15:=fun hu=>k335 hu a2
   let p16:=nn (fun hu=>k42 p14 hu p15)
   let p17:=fun hu=>k159 p16 hu
   let p18:=fun hu=>k167 p13 hu
   let p19:=nn (fun hu=>k60 p18 a5 hu)
   let p20:=fun hu=>k120 p19 hu
   let p21:=nn (fun hu=>k80 hu p17 p20)
   k155 p7 p21
  have k535:c 27 = 2 → c 10 = 1 → c 31 = 1 → c 19 ≠ 1 → c 38 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k533 hu a0 a1 a3 a4 a5 a6 a8
   let p1:=fun hu=>k243 hu a0
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k249 hu p2
   let p4:=fun hu=>k104 a1 hu
   let p5:=fun hu=>k534 hu p3 a0 p4 a3 a5 a6 a8
   let p6:=nn (fun hu=>k503 a2 hu p5 p4 p3 a7 a8)
   let p7:=fun hu=>k100 hu p6
   let p8:=nn (fun hu=>k32 p7 p3 hu)
   let p9:=nn (fun hu=>k68 p5 a4 hu)
   let p10:=fun hu=>k310 p9 hu
   let p11:=nn (fun hu=>k82 hu p4 p10)
   let p12:=fun hu=>k336 hu p11
   let p13:=nn (fun hu=>k65 p12 a6 hu)
   k233 p8 p13
  have k536:c 22 = 1 → c 25 ≠ 1 → c 46 ≠ 0 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 a0 hu
   let p1:=nn (fun hu=>k51 hu p0 a3)
   let p2:=fun hu=>k363 hu p1
   let p3:=fun hu=>k159 a0 hu
   let p4:=nn (fun hu=>k80 a2 p3 hu)
   let p5:=fun hu=>k208 hu p4
   k47 p2 a1 p5
  have k537:c 40 ≠ 0 → c 22 ≠ 1 → c 13 ≠ 0 → c 40 ≠ 2 → c 27 ≠ 2 → c 15 ≠ 1 → c 42 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k73 a0 hu a3)
   let p1:=fun hu=>k172 hu p0
   let p2:=fun hu=>k499 hu p1 a2 a3
   let p3:=nn (fun hu=>k60 hu a7 p2)
   let p4:=fun hu=>k167 hu p3
   let p5:=nn (fun hu=>k4 p4 p1 hu)
   let p6:=fun hu=>k262 p5 hu
   let p7:=nn (fun hu=>k42 hu a1 p6)
   let p8:=fun hu=>k333 p7 hu
   let p9:=nn (fun hu=>k51 p8 hu a4)
   let p10:=fun hu=>k195 hu p9
   let p11:=fun hu=>k98 hu p0
   let p12:=nn (fun hu=>k395 p3 p10 hu a0 p11)
   let p13:=nn (fun hu=>k501 p9 hu a6 a5)
   k368 p12 p13
  have k538:c 38 ≠ 0 → c 27 ≠ 2 → c 47 ≠ 1 → c 10 ≠ 0 → c 15 ≠ 1 → c 6 ≠ 1 → c 42 ≠ 0 → c 38 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k68 a0 a7 hu)
   let p1:=fun hu=>k230 p0 hu
   let p2:=fun hu=>k310 p0 hu
   let p3:=fun hu=>k523 hu a5 a3 p2
   let p4:=nn (fun hu=>k528 p1 a1 p3 a4 a6 hu a8 a10)
   let p5:=fun hu=>k100 hu p4
   let p6:=nn (fun hu=>k82 hu a2 p2)
   let p7:=fun hu=>k336 hu p6
   let p8:=nn (fun hu=>k65 p7 a9 hu)
   let p9:=fun hu=>k233 hu p8
   let p10:=nn (fun hu=>k32 p5 hu p9)
   let p11:=fun hu=>k297 p10 hu
   let p12:=fun hu=>k155 p4 hu
   let p13:=fun hu=>k536 hu p11 p12 a1
   let p14:=nn (fun hu=>k537 hu p13 p3 p1 a1 a4 a6 a8)
   let p15:=fun hu=>k287 hu p14
   let p16:=fun hu=>k527 hu p15 a4 a10
   let p17:=fun hu=>k501 hu p16 a6 a4
   let p18:=nn (fun hu=>k51 hu p17 a1)
   let p19:=fun hu=>k194 hu p18
   let p20:=fun hu=>k171 hu p14
   let p21:=fun hu=>k333 hu p18
   let p22:=nn (fun hu=>k42 p21 p13 hu)
   let p23:=fun hu=>k262 hu p22
   let p24:=nn (fun hu=>k4 p20 hu p23)
   let p25:=fun hu=>k312 hu p24
   let p26:=fun hu=>k274 p18 hu
   let p27:=nn (fun hu=>k72 p26 hu p16)
   let p28:=fun hu=>k367 hu p27
   let p29:=nn (fun hu=>k67 p15 p28 hu)
   let p30:=fun hu=>k223 hu p29
   k3 p19 p25 p30
  have k539:c 10 = 1 → c 31 = 1 → c 42 ≠ 0 → c 19 ≠ 1 → c 38 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k535 hu a0 a1 a3 a4 a5 a6 a7 a8
   let p1:=fun hu=>k104 a0 hu
   let p2:=fun hu=>k20 hu a0
   let p3:=fun hu=>k303 hu a1
   let p4:=fun hu=>k149 hu a0
   let p5:=nn (fun hu=>k538 hu p0 p1 p2 p3 p4 a2 a4 a5 a6 a8)
   let p6:=fun hu=>k228 p5 hu
   let p7:=fun hu=>k308 p5 hu
   let p8:=nn (fun hu=>k82 p7 p1 hu)
   let p9:=fun hu=>k338 hu p8
   let p10:=nn (fun hu=>k65 hu a6 p9)
   let p11:=fun hu=>k231 hu p10
   let p12:=nn (fun hu=>k413 p10 hu p2 p1 a7)
   let p13:=fun hu=>k216 p12 hu
   let p14:=nn (fun hu=>k51 hu p13 p0)
   let p15:=fun hu=>k241 hu p14
   let p16:=fun hu=>k234 hu p10
   let p17:=fun hu=>k113 a0 hu
   let p18:=nn (fun hu=>k44 p16 p17 hu)
   let p19:=fun hu=>k199 hu p18
   let p20:=nn (fun hu=>k39 p15 hu p19)
   let p21:=fun hu=>k249 hu p20
   let p22:=nn (fun hu=>k32 p11 p21 hu)
   let p23:=fun hu=>k102 p22 hu
   let p24:=nn (fun hu=>k37 hu a3 p23)
   let p25:=fun hu=>k155 p24 hu
   let p26:=fun hu=>k363 hu p14
   let p27:=fun hu=>k298 p22 hu
   let p28:=nn (fun hu=>k47 p26 hu p27)
   let p29:=fun hu=>k207 p28 hu
   let p30:=nn (fun hu=>k80 p25 p29 hu)
   let p31:=fun hu=>k120 hu p30
   let p32:=nn (fun hu=>k60 hu a5 p31)
   let p33:=fun hu=>k253 hu p32
   let p34:=fun hu=>k307 hu p8
   let p35:=nn (fun hu=>k24 p33 hu p34)
   let p36:=fun hu=>k98 p35 hu
   let p37:=fun hu=>k167 hu p32
   let p38:=fun hu=>k333 hu p14
   let p39:=fun hu=>k420 hu p29 p38 p31
   let p40:=nn (fun hu=>k4 p37 p39 hu)
   let p41:=fun hu=>k173 p40 hu
   k73 p6 p36 p41
  have k540:c 25 = 1 → c 46 ≠ 0 → c 27 ≠ 2 → c 23 ≠ 2 → c 19 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=nn (fun hu=>k80 a1 p0 hu)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k37 hu a4 p2)
   let p4:=fun hu=>k100 hu p3
   let p5:=fun hu=>k297 hu a0
   let p6:=nn (fun hu=>k32 p4 p5 hu)
   let p7:=fun hu=>k233 p6 hu
   let p8:=nn (fun hu=>k65 hu a5 p7)
   let p9:=fun hu=>k234 hu p8
   let p10:=fun hu=>k364 a0 hu
   let p11:=nn (fun hu=>k51 hu p10 a2)
   let p12:=fun hu=>k241 hu p11
   let p13:=fun hu=>k250 p6 hu
   let p14:=nn (fun hu=>k39 p12 hu p13)
   let p15:=fun hu=>k198 p14 hu
   k44 p9 p15 a3
  have k541:c 40 = 0 → c 27 = 0 → c 2 ≠ 2 → c 15 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k194 hu a1
   let p1:=fun hu=>k171 hu a0
   let p2:=nn (fun hu=>k4 p1 hu a2)
   let p3:=fun hu=>k312 hu p2
   let p4:=nn (fun hu=>k3 p0 p3 hu)
   let p5:=fun hu=>k287 hu a0
   let p6:=fun hu=>k274 a1 hu
   let p7:=fun hu=>k527 hu p5 a3 a4
   let p8:=nn (fun hu=>k72 p6 hu p7)
   let p9:=fun hu=>k367 hu p8
   let p10:=nn (fun hu=>k67 p5 p9 hu)
   k223 p4 p10
  have k542:c 40 = 2 → c 13 ≠ 0 → c 47 ≠ 2 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 hu a0
   let p1:=nn (fun hu=>k68 hu a3 p0)
   let p2:=fun hu=>k308 p1 hu
   let p3:=fun hu=>k99 hu a0
   let p4:=nn (fun hu=>k24 a1 hu p3)
   let p5:=fun hu=>k306 p4 hu
   k82 p2 p5 a2
  have k543:c 27 ≠ 2 → c 40 ≠ 2 → c 13 ≠ 0 → c 23 ≠ 2 → c 15 ≠ 1 → c 42 ≠ 0 → c 19 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k528 a1 a0 a2 a4 a5 hu a7 a9)
   let p1:=fun hu=>k155 p0 hu
   let p2:=fun hu=>k540 hu p1 a0 a3 a6 a8
   let p3:=fun hu=>k536 hu p2 p1 a0
   let p4:=nn (fun hu=>k537 hu p3 a2 a1 a0 a4 a5 a7)
   let p5:=fun hu=>k287 hu p4
   let p6:=fun hu=>k527 hu p5 a4 a9
   let p7:=fun hu=>k501 hu p6 a5 a4
   let p8:=nn (fun hu=>k51 hu p7 a0)
   let p9:=nn (fun hu=>k541 p4 p8 hu a4 a9)
   let p10:=fun hu=>k333 hu p8
   let p11:=nn (fun hu=>k42 p10 p3 hu)
   k262 p9 p11
  have k544:c 31 = 1 → c 42 ≠ 0 → c 19 ≠ 1 → c 38 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k300 hu a0
   let p1:=fun hu=>k107 a0 hu
   let p2:=nn (fun hu=>k85 hu p1 a6)
   let p3:=fun hu=>k257 hu p2
   let p4:=fun hu=>k539 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p5:=nn (fun hu=>k19 p3 p4 hu)
   let p6:=fun hu=>k105 p5 hu
   let p7:=fun hu=>k523 hu p0 p3 p6
   let p8:=fun hu=>k542 hu p7 p6 a3
   let p9:=fun hu=>k188 hu p2
   let p10:=fun hu=>k398 hu p9 p4 a6
   let p11:=fun hu=>k303 hu a0
   let p12:=nn (fun hu=>k543 hu p8 p7 p10 p11 a1 a2 a4 a5 a7)
   let p13:=nn (fun hu=>k524 p12 p4 a1 hu a6)
   let p14:=fun hu=>k40 hu p13
   let p15:=fun hu=>k249 hu p13
   let p16:=nn (fun hu=>k394 p12 a1 hu p4 a6)
   let p17:=fun hu=>k234 p16 hu
   let p18:=nn (fun hu=>k65 p17 a5 hu)
   let p19:=fun hu=>k233 hu p18
   let p20:=nn (fun hu=>k32 hu p15 p19)
   let p21:=fun hu=>k100 p20 hu
   let p22:=nn (fun hu=>k514 p12 p14 p15 p10 p21 hu a4 a6 a7 a8)
   let p23:=fun hu=>k326 hu p22
   let p24:=nn (fun hu=>k502 a4 p7 p15 p8 hu a1 p11 p21)
   let p25:=fun hu=>k358 hu p24
   k35 p23 p25 a7
  have k545:c 42 ≠ 0 → c 19 ≠ 1 → c 31 ≠ 2 → c 38 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k544 hu a0 a1 a3 a4 a5 a6 a7 a2
   let p1:=nn (fun hu=>k58 hu p0 a2)
   let p2:=fun hu=>k302 hu p1
   let p3:=fun hu=>k400 hu a0 a6 p0
   let p4:=nn (fun hu=>k28 p2 hu p3)
   let p5:=fun hu=>k283 p4 hu
   let p6:=nn (fun hu=>k35 hu p5 a7)
   let p7:=fun hu=>k326 p6 hu
   let p8:=nn (fun hu=>k68 p7 a3 hu)
   let p9:=fun hu=>k299 hu p1
   let p10:=fun hu=>k106 p1 hu
   let p11:=nn (fun hu=>k85 p10 hu a6)
   let p12:=fun hu=>k258 hu p11
   let p13:=fun hu=>k520 hu p9 p12 a4
   let p14:=fun hu=>k133 hu p11
   let p15:=nn (fun hu=>k75 a0 p14 hu)
   let p16:=fun hu=>k292 hu p15
   let p17:=fun hu=>k518 hu p2 p9 p0 p16 p7 a4 a6
   let p18:=nn (fun hu=>k82 p13 p17 hu)
   k310 p8 p18
  have k546:c 38 ≠ 0 → c 27 ≠ 2 → c 47 ≠ 0 → c 6 ≠ 0 → c 31 ≠ 1 → c 15 ≠ 0 → c 38 ≠ 1 → c 32 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k518 hu a5 a3 a4 a1 a0 a7 a8
   let p1:=nn (fun hu=>k68 a0 a6 hu)
   let p2:=fun hu=>k310 p1 hu
   k82 a2 p0 p2
  have k547:c 27 ≠ 2 → c 47 ≠ 0 → c 6 ≠ 0 → c 31 ≠ 1 → c 15 ≠ 0 → c 27 ≠ 0 → c 38 ≠ 1 → c 32 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k546 hu a0 a1 a2 a3 a4 a6 a7 a8)
   let p1:=fun hu=>k228 p0 hu
   let p2:=nn (fun hu=>k51 a5 hu a0)
   let p3:=fun hu=>k275 p2 hu
   let p4:=fun hu=>k326 hu p0
   let p5:=nn (fun hu=>k35 p4 hu a9)
   let p6:=fun hu=>k283 hu p5
   let p7:=nn (fun hu=>k28 a4 p6 hu)
   let p8:=fun hu=>k153 p7 hu
   let p9:=nn (fun hu=>k72 hu p3 p8)
   let p10:=fun hu=>k366 hu p9
   let p11:=fun hu=>k358 p5 hu
   let p12:=nn (fun hu=>k67 p10 p11 hu)
   let p13:=fun hu=>k289 p12 hu
   let p14:=nn (fun hu=>k73 p1 hu p13)
   let p15:=fun hu=>k98 hu p14
   let p16:=nn (fun hu=>k521 hu p15 a2 a7)
   let p17:=fun hu=>k253 p16 hu
   let p18:=fun hu=>k195 hu p2
   let p19:=fun hu=>k223 hu p12
   let p20:=nn (fun hu=>k3 hu p18 p19)
   let p21:=fun hu=>k311 p20 hu
   let p22:=fun hu=>k172 hu p14
   let p23:=nn (fun hu=>k4 p21 p22 hu)
   let p24:=fun hu=>k169 p23 hu
   k60 p17 a7 p24
  have k548:c 17 = 0 → c 27 = 2 → c 31 ≠ 1 → c 15 ≠ 0 → c 35 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k404 a1 hu p0 a3 a5 a2)
   let p2:=fun hu=>k231 a0 hu
   let p3:=nn (fun hu=>k65 p2 a4 hu)
   k236 p1 p3
  have k549:c 17 ≠ 1 → c 38 = 0 → c 17 ≠ 0 → c 27 = 2 → c 6 ≠ 0 → c 19 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k326 hu a1
   let p1:=nn (fun hu=>k35 p0 hu a8)
   let p2:=fun hu=>k358 p1 hu
   let p3:=fun hu=>k228 a1 hu
   let p4:=nn (fun hu=>k534 a1 a0 a3 hu a5 a6 a7 a8)
   let p5:=fun hu=>k306 hu p4
   let p6:=nn (fun hu=>k521 hu p5 a4 a6)
   let p7:=fun hu=>k25 p6 hu
   let p8:=nn (fun hu=>k532 hu p2 p3 p7 a3 a6)
   let p9:=fun hu=>k260 p8 hu
   let p10:=fun hu=>k335 hu a3
   let p11:=nn (fun hu=>k42 p9 hu p10)
   let p12:=nn (fun hu=>k32 a2 a0 hu)
   let p13:=fun hu=>k102 p12 hu
   let p14:=nn (fun hu=>k37 hu a5 p13)
   let p15:=fun hu=>k155 p14 hu
   let p16:=fun hu=>k253 p6 hu
   let p17:=nn (fun hu=>k60 p16 a6 hu)
   let p18:=fun hu=>k120 p17 hu
   let p19:=nn (fun hu=>k80 p15 hu p18)
   k159 p11 p19
  have k550:c 13 = 0 → c 46 ≠ 0 → c 37 ≠ 1 → c 40 ≠ 0 → c 27 = 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k25 a0 hu
   let p1:=nn (fun hu=>k532 hu a2 a3 p0 a4 a5)
   let p2:=fun hu=>k260 p1 hu
   let p3:=fun hu=>k335 hu a4
   let p4:=nn (fun hu=>k42 p2 hu p3)
   let p5:=fun hu=>k253 a0 hu
   let p6:=nn (fun hu=>k60 p5 a5 hu)
   let p7:=fun hu=>k120 p6 hu
   let p8:=nn (fun hu=>k80 a1 hu p7)
   k159 p4 p8
  have k551:c 38 = 0 → c 17 ≠ 0 → c 27 = 2 → c 6 ≠ 0 → c 19 ≠ 1 → c 32 ≠ 1 → c 35 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k549 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k297 p0 hu
   let p2:=fun hu=>k365 hu a2
   let p3:=nn (fun hu=>k47 hu p1 p2)
   let p4:=fun hu=>k206 p3 hu
   let p5:=fun hu=>k326 hu a0
   let p6:=nn (fun hu=>k35 p5 hu a7)
   let p7:=fun hu=>k358 p6 hu
   let p8:=fun hu=>k228 a0 hu
   let p9:=fun hu=>k550 hu p4 p7 p8 a2 a5
   let p10:=nn (fun hu=>k521 p9 hu a3 a5)
   let p11:=fun hu=>k98 p10 hu
   let p12:=nn (fun hu=>k531 p11 hu p7 p8 a2)
   let p13:=fun hu=>k260 p12 hu
   let p14:=fun hu=>k335 hu a2
   let p15:=nn (fun hu=>k42 p13 hu p14)
   let p16:=fun hu=>k159 p15 hu
   let p17:=fun hu=>k167 p12 hu
   let p18:=nn (fun hu=>k60 p17 a5 hu)
   let p19:=fun hu=>k120 p18 hu
   k80 p4 p16 p19
  have k552:c 19 ≠ 1 → c 38 ≠ 1 → c 31 ≠ 2 → c 18 ≠ 2 → c 32 ≠ 1 → c 35 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k545 hu a0 a2 a1 a4 a5 a6 a3)
   let p1:=fun hu=>k132 p0 hu
   let p2:=nn (fun hu=>k85 p1 hu a6)
   let p3:=fun hu=>k107 hu p2
   let p4:=nn (fun hu=>k58 hu p3 a2)
   let p5:=fun hu=>k299 hu p4
   let p6:=fun hu=>k258 hu p2
   let p7:=fun hu=>k520 hu p5 p6 a4
   let p8:=fun hu=>k342 hu p0
   let p9:=fun hu=>k290 hu p0
   let p10:=nn (fun hu=>k547 hu p7 p5 p3 p8 p9 a1 a4 a6 a3)
   let p11:=fun hu=>k548 hu p10 p3 p8 a5 a6
   let p12:=fun hu=>k551 hu p11 p10 p5 a0 a4 a5 a3
   let p13:=nn (fun hu=>k68 p12 a1 hu)
   let p14:=fun hu=>k310 p13 hu
   let p15:=nn (fun hu=>k82 p7 hu p14)
   let p16:=fun hu=>k306 hu p15
   let p17:=nn (fun hu=>k521 hu p16 p5 a4)
   let p18:=fun hu=>k253 p17 hu
   let p19:=nn (fun hu=>k60 p18 a4 hu)
   let p20:=fun hu=>k120 p19 hu
   let p21:=nn (fun hu=>k522 p2 p20 hu p14 p12 a4 a6 a2)
   let p22:=fun hu=>k297 hu p21
   let p23:=nn (fun hu=>k32 p11 p22 hu)
   let p24:=fun hu=>k97 p17 hu
   let p25:=fun hu=>k230 p13 hu
   let p26:=nn (fun hu=>k73 p24 hu p25)
   let p27:=fun hu=>k288 hu p26
   let p28:=nn (fun hu=>k550 p17 hu p27 p24 p10 a4)
   let p29:=fun hu=>k155 hu p28
   let p30:=nn (fun hu=>k37 p29 a0 hu)
   k102 p23 p30
  have k553:c 32 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → c 16 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k513 hu a1 a2 a3 a4
   let p1:=fun hu=>k530 hu a0 p0 a1 a2 a4
   let p2:=nn (fun hu=>k29 p1 hu a3)
   let p3:=fun hu=>k270 p2 hu
   let p4:=fun hu=>k239 p2 hu
   k552 p3 p4 a4 a2 a0 p0 a1
  have k554:c 27 = 2 → c 19 = 2 → c 32 = 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k217 hu a0
   let p1:=fun hu=>k119 a2 hu
   let p2:=fun hu=>k157 a1 hu
   let p3:=nn (fun hu=>k80 hu p1 p2)
   let p4:=fun hu=>k206 hu p3
   let p5:=fun hu=>k365 hu a0
   let p6:=nn (fun hu=>k47 p4 hu p5)
   let p7:=fun hu=>k297 hu p6
   let p8:=fun hu=>k102 hu a1
   let p9:=nn (fun hu=>k32 hu p7 p8)
   let p10:=fun hu=>k248 p9 hu
   let p11:=fun hu=>k243 hu a0
   let p12:=nn (fun hu=>k39 p10 hu p11)
   let p13:=fun hu=>k198 p12 hu
   let p14:=fun hu=>k231 p9 hu
   let p15:=nn (fun hu=>k65 p14 a3 hu)
   let p16:=fun hu=>k236 hu p15
   let p17:=nn (fun hu=>k44 hu p13 p16)
   let p18:=fun hu=>k112 hu p17
   let p19:=fun hu=>k433 hu p0 p18 p13
   let p20:=nn (fun hu=>k85 hu p19 a4)
   let p21:=fun hu=>k106 hu p20
   let p22:=nn (fun hu=>k58 p21 hu a5)
   let p23:=fun hu=>k300 hu p22
   let p24:=nn (fun hu=>k497 a2 hu p23)
   let p25:=fun hu=>k338 p15 hu
   k523 p24 p23 p18 p25
  have k555:c 31 = 1 → c 27 ≠ 2 → c 17 ≠ 2 → c 32 = 1 → c 35 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k300 hu a0
   let p1:=nn (fun hu=>k497 a3 hu p0)
   let p2:=fun hu=>k107 a0 hu
   let p3:=nn (fun hu=>k85 hu p2 a5)
   let p4:=fun hu=>k257 hu p3
   let p5:=nn (fun hu=>k523 p1 p0 p4 hu)
   let p6:=fun hu=>k338 hu p5
   let p7:=nn (fun hu=>k65 hu a4 p6)
   let p8:=fun hu=>k231 hu p7
   let p9:=nn (fun hu=>k32 p8 hu a2)
   let p10:=fun hu=>k249 p9 hu
   let p11:=fun hu=>k234 hu p7
   let p12:=fun hu=>k105 hu p5
   let p13:=nn (fun hu=>k19 p4 hu p12)
   let p14:=fun hu=>k113 p13 hu
   let p15:=nn (fun hu=>k44 p11 p14 hu)
   let p16:=fun hu=>k199 hu p15
   let p17:=nn (fun hu=>k39 hu p10 p16)
   let p18:=fun hu=>k83 hu p5
   let p19:=nn (fun hu=>k413 p7 hu p4 p18 a5)
   let p20:=fun hu=>k216 p19 hu
   let p21:=nn (fun hu=>k51 hu p20 a1)
   k241 p17 p21
  have k556:c 18 = 1 → c 15 ≠ 0 → c 31 ≠ 1 → c 27 ≠ 2 → c 22 ≠ 0 → c 2 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k283 hu a0
   let p1:=nn (fun hu=>k28 a1 p0 hu)
   let p2:=nn (fun hu=>k400 p1 hu a6 a2)
   let p3:=fun hu=>k290 hu p2
   let p4:=nn (fun hu=>k51 p3 hu a3)
   let p5:=fun hu=>k334 hu p4
   let p6:=nn (fun hu=>k42 a4 p5 hu)
   let p7:=fun hu=>k262 hu p6
   let p8:=nn (fun hu=>k4 hu a5 p7)
   let p9:=fun hu=>k311 hu p8
   let p10:=fun hu=>k195 hu p4
   let p11:=fun hu=>k275 p4 hu
   let p12:=fun hu=>k153 p1 hu
   let p13:=nn (fun hu=>k72 hu p11 p12)
   let p14:=fun hu=>k366 hu p13
   let p15:=fun hu=>k358 a0 hu
   let p16:=nn (fun hu=>k67 p14 p15 hu)
   let p17:=fun hu=>k223 hu p16
   k3 p9 p10 p17
  have k557:c 19 = 2 → c 38 ≠ 1 → c 32 = 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k168 hu a2
   let p1:=fun hu=>k119 a2 hu
   let p2:=fun hu=>k157 a0 hu
   let p3:=nn (fun hu=>k80 hu p1 p2)
   let p4:=fun hu=>k158 hu p3
   let p5:=fun hu=>k554 hu a0 a2 a3 a4 a6
   let p6:=fun hu=>k102 hu a0
   let p7:=fun hu=>k555 hu p5 p6 a2 a3 a4
   let p8:=nn (fun hu=>k58 hu p7 a6)
   let p9:=fun hu=>k302 hu p8
   let p10:=fun hu=>k556 hu p9 p7 p5 p4 p0 a4
   let p11:=nn (fun hu=>k35 hu p10 a5)
   let p12:=fun hu=>k357 p11 hu
   let p13:=fun hu=>k326 p11 hu
   let p14:=nn (fun hu=>k68 p13 a1 hu)
   let p15:=fun hu=>k230 p14 hu
   let p16:=fun hu=>k61 a2 hu
   let p17:=fun hu=>k401 hu p12 p9 p1 p15 a4 p7 p16
   let p18:=nn (fun hu=>k51 p17 hu p5)
   let p19:=fun hu=>k334 hu p18
   let p20:=nn (fun hu=>k42 p4 p19 hu)
   let p21:=fun hu=>k262 hu p20
   let p22:=nn (fun hu=>k4 hu p0 p21)
   let p23:=fun hu=>k311 hu p22
   let p24:=fun hu=>k195 hu p18
   let p25:=nn (fun hu=>k3 p23 p24 hu)
   let p26:=fun hu=>k422 hu p15 p0 p23
   let p27:=nn (fun hu=>k67 p12 p26 hu)
   k223 p25 p27
  have k558:c 27 = 1 → c 15 ≠ 0 → c 31 ≠ 1 → c 27 ≠ 2 → c 40 ≠ 2 → c 25 ≠ 0 → c 38 ≠ 0 → c 2 ≠ 1 → c 46 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k364 hu a0
   let p1:=nn (fun hu=>k47 a5 p0 hu)
   let p2:=fun hu=>k208 p1 hu
   let p3:=nn (fun hu=>k80 hu a8 p2)
   let p4:=fun hu=>k158 hu p3
   let p5:=fun hu=>k334 hu a0
   let p6:=nn (fun hu=>k42 p4 p5 hu)
   let p7:=fun hu=>k262 hu p6
   let p8:=nn (fun hu=>k4 hu a7 p7)
   let p9:=fun hu=>k311 hu p8
   let p10:=fun hu=>k195 hu a0
   let p11:=nn (fun hu=>k3 p9 p10 hu)
   let p12:=fun hu=>k556 hu a1 a2 a3 p4 a7 a9
   let p13:=fun hu=>k421 hu a4 a6 p12
   let p14:=fun hu=>k422 hu a4 a7 p9
   let p15:=nn (fun hu=>k67 p13 p14 hu)
   k223 p11 p15
  have k559:c 15 ≠ 0 → c 31 ≠ 1 → c 49 ≠ 2 → c 27 ≠ 2 → c 40 ≠ 2 → c 25 ≠ 0 → c 38 ≠ 0 → c 2 ≠ 1 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k558 hu a0 a1 a3 a4 a5 a6 a7 a8 a2
   let p1:=nn (fun hu=>k51 hu p0 a3)
   let p2:=fun hu=>k194 hu p1
   let p3:=fun hu=>k422 hu a4 a7 p2
   k516 p1 p3 a4 a0 a1 a6 a2
  have k560:c 27 ≠ 2 → c 40 ≠ 2 → c 25 ≠ 0 → c 17 ≠ 2 → c 38 ≠ 0 → c 32 = 1 → c 35 ≠ 1 → c 49 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k555 hu a0 a3 a5 a6 a7
   let p1:=fun hu=>k168 hu a5
   let p2:=fun hu=>k119 a5 hu
   let p3:=nn (fun hu=>k559 hu p0 a7 a0 a1 a2 a4 p1 p2)
   let p4:=nn (fun hu=>k58 hu p0 a8)
   k302 p3 p4
  have k561:c 38 ≠ 1 → c 49 ≠ 2 → c 18 ≠ 2 → c 16 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k553 hu a1 a2 a3 a4)
   let p1:=fun hu=>k210 p0 hu
   let p2:=fun hu=>k476 hu
   let p3:=nn (fun hu=>k90 hu p1 p2)
   let p4:=fun hu=>k145 hu p3
   let p5:=fun hu=>k513 hu a1 a2 a3 a4
   let p6:=fun hu=>k557 hu a0 p0 p5 a1 a2 a4
   let p7:=nn (fun hu=>k37 p4 hu p6)
   let p8:=fun hu=>k270 hu p7
   let p9:=nn (fun hu=>k29 hu p8 a3)
   let p10:=fun hu=>k238 p9 hu
   let p11:=nn (fun hu=>k68 p10 a0 hu)
   let p12:=fun hu=>k230 p11 hu
   let p13:=nn (fun hu=>k386 p9 hu p5 p6)
   let p14:=fun hu=>k296 p13 hu
   let p15:=fun hu=>k34 p13 hu
   let p16:=nn (fun hu=>k560 hu p12 p14 p15 p10 p0 p5 a1 a4)
   let p17:=fun hu=>k217 hu p16
   let p18:=fun hu=>k248 p13 hu
   let p19:=fun hu=>k243 hu p16
   let p20:=nn (fun hu=>k39 p18 hu p19)
   let p21:=fun hu=>k198 p20 hu
   let p22:=fun hu=>k317 p9 hu
   let p23:=nn (fun hu=>k65 p22 p5 hu)
   let p24:=fun hu=>k236 hu p23
   let p25:=nn (fun hu=>k44 hu p21 p24)
   let p26:=fun hu=>k112 hu p25
   let p27:=fun hu=>k433 hu p17 p26 p21
   let p28:=nn (fun hu=>k85 hu p27 a1)
   let p29:=fun hu=>k106 hu p28
   let p30:=nn (fun hu=>k58 p29 hu a4)
   let p31:=fun hu=>k300 hu p30
   let p32:=nn (fun hu=>k497 p0 hu p31)
   let p33:=fun hu=>k310 p11 hu
   k523 p32 p31 p26 p33
  have k562:c 49 ≠ 2 → c 31 ≠ 2 → c 18 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k561 hu a0 a2 a3 a1)
   let p1:=fun hu=>k327 hu p0
   let p2:=nn (fun hu=>k35 hu p1 a2)
   let p3:=fun hu=>k282 hu p2
   let p4:=nn (fun hu=>k553 hu a0 a2 a3 a1)
   let p5:=fun hu=>k309 p0 hu
   let p6:=fun hu=>k239 hu p0
   let p7:=nn (fun hu=>k29 hu p6 a3)
   let p8:=fun hu=>k317 p7 hu
   let p9:=fun hu=>k513 hu a0 a2 a3 a1
   let p10:=nn (fun hu=>k65 p8 p9 hu)
   let p11:=fun hu=>k338 p10 hu
   let p12:=nn (fun hu=>k82 hu p5 p11)
   let p13:=fun hu=>k305 hu p12
   let p14:=nn (fun hu=>k497 p4 p13 hu)
   let p15:=fun hu=>k300 p14 hu
   let p16:=fun hu=>k357 p2 hu
   let p17:=fun hu=>k119 p4 hu
   let p18:=fun hu=>k254 hu p4
   let p19:=nn (fun hu=>k24 p13 p18 hu)
   let p20:=fun hu=>k99 p19 hu
   let p21:=fun hu=>k61 p4 hu
   let p22:=fun hu=>k401 hu p16 p3 p17 p20 a0 p15 p21
   let p23:=fun hu=>k405 hu p16 p17 p3 p22 p5 p9 a0 p15 p21
   let p24:=nn (fun hu=>k386 p7 p23 p9 hu)
   let p25:=fun hu=>k554 hu p24 p4 p9 a0 a1
   let p26:=fun hu=>k69 hu p0
   let p27:=fun hu=>k168 hu p4
   let p28:=nn (fun hu=>k559 p3 p15 a0 p25 p20 hu p26 p27 p17)
   let p29:=fun hu=>k206 p28 hu
   let p30:=fun hu=>k157 p24 hu
   k80 p29 p17 p30
  have k563:c 10 = 1 → c 40 ≠ 2 → c 38 ≠ 0 → c 32 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k149 hu a0
   let p1:=nn (fun hu=>k497 a3 hu p0)
   let p2:=fun hu=>k20 hu a0
   let p3:=nn (fun hu=>k523 p1 p0 p2 hu)
   let p4:=fun hu=>k310 hu p3
   let p5:=nn (fun hu=>k68 a2 hu p4)
   let p6:=fun hu=>k97 p1 hu
   let p7:=nn (fun hu=>k73 p6 hu a1)
   k229 p5 p7
  have k564:c 37 = 0 → c 39 ≠ 1 → c 40 ≠ 2 → c 38 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k421 a0 a2 a3 hu)
   let p1:=fun hu=>k283 hu p0
   let p2:=fun hu=>k366 a0 hu
   let p3:=nn (fun hu=>k72 p2 a1 hu)
   let p4:=fun hu=>k153 hu p3
   k28 a4 p1 p4
  have k565:c 27 ≠ 0 → c 37 ≠ 1 → c 35 ≠ 1 → c 23 ≠ 0 → c 40 ≠ 2 → c 38 ≠ 0 → c 15 ≠ 0 → c 27 ≠ 2 → c 32 = 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k51 a0 hu a7)
   let p1:=fun hu=>k334 hu p0
   let p2:=fun hu=>k195 hu p0
   let p3:=fun hu=>k275 p0 hu
   let p4:=fun hu=>k564 hu p3 a4 a5 a6
   let p5:=nn (fun hu=>k67 p4 a1 hu)
   let p6:=fun hu=>k223 hu p5
   let p7:=nn (fun hu=>k3 hu p2 p6)
   let p8:=fun hu=>k311 p7 hu
   let p9:=fun hu=>k168 hu a8
   let p10:=nn (fun hu=>k4 p8 p9 hu)
   let p11:=fun hu=>k262 p10 hu
   let p12:=nn (fun hu=>k42 hu p1 p11)
   let p13:=fun hu=>k158 p12 hu
   let p14:=fun hu=>k119 a8 hu
   let p15:=nn (fun hu=>k80 p13 p14 hu)
   let p16:=fun hu=>k157 hu p15
   let p17:=fun hu=>k391 hu p13 a0 a2 a3 p16
   let p18:=nn (fun hu=>k29 p17 hu a9)
   let p19:=fun hu=>k210 a8 hu
   let p20:=fun hu=>k476 hu
   let p21:=nn (fun hu=>k90 hu p19 p20)
   let p22:=fun hu=>k145 hu p21
   let p23:=nn (fun hu=>k37 p22 hu p16)
   k270 p18 p23
  have k566:c 27 = 0 → c 35 ≠ 1 → c 17 ≠ 0 → c 23 ≠ 0 → c 19 ≠ 0 → c 0 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k215 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a5)
   let p2:=fun hu=>k355 p1 hu
   let p3:=nn (fun hu=>k44 a3 p2 hu)
   let p4:=fun hu=>k236 p3 hu
   let p5:=nn (fun hu=>k65 hu a1 p4)
   let p6:=fun hu=>k317 hu p5
   let p7:=nn (fun hu=>k29 p6 hu a6)
   let p8:=fun hu=>k270 p7 hu
   let p9:=fun hu=>k241 hu a0
   let p10:=fun hu=>k199 hu p3
   let p11:=nn (fun hu=>k39 p9 hu p10)
   let p12:=fun hu=>k249 hu p11
   let p13:=nn (fun hu=>k32 a2 p12 hu)
   let p14:=fun hu=>k102 p13 hu
   k37 a4 p8 p14
  have k567:c 35 ≠ 1 → c 17 ≠ 0 → c 23 ≠ 0 → c 40 ≠ 2 → c 38 ≠ 0 → c 15 ≠ 0 → c 27 ≠ 2 → c 32 = 1 → c 0 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k210 a7 hu
   let p1:=fun hu=>k476 hu
   let p2:=nn (fun hu=>k90 hu p0 p1)
   let p3:=fun hu=>k145 hu p2
   let p4:=fun hu=>k566 hu a0 a1 a2 p3 a8 a9
   let p5:=nn (fun hu=>k51 p4 hu a6)
   let p6:=fun hu=>k334 hu p5
   let p7:=nn (fun hu=>k565 p4 hu a0 a2 a3 a4 a5 a6 a7 a9)
   let p8:=fun hu=>k288 p7 hu
   let p9:=nn (fun hu=>k73 hu p8 a3)
   let p10:=fun hu=>k171 hu p9
   let p11:=fun hu=>k168 hu a7
   let p12:=nn (fun hu=>k4 p10 p11 hu)
   let p13:=fun hu=>k262 p12 hu
   let p14:=nn (fun hu=>k42 hu p6 p13)
   let p15:=fun hu=>k158 p14 hu
   let p16:=fun hu=>k119 a7 hu
   let p17:=nn (fun hu=>k80 p15 p16 hu)
   let p18:=fun hu=>k157 hu p17
   let p19:=fun hu=>k386 hu a1 a0 p18
   let p20:=nn (fun hu=>k29 p19 hu a9)
   let p21:=nn (fun hu=>k37 p3 hu p18)
   k270 p20 p21
  have k568:c 47 = 2 → c 40 ≠ 2 → c 38 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k307 hu a0
   let p1:=nn (fun hu=>k24 hu a3 p0)
   let p2:=fun hu=>k97 p1 hu
   let p3:=fun hu=>k310 hu a0
   let p4:=nn (fun hu=>k68 a2 hu p3)
   let p5:=fun hu=>k229 p4 hu
   k73 p2 p5 a1
  have k569:c 40 ≠ 2 → c 38 ≠ 0 → c 15 ≠ 0 → c 27 ≠ 2 → c 32 = 1 → c 10 ≠ 2 → c 0 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k119 a4 hu
   let p1:=fun hu=>k563 hu a0 a1 a4
   let p2:=nn (fun hu=>k19 hu p1 a5)
   let p3:=fun hu=>k103 p2 hu
   let p4:=fun hu=>k254 hu a4
   let p5:=fun hu=>k568 hu a0 a1 p4
   let p6:=nn (fun hu=>k82 p3 hu p5)
   let p7:=fun hu=>k337 hu p6
   let p8:=fun hu=>k112 p2 hu
   let p9:=nn (fun hu=>k567 p7 hu p8 a0 a1 a2 a3 a4 a6 a7)
   let p10:=fun hu=>k296 p9 hu
   let p11:=fun hu=>k231 p9 hu
   let p12:=nn (fun hu=>k65 p11 p7 hu)
   let p13:=fun hu=>k236 hu p12
   let p14:=nn (fun hu=>k44 p8 hu p13)
   let p15:=fun hu=>k355 hu p14
   let p16:=nn (fun hu=>k2 hu p15 a6)
   let p17:=fun hu=>k215 p16 hu
   let p18:=nn (fun hu=>k51 p17 hu a3)
   let p19:=fun hu=>k364 hu p18
   let p20:=nn (fun hu=>k47 p10 p19 hu)
   let p21:=fun hu=>k208 p20 hu
   let p22:=nn (fun hu=>k80 hu p0 p21)
   let p23:=fun hu=>k158 hu p22
   let p24:=fun hu=>k334 hu p18
   let p25:=nn (fun hu=>k565 p17 hu p7 p8 a0 a1 a2 a3 a4 a7)
   let p26:=fun hu=>k288 p25 hu
   let p27:=nn (fun hu=>k73 hu p26 a0)
   let p28:=fun hu=>k171 hu p27
   let p29:=fun hu=>k168 hu a4
   let p30:=nn (fun hu=>k4 p28 p29 hu)
   let p31:=fun hu=>k262 p30 hu
   k42 p23 p24 p31
  have k570:c 38 ≠ 0 → c 15 ≠ 0 → c 27 ≠ 2 → c 32 = 1 → c 10 ≠ 2 → c 0 ≠ 2 → c 42 ≠ 2 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k569 hu a0 a1 a2 a3 a4 a5 a7)
   let p1:=fun hu=>k230 hu p0
   let p2:=nn (fun hu=>k68 a0 hu p1)
   let p3:=fun hu=>k239 hu p2
   let p4:=nn (fun hu=>k29 hu p3 a7)
   let p5:=fun hu=>k317 p4 hu
   let p6:=fun hu=>k254 hu a3
   let p7:=fun hu=>k99 hu p0
   let p8:=nn (fun hu=>k24 hu p6 p7)
   let p9:=fun hu=>k305 p8 hu
   let p10:=fun hu=>k309 p2 hu
   let p11:=nn (fun hu=>k82 p9 p10 hu)
   let p12:=fun hu=>k338 hu p11
   let p13:=nn (fun hu=>k65 p5 hu p12)
   let p14:=fun hu=>k232 hu p13
   let p15:=fun hu=>k119 a3 hu
   let p16:=fun hu=>k168 hu a3
   let p17:=fun hu=>k74 hu p0
   let p18:=fun hu=>k327 hu p2
   let p19:=fun hu=>k381 hu p16 p17 p1 a1 p18
   let p20:=nn (fun hu=>k75 hu p19 a6)
   let p21:=fun hu=>k290 hu p20
   let p22:=nn (fun hu=>k382 p0 hu p21 p16 a1 p18)
   let p23:=fun hu=>k160 p22 hu
   let p24:=nn (fun hu=>k80 hu p15 p23)
   let p25:=fun hu=>k206 hu p24
   let p26:=nn (fun hu=>k51 p21 hu a2)
   let p27:=fun hu=>k364 hu p26
   let p28:=nn (fun hu=>k47 p25 p27 hu)
   let p29:=fun hu=>k298 hu p28
   let p30:=nn (fun hu=>k32 hu p14 p29)
   let p31:=fun hu=>k242 hu p26
   let p32:=fun hu=>k216 hu p26
   let p33:=nn (fun hu=>k2 hu p32 a5)
   let p34:=fun hu=>k354 p33 hu
   let p35:=fun hu=>k235 hu p13
   let p36:=nn (fun hu=>k44 p34 p35 hu)
   let p37:=fun hu=>k199 hu p36
   let p38:=nn (fun hu=>k39 hu p31 p37)
   k248 p30 p38
  have k571:c 18 = 1 → c 39 ≠ 1 → c 15 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k358 a0 hu
   let p1:=nn (fun hu=>k67 hu p0 a3)
   let p2:=fun hu=>k366 p1 hu
   let p3:=fun hu=>k283 hu a0
   let p4:=nn (fun hu=>k28 a2 p3 hu)
   let p5:=fun hu=>k153 p4 hu
   k72 p2 a1 p5
  have k572:c 27 = 1 → c 15 ≠ 0 → c 47 = 2 → c 14 ≠ 0 → c 6 ≠ 0 → c 22 ≠ 0 → c 46 ≠ 1 → c 37 ≠ 2 → c 38 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k334 hu a0
   let p1:=nn (fun hu=>k42 a5 p0 hu)
   let p2:=fun hu=>k160 p1 hu
   let p3:=nn (fun hu=>k80 hu a6 p2)
   let p4:=fun hu=>k364 hu a0
   let p5:=fun hu=>k238 hu a8
   let p6:=fun hu=>k326 hu a8
   let p7:=fun hu=>k275 a0 hu
   let p8:=fun hu=>k571 hu p7 a1 a7
   let p9:=nn (fun hu=>k35 p6 p8 hu)
   let p10:=fun hu=>k353 hu p9
   let p11:=nn (fun hu=>k26 a3 hu p10)
   let p12:=fun hu=>k192 p11 hu
   let p13:=nn (fun hu=>k29 p5 p12 hu)
   let p14:=fun hu=>k271 p13 hu
   let p15:=nn (fun hu=>k416 p3 hu p4 p14)
   let p16:=fun hu=>k231 p15 hu
   let p17:=fun hu=>k338 hu a2
   let p18:=nn (fun hu=>k65 p16 hu p17)
   let p19:=fun hu=>k235 hu p18
   let p20:=fun hu=>k248 p15 hu
   let p21:=fun hu=>k242 hu a0
   let p22:=nn (fun hu=>k39 p20 p21 hu)
   let p23:=fun hu=>k199 p22 hu
   let p24:=nn (fun hu=>k44 hu p19 p23)
   let p25:=fun hu=>k112 hu p24
   let p26:=fun hu=>k105 hu a2
   let p27:=nn (fun hu=>k19 p25 hu p26)
   let p28:=fun hu=>k258 p27 hu
   let p29:=fun hu=>k354 hu p24
   let p30:=fun hu=>k216 hu a0
   let p31:=nn (fun hu=>k2 p29 p30 hu)
   let p32:=fun hu=>k190 p31 hu
   let p33:=nn (fun hu=>k85 hu p28 p32)
   let p34:=fun hu=>k106 hu p33
   let p35:=fun hu=>k284 hu p9
   let p36:=nn (fun hu=>k28 a1 hu p35)
   let p37:=fun hu=>k303 p36 hu
   let p38:=fun hu=>k149 hu p27
   let p39:=nn (fun hu=>k15 a4 p38 hu)
   let p40:=fun hu=>k301 p39 hu
   k58 p34 p37 p40
  have k573:c 27 ≠ 0 → c 27 ≠ 1 → c 15 ≠ 0 → c 35 ≠ 2 → c 32 = 1 → c 38 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k119 a4 hu
   let p1:=fun hu=>k210 a4 hu
   let p2:=fun hu=>k476 hu
   let p3:=nn (fun hu=>k90 hu p1 p2)
   let p4:=fun hu=>k145 hu p3
   let p5:=fun hu=>k238 hu a5
   let p6:=fun hu=>k345 hu p3
   let p7:=nn (fun hu=>k51 a0 a1 hu)
   let p8:=fun hu=>k335 hu p7
   let p9:=fun hu=>k168 hu a4
   let p10:=fun hu=>k228 a5 hu
   let p11:=fun hu=>k70 a5 hu
   let p12:=nn (fun hu=>k383 p8 a0 p9 p10 p11 a2 hu)
   let p13:=fun hu=>k352 hu p12
   let p14:=nn (fun hu=>k26 p6 p13 hu)
   let p15:=fun hu=>k193 p14 hu
   let p16:=nn (fun hu=>k29 p5 hu p15)
   let p17:=fun hu=>k270 p16 hu
   let p18:=nn (fun hu=>k37 p4 p17 hu)
   let p19:=fun hu=>k157 p18 hu
   let p20:=nn (fun hu=>k80 hu p0 p19)
   let p21:=fun hu=>k206 hu p20
   let p22:=fun hu=>k318 p16 hu
   let p23:=nn (fun hu=>k65 hu p22 a3)
   let p24:=fun hu=>k231 hu p23
   let p25:=fun hu=>k102 hu p18
   let p26:=nn (fun hu=>k32 p24 hu p25)
   let p27:=fun hu=>k297 p26 hu
   let p28:=fun hu=>k365 hu p7
   k47 p21 p27 p28
  have k574:c 16 ≠ 2 → c 27 = 2 → c 47 = 1 → c 32 ≠ 1 → c 38 = 0 → c 31 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k104 hu a2
   let p1:=nn (fun hu=>k553 a3 hu a6 a0 a5)
   let p2:=fun hu=>k259 hu p1
   let p3:=nn (fun hu=>k19 hu p0 p2)
   let p4:=fun hu=>k112 p3 hu
   let p5:=fun hu=>k148 hu p3
   let p6:=fun hu=>k238 hu a4
   let p7:=nn (fun hu=>k29 p6 hu a0)
   let p8:=fun hu=>k270 p7 hu
   let p9:=fun hu=>k337 hu a2
   let p10:=nn (fun hu=>k551 a4 hu a1 p5 p8 a3 p9 a6)
   let p11:=fun hu=>k248 p10 hu
   let p12:=fun hu=>k243 hu a1
   let p13:=nn (fun hu=>k39 p11 hu p12)
   let p14:=fun hu=>k198 p13 hu
   let p15:=fun hu=>k231 p10 hu
   let p16:=nn (fun hu=>k65 p15 p9 hu)
   let p17:=fun hu=>k236 hu p16
   k44 p4 p14 p17
  have k575:c 27 = 2 → c 47 = 1 → c 32 ≠ 1 → c 38 = 0 → c 31 ≠ 2 → c 14 ≠ 1 → c 38 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k337 hu a1
   let p1:=nn (fun hu=>k574 hu a0 a1 a2 a3 a4 a7)
   let p2:=fun hu=>k319 p1 hu
   let p3:=nn (fun hu=>k65 hu p0 p2)
   let p4:=fun hu=>k231 hu p3
   let p5:=fun hu=>k193 hu p1
   let p6:=nn (fun hu=>k26 hu a5 p5)
   let p7:=fun hu=>k345 p6 hu
   let p8:=fun hu=>k476 hu
   let p9:=nn (fun hu=>k90 p7 hu p8)
   let p10:=fun hu=>k146 hu p9
   let p11:=nn (fun hu=>k551 a3 p4 a0 hu p10 a2 p0 a7)
   let p12:=fun hu=>k148 p11 hu
   let p13:=fun hu=>k104 hu a1
   let p14:=nn (fun hu=>k552 p10 a6 a4 a7 a2 p0 hu)
   let p15:=fun hu=>k259 hu p14
   k19 p12 p13 p15
  have k576:c 49 = 2 → c 16 = 2 → c 27 = 0 → c 47 = 1 → c 32 ≠ 1 → c 38 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k363 hu a2
   let p1:=fun hu=>k337 hu a3
   let p2:=fun hu=>k319 a1 hu
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k231 hu p3
   let p5:=fun hu=>k241 hu a2
   let p6:=fun hu=>k104 hu a3
   let p7:=fun hu=>k259 hu a0
   let p8:=nn (fun hu=>k19 hu p6 p7)
   let p9:=fun hu=>k112 p8 hu
   let p10:=fun hu=>k215 hu a2
   let p11:=fun hu=>k190 hu a0
   let p12:=nn (fun hu=>k2 p10 hu p11)
   let p13:=fun hu=>k355 p12 hu
   let p14:=nn (fun hu=>k44 p9 p13 hu)
   let p15:=fun hu=>k199 hu p14
   let p16:=nn (fun hu=>k39 p5 hu p15)
   let p17:=fun hu=>k249 hu p16
   let p18:=nn (fun hu=>k32 p4 p17 hu)
   let p19:=fun hu=>k298 p18 hu
   let p20:=nn (fun hu=>k47 p0 hu p19)
   let p21:=fun hu=>k134 hu a0
   let p22:=fun hu=>k388 a2 p1 a5 p9 a6 p11 p21 hu
   let p23:=fun hu=>k193 hu a1
   let p24:=nn (fun hu=>k26 hu p22 p23)
   let p25:=fun hu=>k345 p24 hu
   let p26:=fun hu=>k476 hu
   let p27:=nn (fun hu=>k90 p25 hu p26)
   let p28:=fun hu=>k146 hu p27
   let p29:=fun hu=>k271 a1 hu
   let p30:=nn (fun hu=>k37 hu p28 p29)
   let p31:=fun hu=>k155 p30 hu
   let p32:=fun hu=>k306 hu a3
   let p33:=fun hu=>k148 hu p8
   let p34:=nn (fun hu=>k521 hu p32 p33 a4)
   let p35:=fun hu=>k253 p34 hu
   let p36:=nn (fun hu=>k60 p35 a4 hu)
   let p37:=fun hu=>k120 p36 hu
   let p38:=nn (fun hu=>k80 p31 hu p37)
   k207 p20 p38
  have k577:c 51 = 2 → c 5 ≠ 2 → c 54 = 2 → c 45 ≠ 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k325 hu a2
   let p1:=nn (fun hu=>k456 a0 a3 hu p0)
   let p2:=fun hu=>k370 hu
   let p3:=fun hu=>k380 a1 a0 hu a2 a4
   let p4:=nn (fun hu=>k88 p2 hu p3)
   k130 p1 p4
  have k578:c 4 = 2 → c 51 ≠ 2 → c 14 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=fun hu=>k370 hu
   let p2:=fun hu=>k375 hu
   let p3:=nn (fun hu=>k467 a2 hu)
   let p4:=fun hu=>k265 hu p3
   let p5:=nn (fun hu=>k55 hu p2 p4)
   let p6:=fun hu=>k127 p5 hu
   let p7:=fun hu=>k186 a0 hu
   let p8:=nn (fun hu=>k64 p6 hu p7)
   let p9:=fun hu=>k321 hu p8
   let p10:=fun hu=>k139 hu p3
   let p11:=nn (fun hu=>k22 hu p9 p10)
   let p12:=fun hu=>k225 hu p11
   let p13:=nn (fun hu=>k17 p12 hu p0)
   let p14:=fun hu=>k329 p13 hu
   let p15:=nn (fun hu=>k88 p1 p14 hu)
   let p16:=fun hu=>k131 hu p15
   let p17:=nn (fun hu=>k445 a2 a1 hu p0 p16 p3)
   let p18:=fun hu=>k373 hu
   let p19:=fun hu=>k244 hu p15
   let p20:=nn (fun hu=>k56 hu p18 p19)
   k121 p17 p20
  have k579:c 52 = 2 → c 51 ≠ 2 → c 14 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k244 hu a0
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k330 hu a0
   let p5:=fun hu=>k131 hu a0
   let p6:=nn (fun hu=>k467 a2 hu)
   k445 a2 a1 p3 p4 p5 p6
  have k580:c 51 ≠ 2 → c 14 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k161 a1 hu
   let p1:=fun hu=>k370 hu
   let p2:=fun hu=>k579 hu a0 a1
   let p3:=nn (fun hu=>k88 p1 hu p2)
   let p4:=fun hu=>k329 hu p3
   let p5:=fun hu=>k375 hu
   let p6:=nn (fun hu=>k467 a1 hu)
   let p7:=fun hu=>k265 hu p6
   let p8:=nn (fun hu=>k55 hu p5 p7)
   let p9:=fun hu=>k127 p8 hu
   let p10:=fun hu=>k139 hu p6
   let p11:=nn (fun hu=>k453 hu p0 p4 p9 p10)
   let p12:=fun hu=>k278 p11 hu
   let p13:=nn (fun hu=>k87 hu p12 a0)
   let p14:=fun hu=>k272 hu p13
   let p15:=fun hu=>k372 hu
   let p16:=fun hu=>k578 hu a0 a1
   let p17:=fun hu=>k455 hu p16 p9
   let p18:=fun hu=>k219 hu p11
   let p19:=nn (fun hu=>k18 p17 p18 hu)
   let p20:=fun hu=>k177 hu p19
   k8 p14 p15 p20
  have k581:c 14 = 0 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k580 hu a0)
   let p1:=fun hu=>k360 a0 hu
   let p2:=nn (fun hu=>k467 a0 hu)
   let p3:=fun hu=>k325 hu p2
   let p4:=nn (fun hu=>k456 p0 p1 hu p3)
   let p5:=fun hu=>k116 hu p4
   let p6:=fun hu=>k139 hu p2
   let p7:=nn (fun hu=>k22 hu p5 p6)
   let p8:=fun hu=>k225 hu p7
   let p9:=nn (fun hu=>k577 p0 hu p2 p1 a1)
   let p10:=fun hu=>k183 hu p9
   let p11:=fun hu=>k14 hu p9
   let p12:=fun hu=>k466 hu p10 p11
   let p13:=fun hu=>k370 hu
   let p14:=fun hu=>k130 p4 hu
   let p15:=nn (fun hu=>k88 p13 p14 hu)
   let p16:=fun hu=>k330 hu p15
   k17 p8 p12 p16
  have k582:c 27 = 0 → c 20 ≠ 2 → c 47 = 1 → c 32 ≠ 1 → c 38 ≠ 1 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k337 hu a2
   let p1:=fun hu=>k319 a6 hu
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k234 hu p2
   let p4:=fun hu=>k241 hu a0
   let p5:=nn (fun hu=>k39 p4 hu a1)
   let p6:=fun hu=>k198 p5 hu
   let p7:=fun hu=>k215 hu a0
   let p8:=fun hu=>k104 hu a2
   let p9:=fun hu=>k576 hu a6 a0 a2 a3 a4 a5
   let p10:=fun hu=>k398 hu p7 p8 p9
   k44 p3 p6 p10
  have k583:c 47 = 1 → c 46 = 0 → c 32 ≠ 1 → c 38 ≠ 1 → c 15 ≠ 0 → c 17 ≠ 1 → c 16 = 2 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k81 a1 hu
   let p1:=fun hu=>k337 hu a0
   let p2:=fun hu=>k319 a6 hu
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k231 hu p3
   let p5:=nn (fun hu=>k32 p4 a5 hu)
   let p6:=fun hu=>k250 p5 hu
   let p7:=fun hu=>k582 hu p6 a0 a2 a3 a4 a6
   let p8:=fun hu=>k271 a6 hu
   let p9:=nn (fun hu=>k416 a1 p4 hu p8)
   let p10:=fun hu=>k364 p9 hu
   let p11:=nn (fun hu=>k51 p7 p10 hu)
   let p12:=fun hu=>k335 hu p11
   let p13:=fun hu=>k155 hu a1
   let p14:=nn (fun hu=>k488 p0 a2 hu p12 p13)
   let p15:=fun hu=>k240 a6 hu
   let p16:=nn (fun hu=>k68 hu a3 p15)
   let p17:=fun hu=>k228 p16 hu
   let p18:=nn (fun hu=>k383 p12 p7 hu p17 p15 a4 a7)
   k5 p14 p18
  have k584:c 10 = 1 → c 49 ≠ 2 → c 31 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=nn (fun hu=>k85 hu p0 a1)
   let p2:=fun hu=>k106 hu p1
   let p3:=fun hu=>k149 hu a0
   let p4:=nn (fun hu=>k15 a3 p3 hu)
   let p5:=fun hu=>k301 p4 hu
   k58 p2 a2 p5
  have k585:c 23 = 1 → c 20 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k193 hu a2
   let p1:=fun hu=>k581 hu p0
   let p2:=nn (fun hu=>k26 p1 hu p0)
   let p3:=fun hu=>k346 p2 hu
   let p4:=fun hu=>k476 hu
   let p5:=nn (fun hu=>k90 hu p3 p4)
   let p6:=fun hu=>k145 hu p5
   let p7:=fun hu=>k235 a0 hu
   let p8:=fun hu=>k319 a2 hu
   let p9:=nn (fun hu=>k65 hu p7 p8)
   let p10:=fun hu=>k231 hu p9
   let p11:=fun hu=>k198 hu a0
   let p12:=nn (fun hu=>k39 a1 p11 hu)
   let p13:=fun hu=>k250 hu p12
   let p14:=nn (fun hu=>k32 p10 hu p13)
   let p15:=fun hu=>k101 p14 hu
   let p16:=fun hu=>k271 a2 hu
   k37 p6 p15 p16
  have k586:c 27 = 0 → c 10 ≠ 2 → c 15 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=fun hu=>k343 a2 hu
   let p2:=nn (fun hu=>k75 p0 p1 hu)
   let p3:=fun hu=>k134 p2 hu
   let p4:=fun hu=>k303 a2 hu
   let p5:=fun hu=>k193 hu a3
   let p6:=fun hu=>k581 hu p5
   let p7:=nn (fun hu=>k26 p6 hu p5)
   let p8:=fun hu=>k346 p7 hu
   let p9:=fun hu=>k468 p4 hu
   let p10:=nn (fun hu=>k90 hu p8 p9)
   let p11:=fun hu=>k203 hu p10
   let p12:=fun hu=>k584 hu p3 p4 p11
   let p13:=nn (fun hu=>k19 hu p12 a1)
   let p14:=fun hu=>k112 p13 hu
   let p15:=fun hu=>k241 hu a0
   let p16:=fun hu=>k585 hu p15 a3
   let p17:=fun hu=>k215 hu a0
   let p18:=fun hu=>k398 hu p17 p12 p3
   k44 p14 p16 p18
  have k587:c 27 ≠ 1 → c 27 ≠ 0 → c 38 = 0 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k319 a4 hu
   let p1:=fun hu=>k573 a1 a0 a3 p0 hu a2
   let p2:=nn (fun hu=>k51 a1 a0 hu)
   let p3:=fun hu=>k335 hu p2
   let p4:=fun hu=>k228 a2 hu
   let p5:=fun hu=>k70 a2 hu
   let p6:=fun hu=>k193 hu a4
   let p7:=fun hu=>k581 hu p6
   let p8:=nn (fun hu=>k26 p7 hu p6)
   let p9:=fun hu=>k352 p8 hu
   let p10:=nn (fun hu=>k383 p3 a1 hu p4 p5 a3 p9)
   let p11:=fun hu=>k5 hu p10
   let p12:=fun hu=>k346 p8 hu
   let p13:=fun hu=>k476 hu
   let p14:=nn (fun hu=>k90 hu p12 p13)
   let p15:=fun hu=>k145 hu p14
   let p16:=nn (fun hu=>k488 hu p1 p11 p3 p15)
   let p17:=fun hu=>k365 hu p2
   let p18:=nn (fun hu=>k489 p16 p17 p15 hu)
   let p19:=fun hu=>k271 a4 hu
   let p20:=nn (fun hu=>k37 p15 hu p19)
   k101 p18 p20
  have k588:c 47 = 2 → c 38 = 0 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k105 hu a0
   let p1:=fun hu=>k326 hu a1
   let p2:=fun hu=>k193 hu a3
   let p3:=fun hu=>k581 hu p2
   let p4:=nn (fun hu=>k26 p3 hu p2)
   let p5:=fun hu=>k352 p4 hu
   let p6:=nn (fun hu=>k35 p1 p5 hu)
   let p7:=fun hu=>k284 hu p6
   let p8:=nn (fun hu=>k28 a2 hu p7)
   let p9:=fun hu=>k586 hu p0 p8 a3
   let p10:=nn (fun hu=>k587 hu p9 a1 a2 a3)
   let p11:=fun hu=>k346 p4 hu
   let p12:=fun hu=>k476 hu
   let p13:=nn (fun hu=>k90 hu p11 p12)
   let p14:=fun hu=>k203 hu p13
   let p15:=fun hu=>k145 hu p13
   let p16:=fun hu=>k271 a3 hu
   let p17:=nn (fun hu=>k37 p15 hu p16)
   let p18:=fun hu=>k156 p17 hu
   let p19:=fun hu=>k359 p6 hu
   let p20:=nn (fun hu=>k572 p10 a2 a0 p3 p14 hu p18 p19 a1)
   let p21:=fun hu=>k43 p20 hu
   let p22:=fun hu=>k228 a1 hu
   let p23:=fun hu=>k70 a1 hu
   let p24:=nn (fun hu=>k383 p21 p9 hu p22 p23 a2 p5)
   let p25:=fun hu=>k260 hu p20
   let p26:=nn (fun hu=>k488 p18 hu p25 p21 p15)
   k168 p24 p26
  have k589:c 32 ≠ 1 → c 38 = 0 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k308 a1 hu
   let p1:=fun hu=>k588 hu a1 a2 a3
   let p2:=nn (fun hu=>k82 p0 hu p1)
   let p3:=fun hu=>k69 a1 hu
   let p4:=fun hu=>k193 hu a3
   let p5:=fun hu=>k581 hu p4
   let p6:=nn (fun hu=>k26 p5 hu p4)
   let p7:=fun hu=>k346 p6 hu
   let p8:=fun hu=>k476 hu
   let p9:=nn (fun hu=>k90 hu p7 p8)
   let p10:=fun hu=>k145 hu p9
   let p11:=fun hu=>k271 a3 hu
   let p12:=nn (fun hu=>k37 p10 hu p11)
   let p13:=fun hu=>k101 hu p12
   let p14:=fun hu=>k352 p6 hu
   let p15:=fun hu=>k583 p2 hu a0 p3 a2 p13 a3 p14
   let p16:=fun hu=>k156 p12 hu
   let p17:=fun hu=>k209 hu p9
   let p18:=nn (fun hu=>k60 p17 a0 hu)
   let p19:=fun hu=>k120 p18 hu
   k80 p15 p16 p19
  have k590:c 38 = 0 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k308 a0 hu
   let p1:=fun hu=>k588 hu a0 a1 a2
   let p2:=nn (fun hu=>k82 p0 hu p1)
   let p3:=fun hu=>k337 hu p2
   let p4:=fun hu=>k319 a2 hu
   let p5:=nn (fun hu=>k65 hu p3 p4)
   let p6:=fun hu=>k234 hu p5
   let p7:=nn (fun hu=>k589 hu a0 a1 a2)
   let p8:=fun hu=>k193 hu a2
   let p9:=fun hu=>k581 hu p8
   let p10:=nn (fun hu=>k26 p9 hu p8)
   let p11:=fun hu=>k271 a2 hu
   let p12:=fun hu=>k387 hu p7 p2 a1 p10 p11
   let p13:=nn (fun hu=>k573 hu p12 a1 p4 p7 a0)
   let p14:=fun hu=>k241 hu p13
   let p15:=fun hu=>k585 hu p14 a2
   let p16:=nn (fun hu=>k44 p6 p15 hu)
   let p17:=fun hu=>k215 hu p13
   let p18:=fun hu=>k104 hu p2
   let p19:=fun hu=>k290 p13 hu
   let p20:=fun hu=>k168 hu p7
   let p21:=fun hu=>k228 a0 hu
   let p22:=fun hu=>k70 a0 hu
   let p23:=fun hu=>k352 p10 hu
   let p24:=fun hu=>k381 hu p20 p21 p22 a1 p23
   let p25:=nn (fun hu=>k75 p19 p24 hu)
   let p26:=fun hu=>k134 p25 hu
   k398 p16 p17 p18 p26
  have k591:c 10 ≠ 2 → c 32 = 1 → c 27 = 0 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k590 hu a3 a4
   let p1:=fun hu=>k240 a4 hu
   let p2:=nn (fun hu=>k68 p0 hu p1)
   let p3:=fun hu=>k327 hu p2
   let p4:=fun hu=>k290 a2 hu
   let p5:=fun hu=>k586 a2 a0 hu a4
   let p6:=fun hu=>k210 a1 hu
   let p7:=fun hu=>k476 hu
   let p8:=nn (fun hu=>k90 hu p6 p7)
   let p9:=fun hu=>k145 hu p8
   let p10:=fun hu=>k309 p2 hu
   let p11:=fun hu=>k271 a4 hu
   let p12:=nn (fun hu=>k37 p9 hu p11)
   let p13:=fun hu=>k101 hu p12
   let p14:=nn (fun hu=>k28 a3 p5 hu)
   let p15:=fun hu=>k284 p14 hu
   let p16:=nn (fun hu=>k496 p3 p4 p5 hu p9 p10 p13 p15)
   let p17:=fun hu=>k149 p16 hu
   let p18:=nn (fun hu=>k19 hu p17 a0)
   let p19:=fun hu=>k168 hu a1
   let p20:=fun hu=>k344 p14 hu
   let p21:=nn (fun hu=>k75 p4 hu p20)
   let p22:=fun hu=>k494 hu p19 p21 a3 p3 p10
   let p23:=fun hu=>k254 hu a1
   let p24:=nn (fun hu=>k24 p22 p23 hu)
   let p25:=fun hu=>k307 p24 hu
   let p26:=nn (fun hu=>k82 hu p10 p25)
   k103 p18 p26
  have k592:c 32 = 1 → c 27 = 0 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=fun hu=>k215 hu a1
   let p2:=fun hu=>k590 hu a2 a3
   let p3:=fun hu=>k240 a3 hu
   let p4:=nn (fun hu=>k68 p2 hu p3)
   let p5:=fun hu=>k309 p4 hu
   let p6:=fun hu=>k241 hu a1
   let p7:=fun hu=>k585 hu p6 a3
   let p8:=nn (fun hu=>k591 hu a0 a1 a2 a3)
   let p9:=fun hu=>k259 p8 hu
   let p10:=fun hu=>k150 hu p8
   let p11:=fun hu=>k429 hu p1 p5 p7 p9 p10
   let p12:=fun hu=>k254 hu a0
   let p13:=nn (fun hu=>k24 p11 p12 hu)
   let p14:=fun hu=>k99 p13 hu
   let p15:=nn (fun hu=>k497 a0 p11 hu)
   let p16:=fun hu=>k300 p15 hu
   let p17:=fun hu=>k61 a0 hu
   let p18:=nn (fun hu=>k401 a1 hu a2 p0 p14 p9 p16 p17)
   let p19:=fun hu=>k327 hu p4
   k421 p18 p14 p2 p19
  have k593:c 10 = 2 → c 32 ≠ 1 → c 23 ≠ 1 → c 27 ≠ 2 → c 47 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=nn (fun hu=>k82 hu a4 p0)
   let p2:=fun hu=>k21 hu a0
   let p3:=nn (fun hu=>k520 p1 hu p2 a1)
   let p4:=fun hu=>k193 hu a5
   let p5:=fun hu=>k581 hu p4
   let p6:=nn (fun hu=>k26 p5 hu p4)
   let p7:=fun hu=>k346 p6 hu
   let p8:=fun hu=>k476 hu
   let p9:=nn (fun hu=>k90 hu p7 p8)
   k203 p3 p9
  have k594:c 27 = 0 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k590 hu a1 a2
   let p1:=fun hu=>k240 a2 hu
   let p2:=nn (fun hu=>k68 p0 hu p1)
   let p3:=fun hu=>k327 hu p2
   let p4:=fun hu=>k592 hu a0 a1 a2
   let p5:=fun hu=>k241 hu a0
   let p6:=fun hu=>k585 hu p5 a2
   let p7:=fun hu=>k53 a0 hu
   let p8:=fun hu=>k309 p2 hu
   let p9:=fun hu=>k593 hu p4 p6 p7 p8 a2
   let p10:=fun hu=>k586 a0 p9 hu a2
   let p11:=nn (fun hu=>k28 a1 p10 hu)
   let p12:=fun hu=>k284 p11 hu
   let p13:=nn (fun hu=>k35 hu p3 p12)
   let p14:=fun hu=>k357 p13 hu
   let p15:=fun hu=>k274 a0 hu
   let p16:=fun hu=>k153 p11 hu
   let p17:=nn (fun hu=>k72 p15 hu p16)
   let p18:=fun hu=>k367 hu p17
   let p19:=fun hu=>k193 hu a2
   let p20:=fun hu=>k581 hu p19
   let p21:=nn (fun hu=>k26 p20 hu p19)
   let p22:=fun hu=>k346 p21 hu
   let p23:=fun hu=>k476 hu
   let p24:=nn (fun hu=>k90 hu p22 p23)
   let p25:=fun hu=>k209 hu p24
   let p26:=nn (fun hu=>k60 p25 p4 hu)
   let p27:=fun hu=>k169 hu p26
   let p28:=fun hu=>k541 hu a0 p27 p10 p12
   let p29:=fun hu=>k229 p2 hu
   let p30:=nn (fun hu=>k73 p28 p29 hu)
   let p31:=fun hu=>k289 hu p30
   k67 p14 p18 p31
  have k595:c 27 = 1 → c 23 ≠ 1 → c 10 ≠ 2 → c 46 = 0 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k364 hu a0
   let p1:=fun hu=>k271 a5 hu
   let p2:=nn (fun hu=>k416 a3 hu p0 p1)
   let p3:=fun hu=>k248 p2 hu
   let p4:=fun hu=>k242 hu a0
   let p5:=nn (fun hu=>k39 p3 p4 hu)
   let p6:=fun hu=>k199 p5 hu
   let p7:=nn (fun hu=>k44 hu a1 p6)
   let p8:=fun hu=>k112 hu p7
   let p9:=nn (fun hu=>k19 p8 hu a2)
   let p10:=fun hu=>k354 hu p7
   let p11:=fun hu=>k216 hu a0
   let p12:=nn (fun hu=>k2 p10 p11 hu)
   let p13:=fun hu=>k190 p12 hu
   let p14:=fun hu=>k155 hu a3
   let p15:=nn (fun hu=>k37 p14 hu p1)
   let p16:=fun hu=>k146 p15 hu
   let p17:=fun hu=>k476 hu
   let p18:=nn (fun hu=>k90 hu p16 p17)
   let p19:=fun hu=>k203 hu p18
   let p20:=nn (fun hu=>k584 p9 p13 hu p19)
   let p21:=fun hu=>k303 hu p20
   let p22:=nn (fun hu=>k28 a4 p21 hu)
   let p23:=fun hu=>k258 p9 hu
   let p24:=nn (fun hu=>k85 hu p23 p13)
   let p25:=fun hu=>k132 hu p24
   let p26:=nn (fun hu=>k501 a0 hu p25 p21)
   k153 p22 p26
  have k596:c 22 ≠ 2 → c 32 ≠ 1 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k594 hu a2 a3
   let p1:=fun hu=>k193 hu a3
   let p2:=fun hu=>k581 hu p1
   let p3:=nn (fun hu=>k26 p2 hu p1)
   let p4:=fun hu=>k346 p3 hu
   let p5:=fun hu=>k476 hu
   let p6:=nn (fun hu=>k90 hu p4 p5)
   let p7:=fun hu=>k145 hu p6
   let p8:=fun hu=>k271 a3 hu
   let p9:=nn (fun hu=>k37 p7 hu p8)
   let p10:=fun hu=>k156 p9 hu
   let p11:=nn (fun hu=>k488 p10 a1 hu a0 p7)
   let p12:=fun hu=>k5 p11 hu
   let p13:=fun hu=>k171 p11 hu
   let p14:=fun hu=>k240 a3 hu
   let p15:=fun hu=>k590 hu a2 a3
   let p16:=nn (fun hu=>k68 p15 hu p14)
   let p17:=fun hu=>k327 hu p16
   k383 a0 p0 p12 p13 p14 a2 p17
  have k597:c 32 ≠ 1 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k594 hu a1 a2
   let p1:=nn (fun hu=>k596 hu a0 a1 a2)
   let p2:=fun hu=>k335 p1 hu
   let p3:=nn (fun hu=>k51 p0 hu p2)
   let p4:=fun hu=>k193 hu a2
   let p5:=fun hu=>k581 hu p4
   let p6:=nn (fun hu=>k26 p5 hu p4)
   let p7:=fun hu=>k346 p6 hu
   let p8:=fun hu=>k476 hu
   let p9:=nn (fun hu=>k90 hu p7 p8)
   let p10:=fun hu=>k145 hu p9
   let p11:=fun hu=>k271 a2 hu
   let p12:=nn (fun hu=>k37 p10 hu p11)
   let p13:=fun hu=>k156 p12 hu
   let p14:=fun hu=>k160 p1 hu
   let p15:=nn (fun hu=>k80 hu p13 p14)
   let p16:=fun hu=>k364 hu p3
   let p17:=nn (fun hu=>k416 p15 hu p16 p11)
   let p18:=fun hu=>k248 p17 hu
   let p19:=fun hu=>k585 hu p18 a2
   let p20:=fun hu=>k590 hu a1 a2
   let p21:=fun hu=>k240 a2 hu
   let p22:=nn (fun hu=>k68 p20 hu p21)
   let p23:=fun hu=>k309 p22 hu
   let p24:=fun hu=>k593 hu a0 p19 p2 p23 a2
   k595 p3 p19 p24 p15 a1 a2
  have k598:c 46 = 0 → c 27 = 1 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k597 hu a2 a3)
   let p1:=fun hu=>k52 hu a1
   let p2:=fun hu=>k364 hu a1
   let p3:=fun hu=>k271 a3 hu
   let p4:=nn (fun hu=>k416 a0 hu p2 p3)
   let p5:=fun hu=>k248 p4 hu
   let p6:=fun hu=>k585 hu p5 a3
   let p7:=nn (fun hu=>k595 a1 p6 hu a0 a2 a3)
   let p8:=fun hu=>k21 hu p7
   let p9:=fun hu=>k590 hu a2 a3
   let p10:=fun hu=>k240 a3 hu
   let p11:=nn (fun hu=>k68 p9 hu p10)
   let p12:=fun hu=>k309 p11 hu
   let p13:=fun hu=>k33 p4 hu
   let p14:=fun hu=>k259 p7 hu
   k511 a1 p0 p1 p8 a2 p9 p12 p6 p13 p14
  have k599:c 27 = 1 → c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k590 hu a1 a2
   let p1:=fun hu=>k240 a2 hu
   let p2:=nn (fun hu=>k68 p0 hu p1)
   let p3:=fun hu=>k309 p2 hu
   let p4:=fun hu=>k598 hu a0 a1 a2
   let p5:=nn (fun hu=>k597 hu a1 a2)
   let p6:=fun hu=>k119 p5 hu
   let p7:=nn (fun hu=>k80 p4 p6 hu)
   let p8:=fun hu=>k160 hu p7
   let p9:=fun hu=>k52 hu a0
   let p10:=fun hu=>k168 hu p5
   let p11:=fun hu=>k327 hu p2
   let p12:=fun hu=>k382 hu p8 p9 p10 a1 p11
   let p13:=fun hu=>k254 hu p5
   let p14:=fun hu=>k568 hu p12 p0 p13
   let p15:=nn (fun hu=>k82 hu p3 p14)
   let p16:=fun hu=>k103 hu p15
   let p17:=fun hu=>k364 hu a0
   let p18:=fun hu=>k208 hu p7
   let p19:=nn (fun hu=>k47 hu p17 p18)
   let p20:=fun hu=>k296 hu p19
   let p21:=fun hu=>k210 p5 hu
   let p22:=fun hu=>k476 hu
   let p23:=nn (fun hu=>k90 hu p21 p22)
   let p24:=fun hu=>k145 hu p23
   let p25:=fun hu=>k271 a2 hu
   let p26:=nn (fun hu=>k37 p24 hu p25)
   let p27:=fun hu=>k101 hu p26
   let p28:=nn (fun hu=>k32 p20 p27 hu)
   let p29:=fun hu=>k250 p28 hu
   let p30:=fun hu=>k336 hu p15
   let p31:=fun hu=>k319 a2 hu
   let p32:=nn (fun hu=>k65 p30 hu p31)
   let p33:=fun hu=>k235 hu p32
   let p34:=fun hu=>k563 hu p12 p0 p5
   let p35:=nn (fun hu=>k19 p16 p34 hu)
   let p36:=fun hu=>k259 p35 hu
   k432 a0 p16 p29 p33 p36
  have k600:c 15 ≠ 0 → c 16 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k594 hu a0 a1
   let p1:=fun hu=>k599 hu a0 a1
   let p2:=nn (fun hu=>k51 p0 p1 hu)
   let p3:=fun hu=>k335 hu p2
   let p4:=nn (fun hu=>k597 hu a0 a1)
   let p5:=fun hu=>k168 hu p4
   let p6:=fun hu=>k590 hu a0 a1
   let p7:=fun hu=>k240 a1 hu
   let p8:=nn (fun hu=>k68 p6 hu p7)
   let p9:=fun hu=>k327 hu p8
   let p10:=fun hu=>k382 hu p3 p0 p5 a0 p9
   let p11:=fun hu=>k421 hu p10 p6 p9
   let p12:=fun hu=>k309 p8 hu
   let p13:=fun hu=>k254 hu p4
   let p14:=fun hu=>k568 hu p10 p6 p13
   let p15:=nn (fun hu=>k82 hu p12 p14)
   let p16:=fun hu=>k103 hu p15
   let p17:=fun hu=>k336 hu p15
   let p18:=fun hu=>k319 a1 hu
   let p19:=nn (fun hu=>k65 p17 hu p18)
   let p20:=fun hu=>k235 hu p19
   let p21:=fun hu=>k563 hu p10 p6 p4
   let p22:=nn (fun hu=>k19 p16 p21 hu)
   let p23:=fun hu=>k259 p22 hu
   let p24:=nn (fun hu=>k491 p4 p2 a0 p9 hu p12)
   let p25:=fun hu=>k300 p24 hu
   k439 p2 p11 p16 p20 p23 p25 p9
  have k601:c 47 = 0 → c 13 ≠ 1 → c 37 = 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k24 p0 a1 hu)
   let p2:=fun hu=>k308 hu a0
   let p3:=nn (fun hu=>k421 a2 hu p2 a3)
   k99 p1 p3
  have k602:c 8 ≠ 1 → c 4 ≠ 2 → c 8 ≠ 2 → c 5 ≠ 0 → c 9 ≠ 0 → c 44 ≠ 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k17 hu a0 a2)
   let p1:=fun hu=>k164 hu p0
   let p2:=nn (fun hu=>k9 p1 hu a1)
   let p3:=fun hu=>k182 p2 hu
   let p4:=nn (fun hu=>k11 a3 p3 hu)
   let p5:=fun hu=>k268 p4 hu
   let p6:=nn (fun hu=>k77 hu a5 p5)
   let p7:=fun hu=>k339 hu p6
   let p8:=fun hu=>k378 hu
   let p9:=nn (fun hu=>k66 p7 p8 hu)
   let p10:=fun hu=>k332 hu p9
   let p11:=nn (fun hu=>k49 hu a6 p10)
   let p12:=fun hu=>k369 hu
   let p13:=fun hu=>k225 p0 hu
   let p14:=fun hu=>k201 p2 hu
   let p15:=nn (fun hu=>k18 a4 p14 hu)
   let p16:=fun hu=>k464 hu a0 p15
   let p17:=nn (fun hu=>k22 p13 hu p16)
   let p18:=fun hu=>k377 hu
   let p19:=fun hu=>k144 p15 hu
   let p20:=nn (fun hu=>k41 hu p18 p19)
   let p21:=fun hu=>k109 p20 hu
   let p22:=nn (fun hu=>k465 p17 p21 hu)
   let p23:=fun hu=>k142 hu p22
   let p24:=nn (fun hu=>k57 hu p12 p23)
   k280 p11 p24
  have k603:c 4 ≠ 2 → c 52 = 2 → c 51 = 2 → c 44 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k581 hu a4
   let p1:=nn (fun hu=>k26 p0 hu a4)
   let p2:=fun hu=>k361 p1 hu
   let p3:=fun hu=>k96 hu a2
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k91 hu p4
   let p6:=fun hu=>k378 hu
   let p7:=fun hu=>k371 hu
   let p8:=fun hu=>k374 hu
   let p9:=fun hu=>k330 hu a1
   let p10:=fun hu=>k162 p1 hu
   let p11:=fun hu=>k279 hu a2
   let p12:=nn (fun hu=>k46 hu p10 p11)
   let p13:=fun hu=>k293 hu p12
   let p14:=fun hu=>k372 hu
   let p15:=fun hu=>k273 hu a2
   let p16:=nn (fun hu=>k8 hu p14 p15)
   let p17:=fun hu=>k176 p16 hu
   let p18:=fun hu=>k213 p1 hu
   let p19:=nn (fun hu=>k602 hu a0 p9 p13 p17 a3 p18)
   let p20:=fun hu=>k251 p19 hu
   let p21:=nn (fun hu=>k86 p8 p20 hu)
   let p22:=fun hu=>k237 hu p21
   let p23:=nn (fun hu=>k16 hu p7 p22)
   let p24:=fun hu=>k263 p23 hu
   let p25:=nn (fun hu=>k77 p24 a3 hu)
   let p26:=fun hu=>k340 hu p25
   let p27:=nn (fun hu=>k66 hu p6 p26)
   let p28:=fun hu=>k331 hu p27
   let p29:=nn (fun hu=>k49 p28 p18 hu)
   let p30:=fun hu=>k126 p29 hu
   let p31:=nn (fun hu=>k62 p5 hu p30)
   let p32:=fun hu=>k459 hu p30 p28
   let p33:=nn (fun hu=>k466 p19 a0 hu)
   let p34:=fun hu=>k14 p33 hu
   let p35:=fun hu=>k380 p34 a2 a1 hu a4
   let p36:=nn (fun hu=>k89 p32 hu p35)
   k324 p31 p36
  have k604:c 52 = 2 → c 51 = 2 → c 44 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k581 hu a3
   let p1:=nn (fun hu=>k26 p0 hu a3)
   let p2:=fun hu=>k361 p1 hu
   let p3:=fun hu=>k96 hu a1
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k91 hu p4
   let p6:=fun hu=>k378 hu
   let p7:=fun hu=>k371 hu
   let p8:=fun hu=>k374 hu
   let p9:=fun hu=>k372 hu
   let p10:=fun hu=>k273 hu a1
   let p11:=nn (fun hu=>k8 hu p9 p10)
   let p12:=fun hu=>k176 p11 hu
   let p13:=nn (fun hu=>k603 hu a0 a1 a2 a3)
   let p14:=fun hu=>k202 p13 hu
   let p15:=nn (fun hu=>k18 p12 hu p14)
   let p16:=fun hu=>k279 hu a1
   let p17:=fun hu=>k10 hu p13
   let p18:=nn (fun hu=>k485 p15 p16 hu p17)
   let p19:=fun hu=>k122 p18 hu
   let p20:=nn (fun hu=>k86 p8 p19 hu)
   let p21:=fun hu=>k237 hu p20
   let p22:=nn (fun hu=>k16 hu p7 p21)
   let p23:=fun hu=>k263 p22 hu
   let p24:=nn (fun hu=>k77 p23 a2 hu)
   let p25:=fun hu=>k340 hu p24
   let p26:=nn (fun hu=>k66 hu p6 p25)
   let p27:=fun hu=>k331 hu p26
   let p28:=fun hu=>k213 p1 hu
   let p29:=nn (fun hu=>k49 p27 p28 hu)
   let p30:=fun hu=>k126 p29 hu
   let p31:=nn (fun hu=>k62 p5 hu p30)
   let p32:=fun hu=>k459 hu p30 p27
   let p33:=fun hu=>k183 p13 hu
   let p34:=fun hu=>k380 p33 a1 a0 hu a3
   let p35:=nn (fun hu=>k89 p32 hu p34)
   k324 p31 p35
  have k605:c 5 ≠ 2 → c 8 ≠ 1 → c 5 ≠ 0 → c 33 ≠ 0 → c 44 ≠ 1 → c 14 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k375 hu
   let p1:=fun hu=>k378 hu
   let p2:=fun hu=>k371 hu
   let p3:=fun hu=>k374 hu
   let p4:=nn (fun hu=>k11 a2 hu a0)
   let p5:=fun hu=>k122 p4 hu
   let p6:=nn (fun hu=>k86 p3 p5 hu)
   let p7:=fun hu=>k237 hu p6
   let p8:=nn (fun hu=>k16 hu p2 p7)
   let p9:=fun hu=>k263 p8 hu
   let p10:=nn (fun hu=>k77 p9 a4 hu)
   let p11:=fun hu=>k340 hu p10
   let p12:=nn (fun hu=>k66 hu p1 p11)
   let p13:=fun hu=>k331 hu p12
   let p14:=fun hu=>k213 a5 hu
   let p15:=nn (fun hu=>k49 p13 p14 hu)
   let p16:=fun hu=>k126 p15 hu
   let p17:=fun hu=>k459 hu p16 p13
   let p18:=nn (fun hu=>k62 a3 hu p16)
   let p19:=fun hu=>k324 p18 hu
   let p20:=nn (fun hu=>k89 p17 p19 hu)
   let p21:=fun hu=>k265 hu p20
   let p22:=nn (fun hu=>k55 hu p0 p21)
   let p23:=fun hu=>k162 a5 hu
   let p24:=fun hu=>k139 hu p20
   let p25:=nn (fun hu=>k451 a0 p23 a1 hu p24)
   k127 p22 p25
  have k606:c 51 = 2 → c 44 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k604 hu a0 a1 a2
   let p2:=nn (fun hu=>k88 p0 hu p1)
   let p3:=fun hu=>k329 hu p2
   let p4:=fun hu=>k581 hu a2
   let p5:=nn (fun hu=>k26 p4 hu a2)
   let p6:=fun hu=>k162 p5 hu
   let p7:=fun hu=>k279 hu a0
   let p8:=nn (fun hu=>k46 hu p6 p7)
   let p9:=fun hu=>k293 hu p8
   let p10:=fun hu=>k361 p5 hu
   let p11:=fun hu=>k96 hu a0
   let p12:=nn (fun hu=>k78 hu p10 p11)
   let p13:=fun hu=>k91 hu p12
   let p14:=nn (fun hu=>k605 hu p3 p9 p13 a1 p5)
   let p15:=fun hu=>k14 hu p14
   let p16:=fun hu=>k268 p14 hu
   let p17:=nn (fun hu=>k77 hu a1 p16)
   let p18:=fun hu=>k339 hu p17
   let p19:=fun hu=>k378 hu
   let p20:=nn (fun hu=>k66 p18 p19 hu)
   let p21:=fun hu=>k332 hu p20
   let p22:=fun hu=>k376 hu
   let p23:=fun hu=>k136 hu a0
   let p24:=nn (fun hu=>k76 hu p22 p23)
   let p25:=fun hu=>k349 hu p24
   let p26:=fun hu=>k486 p15 hu p21 p25 p4 a1
   let p27:=fun hu=>k213 p5 hu
   let p28:=nn (fun hu=>k49 hu p27 p21)
   let p29:=fun hu=>k280 p28 hu
   let p30:=fun hu=>k369 hu
   let p31:=nn (fun hu=>k57 p29 p30 hu)
   let p32:=fun hu=>k142 p31 hu
   let p33:=fun hu=>k465 hu p26 p32
   let p34:=fun hu=>k183 hu p14
   let p35:=fun hu=>k372 hu
   let p36:=fun hu=>k273 hu a0
   let p37:=nn (fun hu=>k8 hu p35 p36)
   let p38:=fun hu=>k176 p37 hu
   let p39:=nn (fun hu=>k602 p3 p34 hu p9 p38 a1 p27)
   let p40:=fun hu=>k227 p39 hu
   let p41:=nn (fun hu=>k22 hu p33 p40)
   let p42:=fun hu=>k130 hu p2
   let p43:=fun hu=>k479 hu p42 p32 a1
   let p44:=nn (fun hu=>k84 hu p42 p43)
   k115 p41 p44
  have k607:c 5 = 2 → c 54 ≠ 2 → c 4 ≠ 2 → c 44 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k14 hu a0
   let p2:=fun hu=>k466 hu a2 p1
   let p3:=fun hu=>k13 hu a0
   let p4:=fun hu=>k295 a0 hu
   let p5:=fun hu=>k467 hu a1
   let p6:=nn (fun hu=>k26 p5 hu a4)
   let p7:=fun hu=>k361 p6 hu
   let p8:=fun hu=>k480 hu p4 p7 p5
   let p9:=fun hu=>k213 p6 hu
   let p10:=nn (fun hu=>k602 p2 a2 hu p3 p8 a3 p9)
   let p11:=fun hu=>k330 p10 hu
   let p12:=nn (fun hu=>k88 p0 hu p11)
   let p13:=fun hu=>k130 hu p12
   let p14:=fun hu=>k479 hu p13 a1 a3
   let p15:=nn (fun hu=>k84 hu p13 p14)
   let p16:=fun hu=>k115 hu p15
   let p17:=fun hu=>k227 p10 hu
   let p18:=nn (fun hu=>k22 p16 hu p17)
   let p19:=fun hu=>k268 a0 hu
   let p20:=nn (fun hu=>k77 hu a3 p19)
   let p21:=fun hu=>k339 hu p20
   let p22:=fun hu=>k378 hu
   let p23:=nn (fun hu=>k66 p21 p22 hu)
   let p24:=fun hu=>k332 hu p23
   let p25:=fun hu=>k178 hu p15
   let p26:=fun hu=>k486 p1 hu p24 p25 p5 a3
   k465 p18 p26 a1
  have k608:c 5 ≠ 1 → c 54 ≠ 2 → c 4 ≠ 2 → c 44 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k607 hu a1 a2 a3 a4
   let p1:=nn (fun hu=>k11 hu a0 p0)
   let p2:=fun hu=>k293 p1 hu
   let p3:=fun hu=>k467 hu a1
   let p4:=nn (fun hu=>k26 p3 hu a4)
   let p5:=fun hu=>k162 p4 hu
   let p6:=nn (fun hu=>k46 p2 p5 hu)
   let p7:=nn (fun hu=>k484 p6 a0 hu p3 a3)
   let p8:=fun hu=>k126 p7 hu
   let p9:=fun hu=>k50 hu p7
   let p10:=fun hu=>k459 hu p8 p9
   let p11:=nn (fun hu=>k89 p10 hu a1)
   let p12:=fun hu=>k324 hu p11
   let p13:=nn (fun hu=>k62 hu p12 p8)
   let p14:=fun hu=>k314 p13 hu
   let p15:=fun hu=>k181 hu p1
   let p16:=nn (fun hu=>k9 p15 hu a2)
   let p17:=fun hu=>k201 p16 hu
   let p18:=fun hu=>k220 hu p6
   let p19:=nn (fun hu=>k18 hu p17 p18)
   let p20:=nn (fun hu=>k455 p19 a2 hu)
   let p21:=fun hu=>k320 hu p20
   let p22:=fun hu=>k138 hu p11
   let p23:=nn (fun hu=>k22 p21 p22 hu)
   let p24:=fun hu=>k117 p23 hu
   let p25:=nn (fun hu=>k84 p14 hu p24)
   let p26:=fun hu=>k606 hu a3 a4
   let p27:=nn (fun hu=>k447 p25 p26 hu p8)
   let p28:=fun hu=>k121 p27 hu
   let p29:=fun hu=>k373 hu
   let p30:=fun hu=>k370 hu
   let p31:=fun hu=>k130 p25 hu
   let p32:=nn (fun hu=>k88 p30 p31 hu)
   let p33:=fun hu=>k244 hu p32
   k56 p28 p29 p33
  have k609:c 54 ≠ 2 → c 4 ≠ 2 → c 44 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k606 hu a2 a3
   let p1:=fun hu=>k373 hu
   let p2:=fun hu=>k370 hu
   let p3:=fun hu=>k374 hu
   let p4:=nn (fun hu=>k608 hu a0 a1 a2 a3)
   let p5:=fun hu=>k122 p4 hu
   let p6:=nn (fun hu=>k86 p3 p5 hu)
   let p7:=fun hu=>k252 hu p6
   let p8:=fun hu=>k12 hu p4
   let p9:=fun hu=>k182 hu p4
   let p10:=nn (fun hu=>k9 hu p9 a1)
   let p11:=fun hu=>k200 p10 hu
   let p12:=fun hu=>k467 hu a0
   let p13:=nn (fun hu=>k26 p12 hu a3)
   let p14:=fun hu=>k213 p13 hu
   let p15:=nn (fun hu=>k602 hu a1 p7 p8 p11 a2 p14)
   let p16:=fun hu=>k329 p15 hu
   let p17:=nn (fun hu=>k88 p2 p16 hu)
   let p18:=fun hu=>k244 hu p17
   let p19:=nn (fun hu=>k56 hu p1 p18)
   let p20:=fun hu=>k121 hu p19
   let p21:=fun hu=>k378 hu
   let p22:=fun hu=>k371 hu
   let p23:=fun hu=>k237 hu p6
   let p24:=nn (fun hu=>k16 hu p22 p23)
   let p25:=fun hu=>k263 p24 hu
   let p26:=nn (fun hu=>k77 p25 a2 hu)
   let p27:=fun hu=>k340 hu p26
   let p28:=nn (fun hu=>k66 hu p21 p27)
   let p29:=fun hu=>k331 hu p28
   let p30:=nn (fun hu=>k49 p29 p14 hu)
   let p31:=fun hu=>k126 p30 hu
   let p32:=fun hu=>k447 hu p0 p20 p31
   let p33:=fun hu=>k131 hu p17
   let p34:=nn (fun hu=>k84 hu p32 p33)
   let p35:=fun hu=>k314 hu p34
   let p36:=fun hu=>k459 hu p31 p29
   let p37:=nn (fun hu=>k89 p36 hu a0)
   let p38:=fun hu=>k324 hu p37
   k62 p35 p38 p31
  have k610:c 54 = 2 → c 51 ≠ 2 → c 44 ≠ 1 → c 14 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k369 hu
   let p2:=fun hu=>k142 hu a0
   let p3:=nn (fun hu=>k57 hu p1 p2)
   let p4:=fun hu=>k280 hu p3
   let p5:=fun hu=>k213 a3 hu
   let p6:=nn (fun hu=>k49 p4 p5 hu)
   let p7:=fun hu=>k332 p6 hu
   let p8:=nn (fun hu=>k66 hu p0 p7)
   let p9:=fun hu=>k339 p8 hu
   let p10:=nn (fun hu=>k77 p9 a2 hu)
   let p11:=fun hu=>k268 hu p10
   let p12:=fun hu=>k162 a3 hu
   let p13:=fun hu=>k375 hu
   let p14:=fun hu=>k265 hu a0
   let p15:=nn (fun hu=>k55 hu p13 p14)
   let p16:=fun hu=>k127 p15 hu
   let p17:=fun hu=>k450 hu p11 p12 p16
   let p18:=fun hu=>k139 hu a0
   let p19:=nn (fun hu=>k22 hu p17 p18)
   let p20:=fun hu=>k115 p19 hu
   let p21:=fun hu=>k370 hu
   let p22:=nn (fun hu=>k451 p11 p12 hu p16 p18)
   let p23:=fun hu=>k329 p22 hu
   let p24:=nn (fun hu=>k88 p21 p23 hu)
   let p25:=fun hu=>k131 hu p24
   let p26:=nn (fun hu=>k84 p20 hu p25)
   let p27:=fun hu=>k373 hu
   let p28:=fun hu=>k244 hu p24
   let p29:=nn (fun hu=>k56 hu p27 p28)
   let p30:=fun hu=>k121 hu p29
   let p31:=fun hu=>k325 hu a0
   k447 p26 a1 p30 p31
  have k611:c 52 = 2 → c 48 ≠ 0 → c 33 ≠ 2 → c 51 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k131 hu a0
   let p1:=nn (fun hu=>k84 a1 hu p0)
   let p2:=fun hu=>k373 hu
   let p3:=fun hu=>k244 hu a0
   let p4:=nn (fun hu=>k56 hu p2 p3)
   let p5:=fun hu=>k121 hu p4
   k447 p1 a3 p5 a2
  have k612:c 26 = 2 → c 54 ≠ 2 → c 51 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=fun hu=>k50 hu a0
   let p2:=fun hu=>k459 hu p0 p1
   let p3:=nn (fun hu=>k89 p2 hu a1)
   let p4:=fun hu=>k324 hu p3
   let p5:=nn (fun hu=>k62 hu p4 p0)
   let p6:=fun hu=>k314 p5 hu
   let p7:=fun hu=>k370 hu
   let p8:=fun hu=>k611 hu p6 p0 a2
   let p9:=nn (fun hu=>k88 p7 hu p8)
   let p10:=fun hu=>k130 hu p9
   let p11:=fun hu=>k467 hu a1
   let p12:=fun hu=>k478 p3 hu p10 p11 a3
   k84 p6 p10 p12
  have k613:c 44 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k374 hu
   let p1:=fun hu=>k581 hu a1
   let p2:=nn (fun hu=>k26 p1 hu a1)
   let p3:=fun hu=>k213 p2 hu
   let p4:=fun hu=>k606 hu a0 a1
   let p5:=fun hu=>k610 hu p4 a0 p2
   let p6:=fun hu=>k612 hu p5 p4 a0
   let p7:=nn (fun hu=>k49 hu p3 p6)
   let p8:=fun hu=>k331 p7 hu
   let p9:=fun hu=>k378 hu
   let p10:=nn (fun hu=>k66 p8 p9 hu)
   let p11:=fun hu=>k340 p10 hu
   let p12:=nn (fun hu=>k77 hu a0 p11)
   let p13:=fun hu=>k266 hu p12
   let p14:=nn (fun hu=>k609 p5 hu a0 a1)
   let p15:=fun hu=>k183 p14 hu
   let p16:=nn (fun hu=>k11 p13 hu p15)
   let p17:=fun hu=>k122 p16 hu
   let p18:=fun hu=>k263 hu p12
   let p19:=fun hu=>k371 hu
   let p20:=nn (fun hu=>k16 p18 p19 hu)
   let p21:=fun hu=>k237 p20 hu
   k86 p0 p17 p21
  have k614:c 27 = 2 → c 16 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k600 hu a1)
   let p1:=fun hu=>k342 p0 hu
   let p2:=fun hu=>k302 p0 hu
   let p3:=fun hu=>k193 hu a1
   let p4:=nn (fun hu=>k613 hu p3)
   let p5:=fun hu=>k285 hu p4
   let p6:=nn (fun hu=>k58 p2 p5 hu)
   let p7:=fun hu=>k108 p6 hu
   let p8:=fun hu=>k581 hu p3
   let p9:=nn (fun hu=>k26 p8 hu p3)
   let p10:=fun hu=>k346 p9 hu
   let p11:=fun hu=>k476 hu
   let p12:=nn (fun hu=>k90 hu p10 p11)
   let p13:=fun hu=>k203 hu p12
   let p14:=fun hu=>k584 hu p7 p5 p13
   let p15:=nn (fun hu=>k394 a0 p1 hu p14 p7)
   let p16:=fun hu=>k234 p15 hu
   let p17:=fun hu=>k319 a1 hu
   let p18:=nn (fun hu=>k65 p16 hu p17)
   let p19:=fun hu=>k301 hu p6
   let p20:=nn (fun hu=>k15 p13 hu p19)
   let p21:=fun hu=>k246 p20 hu
   let p22:=fun hu=>k151 p0 hu
   let p23:=fun hu=>k276 a0 hu
   let p24:=nn (fun hu=>k72 p22 hu p23)
   let p25:=fun hu=>k367 hu p24
   let p26:=fun hu=>k282 p0 hu
   let p27:=fun hu=>k352 p9 hu
   let p28:=nn (fun hu=>k35 p26 p27 hu)
   let p29:=fun hu=>k359 p28 hu
   let p30:=nn (fun hu=>k67 hu p25 p29)
   let p31:=fun hu=>k601 hu p21 p30 p27
   let p32:=fun hu=>k292 a0 hu
   let p33:=nn (fun hu=>k75 p1 hu p32)
   let p34:=fun hu=>k133 p33 hu
   let p35:=nn (fun hu=>k85 hu p34 p7)
   let p36:=fun hu=>k257 hu p35
   let p37:=nn (fun hu=>k19 p36 p14 hu)
   let p38:=fun hu=>k105 p37 hu
   let p39:=nn (fun hu=>k82 p31 hu p38)
   k337 p18 p39
  have k615:c 47 = 0 → c 47 ≠ 1 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k336 hu a0
   let p1:=fun hu=>k319 a2 hu
   let p2:=nn (fun hu=>k65 p0 hu p1)
   let p3:=fun hu=>k235 hu p2
   let p4:=fun hu=>k103 hu a0
   let p5:=nn (fun hu=>k600 hu a2)
   let p6:=fun hu=>k302 p5 hu
   let p7:=fun hu=>k193 hu a2
   let p8:=nn (fun hu=>k613 hu p7)
   let p9:=fun hu=>k285 hu p8
   let p10:=nn (fun hu=>k58 p6 p9 hu)
   let p11:=fun hu=>k108 p10 hu
   let p12:=fun hu=>k581 hu p7
   let p13:=nn (fun hu=>k26 p12 hu p7)
   let p14:=fun hu=>k346 p13 hu
   let p15:=fun hu=>k476 hu
   let p16:=nn (fun hu=>k90 hu p14 p15)
   let p17:=fun hu=>k203 hu p16
   let p18:=fun hu=>k584 hu p11 p9 p17
   let p19:=nn (fun hu=>k19 p4 p18 hu)
   let p20:=fun hu=>k114 p19 hu
   let p21:=nn (fun hu=>k44 hu p3 p20)
   let p22:=fun hu=>k301 hu p10
   let p23:=nn (fun hu=>k15 p17 hu p22)
   let p24:=fun hu=>k246 p23 hu
   let p25:=fun hu=>k305 hu a0
   let p26:=nn (fun hu=>k504 p23 p25 hu)
   let p27:=fun hu=>k168 hu p26
   let p28:=fun hu=>k145 hu p16
   let p29:=fun hu=>k271 a2 hu
   let p30:=nn (fun hu=>k37 p28 hu p29)
   let p31:=fun hu=>k156 p30 hu
   let p32:=fun hu=>k61 p26 hu
   let p33:=fun hu=>k308 hu a0
   let p34:=fun hu=>k240 a2 hu
   let p35:=nn (fun hu=>k68 p33 hu p34)
   let p36:=fun hu=>k327 hu p35
   let p37:=fun hu=>k601 a0 p24 hu p36
   let p38:=fun hu=>k614 hu a2
   let p39:=fun hu=>k232 hu p2
   k508 p21 p24 p27 p31 p32 p37 p36 p38 p18 p9 p33 a1 p3 p39 p11
  have k616:c 23 ≠ 1 → c 2 ≠ 2 → c 47 ≠ 1 → c 27 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k54 a3 hu
   let p1:=nn (fun hu=>k600 hu a4)
   let p2:=fun hu=>k302 p1 hu
   let p3:=fun hu=>k193 hu a4
   let p4:=nn (fun hu=>k613 hu p3)
   let p5:=fun hu=>k285 hu p4
   let p6:=nn (fun hu=>k58 p2 p5 hu)
   let p7:=fun hu=>k108 p6 hu
   let p8:=fun hu=>k581 hu p3
   let p9:=nn (fun hu=>k26 p8 hu p3)
   let p10:=fun hu=>k346 p9 hu
   let p11:=fun hu=>k476 hu
   let p12:=nn (fun hu=>k90 hu p10 p11)
   let p13:=fun hu=>k203 hu p12
   let p14:=fun hu=>k584 hu p7 p5 p13
   let p15:=fun hu=>k145 hu p12
   let p16:=fun hu=>k271 a4 hu
   let p17:=nn (fun hu=>k37 p15 hu p16)
   let p18:=fun hu=>k101 hu p17
   let p19:=nn (fun hu=>k507 hu p0 p14 p13 p15 a2 a0 p18 p7)
   let p20:=fun hu=>k168 hu p19
   let p21:=nn (fun hu=>k4 hu p20 a1)
   let p22:=fun hu=>k260 p21 hu
   let p23:=fun hu=>k334 hu a3
   let p24:=nn (fun hu=>k42 p22 p23 hu)
   let p25:=fun hu=>k242 hu a3
   let p26:=fun hu=>k615 hu a2 a4
   let p27:=nn (fun hu=>k82 p26 a2 hu)
   let p28:=fun hu=>k105 hu p27
   let p29:=nn (fun hu=>k19 hu p14 p28)
   let p30:=fun hu=>k112 p29 hu
   let p31:=nn (fun hu=>k44 p30 a0 hu)
   let p32:=fun hu=>k199 hu p31
   let p33:=nn (fun hu=>k39 hu p25 p32)
   let p34:=fun hu=>k248 hu p33
   let p35:=fun hu=>k364 hu a3
   let p36:=fun hu=>k416 hu p34 p35 p16
   let p37:=fun hu=>k156 p17 hu
   let p38:=nn (fun hu=>k80 p36 p37 hu)
   k160 p24 p38
  have k617:c 2 ≠ 2 → c 47 ≠ 1 → c 27 = 1 → c 16 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu a2
   let p1:=nn (fun hu=>k616 hu a0 a1 a2 a3)
   let p2:=fun hu=>k235 p1 hu
   let p3:=fun hu=>k319 a3 hu
   let p4:=nn (fun hu=>k65 hu p2 p3)
   let p5:=fun hu=>k231 hu p4
   let p6:=fun hu=>k364 hu a2
   let p7:=fun hu=>k271 a3 hu
   let p8:=fun hu=>k416 hu p5 p6 p7
   let p9:=fun hu=>k193 hu a3
   let p10:=fun hu=>k581 hu p9
   let p11:=nn (fun hu=>k26 p10 hu p9)
   let p12:=fun hu=>k346 p11 hu
   let p13:=fun hu=>k476 hu
   let p14:=nn (fun hu=>k90 hu p12 p13)
   let p15:=fun hu=>k145 hu p14
   let p16:=nn (fun hu=>k37 p15 hu p7)
   let p17:=fun hu=>k156 p16 hu
   let p18:=nn (fun hu=>k80 p8 p17 hu)
   let p19:=fun hu=>k160 hu p18
   let p20:=nn (fun hu=>k42 hu p0 p19)
   let p21:=fun hu=>k260 hu p20
   let p22:=fun hu=>k209 hu p14
   let p23:=fun hu=>k120 hu p18
   let p24:=nn (fun hu=>k60 p22 hu p23)
   let p25:=fun hu=>k168 hu p24
   k4 p21 p25 a0
  have k618:c 47 ≠ 1 → c 27 = 1 → c 16 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k193 hu a2
   let p1:=fun hu=>k581 hu p0
   let p2:=nn (fun hu=>k26 p1 hu p0)
   let p3:=fun hu=>k346 p2 hu
   let p4:=fun hu=>k476 hu
   let p5:=nn (fun hu=>k90 hu p3 p4)
   let p6:=fun hu=>k203 hu p5
   let p7:=nn (fun hu=>k600 hu a2)
   let p8:=fun hu=>k302 p7 hu
   let p9:=nn (fun hu=>k613 hu p0)
   let p10:=fun hu=>k285 hu p9
   let p11:=nn (fun hu=>k58 p8 p10 hu)
   let p12:=fun hu=>k301 hu p11
   let p13:=nn (fun hu=>k15 p6 hu p12)
   let p14:=fun hu=>k246 p13 hu
   let p15:=fun hu=>k615 hu a0 a2
   let p16:=nn (fun hu=>k82 p15 a0 hu)
   let p17:=fun hu=>k307 hu p16
   let p18:=nn (fun hu=>k24 hu p14 p17)
   let p19:=fun hu=>k195 hu a1
   let p20:=nn (fun hu=>k617 hu a0 a1 a2)
   let p21:=fun hu=>k313 hu p20
   let p22:=nn (fun hu=>k3 hu p19 p21)
   let p23:=fun hu=>k221 p22 hu
   let p24:=fun hu=>k282 p7 hu
   let p25:=fun hu=>k352 p2 hu
   let p26:=nn (fun hu=>k35 p24 p25 hu)
   let p27:=fun hu=>k359 p26 hu
   let p28:=nn (fun hu=>k67 p23 hu p27)
   let p29:=fun hu=>k288 p28 hu
   let p30:=fun hu=>k173 p20 hu
   let p31:=nn (fun hu=>k73 hu p29 p30)
   k97 p18 p31
  have k619:c 27 = 1 → c 16 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k195 hu a0
   let p1:=fun hu=>k334 hu a0
   let p2:=nn (fun hu=>k618 hu a0 a1)
   let p3:=fun hu=>k337 hu p2
   let p4:=fun hu=>k319 a1 hu
   let p5:=nn (fun hu=>k65 hu p3 p4)
   let p6:=fun hu=>k231 hu p5
   let p7:=fun hu=>k364 hu a0
   let p8:=fun hu=>k271 a1 hu
   let p9:=fun hu=>k416 hu p6 p7 p8
   let p10:=fun hu=>k193 hu a1
   let p11:=fun hu=>k581 hu p10
   let p12:=nn (fun hu=>k26 p11 hu p10)
   let p13:=fun hu=>k346 p12 hu
   let p14:=fun hu=>k476 hu
   let p15:=nn (fun hu=>k90 hu p13 p14)
   let p16:=fun hu=>k145 hu p15
   let p17:=nn (fun hu=>k37 p16 hu p8)
   let p18:=fun hu=>k156 p17 hu
   let p19:=nn (fun hu=>k80 p9 p18 hu)
   let p20:=fun hu=>k160 hu p19
   let p21:=nn (fun hu=>k42 hu p1 p20)
   let p22:=fun hu=>k260 hu p21
   let p23:=fun hu=>k209 hu p15
   let p24:=fun hu=>k120 hu p19
   let p25:=nn (fun hu=>k60 p23 hu p24)
   let p26:=fun hu=>k168 hu p25
   let p27:=nn (fun hu=>k4 p22 p26 hu)
   let p28:=fun hu=>k313 hu p27
   let p29:=nn (fun hu=>k3 hu p0 p28)
   let p30:=fun hu=>k221 p29 hu
   let p31:=fun hu=>k309 hu p2
   let p32:=fun hu=>k240 a1 hu
   let p33:=nn (fun hu=>k68 hu p31 p32)
   let p34:=fun hu=>k228 p33 hu
   let p35:=fun hu=>k173 p27 hu
   let p36:=nn (fun hu=>k73 p34 hu p35)
   let p37:=fun hu=>k288 hu p36
   let p38:=nn (fun hu=>k600 hu a1)
   let p39:=fun hu=>k282 p38 hu
   let p40:=fun hu=>k352 p12 hu
   let p41:=nn (fun hu=>k35 p39 p40 hu)
   let p42:=fun hu=>k359 p41 hu
   k67 p30 p37 p42
  have k620:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k619 hu a0
   let p1:=fun hu=>k614 hu a0
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k241 hu p2
   let p4:=fun hu=>k585 hu p3 a0
   let p5:=fun hu=>k215 hu p2
   let p6:=nn (fun hu=>k600 hu a0)
   let p7:=fun hu=>k302 p6 hu
   let p8:=fun hu=>k193 hu a0
   let p9:=nn (fun hu=>k613 hu p8)
   let p10:=fun hu=>k285 hu p9
   let p11:=nn (fun hu=>k58 p7 p10 hu)
   let p12:=fun hu=>k108 p11 hu
   let p13:=fun hu=>k581 hu p8
   let p14:=nn (fun hu=>k26 p13 hu p8)
   let p15:=fun hu=>k346 p14 hu
   let p16:=fun hu=>k476 hu
   let p17:=nn (fun hu=>k90 hu p15 p16)
   let p18:=fun hu=>k203 hu p17
   let p19:=fun hu=>k584 hu p12 p10 p18
   let p20:=fun hu=>k398 hu p5 p19 p12
   let p21:=nn (fun hu=>k44 hu p4 p20)
   let p22:=fun hu=>k234 p21 hu
   let p23:=fun hu=>k319 a0 hu
   let p24:=nn (fun hu=>k65 p22 hu p23)
   let p25:=fun hu=>k337 p24 hu
   let p26:=fun hu=>k615 hu p25 a0
   let p27:=fun hu=>k112 hu p21
   let p28:=nn (fun hu=>k19 p27 p19 hu)
   let p29:=fun hu=>k105 p28 hu
   k82 p26 p25 p29
  have k621:c 45 = 1 → c 33 ≠ 0 → c 51 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k370 hu
   let p1:=nn (fun hu=>k483 a0 a2 hu)
   let p2:=fun hu=>k178 p1 hu
   let p3:=fun hu=>k92 hu a0
   let p4:=nn (fun hu=>k62 a1 p3 hu)
   let p5:=fun hu=>k316 p4 hu
   let p6:=nn (fun hu=>k84 p2 hu p5)
   let p7:=fun hu=>k130 p6 hu
   let p8:=fun hu=>k121 p1 hu
   let p9:=fun hu=>k373 hu
   let p10:=nn (fun hu=>k56 p8 p9 hu)
   let p11:=fun hu=>k244 p10 hu
   k88 p0 p7 p11
  have k622:c 8 = 0 → c 8 ≠ 1 → c 9 ≠ 0 → c 54 ≠ 2 → c 5 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k225 a0 hu
   let p1:=fun hu=>k164 hu a0
   let p2:=fun hu=>k485 hu a5 a4 p1
   let p3:=nn (fun hu=>k18 a2 p2 hu)
   let p4:=fun hu=>k464 hu a1 p3
   let p5:=nn (fun hu=>k22 p0 hu p4)
   let p6:=fun hu=>k377 hu
   let p7:=fun hu=>k144 p3 hu
   let p8:=nn (fun hu=>k41 hu p6 p7)
   let p9:=fun hu=>k109 p8 hu
   k465 p5 p9 a3
  have k623:c 11 = 0 → c 48 ≠ 1 → c 33 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=nn (fun hu=>k89 p0 hu a3)
   let p2:=fun hu=>k324 hu p1
   let p3:=fun hu=>k115 a0 hu
   let p4:=nn (fun hu=>k84 p3 a1 hu)
   let p5:=fun hu=>k316 hu p4
   k62 a2 p2 p5
  have k624:c 33 ≠ 0 → c 54 ≠ 2 → c 51 ≠ 2 → c 5 ≠ 1 → c 24 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k621 hu a0 a2
   let p2:=fun hu=>k481 hu a4 p1 a5
   let p3:=nn (fun hu=>k87 p2 hu a2)
   let p4:=fun hu=>k278 hu p3
   let p5:=nn (fun hu=>k46 hu p4 a4)
   let p6:=fun hu=>k293 hu p5
   let p7:=nn (fun hu=>k11 p6 a3 hu)
   let p8:=fun hu=>k183 hu p7
   let p9:=fun hu=>k466 hu p8 a3
   let p10:=fun hu=>k480 hu a4 p1 a5
   let p11:=fun hu=>k622 hu p9 p10 a1 a3 a4
   let p12:=nn (fun hu=>k17 p11 p9 hu)
   let p13:=fun hu=>k330 p12 hu
   let p14:=nn (fun hu=>k88 p0 hu p13)
   let p15:=fun hu=>k130 hu p14
   let p16:=fun hu=>k623 hu p15 a0 a1
   let p17:=fun hu=>k227 p12 hu
   let p18:=nn (fun hu=>k22 p16 hu p17)
   let p19:=nn (fun hu=>k465 p18 hu a1)
   let p20:=fun hu=>k109 hu p19
   let p21:=fun hu=>k377 hu
   let p22:=fun hu=>k482 hu p9 p16 a1
   let p23:=fun hu=>k485 hu a4 a3 p22
   let p24:=nn (fun hu=>k18 p10 p23 hu)
   let p25:=fun hu=>k144 p24 hu
   k41 p20 p21 p25
  have k625:c 54 ≠ 2 → c 51 ≠ 2 → c 5 ≠ 1 → c 14 = 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k163 a3 hu
   let p1:=nn (fun hu=>k624 hu a0 a1 a2 p0 a4)
   let p2:=fun hu=>k91 p1 hu
   let p3:=fun hu=>k362 a3 hu
   let p4:=nn (fun hu=>k78 p2 hu p3)
   let p5:=fun hu=>k95 p4 hu
   let p6:=nn (fun hu=>k87 hu p5 a1)
   let p7:=fun hu=>k323 p1 hu
   let p8:=nn (fun hu=>k89 p7 hu a0)
   let p9:=fun hu=>k314 p1 hu
   let p10:=fun hu=>k370 hu
   let p11:=fun hu=>k63 p1 hu
   let p12:=fun hu=>k611 hu p9 p11 a1
   let p13:=nn (fun hu=>k88 p10 hu p12)
   let p14:=fun hu=>k130 hu p13
   let p15:=nn (fun hu=>k84 p9 p14 hu)
   k477 p6 p8 p15
  have k626:c 51 ≠ 2 → c 5 ≠ 1 → c 14 = 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k369 hu
   let p2:=nn (fun hu=>k625 hu a0 a1 a2 a3)
   let p3:=fun hu=>k142 hu p2
   let p4:=nn (fun hu=>k57 hu p1 p3)
   let p5:=fun hu=>k280 hu p4
   let p6:=fun hu=>k214 a2 hu
   let p7:=nn (fun hu=>k49 p5 hu p6)
   let p8:=fun hu=>k125 p7 hu
   let p9:=fun hu=>k325 hu p2
   let p10:=nn (fun hu=>k62 hu p8 p9)
   let p11:=fun hu=>k314 p10 hu
   let p12:=fun hu=>k611 hu p11 p9 a0
   let p13:=nn (fun hu=>k88 p0 hu p12)
   let p14:=fun hu=>k329 hu p13
   let p15:=fun hu=>k91 p10 hu
   let p16:=fun hu=>k362 a2 hu
   let p17:=nn (fun hu=>k78 p15 hu p16)
   let p18:=fun hu=>k95 p17 hu
   let p19:=nn (fun hu=>k87 hu p18 a0)
   let p20:=fun hu=>k277 hu p19
   let p21:=fun hu=>k375 hu
   let p22:=fun hu=>k265 hu p2
   let p23:=nn (fun hu=>k55 hu p21 p22)
   let p24:=fun hu=>k127 p23 hu
   let p25:=fun hu=>k139 hu p2
   let p26:=nn (fun hu=>k453 hu p20 p14 p24 p25)
   let p27:=fun hu=>k219 hu p26
   let p28:=fun hu=>k272 hu p19
   let p29:=fun hu=>k372 hu
   let p30:=nn (fun hu=>k8 p28 p29 hu)
   let p31:=fun hu=>k177 p30 hu
   let p32:=nn (fun hu=>k18 hu p27 p31)
   let p33:=nn (fun hu=>k455 p32 hu p24)
   let p34:=fun hu=>k166 p33 hu
   let p35:=nn (fun hu=>k17 hu p14 p34)
   let p36:=fun hu=>k225 p35 hu
   let p37:=fun hu=>k143 p32 hu
   let p38:=fun hu=>k377 hu
   let p39:=nn (fun hu=>k41 p37 p38 hu)
   let p40:=fun hu=>k110 p39 hu
   let p41:=nn (fun hu=>k64 p24 hu p40)
   let p42:=fun hu=>k321 hu p41
   k22 p36 p42 p25
  have k627:c 4 = 2 → c 9 ≠ 0 → c 5 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k10 hu a0
   let p1:=fun hu=>k485 hu a3 a2 p0
   let p2:=fun hu=>k202 a0 hu
   k18 a1 p1 p2
  have k628:c 54 = 2 → c 48 ≠ 1 → c 51 = 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k369 hu
   let p1:=fun hu=>k142 hu a0
   let p2:=nn (fun hu=>k57 hu p0 p1)
   let p3:=fun hu=>k280 hu p2
   let p4:=nn (fun hu=>k49 p3 hu a3)
   let p5:=fun hu=>k325 hu a0
   let p6:=nn (fun hu=>k456 a2 hu a1 p5)
   let p7:=fun hu=>k91 hu p6
   let p8:=nn (fun hu=>k62 p7 hu p5)
   k125 p4 p8
  have k629:c 4 = 0 → c 8 ≠ 1 → c 51 = 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k164 a0 hu
   let p2:=nn (fun hu=>k17 p1 a1 hu)
   let p3:=fun hu=>k330 p2 hu
   let p4:=nn (fun hu=>k88 p0 hu p3)
   let p5:=fun hu=>k130 hu p4
   let p6:=fun hu=>k628 hu p5 a2 a3
   let p7:=nn (fun hu=>k482 a0 a1 hu p6)
   let p8:=nn (fun hu=>k623 p7 p5 hu p6)
   let p9:=fun hu=>k91 p8 hu
   let p10:=fun hu=>k63 p8 hu
   k456 a2 p9 p5 p10
  have k630:c 54 ≠ 2 → c 34 ≠ 0 → c 11 ≠ 2 → c 51 = 2 → c 5 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k465 hu a1 a0
   let p1:=nn (fun hu=>k22 hu p0 a2)
   let p2:=fun hu=>k115 p1 hu
   let p3:=fun hu=>k370 hu
   let p4:=fun hu=>k225 hu p1
   let p5:=fun hu=>k372 hu
   let p6:=fun hu=>k273 hu a3
   let p7:=nn (fun hu=>k8 hu p5 p6)
   let p8:=fun hu=>k176 p7 hu
   let p9:=fun hu=>k627 hu p8 a4 a5
   let p10:=fun hu=>k466 hu p9 a4
   let p11:=nn (fun hu=>k17 p4 p10 hu)
   let p12:=fun hu=>k330 p11 hu
   let p13:=nn (fun hu=>k88 p3 hu p12)
   let p14:=fun hu=>k130 hu p13
   let p15:=nn (fun hu=>k84 p2 p14 hu)
   let p16:=fun hu=>k180 hu p15
   let p17:=nn (fun hu=>k623 p1 p14 hu a0)
   let p18:=fun hu=>k91 p17 hu
   k454 a3 p16 p18
  have k631:c 5 ≠ 1 → c 14 = 2 → c 14 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k377 hu
   let p1:=fun hu=>k372 hu
   let p2:=nn (fun hu=>k626 hu a0 a1 a2)
   let p3:=fun hu=>k273 hu p2
   let p4:=nn (fun hu=>k8 hu p1 p3)
   let p5:=fun hu=>k176 p4 hu
   let p6:=fun hu=>k163 a1 hu
   let p7:=fun hu=>k627 hu p5 a0 p6
   let p8:=fun hu=>k466 hu p7 a0
   let p9:=fun hu=>k214 a1 hu
   let p10:=fun hu=>k629 hu p8 p2 p9
   let p11:=nn (fun hu=>k9 p10 hu p7)
   let p12:=fun hu=>k201 p11 hu
   let p13:=nn (fun hu=>k18 p5 p12 hu)
   let p14:=fun hu=>k144 p13 hu
   let p15:=nn (fun hu=>k41 hu p0 p14)
   let p16:=fun hu=>k109 p15 hu
   let p17:=fun hu=>k464 hu p8 p13
   let p18:=nn (fun hu=>k630 hu p16 p17 p2 a0 p6)
   let p19:=nn (fun hu=>k628 p18 hu p2 p9)
   let p20:=fun hu=>k116 hu p19
   let p21:=nn (fun hu=>k22 hu p20 p17)
   let p22:=fun hu=>k225 hu p21
   let p23:=fun hu=>k370 hu
   let p24:=fun hu=>k130 p19 hu
   let p25:=nn (fun hu=>k88 p23 p24 hu)
   let p26:=fun hu=>k330 hu p25
   k17 p22 p8 p26
  have k632:c 38 ≠ 0 → c 32 = 1 → c 13 ≠ 1 → c 18 ≠ 2 → c 2 = 2 → c 27 = 0 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k210 a1 hu
   let p1:=fun hu=>k476 hu
   let p2:=nn (fun hu=>k90 hu p0 p1)
   let p3:=fun hu=>k345 hu p2
   let p4:=fun hu=>k119 a1 hu
   let p5:=fun hu=>k568 hu a6 a0 a2
   let p6:=nn (fun hu=>k82 hu a7 p5)
   let p7:=fun hu=>k103 hu p6
   let p8:=fun hu=>k563 hu a6 a0 a1
   let p9:=nn (fun hu=>k19 p7 p8 hu)
   let p10:=fun hu=>k259 p9 hu
   let p11:=fun hu=>k305 hu p6
   let p12:=nn (fun hu=>k497 a1 p11 hu)
   let p13:=fun hu=>k300 p12 hu
   let p14:=fun hu=>k61 a1 hu
   let p15:=nn (fun hu=>k423 a6 p4 a0 a5 p10 p13 hu p14)
   let p16:=fun hu=>k352 hu p15
   let p17:=nn (fun hu=>k26 p3 p16 hu)
   let p18:=nn (fun hu=>k631 hu p17 p3)
   let p19:=fun hu=>k267 p18 hu
   let p20:=fun hu=>k620 hu
   let p21:=nn (fun hu=>k562 p10 hu a3 p20)
   let p22:=fun hu=>k286 p21 hu
   let p23:=nn (fun hu=>k77 hu p19 p22)
   let p24:=fun hu=>k263 hu p23
   let p25:=fun hu=>k371 hu
   let p26:=fun hu=>k374 hu
   let p27:=fun hu=>k122 p18 hu
   let p28:=nn (fun hu=>k86 p26 p27 hu)
   let p29:=fun hu=>k237 hu p28
   k16 p24 p25 p29
  have k633:c 32 = 1 → c 13 ≠ 1 → c 18 ≠ 2 → c 2 = 2 → c 27 = 0 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k374 hu
   let p2:=fun hu=>k210 a0 hu
   let p3:=fun hu=>k476 hu
   let p4:=nn (fun hu=>k90 hu p2 p3)
   let p5:=fun hu=>k345 hu p4
   let p6:=nn (fun hu=>k632 hu a0 a1 a2 a3 a4 a5 a6)
   let p7:=fun hu=>k238 hu p6
   let p8:=fun hu=>k620 hu
   let p9:=nn (fun hu=>k29 p7 hu p8)
   let p10:=fun hu=>k192 hu p9
   let p11:=nn (fun hu=>k26 p5 p10 hu)
   let p12:=nn (fun hu=>k631 hu p11 p5)
   let p13:=fun hu=>k122 p12 hu
   let p14:=nn (fun hu=>k86 p1 p13 hu)
   let p15:=fun hu=>k237 hu p14
   let p16:=nn (fun hu=>k16 hu p0 p15)
   let p17:=fun hu=>k267 p12 hu
   let p18:=fun hu=>k145 hu p4
   let p19:=fun hu=>k270 p9 hu
   let p20:=nn (fun hu=>k37 p18 p19 hu)
   let p21:=fun hu=>k69 p6 hu
   let p22:=fun hu=>k318 p9 hu
   let p23:=fun hu=>k308 p6 hu
   let p24:=nn (fun hu=>k82 p23 a6 hu)
   let p25:=fun hu=>k338 hu p24
   let p26:=nn (fun hu=>k65 hu p22 p25)
   let p27:=fun hu=>k231 hu p26
   let p28:=fun hu=>k234 hu p26
   let p29:=nn (fun hu=>k566 a4 p22 p27 p28 p18 hu p8)
   let p30:=fun hu=>k190 p29 hu
   let p31:=nn (fun hu=>k557 p20 p21 a0 p22 p30 a2 hu)
   let p32:=fun hu=>k286 p31 hu
   let p33:=nn (fun hu=>k77 hu p17 p32)
   k263 p16 p33
  have k634:c 40 = 1 → c 37 = 2 → c 2 = 2 → c 27 = 0 → c 40 ≠ 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k98 hu a0
   let p1:=fun hu=>k359 hu a1
   let p2:=fun hu=>k633 hu p0 p1 a2 a3 a4 a6
   let p3:=fun hu=>k169 a2 hu
   let p4:=nn (fun hu=>k60 hu p2 p3)
   let p5:=fun hu=>k253 hu p4
   let p6:=nn (fun hu=>k24 p5 p0 hu)
   let p7:=fun hu=>k307 p6 hu
   let p8:=nn (fun hu=>k82 hu a6 p7)
   let p9:=fun hu=>k308 hu p8
   let p10:=nn (fun hu=>k521 p5 p0 hu p2)
   let p11:=fun hu=>k148 p10 hu
   let p12:=fun hu=>k274 a3 hu
   let p13:=fun hu=>k368 a1 hu
   let p14:=nn (fun hu=>k72 p12 hu p13)
   let p15:=fun hu=>k152 hu p14
   let p16:=fun hu=>k504 hu p5 p2
   let p17:=fun hu=>k290 a3 hu
   let p18:=fun hu=>k229 hu a0
   let p19:=fun hu=>k333 hu a3
   let p20:=fun hu=>k262 a2 hu
   let p21:=nn (fun hu=>k42 p19 hu p20)
   let p22:=fun hu=>k159 p21 hu
   let p23:=nn (fun hu=>k487 p4 p22 hu)
   let p24:=fun hu=>k269 hu p23
   let p25:=fun hu=>k620 hu
   let p26:=nn (fun hu=>k29 p24 hu p25)
   let p27:=fun hu=>k318 p26 hu
   k538 p9 a5 a6 p11 p15 p16 p17 p18 p2 p27 p1
  have k635:c 32 ≠ 1 → c 38 ≠ 0 → c 13 ≠ 0 → c 15 ≠ 1 → c 18 ≠ 2 → c 46 ≠ 1 → c 22 ≠ 2 → c 2 ≠ 0 → c 42 ≠ 0 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k504 hu a2 a0
   let p1:=nn (fun hu=>k488 a5 a0 a7 a6 hu)
   let p2:=fun hu=>k269 hu p1
   let p3:=fun hu=>k620 hu
   let p4:=nn (fun hu=>k29 p2 hu p3)
   let p5:=fun hu=>k239 p4 hu
   let p6:=fun hu=>k318 p4 hu
   let p7:=nn (fun hu=>k538 a1 a9 a10 hu a3 p0 a8 p5 a0 p6 a4)
   let p8:=fun hu=>k103 p7 hu
   let p9:=nn (fun hu=>k68 a1 p5 hu)
   let p10:=fun hu=>k310 p9 hu
   k82 p8 a10 p10
  have k636:c 37 = 2 → c 2 = 2 → c 27 = 0 → c 40 ≠ 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k634 hu a0 a1 a2 a3 a4 a5
   let p1:=nn (fun hu=>k73 hu p0 a3)
   let p2:=fun hu=>k228 hu p1
   let p3:=fun hu=>k97 hu p1
   let p4:=fun hu=>k274 a2 hu
   let p5:=fun hu=>k368 a0 hu
   let p6:=nn (fun hu=>k72 p4 hu p5)
   let p7:=fun hu=>k152 hu p6
   let p8:=fun hu=>k359 hu a0
   let p9:=fun hu=>k333 hu a2
   let p10:=fun hu=>k262 a1 hu
   let p11:=nn (fun hu=>k42 p9 hu p10)
   let p12:=fun hu=>k159 p11 hu
   let p13:=fun hu=>k6 hu a1
   let p14:=fun hu=>k290 a2 hu
   let p15:=nn (fun hu=>k635 hu p2 p3 p7 p8 p12 p10 p13 p14 a4 a5)
   let p16:=fun hu=>k254 hu p15
   k633 p15 p16 p8 a1 a2 a3 a5
  have k637:c 32 = 1 → c 37 = 0 → c 2 = 2 → c 27 = 0 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k633 a0 p0 hu a2 a3 a4 a5)
   let p2:=fun hu=>k36 hu p1
   let p3:=nn (fun hu=>k421 a1 a4 hu p2)
   let p4:=fun hu=>k238 hu p3
   let p5:=fun hu=>k210 a0 hu
   let p6:=fun hu=>k476 hu
   let p7:=nn (fun hu=>k90 hu p5 p6)
   let p8:=fun hu=>k345 hu p7
   let p9:=fun hu=>k353 hu p1
   let p10:=nn (fun hu=>k26 p8 hu p9)
   let p11:=fun hu=>k192 p10 hu
   let p12:=fun hu=>k620 hu
   k29 p4 p11 p12
  have k638:c 2 = 2 → c 27 = 0 → c 40 ≠ 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k7 hu a0
   let p1:=fun hu=>k194 hu a1
   let p2:=fun hu=>k422 hu a2 p0 p1
   let p3:=fun hu=>k636 hu a0 a1 a2 a3 a4
   let p4:=nn (fun hu=>k67 hu p2 p3)
   let p5:=fun hu=>k637 hu p4 a0 a1 a2 a4
   let p6:=fun hu=>k169 a0 hu
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k253 hu p7
   let p9:=fun hu=>k287 p4 hu
   let p10:=nn (fun hu=>k73 p9 hu a2)
   let p11:=fun hu=>k98 hu p10
   let p12:=nn (fun hu=>k24 p8 p11 hu)
   let p13:=fun hu=>k307 p12 hu
   let p14:=nn (fun hu=>k82 hu a4 p13)
   let p15:=fun hu=>k336 hu p14
   let p16:=fun hu=>k333 hu a1
   let p17:=fun hu=>k262 a0 hu
   let p18:=nn (fun hu=>k42 p16 hu p17)
   let p19:=fun hu=>k159 p18 hu
   let p20:=nn (fun hu=>k487 p7 p19 hu)
   let p21:=fun hu=>k269 hu p20
   let p22:=fun hu=>k620 hu
   let p23:=nn (fun hu=>k29 p21 hu p22)
   let p24:=fun hu=>k318 p23 hu
   let p25:=fun hu=>k100 hu p20
   let p26:=fun hu=>k118 p7 hu
   let p27:=nn (fun hu=>k536 p18 hu p26 a3)
   let p28:=fun hu=>k297 hu p27
   let p29:=nn (fun hu=>k32 p25 p28 hu)
   let p30:=fun hu=>k233 p29 hu
   k65 p15 p24 p30
  have k639:c 14 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k26 hu a1 a0)
   k581 p0 a0
  have k640:c 40 = 1 → c 13 ≠ 1 → c 32 ≠ 1 → c 2 ≠ 2 → c 27 = 0 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a3)
   let p2:=fun hu=>k167 p1 hu
   let p3:=nn (fun hu=>k60 p2 a2 hu)
   let p4:=nn (fun hu=>k499 p3 p0 hu a5)
   let p5:=fun hu=>k305 p4 hu
   let p6:=nn (fun hu=>k82 p5 a6 hu)
   let p7:=nn (fun hu=>k568 p6 a5 hu a1)
   let p8:=fun hu=>k238 hu p7
   let p9:=fun hu=>k620 hu
   let p10:=nn (fun hu=>k29 p8 hu p9)
   let p11:=fun hu=>k318 p10 hu
   let p12:=fun hu=>k338 hu p6
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=fun hu=>k231 hu p13
   let p15:=fun hu=>k241 hu a4
   let p16:=fun hu=>k234 hu p13
   let p17:=fun hu=>k215 hu a4
   let p18:=fun hu=>k270 p10 hu
   let p19:=fun hu=>k229 hu a0
   let p20:=fun hu=>k371 hu
   let p21:=fun hu=>k374 hu
   let p22:=fun hu=>k192 hu p10
   let p23:=nn (fun hu=>k639 hu p22)
   let p24:=fun hu=>k27 hu p23
   let p25:=nn (fun hu=>k631 hu p23 p24)
   let p26:=fun hu=>k122 p25 hu
   let p27:=nn (fun hu=>k86 p21 p26 hu)
   let p28:=fun hu=>k237 hu p27
   let p29:=nn (fun hu=>k16 hu p20 p28)
   let p30:=fun hu=>k263 p29 hu
   let p31:=fun hu=>k267 p25 hu
   let p32:=nn (fun hu=>k77 p30 p31 hu)
   let p33:=fun hu=>k286 hu p32
   let p34:=fun hu=>k353 p23 hu
   let p35:=nn (fun hu=>k552 p18 p19 p33 p34 a2 p11 hu)
   let p36:=fun hu=>k190 hu p35
   let p37:=nn (fun hu=>k2 p17 hu p36)
   let p38:=fun hu=>k355 p37 hu
   let p39:=nn (fun hu=>k44 p16 p38 hu)
   let p40:=fun hu=>k199 hu p39
   let p41:=nn (fun hu=>k39 p15 hu p40)
   let p42:=fun hu=>k249 hu p41
   let p43:=fun hu=>k363 hu a4
   let p44:=nn (fun hu=>k566 a4 p11 p14 p16 hu p36 p9)
   let p45:=fun hu=>k155 p44 hu
   let p46:=fun hu=>k120 p3 hu
   let p47:=nn (fun hu=>k80 p45 hu p46)
   let p48:=fun hu=>k207 hu p47
   let p49:=nn (fun hu=>k47 p43 p48 hu)
   let p50:=fun hu=>k298 hu p49
   k32 p14 p42 p50
  have k641:c 13 ≠ 1 → c 32 ≠ 1 → c 37 ≠ 2 → c 2 ≠ 2 → c 27 = 0 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k371 hu
   let p1:=fun hu=>k374 hu
   let p2:=fun hu=>k640 hu a0 a1 a3 a4 a5 a6
   let p3:=nn (fun hu=>k73 hu p2 a5)
   let p4:=fun hu=>k97 hu p3
   let p5:=nn (fun hu=>k521 p4 a0 hu a1)
   let p6:=fun hu=>k203 p5 hu
   let p7:=fun hu=>k476 hu
   let p8:=nn (fun hu=>k90 p6 hu p7)
   let p9:=fun hu=>k346 hu p8
   let p10:=nn (fun hu=>k639 hu p9)
   let p11:=fun hu=>k27 hu p10
   let p12:=nn (fun hu=>k631 hu p10 p11)
   let p13:=fun hu=>k122 p12 hu
   let p14:=nn (fun hu=>k86 p1 p13 hu)
   let p15:=fun hu=>k237 hu p14
   let p16:=nn (fun hu=>k16 hu p0 p15)
   let p17:=fun hu=>k267 p12 hu
   let p18:=fun hu=>k299 p5 hu
   let p19:=fun hu=>k274 a4 hu
   let p20:=fun hu=>k287 hu p3
   let p21:=nn (fun hu=>k67 p20 hu a2)
   let p22:=fun hu=>k367 p21 hu
   let p23:=nn (fun hu=>k72 p19 p22 hu)
   let p24:=fun hu=>k353 p10 hu
   let p25:=nn (fun hu=>k527 p23 p20 hu p24)
   let p26:=fun hu=>k303 p25 hu
   let p27:=nn (fun hu=>k58 p18 p26 hu)
   let p28:=fun hu=>k286 p27 hu
   let p29:=nn (fun hu=>k77 hu p17 p28)
   k263 p16 p29
  have k642:c 18 ≠ 2 → c 39 = 2 → c 18 ≠ 1 → c 37 ≠ 0 → c 6 ≠ 1 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k527 a1 a3 hu a0)
   let p1:=fun hu=>k343 p0 hu
   let p2:=nn (fun hu=>k75 a5 p1 hu)
   let p3:=fun hu=>k134 p2 hu
   let p4:=nn (fun hu=>k35 hu a2 a0)
   let p5:=fun hu=>k282 hu p4
   let p6:=fun hu=>k600 p5 hu
   let p7:=nn (fun hu=>k562 p3 hu a0 p6)
   let p8:=fun hu=>k301 hu p7
   let p9:=nn (fun hu=>k15 hu a4 p8)
   let p10:=fun hu=>k203 p9 hu
   let p11:=fun hu=>k476 hu
   let p12:=nn (fun hu=>k90 p10 hu p11)
   let p13:=fun hu=>k346 hu p12
   let p14:=nn (fun hu=>k639 hu p13)
   let p15:=fun hu=>k351 hu p4
   let p16:=nn (fun hu=>k631 hu p14 p15)
   let p17:=fun hu=>k267 p16 hu
   let p18:=fun hu=>k286 p7 hu
   let p19:=nn (fun hu=>k77 hu p17 p18)
   let p20:=fun hu=>k263 hu p19
   let p21:=fun hu=>k371 hu
   let p22:=fun hu=>k374 hu
   let p23:=fun hu=>k122 p16 hu
   let p24:=nn (fun hu=>k86 p22 p23 hu)
   let p25:=fun hu=>k237 hu p24
   k16 p20 p21 p25
  have k643:c 32 ≠ 1 → c 37 ≠ 2 → c 2 ≠ 2 → c 27 = 0 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k274 a3 hu
   let p1:=nn (fun hu=>k641 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k98 p1 hu
   let p3:=nn (fun hu=>k73 hu p2 a4)
   let p4:=fun hu=>k287 hu p3
   let p5:=nn (fun hu=>k67 p4 hu a1)
   let p6:=fun hu=>k367 p5 hu
   let p7:=nn (fun hu=>k72 p0 p6 hu)
   let p8:=fun hu=>k358 hu p5
   let p9:=fun hu=>k246 hu p1
   let p10:=fun hu=>k290 a3 hu
   let p11:=nn (fun hu=>k642 hu p7 p8 p4 p9 p10)
   let p12:=fun hu=>k353 hu p11
   let p13:=nn (fun hu=>k639 p12 hu)
   let p14:=fun hu=>k192 p13 hu
   let p15:=fun hu=>k620 hu
   let p16:=nn (fun hu=>k29 hu p14 p15)
   let p17:=fun hu=>k317 p16 hu
   let p18:=nn (fun hu=>k613 hu p12)
   let p19:=fun hu=>k285 hu p18
   let p20:=fun hu=>k346 p13 hu
   let p21:=fun hu=>k476 hu
   let p22:=nn (fun hu=>k90 hu p20 p21)
   let p23:=fun hu=>k203 hu p22
   let p24:=nn (fun hu=>k15 p23 p9 hu)
   let p25:=fun hu=>k301 p24 hu
   let p26:=nn (fun hu=>k58 hu p19 p25)
   let p27:=fun hu=>k302 hu p26
   let p28:=fun hu=>k153 hu p7
   let p29:=nn (fun hu=>k28 p27 hu p28)
   let p30:=fun hu=>k343 p29 hu
   let p31:=nn (fun hu=>k75 p10 p30 hu)
   let p32:=fun hu=>k134 p31 hu
   let p33:=fun hu=>k584 hu p32 p19 p23
   let p34:=fun hu=>k150 p24 hu
   let p35:=nn (fun hu=>k19 hu p33 p34)
   let p36:=fun hu=>k112 p35 hu
   let p37:=fun hu=>k215 hu a3
   let p38:=fun hu=>k398 hu p37 p33 p32
   let p39:=nn (fun hu=>k44 p36 hu p38)
   let p40:=fun hu=>k235 p39 hu
   let p41:=fun hu=>k103 p35 hu
   let p42:=nn (fun hu=>k82 p41 a5 hu)
   let p43:=fun hu=>k338 hu p42
   k65 p17 p40 p43
  have k644:c 18 = 2 → c 14 ≠ 0 → c 37 = 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k36 hu a0
   let p1:=nn (fun hu=>k421 a2 a3 hu p0)
   let p2:=fun hu=>k238 hu p1
   let p3:=fun hu=>k353 hu a0
   let p4:=nn (fun hu=>k639 p3 hu)
   let p5:=fun hu=>k192 p4 hu
   let p6:=fun hu=>k620 hu
   k29 p2 p5 p6
  have k645:c 38 ≠ 0 → c 10 ≠ 2 → c 32 = 1 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k563 hu a3 a0 a2
   let p1:=nn (fun hu=>k19 hu p0 a1)
   let p2:=fun hu=>k254 hu a2
   let p3:=fun hu=>k568 hu a3 a0 p2
   let p4:=nn (fun hu=>k82 hu a4 p3)
   k103 p1 p4
  have k646:c 37 ≠ 2 → c 2 ≠ 2 → c 27 = 0 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k643 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k168 hu p0
   let p2:=nn (fun hu=>k4 hu p1 a1)
   let p3:=fun hu=>k171 p2 hu
   let p4:=nn (fun hu=>k73 p3 hu a3)
   let p5:=fun hu=>k229 hu p4
   let p6:=fun hu=>k210 p0 hu
   let p7:=fun hu=>k476 hu
   let p8:=nn (fun hu=>k90 hu p6 p7)
   let p9:=fun hu=>k345 hu p8
   let p10:=fun hu=>k194 hu a2
   let p11:=fun hu=>k422 hu a3 p1 p10
   let p12:=nn (fun hu=>k67 hu p11 a0)
   let p13:=fun hu=>k644 hu p9 p12 a3
   let p14:=fun hu=>k620 hu
   let p15:=fun hu=>k371 hu
   let p16:=fun hu=>k374 hu
   let p17:=fun hu=>k357 hu p12
   let p18:=nn (fun hu=>k35 p17 hu p13)
   let p19:=fun hu=>k352 hu p18
   let p20:=nn (fun hu=>k639 hu p19)
   let p21:=nn (fun hu=>k631 hu p20 p9)
   let p22:=fun hu=>k122 p21 hu
   let p23:=nn (fun hu=>k86 p16 p22 hu)
   let p24:=fun hu=>k237 hu p23
   let p25:=nn (fun hu=>k16 hu p15 p24)
   let p26:=fun hu=>k263 p25 hu
   let p27:=fun hu=>k267 p21 hu
   let p28:=nn (fun hu=>k77 p26 p27 hu)
   let p29:=fun hu=>k286 hu p28
   let p30:=nn (fun hu=>k561 p5 hu p13 p14 p29)
   let p31:=fun hu=>k259 hu p30
   let p32:=nn (fun hu=>k645 hu p31 p0 a3 a4)
   let p33:=fun hu=>k238 hu p32
   let p34:=nn (fun hu=>k29 p33 hu p14)
   let p35:=fun hu=>k318 p34 hu
   let p36:=fun hu=>k308 p32 hu
   let p37:=nn (fun hu=>k82 p36 a4 hu)
   let p38:=fun hu=>k338 hu p37
   let p39:=nn (fun hu=>k65 hu p35 p38)
   let p40:=fun hu=>k231 hu p39
   let p41:=fun hu=>k234 hu p39
   let p42:=fun hu=>k145 hu p8
   let p43:=fun hu=>k190 hu p30
   k566 a2 p35 p40 p41 p42 p43 p14
  have k647:c 16 = 1 → c 32 = 1 → c 18 ≠ 2 → c 27 = 0 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k318 a0 hu
   let p1:=fun hu=>k210 a1 hu
   let p2:=fun hu=>k476 hu
   let p3:=nn (fun hu=>k90 hu p1 p2)
   let p4:=fun hu=>k145 hu p3
   let p5:=fun hu=>k270 a0 hu
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k239 a0 hu
   let p8:=fun hu=>k371 hu
   let p9:=fun hu=>k374 hu
   let p10:=fun hu=>k192 hu a0
   let p11:=nn (fun hu=>k639 hu p10)
   let p12:=fun hu=>k27 hu p11
   let p13:=nn (fun hu=>k631 hu p11 p12)
   let p14:=fun hu=>k122 p13 hu
   let p15:=nn (fun hu=>k86 p9 p14 hu)
   let p16:=fun hu=>k237 hu p15
   let p17:=nn (fun hu=>k16 hu p8 p16)
   let p18:=fun hu=>k263 p17 hu
   let p19:=fun hu=>k267 p13 hu
   let p20:=nn (fun hu=>k77 p18 p19 hu)
   let p21:=fun hu=>k286 hu p20
   let p22:=nn (fun hu=>k557 p6 p7 a1 p0 hu a2 p21)
   let p23:=fun hu=>k259 hu p22
   let p24:=nn (fun hu=>k645 hu p23 a1 a4 a5)
   let p25:=fun hu=>k308 p24 hu
   let p26:=nn (fun hu=>k82 p25 a5 hu)
   let p27:=fun hu=>k338 hu p26
   let p28:=nn (fun hu=>k65 hu p0 p27)
   let p29:=fun hu=>k231 hu p28
   let p30:=fun hu=>k234 hu p28
   let p31:=fun hu=>k190 hu p22
   let p32:=fun hu=>k31 a0 hu
   k566 a3 p0 p29 p30 p4 p31 p32
  have k648:c 27 = 0 → c 40 ≠ 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k638 hu a0 a1 a2 a3
   let p1:=fun hu=>k274 a0 hu
   let p2:=nn (fun hu=>k646 hu p0 a0 a1 a3)
   let p3:=fun hu=>k368 p2 hu
   let p4:=nn (fun hu=>k72 p1 hu p3)
   let p5:=fun hu=>k152 hu p4
   let p6:=fun hu=>k359 hu p2
   let p7:=fun hu=>k541 hu a0 p0 p5 p6
   let p8:=nn (fun hu=>k73 p7 hu a1)
   let p9:=fun hu=>k98 hu p8
   let p10:=nn (fun hu=>k640 p8 p9 hu p0 a0 a1 a3)
   let p11:=fun hu=>k119 p10 hu
   let p12:=fun hu=>k647 hu p10 p6 a0 a1 a3
   let p13:=fun hu=>k620 hu
   let p14:=nn (fun hu=>k29 hu p12 p13)
   let p15:=fun hu=>k238 p14 hu
   let p16:=nn (fun hu=>k645 p15 hu p10 a1 a3)
   let p17:=fun hu=>k259 p16 hu
   let p18:=fun hu=>k229 hu p8
   let p19:=nn (fun hu=>k561 p18 p17 p6 p13 hu)
   let p20:=fun hu=>k59 hu p19
   let p21:=fun hu=>k61 p10 hu
   let p22:=nn (fun hu=>k423 a1 p11 p15 a0 p17 p20 hu p21)
   let p23:=fun hu=>k352 hu p22
   let p24:=nn (fun hu=>k639 hu p23)
   let p25:=fun hu=>k191 hu p14
   let p26:=nn (fun hu=>k631 hu p24 p25)
   let p27:=fun hu=>k267 p26 hu
   let p28:=fun hu=>k286 p19 hu
   let p29:=nn (fun hu=>k77 hu p27 p28)
   let p30:=fun hu=>k263 hu p29
   let p31:=fun hu=>k371 hu
   let p32:=fun hu=>k374 hu
   let p33:=fun hu=>k122 p26 hu
   let p34:=nn (fun hu=>k86 p32 p33 hu)
   let p35:=fun hu=>k237 hu p34
   k16 p30 p31 p35
  have k649:c 5 = 1 → c 44 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=nn (fun hu=>k77 hu p0 a1)
   let p2:=fun hu=>k263 hu p1
   let p3:=fun hu=>k371 hu
   let p4:=fun hu=>k374 hu
   let p5:=fun hu=>k122 a0 hu
   let p6:=nn (fun hu=>k86 p4 p5 hu)
   let p7:=fun hu=>k237 hu p6
   k16 p2 p3 p7
  have k650:c 49 ≠ 2 → c 16 = 0 → c 37 = 2 → c 40 ≠ 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k648 hu a3 a4 a5
   let p1:=nn (fun hu=>k51 p0 hu a4)
   let p2:=fun hu=>k359 hu a2
   let p3:=fun hu=>k30 a1 hu
   let p4:=nn (fun hu=>k562 a0 hu p2 p3)
   let p5:=fun hu=>k286 p4 hu
   let p6:=fun hu=>k649 hu p5
   let p7:=fun hu=>k191 hu a1
   let p8:=fun hu=>k631 p6 hu p7
   let p9:=nn (fun hu=>k639 p8 hu)
   let p10:=fun hu=>k346 p9 hu
   let p11:=fun hu=>k476 hu
   let p12:=nn (fun hu=>k90 hu p10 p11)
   let p13:=fun hu=>k203 hu p12
   let p14:=fun hu=>k301 hu p4
   let p15:=nn (fun hu=>k15 p13 hu p14)
   let p16:=fun hu=>k238 a1 hu
   let p17:=fun hu=>k246 p15 hu
   let p18:=fun hu=>k568 hu a3 p16 p17
   let p19:=nn (fun hu=>k82 hu a5 p18)
   let p20:=fun hu=>k305 hu p19
   let p21:=nn (fun hu=>k504 p15 p20 hu)
   let p22:=fun hu=>k59 hu p4
   let p23:=fun hu=>k584 hu a0 p22 p13
   let p24:=fun hu=>k275 p1 hu
   let p25:=fun hu=>k368 a2 hu
   let p26:=nn (fun hu=>k72 hu p24 p25)
   let p27:=fun hu=>k151 hu p26
   let p28:=fun hu=>k168 hu p21
   let p29:=fun hu=>k119 p21 hu
   let p30:=nn (fun hu=>k559 p27 p22 a0 a4 a3 hu p16 p28 p29)
   let p31:=fun hu=>k296 hu p30
   let p32:=fun hu=>k206 p30 hu
   let p33:=nn (fun hu=>k80 p32 p29 hu)
   let p34:=fun hu=>k157 hu p33
   let p35:=nn (fun hu=>k386 a1 p31 hu p34)
   let p36:=fun hu=>k235 hu p35
   let p37:=fun hu=>k269 a1 hu
   let p38:=nn (fun hu=>k37 p37 hu p34)
   let p39:=fun hu=>k101 hu p38
   k511 p1 p21 p0 p23 p27 p16 a5 p36 p39 a0
  have k651:c 23 = 2 → c 32 ≠ 1 → c 35 ≠ 0 → c 19 ≠ 0 → c 37 = 2 → c 39 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k199 hu a0
   let p1:=nn (fun hu=>k505 a4 p0 a1 a5 a6 a3 hu)
   let p2:=fun hu=>k236 a0 hu
   let p3:=nn (fun hu=>k65 a2 hu p2)
   k232 p1 p3
  have k652:c 16 = 0 → c 37 = 2 → c 40 ≠ 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k648 hu a2 a3 a4
   let p1:=nn (fun hu=>k51 p0 hu a3)
   let p2:=fun hu=>k216 hu p1
   let p3:=nn (fun hu=>k650 hu a0 a1 a2 a3 a4)
   let p4:=fun hu=>k190 hu p3
   let p5:=nn (fun hu=>k2 hu p2 p4)
   let p6:=fun hu=>k354 p5 hu
   let p7:=fun hu=>k238 a0 hu
   let p8:=fun hu=>k259 hu p3
   let p9:=fun hu=>k645 p7 p8 hu a2 a4
   let p10:=fun hu=>k317 a0 hu
   let p11:=fun hu=>k269 a0 hu
   let p12:=fun hu=>k275 p1 hu
   let p13:=fun hu=>k651 hu p9 p10 p11 a1 p12 a3
   let p14:=nn (fun hu=>k44 p6 hu p13)
   let p15:=fun hu=>k113 hu p14
   let p16:=nn (fun hu=>k19 hu p15 p8)
   let p17:=fun hu=>k103 p16 hu
   let p18:=fun hu=>k235 p14 hu
   let p19:=nn (fun hu=>k65 p10 p18 hu)
   let p20:=fun hu=>k338 p19 hu
   k82 p17 a4 p20
  have k653:c 47 = 0 → c 23 ≠ 0 → c 10 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 hu a0
   let p1:=nn (fun hu=>k19 p0 hu a2)
   let p2:=fun hu=>k113 p1 hu
   let p3:=fun hu=>k336 hu a0
   let p4:=nn (fun hu=>k65 p3 a3 hu)
   let p5:=fun hu=>k236 hu p4
   k44 a1 p2 p5
  have k654:c 37 = 2 → c 40 ≠ 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k652 hu a0 a1 a2 a3
   let p1:=fun hu=>k620 hu
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k239 p2 hu
   let p4:=fun hu=>k648 hu a1 a2 a3
   let p5:=nn (fun hu=>k51 p4 hu a2)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k359 hu a0
   let p8:=fun hu=>k192 hu p2
   let p9:=nn (fun hu=>k639 hu p8)
   let p10:=fun hu=>k27 hu p9
   let p11:=nn (fun hu=>k631 hu p9 p10)
   let p12:=nn (fun hu=>k649 p11 hu)
   let p13:=fun hu=>k286 hu p12
   let p14:=nn (fun hu=>k561 p3 hu p7 p1 p13)
   let p15:=fun hu=>k190 hu p14
   let p16:=nn (fun hu=>k2 hu p6 p15)
   let p17:=fun hu=>k354 p16 hu
   let p18:=fun hu=>k259 hu p14
   let p19:=fun hu=>k318 p2 hu
   let p20:=fun hu=>k653 hu p17 p18 p19
   let p21:=nn (fun hu=>k82 p20 a3 hu)
   let p22:=fun hu=>k310 hu p21
   let p23:=nn (fun hu=>k68 hu p3 p22)
   let p24:=fun hu=>k228 p23 hu
   let p25:=nn (fun hu=>k73 p24 hu a1)
   let p26:=fun hu=>k98 hu p25
   let p27:=fun hu=>k307 hu p21
   let p28:=nn (fun hu=>k24 hu p26 p27)
   let p29:=fun hu=>k253 p28 hu
   let p30:=fun hu=>k195 hu p5
   let p31:=fun hu=>k223 hu a0
   let p32:=nn (fun hu=>k3 hu p30 p31)
   let p33:=fun hu=>k311 p32 hu
   let p34:=fun hu=>k172 hu p25
   let p35:=nn (fun hu=>k4 p33 p34 hu)
   let p36:=fun hu=>k169 p35 hu
   let p37:=nn (fun hu=>k60 p29 hu p36)
   let p38:=fun hu=>k210 p37 hu
   let p39:=fun hu=>k476 hu
   let p40:=nn (fun hu=>k90 hu p38 p39)
   let p41:=fun hu=>k145 hu p40
   let p42:=fun hu=>k270 p2 hu
   let p43:=fun hu=>k334 hu p5
   let p44:=fun hu=>k262 p35 hu
   let p45:=nn (fun hu=>k42 hu p43 p44)
   let p46:=fun hu=>k158 p45 hu
   let p47:=fun hu=>k119 p37 hu
   let p48:=nn (fun hu=>k80 p46 p47 hu)
   let p49:=fun hu=>k157 hu p48
   k37 p41 p42 p49
  have k655:c 47 = 2 → c 35 ≠ 1 → c 37 ≠ 2 → c 42 ≠ 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k338 hu a0
   let p1:=nn (fun hu=>k65 hu a1 p0)
   let p2:=fun hu=>k317 hu p1
   let p3:=fun hu=>k620 hu
   let p4:=nn (fun hu=>k29 p2 hu p3)
   let p5:=fun hu=>k239 p4 hu
   let p6:=fun hu=>k310 hu a0
   let p7:=nn (fun hu=>k68 hu p5 p6)
   let p8:=fun hu=>k326 hu p7
   let p9:=fun hu=>k192 hu p4
   let p10:=nn (fun hu=>k639 hu p9)
   let p11:=fun hu=>k353 p10 hu
   let p12:=nn (fun hu=>k35 p8 hu p11)
   let p13:=nn (fun hu=>k571 p12 a4 hu a2)
   let p14:=fun hu=>k342 p13 hu
   let p15:=fun hu=>k27 hu p10
   let p16:=nn (fun hu=>k631 hu p10 p15)
   let p17:=nn (fun hu=>k649 p16 hu)
   let p18:=fun hu=>k286 hu p17
   let p19:=nn (fun hu=>k561 p5 hu p11 p3 p18)
   let p20:=fun hu=>k134 hu p19
   k75 p14 a3 p20
  have k656:c 14 = 2 → c 49 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k353 a0 hu
   let p1:=fun hu=>k193 a0 hu
   let p2:=nn (fun hu=>k562 a1 hu p0 p1)
   let p3:=fun hu=>k27 hu a0
   let p4:=nn (fun hu=>k631 hu a0 p3)
   let p5:=nn (fun hu=>k649 p4 hu)
   k286 p2 p5
  have k657:c 10 ≠ 2 → c 47 = 0 → c 35 ≠ 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 hu a1
   let p1:=nn (fun hu=>k19 p0 hu a0)
   let p2:=nn (fun hu=>k653 a1 hu a0 a2)
   let p3:=fun hu=>k354 hu p2
   let p4:=nn (fun hu=>k2 p3 a3 hu)
   let p5:=fun hu=>k190 p4 hu
   let p6:=fun hu=>k656 hu p5
   let p7:=nn (fun hu=>k613 hu p6)
   let p8:=fun hu=>k285 hu p7
   let p9:=nn (fun hu=>k584 p1 p5 p8 hu)
   let p10:=nn (fun hu=>k639 p6 hu)
   let p11:=fun hu=>k346 p10 hu
   let p12:=fun hu=>k476 hu
   let p13:=nn (fun hu=>k90 hu p11 p12)
   k203 p9 p13
  have k658:c 35 ≠ 1 → c 37 ≠ 2 → c 25 ≠ 1 → c 22 ≠ 1 → c 42 ≠ 1 → c 39 ≠ 1 → c 0 ≠ 1 → c 40 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k655 hu a0 a1 a4 a5
   let p1:=nn (fun hu=>k82 hu a8 p0)
   let p2:=nn (fun hu=>k657 hu p1 a0 a6)
   let p3:=fun hu=>k259 p2 hu
   let p4:=fun hu=>k656 hu p3
   let p5:=nn (fun hu=>k639 p4 hu)
   let p6:=fun hu=>k192 p5 hu
   let p7:=fun hu=>k620 hu
   let p8:=nn (fun hu=>k29 hu p6 p7)
   let p9:=fun hu=>k308 hu p1
   let p10:=fun hu=>k352 p5 hu
   let p11:=fun hu=>k421 hu a7 p9 p10
   let p12:=nn (fun hu=>k67 p11 hu a1)
   let p13:=fun hu=>k288 p12 hu
   let p14:=nn (fun hu=>k73 hu p13 a7)
   let p15:=fun hu=>k171 hu p14
   let p16:=fun hu=>k346 p5 hu
   let p17:=fun hu=>k476 hu
   let p18:=nn (fun hu=>k90 hu p16 p17)
   let p19:=fun hu=>k203 hu p18
   let p20:=fun hu=>k21 hu p2
   let p21:=nn (fun hu=>k520 p1 p19 p20 hu)
   let p22:=fun hu=>k168 hu p21
   let p23:=nn (fun hu=>k4 p15 p22 hu)
   let p24:=fun hu=>k262 p23 hu
   let p25:=nn (fun hu=>k42 hu a3 p24)
   let p26:=fun hu=>k158 p25 hu
   let p27:=fun hu=>k119 p21 hu
   let p28:=nn (fun hu=>k80 p26 p27 hu)
   let p29:=fun hu=>k157 hu p28
   let p30:=nn (fun hu=>k386 p8 hu a0 p29)
   let p31:=fun hu=>k208 hu p28
   let p32:=nn (fun hu=>k47 hu a2 p31)
   k296 p30 p32
  have k659:c 49 ≠ 2 → c 40 ≠ 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k656 hu a0
   let p1:=nn (fun hu=>k613 hu p0)
   let p2:=fun hu=>k285 hu p1
   let p3:=nn (fun hu=>k639 p0 hu)
   let p4:=fun hu=>k346 p3 hu
   let p5:=fun hu=>k476 hu
   let p6:=nn (fun hu=>k90 hu p4 p5)
   let p7:=fun hu=>k203 hu p6
   let p8:=fun hu=>k584 hu a0 p2 p7
   let p9:=fun hu=>k145 hu p6
   let p10:=fun hu=>k654 hu a1 a2 a3
   let p11:=fun hu=>k648 hu a1 a2 a3
   let p12:=nn (fun hu=>k51 p11 hu a2)
   let p13:=fun hu=>k364 hu p12
   let p14:=fun hu=>k334 hu p12
   let p15:=fun hu=>k291 p12 hu
   let p16:=fun hu=>k275 p12 hu
   let p17:=fun hu=>k216 hu p12
   let p18:=nn (fun hu=>k658 hu p10 p13 p14 p15 p16 p17 a1 a3)
   let p19:=fun hu=>k235 hu p18
   let p20:=fun hu=>k232 hu p18
   let p21:=nn (fun hu=>k507 hu a2 p8 p7 p9 a3 p19 p20 a0)
   let p22:=fun hu=>k254 hu p21
   let p23:=fun hu=>k168 hu p21
   let p24:=fun hu=>k119 p21 hu
   let p25:=fun hu=>k61 p21 hu
   let p26:=fun hu=>k192 p3 hu
   let p27:=fun hu=>k620 hu
   let p28:=nn (fun hu=>k29 hu p26 p27)
   let p29:=fun hu=>k238 p28 hu
   let p30:=fun hu=>k352 p3 hu
   let p31:=fun hu=>k421 hu a1 p29 p30
   let p32:=fun hu=>k508 hu p22 p23 p24 p25 p31 p30 a2 p8 p2 p29 a3 p19 p20 a0
   let p33:=nn (fun hu=>k645 p29 hu p21 a1 a3)
   let p34:=fun hu=>k114 p33 hu
   k44 p32 p19 p34
  have k660:c 40 ≠ 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k648 hu a0 a1 a2
   let p1:=nn (fun hu=>k51 p0 hu a1)
   let p2:=fun hu=>k242 hu p1
   let p3:=fun hu=>k216 hu p1
   let p4:=nn (fun hu=>k659 hu a0 a1 a2)
   let p5:=fun hu=>k190 hu p4
   let p6:=nn (fun hu=>k2 hu p3 p5)
   let p7:=fun hu=>k354 p6 hu
   let p8:=fun hu=>k654 hu a0 a1 a2
   let p9:=fun hu=>k364 hu p1
   let p10:=fun hu=>k334 hu p1
   let p11:=fun hu=>k291 p1 hu
   let p12:=fun hu=>k275 p1 hu
   let p13:=nn (fun hu=>k658 hu p8 p9 p10 p11 p12 p3 a0 a2)
   let p14:=fun hu=>k235 hu p13
   let p15:=nn (fun hu=>k44 p7 p14 hu)
   let p16:=fun hu=>k199 hu p15
   let p17:=nn (fun hu=>k39 hu p2 p16)
   let p18:=fun hu=>k248 hu p17
   let p19:=fun hu=>k232 hu p13
   let p20:=nn (fun hu=>k32 p18 p19 hu)
   let p21:=fun hu=>k298 p20 hu
   let p22:=fun hu=>k318 hu p13
   let p23:=fun hu=>k620 hu
   let p24:=nn (fun hu=>k29 hu p22 p23)
   let p25:=fun hu=>k269 p24 hu
   let p26:=fun hu=>k489 hu p21 p25 p19
   let p27:=fun hu=>k238 p24 hu
   let p28:=fun hu=>k134 hu p4
   let p29:=nn (fun hu=>k75 hu p11 p28)
   let p30:=fun hu=>k342 hu p29
   let p31:=fun hu=>k259 hu p4
   let p32:=fun hu=>k569 a0 p27 p30 a1 hu p31 p5 p23
   let p33:=fun hu=>k571 hu p12 p30 p8
   let p34:=fun hu=>k421 hu a0 p27 p33
   let p35:=nn (fun hu=>k67 p34 hu p8)
   let p36:=fun hu=>k288 p35 hu
   let p37:=nn (fun hu=>k73 hu p36 a0)
   let p38:=fun hu=>k171 hu p37
   let p39:=fun hu=>k102 p20 hu
   let p40:=fun hu=>k416 hu p18 p9 p39
   let p41:=nn (fun hu=>k80 p40 p26 hu)
   let p42:=fun hu=>k160 hu p41
   k488 p26 p32 p38 p42 p25
  have k661:c 27 = 1 → c 17 ≠ 1 → c 20 ≠ 2 → c 25 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k39 hu p0 a2)
   let p2:=fun hu=>k248 hu p1
   let p3:=fun hu=>k364 hu a0
   let p4:=nn (fun hu=>k47 a3 p3 hu)
   let p5:=fun hu=>k298 hu p4
   k32 p2 a1 p5
  have k662:c 27 = 0 → c 39 ≠ 1 → c 37 ≠ 0 → c 49 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=fun hu=>k134 hu a3
   let p2:=nn (fun hu=>k75 p0 hu p1)
   let p3:=fun hu=>k343 hu p2
   let p4:=fun hu=>k274 a0 hu
   let p5:=nn (fun hu=>k72 p4 a1 hu)
   let p6:=fun hu=>k153 hu p5
   let p7:=nn (fun hu=>k28 hu p3 p6)
   let p8:=fun hu=>k302 p7 hu
   let p9:=fun hu=>k108 hu a3
   let p10:=nn (fun hu=>k58 p8 hu p9)
   let p11:=nn (fun hu=>k527 p5 a2 p3 hu)
   let p12:=fun hu=>k353 hu p11
   let p13:=nn (fun hu=>k613 hu p12)
   k285 p10 p13
  have k663:c 16 ≠ 0 → c 16 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k29 a0 a1 hu)
   k620 p0
  have k664:c 55 ≠ 0 → c 55 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k90 a0 a1 hu)
   k476 p0
  have k665:c 31 ≠ 2 → c 18 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k562 a2 a0 a1 hu)
   k620 p0
  have k666:c 17 ≠ 0 → c 35 ≠ 1 → c 19 ≠ 0 → c 27 = 0 → c 0 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k566 a3 a1 a0 a5 a2 a4 hu)
   k620 p0
  have k667:c 32 = 1 → c 38 ≠ 0 → c 40 ≠ 2 → c 15 ≠ 0 → c 27 ≠ 2 → c 10 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k569 a2 a1 a3 a4 a0 a5 a6 hu)
   k600 a3 p0
  have k668:c 32 = 1 → c 15 ≠ 0 → c 42 ≠ 2 → c 0 ≠ 2 → c 27 ≠ 2 → c 38 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k570 a5 a1 a4 a0 a6 a3 a2 hu)
   k600 a1 p0
  have k669:c 23 = 2 → c 27 = 1 → c 25 ≠ 0 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 hu a0
   let p1:=nn (fun hu=>k661 a1 hu p0 a2)
   let p2:=fun hu=>k236 a0 hu
   let p3:=nn (fun hu=>k65 a3 hu p2)
   k232 p1 p3
  have k670:c 35 ≠ 1 → c 42 ≠ 1 → c 0 ≠ 1 → c 39 ≠ 1 → c 10 ≠ 2 → c 37 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k657 a4 hu a0 a2
   let p1:=fun hu=>k655 hu a0 a5 a1 a3
   k82 p0 a6 p1
  have k671:c 37 ≠ 0 → c 25 ≠ 0 → c 35 ≠ 0 → c 49 = 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k660 hu a4 a5)
   let p1:=fun hu=>k289 hu p0
   let p2:=nn (fun hu=>k67 a0 hu p1)
   let p3:=fun hu=>k367 p2 hu
   let p4:=fun hu=>k662 hu p3 a0 a3
   let p5:=nn (fun hu=>k51 p4 hu a4)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k190 hu a3
   let p8:=nn (fun hu=>k2 hu p6 p7)
   let p9:=fun hu=>k354 p8 hu
   let p10:=fun hu=>k291 p5 hu
   let p11:=fun hu=>k259 hu a3
   let p12:=nn (fun hu=>k670 hu p10 p6 p3 p11 p1 a5)
   let p13:=fun hu=>k235 hu p12
   let p14:=fun hu=>k669 hu p5 a1 a2
   k44 p9 p13 p14
  have k672:c 25 ≠ 0 → c 38 = 1 → c 49 = 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k239 hu a1
   let p1:=nn (fun hu=>k663 hu p0)
   let p2:=fun hu=>k317 p1 hu
   let p3:=nn (fun hu=>k671 hu a0 p2 a2 a3 a4)
   let p4:=fun hu=>k357 hu p3
   let p5:=fun hu=>k327 hu a1
   let p6:=nn (fun hu=>k35 p4 p5 hu)
   let p7:=fun hu=>k353 hu p6
   let p8:=nn (fun hu=>k613 hu p7)
   let p9:=fun hu=>k285 hu p8
   let p10:=fun hu=>k108 hu a2
   let p11:=nn (fun hu=>k58 hu p9 p10)
   let p12:=fun hu=>k302 hu p11
   let p13:=fun hu=>k284 hu p6
   let p14:=nn (fun hu=>k28 p12 hu p13)
   let p15:=fun hu=>k343 p14 hu
   let p16:=fun hu=>k134 hu a2
   let p17:=nn (fun hu=>k75 hu p15 p16)
   let p18:=fun hu=>k290 hu p17
   let p19:=nn (fun hu=>k51 p18 hu a3)
   let p20:=fun hu=>k216 hu p19
   let p21:=fun hu=>k190 hu a2
   let p22:=nn (fun hu=>k2 hu p20 p21)
   let p23:=fun hu=>k354 p22 hu
   let p24:=fun hu=>k152 p14 hu
   let p25:=fun hu=>k259 hu a2
   let p26:=nn (fun hu=>k660 hu a3 a4)
   let p27:=fun hu=>k289 hu p26
   let p28:=nn (fun hu=>k670 hu p15 p20 p24 p25 p27 a4)
   let p29:=fun hu=>k235 hu p28
   let p30:=fun hu=>k669 hu p19 a0 p2
   k44 p23 p29 p30
  have k673:c 38 ≠ 0 → c 49 = 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k660 hu a2 a3)
   let p1:=fun hu=>k230 hu p0
   let p2:=nn (fun hu=>k68 a0 hu p1)
   let p3:=nn (fun hu=>k672 hu p2 a1 a2 a3)
   let p4:=fun hu=>k48 p3 hu
   let p5:=fun hu=>k239 hu p2
   let p6:=nn (fun hu=>k663 hu p5)
   let p7:=fun hu=>k269 p6 hu
   let p8:=fun hu=>k363 p3 hu
   let p9:=nn (fun hu=>k51 p8 hu a2)
   let p10:=fun hu=>k291 p9 hu
   let p11:=fun hu=>k216 hu p9
   let p12:=fun hu=>k275 p9 hu
   let p13:=fun hu=>k259 hu a1
   let p14:=fun hu=>k289 hu p0
   let p15:=nn (fun hu=>k670 hu p10 p11 p12 p13 p14 a3)
   let p16:=fun hu=>k232 hu p15
   let p17:=fun hu=>k489 hu p4 p7 p16
   let p18:=fun hu=>k134 hu a1
   let p19:=nn (fun hu=>k75 hu p10 p18)
   let p20:=fun hu=>k342 hu p19
   let p21:=fun hu=>k190 hu a1
   let p22:=fun hu=>k668 hu p20 p18 p21 a2 a0 p13
   let p23:=fun hu=>k206 p3 hu
   let p24:=nn (fun hu=>k80 p23 p17 hu)
   let p25:=fun hu=>k160 hu p24
   let p26:=nn (fun hu=>k488 p17 p22 hu p25 p7)
   let p27:=fun hu=>k327 hu p2
   let p28:=nn (fun hu=>k382 p0 p25 p8 hu p20 p27)
   k5 p26 p28
  have k674:c 27 = 1 → c 35 ≠ 1 → c 10 ≠ 2 → c 37 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=fun hu=>k216 hu a0
   let p2:=fun hu=>k275 a0 hu
   k670 a1 p0 p1 p2 a2 a3 a4
  have k675:c 49 = 2 → c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k673 hu a0 a1 a2)
   let p1:=fun hu=>k238 hu p0
   let p2:=nn (fun hu=>k663 p1 hu)
   let p3:=fun hu=>k318 p2 hu
   let p4:=fun hu=>k259 hu a0
   let p5:=nn (fun hu=>k660 hu a1 a2)
   let p6:=fun hu=>k289 hu p5
   let p7:=fun hu=>k674 hu p3 p4 p6 a2
   let p8:=nn (fun hu=>k51 hu p7 a1)
   let p9:=fun hu=>k363 hu p8
   let p10:=fun hu=>k308 p0 hu
   let p11:=nn (fun hu=>k82 p10 a2 hu)
   let p12:=fun hu=>k338 hu p11
   let p13:=nn (fun hu=>k65 hu p3 p12)
   let p14:=fun hu=>k231 hu p13
   let p15:=fun hu=>k241 hu p8
   let p16:=fun hu=>k234 hu p13
   let p17:=fun hu=>k215 hu p8
   let p18:=fun hu=>k190 hu a0
   let p19:=nn (fun hu=>k2 p17 hu p18)
   let p20:=fun hu=>k355 p19 hu
   let p21:=nn (fun hu=>k44 p16 p20 hu)
   let p22:=fun hu=>k199 hu p21
   let p23:=nn (fun hu=>k39 p15 hu p22)
   let p24:=fun hu=>k249 hu p23
   let p25:=nn (fun hu=>k32 p14 p24 hu)
   let p26:=fun hu=>k298 p25 hu
   let p27:=nn (fun hu=>k47 p9 hu p26)
   let p28:=fun hu=>k207 p27 hu
   let p29:=fun hu=>k333 hu p8
   let p30:=nn (fun hu=>k666 p14 p3 hu p8 p18 p16)
   let p31:=fun hu=>k155 p30 hu
   let p32:=nn (fun hu=>k80 p31 p28 hu)
   let p33:=fun hu=>k120 hu p32
   let p34:=fun hu=>k420 hu p28 p29 p33
   let p35:=fun hu=>k173 hu p5
   let p36:=nn (fun hu=>k4 hu p34 p35)
   let p37:=fun hu=>k145 p30 hu
   let p38:=nn (fun hu=>k664 p37 hu)
   let p39:=fun hu=>k210 hu p38
   let p40:=nn (fun hu=>k60 hu p39 p33)
   k167 p36 p40
  have k676:c 47 = 0 → c 10 ≠ 1 → c 6 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k24 p0 hu a3)
   let p2:=nn (fun hu=>k520 a0 a2 a1 hu)
   k254 p1 p2
  have k677:c 27 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k675 hu a0 a1
   let p1:=fun hu=>k656 hu p0
   let p2:=nn (fun hu=>k613 hu p1)
   let p3:=fun hu=>k285 hu p2
   let p4:=nn (fun hu=>k639 p1 hu)
   let p5:=fun hu=>k346 p4 hu
   let p6:=nn (fun hu=>k664 hu p5)
   let p7:=fun hu=>k203 hu p6
   let p8:=fun hu=>k584 hu p0 p3 p7
   let p9:=nn (fun hu=>k660 hu a0 a1)
   let p10:=fun hu=>k99 hu p9
   let p11:=fun hu=>k676 hu p8 p7 p10
   let p12:=nn (fun hu=>k82 p11 a1 hu)
   let p13:=fun hu=>k105 hu p12
   let p14:=nn (fun hu=>k19 hu p8 p13)
   let p15:=fun hu=>k112 p14 hu
   let p16:=fun hu=>k192 p4 hu
   let p17:=nn (fun hu=>k663 hu p16)
   let p18:=fun hu=>k317 p17 hu
   let p19:=fun hu=>k338 hu p12
   let p20:=nn (fun hu=>k65 p18 hu p19)
   let p21:=fun hu=>k235 hu p20
   let p22:=nn (fun hu=>k44 p15 p21 hu)
   let p23:=nn (fun hu=>k398 p22 hu p8 p0)
   let p24:=fun hu=>k215 p23 hu
   let p25:=nn (fun hu=>k51 p24 hu a0)
   let p26:=fun hu=>k232 hu p20
   let p27:=fun hu=>k199 hu p22
   let p28:=nn (fun hu=>k661 p25 p26 p27 hu)
   let p29:=fun hu=>k206 p28 hu
   let p30:=fun hu=>k145 hu p6
   let p31:=nn (fun hu=>k507 hu a0 p8 p7 p30 a1 p21 p26 p0)
   let p32:=fun hu=>k119 p31 hu
   let p33:=fun hu=>k168 hu p31
   let p34:=fun hu=>k173 hu p9
   let p35:=nn (fun hu=>k4 hu p33 p34)
   let p36:=fun hu=>k260 p35 hu
   let p37:=fun hu=>k334 hu p25
   let p38:=nn (fun hu=>k42 p36 p37 hu)
   let p39:=fun hu=>k160 p38 hu
   k80 p29 p32 p39
  have k678:c 47 = 2 → c 32 = 1 → c 49 ≠ 2 → c 27 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu a3
   let p1:=fun hu=>k53 hu a3
   let p2:=fun hu=>k168 hu a1
   let p3:=fun hu=>k254 hu a1
   let p4:=fun hu=>k307 hu a0
   let p5:=nn (fun hu=>k24 hu p3 p4)
   let p6:=fun hu=>k97 p5 hu
   let p7:=fun hu=>k310 hu a0
   let p8:=fun hu=>k656 hu a2
   let p9:=nn (fun hu=>k639 p8 hu)
   let p10:=fun hu=>k352 p9 hu
   let p11:=nn (fun hu=>k383 p0 p1 p2 p6 p7 hu p10)
   let p12:=fun hu=>k342 p11 hu
   let p13:=nn (fun hu=>k613 hu p8)
   let p14:=fun hu=>k285 hu p13
   let p15:=fun hu=>k210 a1 hu
   let p16:=nn (fun hu=>k664 hu p15)
   let p17:=fun hu=>k203 hu p16
   let p18:=fun hu=>k584 hu a2 p14 p17
   let p19:=fun hu=>k105 hu a0
   let p20:=nn (fun hu=>k19 hu p18 p19)
   let p21:=fun hu=>k112 p20 hu
   k394 a3 p12 p21 p18 a2
  have k679:c 32 = 1 → c 49 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k677 hu a2)
   let p1:=fun hu=>k678 hu a0 a1 p0
   let p2:=nn (fun hu=>k82 hu a2 p1)
   let p3:=fun hu=>k305 hu p2
   let p4:=fun hu=>k254 hu a0
   let p5:=nn (fun hu=>k24 p3 p4 hu)
   let p6:=fun hu=>k99 p5 hu
   let p7:=fun hu=>k308 hu p2
   let p8:=fun hu=>k656 hu a1
   let p9:=nn (fun hu=>k639 p8 hu)
   let p10:=fun hu=>k352 p9 hu
   let p11:=fun hu=>k421 hu p6 p7 p10
   let p12:=fun hu=>k103 hu p2
   let p13:=nn (fun hu=>k613 hu p8)
   let p14:=fun hu=>k285 hu p13
   let p15:=nn (fun hu=>k439 p0 p11 p12 hu a1 p14 p10)
   let p16:=fun hu=>k198 hu p15
   let p17:=fun hu=>k243 hu p0
   let p18:=nn (fun hu=>k39 hu p16 p17)
   let p19:=fun hu=>k248 hu p18
   let p20:=fun hu=>k336 hu p2
   let p21:=fun hu=>k235 p15 hu
   let p22:=nn (fun hu=>k65 p20 p21 hu)
   let p23:=fun hu=>k233 hu p22
   let p24:=nn (fun hu=>k32 p19 hu p23)
   let p25:=fun hu=>k297 p24 hu
   let p26:=fun hu=>k365 hu p0
   let p27:=nn (fun hu=>k47 hu p25 p26)
   let p28:=fun hu=>k119 a0 hu
   let p29:=fun hu=>k192 p9 hu
   let p30:=nn (fun hu=>k663 hu p29)
   let p31:=nn (fun hu=>k386 p30 p19 p21 hu)
   let p32:=fun hu=>k157 p31 hu
   let p33:=nn (fun hu=>k80 hu p28 p32)
   k206 p27 p33
  have k680:c 49 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k677 hu a1)
   let p1:=fun hu=>k335 hu p0
   let p2:=fun hu=>k53 hu p0
   let p3:=fun hu=>k365 hu p0
   let p4:=fun hu=>k656 hu a0
   let p5:=nn (fun hu=>k639 p4 hu)
   let p6:=fun hu=>k346 p5 hu
   let p7:=nn (fun hu=>k664 hu p6)
   let p8:=fun hu=>k145 hu p7
   let p9:=fun hu=>k192 p5 hu
   let p10:=nn (fun hu=>k663 hu p9)
   let p11:=fun hu=>k317 p10 hu
   let p12:=fun hu=>k203 hu p7
   let p13:=nn (fun hu=>k613 hu p4)
   let p14:=fun hu=>k285 hu p13
   let p15:=fun hu=>k584 hu a0 p14 p12
   let p16:=fun hu=>k679 hu a0 a1
   let p17:=fun hu=>k520 hu p12 p15 p16
   let p18:=nn (fun hu=>k82 p17 a1 hu)
   let p19:=fun hu=>k338 hu p18
   let p20:=nn (fun hu=>k65 p11 hu p19)
   let p21:=fun hu=>k232 hu p20
   let p22:=fun hu=>k489 hu p3 p8 p21
   let p23:=nn (fun hu=>k488 p22 p16 hu p1 p8)
   let p24:=fun hu=>k5 p23 hu
   let p25:=fun hu=>k171 p23 hu
   let p26:=fun hu=>k310 hu p18
   let p27:=fun hu=>k105 hu p18
   let p28:=nn (fun hu=>k19 hu p15 p27)
   let p29:=fun hu=>k112 p28 hu
   let p30:=nn (fun hu=>k394 p0 hu p29 p15 a0)
   let p31:=fun hu=>k342 hu p30
   let p32:=fun hu=>k352 p5 hu
   k383 p1 p2 p24 p25 p26 p31 p32
  have k681:c 2 = 0 → c 15 ≠ 0 → c 18 ≠ 1 → c 38 ≠ 2 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k335 hu a4
   let p1:=fun hu=>k53 hu a4
   let p2:=fun hu=>k5 a0 hu
   let p3:=fun hu=>k171 a0 hu
   k383 p0 p1 p2 p3 a3 a1 a2
  have k682:c 19 = 0 → c 6 ≠ 0 → c 38 ≠ 2 → c 32 ≠ 1 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k269 hu a0
   let p1:=nn (fun hu=>k663 p0 hu)
   let p2:=fun hu=>k239 p1 hu
   let p3:=nn (fun hu=>k68 hu p2 a2)
   let p4:=fun hu=>k100 hu a0
   let p5:=fun hu=>k38 a0 hu
   let p6:=fun hu=>k318 p1 hu
   let p7:=fun hu=>k192 hu p1
   let p8:=nn (fun hu=>k639 hu p7)
   let p9:=fun hu=>k353 p8 hu
   k551 p3 p4 a4 a1 p5 a3 p6 p9
  have k683:c 46 = 1 → c 6 ≠ 0 → c 47 = 2 → c 32 ≠ 1 → c 27 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k365 hu a4
   let p1:=fun hu=>k310 hu a2
   let p2:=fun hu=>k682 hu a1 p1 a3 a4
   let p3:=nn (fun hu=>k489 a0 p0 p2 hu)
   let p4:=fun hu=>k232 p3 hu
   let p5:=fun hu=>k338 hu a2
   let p6:=nn (fun hu=>k65 hu p4 p5)
   let p7:=fun hu=>k317 hu p6
   let p8:=nn (fun hu=>k663 p7 hu)
   let p9:=fun hu=>k239 p8 hu
   let p10:=nn (fun hu=>k68 hu p9 p1)
   let p11:=fun hu=>k207 hu a0
   let p12:=nn (fun hu=>k47 hu p11 p0)
   let p13:=fun hu=>k296 hu p12
   let p14:=fun hu=>k156 hu a0
   let p15:=fun hu=>k192 hu p8
   let p16:=nn (fun hu=>k639 hu p15)
   let p17:=fun hu=>k353 p16 hu
   k551 p10 p13 a4 a1 p14 a3 p4 p17
  have k684:c 18 ≠ 1 → c 2 = 0 → c 38 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k677 hu a3)
   let p1:=nn (fun hu=>k681 a1 hu a0 a2 p0)
   let p2:=fun hu=>k302 p1 hu
   let p3:=nn (fun hu=>k680 hu a3)
   let p4:=fun hu=>k108 hu p3
   let p5:=nn (fun hu=>k58 p2 hu p4)
   let p6:=fun hu=>k285 p5 hu
   let p7:=fun hu=>k282 p1 hu
   let p8:=nn (fun hu=>k35 p7 a0 hu)
   let p9:=fun hu=>k353 hu p8
   k613 p6 p9
  have k685:c 6 ≠ 0 → c 47 = 2 → c 32 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k677 hu a3)
   let p1:=fun hu=>k683 hu a0 a1 a2 p0
   let p2:=fun hu=>k335 hu p0
   let p3:=fun hu=>k310 hu a1
   let p4:=fun hu=>k682 hu a0 p3 a2 p0
   let p5:=nn (fun hu=>k488 p1 a2 hu p2 p4)
   let p6:=nn (fun hu=>k684 hu p5 p3 a3)
   let p7:=fun hu=>k327 p6 hu
   let p8:=nn (fun hu=>k68 hu p7 p3)
   let p9:=fun hu=>k487 hu p1 p4
   let p10:=nn (fun hu=>k60 p9 a2 hu)
   let p11:=fun hu=>k120 p10 hu
   let p12:=nn (fun hu=>k80 hu p1 p11)
   let p13:=fun hu=>k206 hu p12
   let p14:=fun hu=>k365 hu p0
   let p15:=nn (fun hu=>k47 p13 hu p14)
   let p16:=fun hu=>k297 hu p15
   let p17:=fun hu=>k238 hu p8
   let p18:=nn (fun hu=>k663 p17 hu)
   let p19:=fun hu=>k270 p18 hu
   let p20:=fun hu=>k318 p18 hu
   let p21:=fun hu=>k36 p6 hu
   k534 p8 p16 p0 a3 p19 a2 p20 p21
  have k686:c 19 ≠ 0 → c 46 ≠ 1 → c 47 = 2 → c 32 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k677 hu a4)
   let p1:=fun hu=>k335 hu p0
   let p2:=nn (fun hu=>k488 a1 a3 hu p1 a0)
   let p3:=fun hu=>k310 hu a2
   let p4:=nn (fun hu=>k684 hu p2 p3 a4)
   let p5:=fun hu=>k327 p4 hu
   let p6:=nn (fun hu=>k68 hu p5 p3)
   let p7:=fun hu=>k238 hu p6
   let p8:=nn (fun hu=>k663 p7 hu)
   let p9:=fun hu=>k487 hu a1 a0
   let p10:=nn (fun hu=>k60 p9 a3 hu)
   let p11:=fun hu=>k120 p10 hu
   let p12:=nn (fun hu=>k80 hu a1 p11)
   let p13:=fun hu=>k206 hu p12
   let p14:=fun hu=>k365 hu p0
   let p15:=nn (fun hu=>k47 p13 hu p14)
   let p16:=fun hu=>k297 hu p15
   let p17:=nn (fun hu=>k685 hu a2 a3 a4)
   let p18:=fun hu=>k203 p17 hu
   let p19:=nn (fun hu=>k664 p18 hu)
   let p20:=fun hu=>k146 hu p19
   let p21:=fun hu=>k36 p4 hu
   let p22:=nn (fun hu=>k534 p6 p16 p0 a4 p20 a3 hu p21)
   k318 p8 p22
  have k687:c 16 = 1 → c 47 = 2 → c 32 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k192 hu a0
   let p1:=nn (fun hu=>k639 hu p0)
   let p2:=nn (fun hu=>k656 p1 hu)
   let p3:=nn (fun hu=>k675 p2 hu a3)
   let p4:=nn (fun hu=>k685 hu a1 a2 a3)
   let p5:=fun hu=>k148 p4 hu
   let p6:=fun hu=>k105 hu a1
   let p7:=nn (fun hu=>k19 p5 hu p6)
   let p8:=fun hu=>k270 a0 hu
   let p9:=fun hu=>k239 a0 hu
   let p10:=fun hu=>k318 a0 hu
   let p11:=fun hu=>k353 p1 hu
   let p12:=fun hu=>k533 hu p3 p7 p8 p9 a2 p10 p11
   let p13:=fun hu=>k310 hu a1
   let p14:=nn (fun hu=>k68 hu p9 p13)
   let p15:=nn (fun hu=>k534 p14 hu p3 a3 p8 a2 p10 p11)
   let p16:=fun hu=>k249 p15 hu
   let p17:=fun hu=>k243 hu p3
   k39 p12 p16 p17
  have k688:c 47 = 2 → c 32 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k687 hu a0 a1 a2
   let p1:=nn (fun hu=>k663 hu p0)
   let p2:=fun hu=>k269 p1 hu
   let p3:=nn (fun hu=>k686 p2 hu a0 a1 a2)
   let p4:=nn (fun hu=>k677 hu a2)
   let p5:=fun hu=>k365 hu p4
   let p6:=fun hu=>k317 p1 hu
   let p7:=fun hu=>k338 hu a0
   let p8:=nn (fun hu=>k65 p6 hu p7)
   let p9:=fun hu=>k232 hu p8
   k489 p3 p5 p2 p9
  have k689:c 35 = 1 → c 32 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k677 hu a2)
   let p1:=fun hu=>k365 hu p0
   let p2:=fun hu=>k318 hu a0
   let p3:=nn (fun hu=>k663 hu p2)
   let p4:=fun hu=>k269 p3 hu
   let p5:=fun hu=>k232 hu a0
   let p6:=fun hu=>k489 hu p1 p4 p5
   let p7:=fun hu=>k487 hu p6 p4
   let p8:=nn (fun hu=>k60 p7 a1 hu)
   let p9:=fun hu=>k335 hu p0
   let p10:=nn (fun hu=>k488 p6 a1 hu p9 p4)
   let p11:=fun hu=>k5 p10 hu
   let p12:=fun hu=>k688 hu a1 a2
   let p13:=nn (fun hu=>k82 hu a2 p12)
   let p14:=fun hu=>k305 hu p13
   let p15:=nn (fun hu=>k499 p8 p11 p14 hu)
   let p16:=nn (fun hu=>k542 p15 p14 p12 hu)
   let p17:=fun hu=>k327 hu p16
   let p18:=fun hu=>k71 p16 hu
   k684 p17 p10 p18 a2
  have k690:c 32 ≠ 1 → c 47 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k677 hu a1)
   let p1:=fun hu=>k365 hu p0
   let p2:=fun hu=>k688 hu a0 a1
   let p3:=nn (fun hu=>k82 hu a1 p2)
   let p4:=nn (fun hu=>k680 hu a1)
   let p5:=fun hu=>k259 hu p4
   let p6:=fun hu=>k689 hu a0 a1
   let p7:=nn (fun hu=>k653 p3 hu p5 p6)
   let p8:=fun hu=>k197 hu p7
   let p9:=fun hu=>k243 hu p0
   let p10:=nn (fun hu=>k39 p8 hu p9)
   let p11:=fun hu=>k249 hu p10
   let p12:=fun hu=>k336 hu p3
   let p13:=nn (fun hu=>k65 p12 p6 hu)
   let p14:=fun hu=>k233 hu p13
   let p15:=nn (fun hu=>k32 hu p11 p14)
   let p16:=fun hu=>k100 p15 hu
   let p17:=fun hu=>k489 hu p1 p16 p11
   let p18:=fun hu=>k487 hu p17 p16
   let p19:=nn (fun hu=>k60 p18 a0 hu)
   let p20:=fun hu=>k335 hu p0
   let p21:=nn (fun hu=>k488 p17 a0 hu p20 p16)
   let p22:=fun hu=>k5 p21 hu
   let p23:=fun hu=>k305 hu p3
   let p24:=nn (fun hu=>k499 p19 p22 p23 hu)
   let p25:=nn (fun hu=>k542 p24 p23 p2 hu)
   let p26:=fun hu=>k327 hu p25
   let p27:=fun hu=>k71 p25 hu
   k684 p26 p21 p27 a1
  have k691:c 47 = 0 → c 47 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k690 hu a1)
   let p2:=fun hu=>k254 hu p1
   let p3:=nn (fun hu=>k24 p0 p2 hu)
   let p4:=fun hu=>k308 hu a0
   let p5:=nn (fun hu=>k680 hu a1)
   let p6:=fun hu=>k259 hu p5
   let p7:=nn (fun hu=>k645 p4 p6 p1 hu a1)
   k99 p3 p7
  have k692:c 35 = 0 → c 47 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k690 hu a1)
   let p1:=fun hu=>k119 p0 hu
   let p2:=fun hu=>k210 p0 hu
   let p3:=nn (fun hu=>k664 hu p2)
   let p4:=fun hu=>k145 hu p3
   let p5:=fun hu=>k317 hu a0
   let p6:=nn (fun hu=>k663 p5 hu)
   let p7:=fun hu=>k270 p6 hu
   let p8:=nn (fun hu=>k37 p4 p7 hu)
   let p9:=fun hu=>k157 p8 hu
   let p10:=nn (fun hu=>k80 hu p1 p9)
   let p11:=fun hu=>k206 hu p10
   let p12:=fun hu=>k231 hu a0
   let p13:=fun hu=>k102 hu p8
   let p14:=nn (fun hu=>k32 p12 hu p13)
   let p15:=fun hu=>k297 p14 hu
   let p16:=nn (fun hu=>k677 hu a1)
   let p17:=fun hu=>k365 hu p16
   k47 p11 p15 p17
  have k693:c 47 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k692 hu a0
   let p1:=fun hu=>k691 hu a0
   let p2:=nn (fun hu=>k82 p1 a0 hu)
   let p3:=fun hu=>k338 hu p2
   let p4:=nn (fun hu=>k65 p0 hu p3)
   let p5:=fun hu=>k318 hu p4
   let p6:=nn (fun hu=>k663 hu p5)
   let p7:=fun hu=>k238 p6 hu
   let p8:=fun hu=>k310 hu p2
   let p9:=nn (fun hu=>k68 p7 hu p8)
   let p10:=fun hu=>k327 hu p9
   let p11:=fun hu=>k684 p10 hu p8 a0
   let p12:=nn (fun hu=>k690 hu a0)
   let p13:=fun hu=>k168 hu p12
   let p14:=fun hu=>k254 hu p12
   let p15:=nn (fun hu=>k568 p2 hu p7 p14)
   let p16:=fun hu=>k173 hu p15
   k4 p11 p13 p16
  have k694:c 47 = 2 → False :=fun a0=>
   let p0:=fun hu=>k83 hu a0
   k693 p0
  have k695:c 10 = 1 → False :=fun a0=>
   let p0:=fun hu=>k104 a0 hu
   k693 p0
  have k696:c 13 = 1 → False :=fun a0=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=fun hu=>k306 a0 hu
   k690 p0 p1
  have k697:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k309 a0 hu
   k693 p0
  have k698:c 35 = 1 → False :=fun a0=>
   let p0:=fun hu=>k337 a0 hu
   k693 p0
  have k699:c 23 = 1 → c 32 = 1 → c 38 ≠ 0 → c 27 ≠ 1 → c 20 ≠ 0 → c 17 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k697 hu
   let p1:=nn (fun hu=>k68 a2 p0 hu)
   let p2:=fun hu=>k230 p1 hu
   let p3:=fun hu=>k198 hu a0
   let p4:=nn (fun hu=>k39 a4 p3 hu)
   let p5:=fun hu=>k243 p4 hu
   let p6:=nn (fun hu=>k51 hu a3 p5)
   let p7:=fun hu=>k215 hu p6
   let p8:=fun hu=>k355 hu a0
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k190 p9 hu
   let p11:=fun hu=>k235 a0 hu
   let p12:=fun hu=>k555 hu p5 a5 a1 p11 p10
   let p13:=fun hu=>k210 a1 hu
   let p14:=nn (fun hu=>k664 hu p13)
   let p15:=fun hu=>k345 hu p14
   let p16:=fun hu=>k656 hu p10
   let p17:=nn (fun hu=>k26 p15 hu p16)
   let p18:=fun hu=>k352 p17 hu
   let p19:=fun hu=>k61 a1 hu
   k423 p2 a6 a2 p6 p10 p12 p18 p19
  have k700:c 31 ≠ 1 → c 10 ≠ 0 → c 23 ≠ 1 → c 32 ≠ 2 → c 38 ≠ 0 → c 27 ≠ 1 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k697 hu
   let p1:=nn (fun hu=>k68 a4 p0 hu)
   let p2:=fun hu=>k230 p1 hu
   let p3:=fun hu=>k695 hu
   let p4:=nn (fun hu=>k19 a1 p3 hu)
   let p5:=fun hu=>k259 p4 hu
   let p6:=fun hu=>k656 hu p5
   let p7:=nn (fun hu=>k639 p6 hu)
   let p8:=fun hu=>k352 p7 hu
   let p9:=fun hu=>k423 p2 a6 a4 hu p5 a0 p8 a3
   let p10:=fun hu=>k421 hu p2 a4 p8
   let p11:=fun hu=>k439 hu p10 a1 a2 p5 a0 p8
   k51 p9 a5 p11
  have k701:c 32 = 1 → c 38 ≠ 0 → c 27 ≠ 1 → c 20 ≠ 0 → c 23 ≠ 2 → c 17 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k699 hu a0 a1 a2 a3 a5 a6
   let p1:=nn (fun hu=>k44 hu p0 a4)
   let p2:=fun hu=>k112 hu p1
   let p3:=fun hu=>k61 a0 hu
   let p4:=nn (fun hu=>k700 hu p2 p0 p3 a1 a2 a6)
   let p5:=fun hu=>k300 hu p4
   let p6:=nn (fun hu=>k497 a0 hu p5)
   let p7:=fun hu=>k694 hu
   k523 p6 p5 p2 p7
  have k702:c 23 = 0 → c 13 = 0 → c 38 ≠ 0 → c 25 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k697 hu
   let p1:=nn (fun hu=>k68 a2 p0 hu)
   let p2:=fun hu=>k328 hu p1
   let p3:=fun hu=>k112 hu a0
   let p4:=fun hu=>k695 hu
   let p5:=nn (fun hu=>k19 p3 p4 hu)
   let p6:=fun hu=>k259 p5 hu
   let p7:=nn (fun hu=>k665 hu p2 p6)
   let p8:=fun hu=>k59 hu p7
   let p9:=fun hu=>k230 p1 hu
   let p10:=fun hu=>k656 hu p6
   let p11:=nn (fun hu=>k639 p10 hu)
   let p12:=fun hu=>k352 p11 hu
   let p13:=fun hu=>k421 hu p9 a2 p12
   let p14:=fun hu=>k45 a0 hu
   let p15:=fun hu=>k439 hu p13 p3 p14 p6 p8 p12
   let p16:=fun hu=>k97 a1 hu
   let p17:=nn (fun hu=>k73 p16 hu p9)
   let p18:=fun hu=>k172 hu p17
   let p19:=nn (fun hu=>k559 hu p8 p6 p15 p9 a3 a2 p18 a4)
   let p20:=nn (fun hu=>k35 hu p12 p2)
   k282 p19 p20
  have k703:c 38 ≠ 0 → c 27 ≠ 1 → c 25 ≠ 0 → c 20 ≠ 0 → c 23 ≠ 2 → c 17 ≠ 2 → c 32 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k696 hu
   let p1:=fun hu=>k701 hu a0 a1 a3 a4 a5 a7
   let p2:=nn (fun hu=>k60 a6 p1 hu)
   let p3:=fun hu=>k255 hu p2
   let p4:=nn (fun hu=>k24 hu p0 p3)
   let p5:=fun hu=>k702 hu p4 a0 a2 a7
   let p6:=nn (fun hu=>k44 p5 hu a4)
   let p7:=fun hu=>k198 hu p6
   let p8:=nn (fun hu=>k39 a3 p7 hu)
   let p9:=fun hu=>k243 p8 hu
   let p10:=nn (fun hu=>k51 hu a1 p9)
   let p11:=fun hu=>k97 p4 hu
   let p12:=fun hu=>k697 hu
   let p13:=nn (fun hu=>k68 a0 p12 hu)
   let p14:=fun hu=>k230 p13 hu
   let p15:=nn (fun hu=>k73 p11 hu p14)
   let p16:=fun hu=>k288 hu p15
   let p17:=fun hu=>k328 hu p13
   let p18:=fun hu=>k215 hu p10
   let p19:=fun hu=>k355 hu p6
   let p20:=nn (fun hu=>k2 p18 p19 hu)
   let p21:=fun hu=>k190 p20 hu
   let p22:=nn (fun hu=>k665 hu p17 p21)
   let p23:=fun hu=>k59 hu p22
   let p24:=nn (fun hu=>k516 p10 p16 p14 hu p23 a0 p21)
   let p25:=fun hu=>k282 p24 hu
   let p26:=fun hu=>k656 hu p21
   let p27:=nn (fun hu=>k639 p26 hu)
   let p28:=fun hu=>k352 p27 hu
   k35 p25 p28 p17
  have k704:c 27 ≠ 1 → c 25 ≠ 0 → c 46 ≠ 1 → c 20 ≠ 0 → c 23 ≠ 2 → c 17 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k695 hu
   let p1:=nn (fun hu=>k703 hu a0 a1 a3 a4 a5 a6 a2)
   let p2:=fun hu=>k238 hu p1
   let p3:=nn (fun hu=>k663 p2 hu)
   let p4:=fun hu=>k192 hu p3
   let p5:=nn (fun hu=>k639 hu p4)
   let p6:=nn (fun hu=>k656 p5 hu)
   let p7:=fun hu=>k259 hu p6
   let p8:=nn (fun hu=>k19 hu p0 p7)
   let p9:=fun hu=>k112 p8 hu
   let p10:=nn (fun hu=>k44 p9 hu a4)
   let p11:=fun hu=>k355 hu p10
   let p12:=fun hu=>k190 hu p6
   let p13:=nn (fun hu=>k2 hu p11 p12)
   let p14:=fun hu=>k215 p13 hu
   let p15:=fun hu=>k198 hu p10
   let p16:=nn (fun hu=>k39 a3 p15 hu)
   let p17:=fun hu=>k243 p16 hu
   k51 p14 a0 p17
  have k705:c 35 = 2 → c 25 ≠ 2 → c 32 ≠ 0 → c 46 ≠ 1 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k233 hu a0
   let p1:=nn (fun hu=>k32 hu a4 p0)
   let p2:=fun hu=>k296 p1 hu
   let p3:=nn (fun hu=>k47 p2 hu a1)
   let p4:=fun hu=>k248 p1 hu
   let p5:=fun hu=>k236 hu a0
   let p6:=nn (fun hu=>k704 hu p2 a3 p4 p5 p0 a2)
   k364 p3 p6
  have k706:c 35 = 0 → c 19 ≠ 0 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k317 hu a0
   let p1:=nn (fun hu=>k663 p0 hu)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k231 hu a0
   let p4:=nn (fun hu=>k32 p3 a2 hu)
   let p5:=fun hu=>k102 p4 hu
   k37 a1 p2 p5
  have k707:c 38 = 0 → c 15 ≠ 0 → c 18 ≠ 2 → c 2 ≠ 2 → c 39 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k326 hu a0
   let p1:=nn (fun hu=>k35 p0 hu a2)
   let p2:=nn (fun hu=>k571 p1 a4 a1 hu)
   let p3:=fun hu=>k223 hu p2
   let p4:=nn (fun hu=>k3 hu a5 p3)
   let p5:=fun hu=>k311 p4 hu
   let p6:=fun hu=>k228 a0 hu
   let p7:=fun hu=>k289 p2 hu
   let p8:=nn (fun hu=>k73 p6 hu p7)
   let p9:=fun hu=>k172 hu p8
   k4 p5 p9 a3
  have k708:c 14 = 2 → c 2 ≠ 2 → c 42 ≠ 1 → c 39 ≠ 1 → c 1 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k696 hu
   let p1:=fun hu=>k695 hu
   let p2:=nn (fun hu=>k656 a0 hu)
   let p3:=fun hu=>k259 hu p2
   let p4:=nn (fun hu=>k19 hu p1 p3)
   let p5:=fun hu=>k148 hu p4
   let p6:=fun hu=>k134 hu p2
   let p7:=nn (fun hu=>k75 hu a2 p6)
   let p8:=fun hu=>k342 hu p7
   let p9:=fun hu=>k353 a0 hu
   let p10:=fun hu=>k707 hu p8 p9 a1 a3 a4
   let p11:=fun hu=>k697 hu
   let p12:=nn (fun hu=>k68 p10 p11 hu)
   let p13:=fun hu=>k230 p12 hu
   let p14:=fun hu=>k190 hu p2
   let p15:=fun hu=>k667 hu p10 p13 p8 a5 p3 p14
   let p16:=nn (fun hu=>k521 hu p0 p5 p15)
   let p17:=fun hu=>k97 p16 hu
   let p18:=nn (fun hu=>k73 p17 hu p13)
   let p19:=fun hu=>k172 hu p18
   let p20:=nn (fun hu=>k4 hu p19 a1)
   let p21:=fun hu=>k311 hu p20
   let p22:=fun hu=>k564 hu a3 p13 p10 p8
   let p23:=fun hu=>k288 hu p18
   let p24:=nn (fun hu=>k67 p22 p23 hu)
   let p25:=fun hu=>k223 hu p24
   k3 p21 a4 p25
  have k709:c 2 ≠ 1 → c 37 ≠ 0 → c 40 ≠ 2 → c 2 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k4 hu a0 a3)
   let p1:=fun hu=>k311 hu p0
   let p2:=nn (fun hu=>k3 p1 a4 hu)
   let p3:=fun hu=>k422 hu a2 a0 p1
   let p4:=nn (fun hu=>k67 a1 p3 hu)
   k223 p2 p4
  have k710:c 2 ≠ 2 → c 27 ≠ 2 → c 42 ≠ 1 → c 39 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k696 hu
   let p1:=fun hu=>k708 hu a0 a2 a3 a4 a1
   let p2:=nn (fun hu=>k639 p1 hu)
   let p3:=fun hu=>k346 p2 hu
   let p4:=nn (fun hu=>k664 hu p3)
   let p5:=fun hu=>k203 hu p4
   let p6:=fun hu=>k192 p2 hu
   let p7:=nn (fun hu=>k663 hu p6)
   let p8:=fun hu=>k238 p7 hu
   let p9:=fun hu=>k697 hu
   let p10:=nn (fun hu=>k68 p8 p9 hu)
   let p11:=fun hu=>k230 p10 hu
   let p12:=fun hu=>k352 p2 hu
   let p13:=fun hu=>k421 hu p11 p8 p12
   let p14:=nn (fun hu=>k709 hu p13 p11 a0 a4)
   let p15:=fun hu=>k168 p14 hu
   let p16:=nn (fun hu=>k521 hu p0 p5 p15)
   let p17:=fun hu=>k172 p14 hu
   let p18:=nn (fun hu=>k73 hu p17 p11)
   k97 p16 p18
  have k711:c 19 ≠ 0 → c 46 ≠ 1 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k706 hu a0 a2
   let p1:=fun hu=>k698 hu
   let p2:=nn (fun hu=>k65 p0 p1 hu)
   let p3:=fun hu=>k487 hu a1 a0
   let p4:=nn (fun hu=>k705 p2 hu p3 a1 a2)
   let p5:=fun hu=>k365 p4 hu
   let p6:=fun hu=>k48 hu p4
   let p7:=fun hu=>k233 hu p2
   let p8:=nn (fun hu=>k32 hu a2 p7)
   let p9:=fun hu=>k248 p8 hu
   let p10:=fun hu=>k236 hu p2
   let p11:=nn (fun hu=>k704 hu p6 a1 p9 p10 p7 p3)
   let p12:=fun hu=>k291 p11 hu
   let p13:=fun hu=>k275 p11 hu
   let p14:=fun hu=>k195 hu p11
   let p15:=nn (fun hu=>k710 hu p5 p12 p13 p14)
   let p16:=fun hu=>k208 p4 hu
   let p17:=nn (fun hu=>k80 hu a1 p16)
   let p18:=fun hu=>k158 hu p17
   let p19:=fun hu=>k334 hu p11
   let p20:=nn (fun hu=>k42 p18 p19 hu)
   k262 p15 p20
  have k712:c 46 ≠ 1 → c 17 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k711 hu a0 a1)
   let p1:=fun hu=>k145 p0 hu
   let p2:=nn (fun hu=>k664 p1 hu)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k155 p0 hu
   let p5:=nn (fun hu=>k80 p4 a0 hu)
   let p6:=fun hu=>k120 hu p5
   let p7:=nn (fun hu=>k60 hu p3 p6)
   let p8:=fun hu=>k253 hu p7
   let p9:=fun hu=>k696 hu
   let p10:=nn (fun hu=>k521 p8 p9 hu p3)
   let p11:=fun hu=>k695 hu
   let p12:=fun hu=>k269 hu p0
   let p13:=nn (fun hu=>k663 p12 hu)
   let p14:=fun hu=>k192 hu p13
   let p15:=nn (fun hu=>k639 hu p14)
   let p16:=nn (fun hu=>k656 p15 hu)
   let p17:=fun hu=>k259 hu p16
   let p18:=nn (fun hu=>k19 hu p11 p17)
   k148 p10 p18
  have k713:c 27 ≠ 2 → c 39 ≠ 1 → c 1 ≠ 1 → c 2 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k51 a4 hu a0)
   let p1:=fun hu=>k291 p0 hu
   k710 a3 a0 p1 a1 a2
  have k714:c 27 = 2 → c 19 = 0 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k159 hu a2
   let p1:=fun hu=>k335 hu a0
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k260 hu p2
   let p4:=fun hu=>k696 hu
   let p5:=fun hu=>k695 hu
   let p6:=fun hu=>k269 hu a1
   let p7:=nn (fun hu=>k663 p6 hu)
   let p8:=fun hu=>k192 hu p7
   let p9:=nn (fun hu=>k639 hu p8)
   let p10:=nn (fun hu=>k656 p9 hu)
   let p11:=fun hu=>k259 hu p10
   let p12:=nn (fun hu=>k19 hu p5 p11)
   let p13:=fun hu=>k148 hu p12
   let p14:=fun hu=>k119 hu a2
   let p15:=nn (fun hu=>k521 hu p4 p13 p14)
   let p16:=fun hu=>k97 p15 hu
   let p17:=fun hu=>k25 p15 hu
   let p18:=nn (fun hu=>k532 p3 hu p16 p17 a0 p14)
   let p19:=nn (fun hu=>k690 p14 hu)
   let p20:=fun hu=>k108 hu p10
   let p21:=fun hu=>k697 hu
   let p22:=fun hu=>k353 p9 hu
   let p23:=fun hu=>k575 a0 p19 p14 hu p20 p8 p21 p22
   let p24:=nn (fun hu=>k68 p23 p21 hu)
   let p25:=fun hu=>k230 p24 hu
   let p26:=nn (fun hu=>k73 p16 hu p25)
   k288 p18 p26
  have k715:c 19 = 0 → c 17 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k696 hu
   let p1:=fun hu=>k695 hu
   let p2:=fun hu=>k269 hu a0
   let p3:=nn (fun hu=>k663 p2 hu)
   let p4:=fun hu=>k192 hu p3
   let p5:=nn (fun hu=>k639 hu p4)
   let p6:=nn (fun hu=>k656 p5 hu)
   let p7:=fun hu=>k259 hu p6
   let p8:=nn (fun hu=>k19 hu p1 p7)
   let p9:=fun hu=>k148 hu p8
   let p10:=nn (fun hu=>k712 hu a1)
   let p11:=fun hu=>k119 hu p10
   let p12:=nn (fun hu=>k521 hu p0 p9 p11)
   let p13:=fun hu=>k253 p12 hu
   let p14:=fun hu=>k714 hu a0 p10
   let p15:=fun hu=>k207 hu p10
   let p16:=fun hu=>k100 hu a0
   let p17:=nn (fun hu=>k32 p16 a1 hu)
   let p18:=fun hu=>k298 p17 hu
   let p19:=nn (fun hu=>k47 hu p15 p18)
   let p20:=fun hu=>k363 p19 hu
   let p21:=nn (fun hu=>k51 p20 hu p14)
   let p22:=fun hu=>k291 p21 hu
   let p23:=fun hu=>k275 p21 hu
   let p24:=fun hu=>k195 hu p21
   let p25:=nn (fun hu=>k710 hu p14 p22 p23 p24)
   let p26:=fun hu=>k169 p25 hu
   k60 p13 p11 p26
  have k716:c 49 = 2 → c 0 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k695 hu
   let p1:=fun hu=>k259 hu a0
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k112 p2 hu
   let p4:=fun hu=>k190 hu a0
   let p5:=nn (fun hu=>k2 a1 hu p4)
   let p6:=fun hu=>k355 p5 hu
   k44 p3 p6 a2
  have k717:c 39 ≠ 1 → c 1 ≠ 1 → c 2 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k712 hu a3)
   let p1:=fun hu=>k715 hu a3
   let p2:=nn (fun hu=>k489 p0 hu p1 a3)
   let p3:=fun hu=>k365 p2 hu
   let p4:=nn (fun hu=>k713 p3 a0 a1 a2 hu)
   let p5:=fun hu=>k215 hu p4
   let p6:=fun hu=>k706 hu p1 a3
   let p7:=fun hu=>k698 hu
   let p8:=nn (fun hu=>k65 p6 p7 hu)
   let p9:=fun hu=>k236 hu p8
   let p10:=fun hu=>k716 hu p5 p9
   let p11:=fun hu=>k656 hu p10
   let p12:=nn (fun hu=>k639 p11 hu)
   let p13:=fun hu=>k192 p12 hu
   let p14:=nn (fun hu=>k663 hu p13)
   let p15:=fun hu=>k238 p14 hu
   let p16:=fun hu=>k697 hu
   let p17:=nn (fun hu=>k710 a2 p3 hu a0 a1)
   let p18:=fun hu=>k343 hu p17
   let p19:=fun hu=>k274 p4 hu
   let p20:=nn (fun hu=>k72 p19 a0 hu)
   let p21:=fun hu=>k153 hu p20
   let p22:=nn (fun hu=>k28 hu p18 p21)
   let p23:=fun hu=>k282 p22 hu
   let p24:=fun hu=>k352 p12 hu
   let p25:=nn (fun hu=>k35 p23 p24 hu)
   let p26:=fun hu=>k328 p25 hu
   k68 p15 p16 p26
  have k718:c 1 ≠ 1 → c 2 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k717 hu a0 a1 a2)
   let p1:=fun hu=>k275 hu p0
   let p2:=nn (fun hu=>k712 hu a2)
   let p3:=fun hu=>k715 hu a2
   let p4:=nn (fun hu=>k489 p2 hu p3 a2)
   let p5:=fun hu=>k365 p4 hu
   let p6:=nn (fun hu=>k51 hu p1 p5)
   let p7:=fun hu=>k215 hu p6
   let p8:=fun hu=>k706 hu p3 a2
   let p9:=fun hu=>k698 hu
   let p10:=nn (fun hu=>k65 p8 p9 hu)
   let p11:=fun hu=>k236 hu p10
   let p12:=fun hu=>k716 hu p7 p11
   let p13:=fun hu=>k656 hu p12
   let p14:=nn (fun hu=>k639 p13 hu)
   let p15:=fun hu=>k192 p14 hu
   let p16:=nn (fun hu=>k663 hu p15)
   let p17:=fun hu=>k238 p16 hu
   let p18:=fun hu=>k697 hu
   let p19:=fun hu=>k367 hu p0
   let p20:=fun hu=>k194 hu p6
   let p21:=nn (fun hu=>k3 p20 a0 hu)
   let p22:=fun hu=>k223 p21 hu
   let p23:=nn (fun hu=>k67 hu p19 p22)
   let p24:=fun hu=>k357 hu p23
   let p25:=fun hu=>k352 p14 hu
   let p26:=nn (fun hu=>k35 p24 p25 hu)
   let p27:=fun hu=>k328 p26 hu
   k68 p17 p18 p27
  have k719:c 1 = 1 → c 17 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k693 hu)
   let p1:=fun hu=>k696 hu
   let p2:=fun hu=>k195 a0 hu
   let p3:=fun hu=>k312 a0 hu
   let p4:=fun hu=>k715 hu a1
   let p5:=fun hu=>k498 hu p2 p3 p4 a1
   let p6:=nn (fun hu=>k712 hu a1)
   let p7:=fun hu=>k119 hu p6
   let p8:=nn (fun hu=>k60 p5 p7 hu)
   let p9:=fun hu=>k255 hu p8
   let p10:=nn (fun hu=>k24 hu p1 p9)
   let p11:=fun hu=>k245 hu p10
   let p12:=nn (fun hu=>k489 p6 hu p4 a1)
   let p13:=fun hu=>k365 p12 hu
   let p14:=nn (fun hu=>k51 hu p2 p13)
   let p15:=fun hu=>k215 hu p14
   let p16:=fun hu=>k706 hu p4 a1
   let p17:=fun hu=>k698 hu
   let p18:=nn (fun hu=>k65 p16 p17 hu)
   let p19:=fun hu=>k236 hu p18
   let p20:=fun hu=>k716 hu p15 p19
   let p21:=fun hu=>k656 hu p20
   let p22:=nn (fun hu=>k613 hu p21)
   let p23:=fun hu=>k285 hu p22
   let p24:=nn (fun hu=>k639 p21 hu)
   let p25:=fun hu=>k192 p24 hu
   let p26:=nn (fun hu=>k663 hu p25)
   let p27:=fun hu=>k238 p26 hu
   let p28:=nn (fun hu=>k518 p0 hu p11 p23 p13 p27 p7 p20)
   let p29:=fun hu=>k282 p28 hu
   let p30:=fun hu=>k352 p24 hu
   let p31:=fun hu=>k697 hu
   let p32:=nn (fun hu=>k68 p27 p31 hu)
   let p33:=fun hu=>k328 hu p32
   k35 p29 p30 p33
  have k720:c 32 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k60 hu a1 a0)
   let p1:=fun hu=>k253 hu p0
   let p2:=fun hu=>k696 hu
   let p3:=nn (fun hu=>k521 p1 p2 hu a1)
   let p4:=fun hu=>k148 p3 hu
   let p5:=fun hu=>k695 hu
   let p6:=fun hu=>k209 p0 hu
   let p7:=nn (fun hu=>k664 p6 hu)
   let p8:=fun hu=>k346 hu p7
   let p9:=nn (fun hu=>k639 hu p8)
   let p10:=nn (fun hu=>k656 p9 hu)
   let p11:=fun hu=>k259 hu p10
   k19 p4 p5 p11
  have k721:c 17 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k719 hu a0
   let p1:=nn (fun hu=>k718 p0 hu a0)
   let p2:=nn (fun hu=>k712 hu a0)
   let p3:=fun hu=>k119 hu p2
   let p4:=nn (fun hu=>k720 hu p3)
   k169 p1 p4
  have k722:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k33 a0 hu
   k721 p0
  have k723:c 19 = 1 → False :=fun a0=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=fun hu=>k101 hu a0
   k712 p0 p1
  have k724:c 20 = 1 → False :=fun a0=>
   let p0:=fun hu=>k249 hu a0
   k721 p0
  have k725:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=fun hu=>k297 hu a0
   k712 p0 p1
  have k726:c 32 = 1 → c 49 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=fun hu=>k210 a0 hu
   let p2:=nn (fun hu=>k664 hu p1)
   let p3:=fun hu=>k145 hu p2
   let p4:=fun hu=>k723 hu
   let p5:=nn (fun hu=>k37 p3 p4 hu)
   let p6:=fun hu=>k157 p5 hu
   let p7:=nn (fun hu=>k80 hu p0 p6)
   let p8:=fun hu=>k206 hu p7
   let p9:=fun hu=>k725 hu
   let p10:=nn (fun hu=>k47 p8 p9 hu)
   let p11:=fun hu=>k365 p10 hu
   let p12:=fun hu=>k722 hu
   let p13:=fun hu=>k698 hu
   let p14:=fun hu=>k190 hu a1
   let p15:=fun hu=>k695 hu
   let p16:=fun hu=>k259 hu a1
   let p17:=nn (fun hu=>k19 hu p15 p16)
   let p18:=fun hu=>k112 p17 hu
   let p19:=fun hu=>k666 p12 p13 p3 hu p14 p18
   let p20:=nn (fun hu=>k51 p19 hu p11)
   let p21:=fun hu=>k291 p20 hu
   let p22:=fun hu=>k275 p20 hu
   let p23:=fun hu=>k195 hu p20
   let p24:=nn (fun hu=>k710 hu p11 p21 p22 p23)
   let p25:=fun hu=>k158 hu p7
   let p26:=fun hu=>k334 hu p20
   let p27:=nn (fun hu=>k42 p25 p26 hu)
   k262 p24 p27
  have k727:c 27 ≠ 2 → c 1 ≠ 1 → c 27 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k51 a2 hu a0)
   let p1:=fun hu=>k291 p0 hu
   let p2:=fun hu=>k275 p0 hu
   k710 a3 a0 p1 p2 a1
  have k728:c 1 ≠ 1 → c 27 ≠ 0 → c 14 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k656 a2 hu)
   let p1:=fun hu=>k726 hu p0
   let p2:=nn (fun hu=>k720 hu p1)
   let p3:=fun hu=>k169 hu p2
   let p4:=nn (fun hu=>k727 hu a0 a1 p3)
   let p5:=fun hu=>k196 hu p4
   let p6:=nn (fun hu=>k3 hu a0 p5)
   let p7:=fun hu=>k221 p6 hu
   let p8:=fun hu=>k722 hu
   let p9:=fun hu=>k695 hu
   let p10:=fun hu=>k259 hu p0
   let p11:=nn (fun hu=>k19 hu p9 p10)
   let p12:=fun hu=>k148 hu p11
   let p13:=fun hu=>k723 hu
   let p14:=fun hu=>k698 hu
   let p15:=fun hu=>k353 a2 hu
   let p16:=fun hu=>k551 hu p8 p4 p12 p13 p1 p14 p15
   let p17:=fun hu=>k697 hu
   let p18:=nn (fun hu=>k68 p16 p17 hu)
   let p19:=fun hu=>k230 p18 hu
   let p20:=nn (fun hu=>k709 hu p7 p19 p3 a0)
   let p21:=fun hu=>k696 hu
   let p22:=nn (fun hu=>k521 hu p21 p12 p1)
   let p23:=fun hu=>k97 p22 hu
   let p24:=nn (fun hu=>k73 p23 hu p19)
   k172 p20 p24
  have k729:c 37 ≠ 1 → c 27 = 2 → c 13 = 0 → c 40 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k725 hu
   let p1:=fun hu=>k365 hu a1
   let p2:=nn (fun hu=>k47 hu p0 p1)
   let p3:=nn (fun hu=>k550 a2 hu a0 a3 a1 a4)
   k206 p2 p3
  have k730:c 27 ≠ 0 → c 14 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k696 hu
   let p1:=fun hu=>k695 hu
   let p2:=nn (fun hu=>k656 a1 hu)
   let p3:=fun hu=>k259 hu p2
   let p4:=nn (fun hu=>k19 hu p1 p3)
   let p5:=fun hu=>k148 hu p4
   let p6:=fun hu=>k726 hu p2
   let p7:=nn (fun hu=>k521 hu p0 p5 p6)
   let p8:=nn (fun hu=>k728 hu a0 a1)
   let p9:=fun hu=>k222 p8 hu
   let p10:=fun hu=>k195 p8 hu
   let p11:=nn (fun hu=>k51 a0 p10 hu)
   let p12:=nn (fun hu=>k729 p9 p11 p7 hu p6)
   k97 p7 p12
  have k731:c 14 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k730 hu a0)
   let p1:=fun hu=>k241 hu p0
   let p2:=fun hu=>k724 hu
   let p3:=nn (fun hu=>k39 p1 p2 hu)
   let p4:=nn (fun hu=>k656 a0 hu)
   let p5:=fun hu=>k215 hu p0
   let p6:=nn (fun hu=>k716 p4 p5 hu)
   k199 p3 p6
  have k732:c 31 = 1 → False :=fun a0=>
   let p0:=fun hu=>k285 a0 hu
   let p1:=nn (fun hu=>k613 p0 hu)
   k731 p1
  have k733:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k192 hu a0
   let p1:=nn (fun hu=>k639 hu p0)
   k731 p1
  have k734:c 55 = 1 → False :=fun a0=>
   let p0:=fun hu=>k346 hu a0
   let p1:=nn (fun hu=>k639 hu p0)
   k731 p1
  have k735:c 18 = 1 → False :=fun a0=>
   let p0:=fun hu=>k352 hu a0
   let p1:=nn (fun hu=>k639 hu p0)
   k731 p1
  have k736:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k238 hu a0
   let p1:=nn (fun hu=>k663 p0 hu)
   k733 p1
  have k737:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k269 hu a0
   let p1:=nn (fun hu=>k663 p0 hu)
   k733 p1
  have k738:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k317 hu a0
   let p1:=nn (fun hu=>k663 p0 hu)
   k733 p1
  have k739:c 19 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k737 hu
   let p1:=fun hu=>k723 hu
   k37 p0 p1 a0
  have k740:c 6 = 0 → False :=fun a0=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k664 p0 hu)
   k734 p1
  have k741:c 38 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k736 hu
   let p1:=fun hu=>k697 hu
   k68 p0 p1 a0
  have k742:c 35 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k738 hu
   let p1:=fun hu=>k698 hu
   k65 p0 p1 a0
  have k743:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k157 hu a0
   k739 p0
  have k744:c 40 = 2 → False :=fun a0=>
   let p0:=fun hu=>k230 hu a0
   k741 p0
  have k745:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k328 a0 hu
   k741 p0
  have k746:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k236 a0 hu
   k742 p0
  have k747:c 18 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k735 hu
   let p1:=fun hu=>k745 hu
   k35 a0 p0 p1
  have k748:c 15 = 0 → False :=fun a0=>
   let p0:=fun hu=>k282 a0 hu
   k747 p0
  have k749:c 32 ≠ 1 → c 27 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k677 a1 hu)
   let p1:=fun hu=>k748 hu
   let p2:=fun hu=>k740 hu
   let p3:=fun hu=>k732 hu
   let p4:=fun hu=>k736 hu
   let p5:=nn (fun hu=>k518 p0 p1 p2 p3 a1 p4 a0 hu)
   let p6:=fun hu=>k746 hu
   let p7:=nn (fun hu=>k716 p5 hu p6)
   let p8:=fun hu=>k215 p7 hu
   let p9:=nn (fun hu=>k720 hu a0)
   let p10:=fun hu=>k169 hu p9
   let p11:=nn (fun hu=>k727 a1 hu p8 p10)
   let p12:=nn (fun hu=>k51 p8 hu a1)
   k195 p11 p12
  have k750:c 27 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k748 hu
   let p1:=fun hu=>k732 hu
   let p2:=nn (fun hu=>k749 hu a0)
   let p3:=fun hu=>k726 p2 hu
   let p4:=fun hu=>k744 hu
   let p5:=fun hu=>k119 p2 hu
   let p6:=fun hu=>k743 hu
   let p7:=nn (fun hu=>k80 hu p5 p6)
   let p8:=fun hu=>k206 hu p7
   let p9:=fun hu=>k736 hu
   let p10:=fun hu=>k168 hu p2
   k559 p0 p1 p3 a0 p4 p8 p9 p10 p5
  have k751:c 22 = 2 → False :=fun a0=>
   let p0:=fun hu=>k335 a0 hu
   k750 p0
  have k752:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k365 a0 hu
   k750 p0
  have k753:c 25 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k725 hu
   let p1:=fun hu=>k752 hu
   k47 a0 p0 p1
  have k754:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k206 hu a0
   k753 p0
  have k755:c 46 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k754 hu
   let p1:=fun hu=>k743 hu
   k80 p0 a0 p1
  have k756:c 32 = 1 → False :=fun a0=>
   let p0:=fun hu=>k119 a0 hu
   k755 p0
  have k757:c 22 = 1 → False :=fun a0=>
   let p0:=fun hu=>k159 a0 hu
   k755 p0
  have k758:c 32 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k720 a0 hu)
   k756 p0
  have k759:c 13 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k696 hu
   let p1:=nn (fun hu=>k24 a0 p0 hu)
   let p2:=nn (fun hu=>k758 hu)
   k255 p1 p2
  have k760:c 22 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k757 hu
   let p1:=fun hu=>k751 hu
   k42 a0 p0 p1
  have k761:c 2 = 2 → False :=fun a0=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=nn (fun hu=>k720 p0 hu)
   k756 p1
  have k762:c 40 = 0 → False :=fun a0=>
   let p0:=fun hu=>k97 hu a0
   k759 p0
  have k763:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k260 a0 hu
   k760 p0
  have k764:c 40 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k762 hu
   let p1:=fun hu=>k744 hu
   k73 p0 a0 p1
  have k765:c 2 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k763 hu
   let p1:=fun hu=>k761 hu
   k4 p0 a0 p1
  have k766:False :=
   let p0:=nn (fun hu=>k765 hu)
   let p1:=nn (fun hu=>k764 hu)
   k172 p0 p1
  exact k766
