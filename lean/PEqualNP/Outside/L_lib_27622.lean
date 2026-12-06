import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27622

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

end PEqualNP.Outside.L_lib_27622

open PEqualNP.Outside.L_lib_27622 in
theorem PEqualNP.Outside.L_lib_27622 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 22), (0, 25), (0, 38), (1, 16), (1, 29), (1, 43), (2, 12), (2, 13), (2, 37), (2, 47), (3, 9), (3, 46), (3, 48), (3, 49), (4, 9), (4, 30), (4, 32), (4, 49), (5, 9), (5, 11), (5, 20), (5, 46), (6, 12), (6, 13), (6, 43), (6, 51), (7, 18), (7, 19), (7, 33), (7, 35), (8, 28), (8, 38), (8, 39), (8, 44), (9, 47), (10, 25), (10, 38), (10, 39), (11, 41), (11, 42), (11, 47), (11, 49), (12, 26), (12, 36), (13, 24), (13, 31), (14, 25), (14, 42), (14, 47), (15, 28), (15, 44), (15, 46), (15, 48), (16, 23), (16, 32), (16, 37), (16, 47), (17, 19), (17, 35), (17, 48), (17, 49), (18, 20), (18, 28), (18, 46), (19, 22), (19, 50), (20, 35), (20, 41), (21, 25), (21, 37), (21, 41), (22, 33), (22, 45), (23, 27), (23, 43), (24, 27), (24, 43), (25, 30), (25, 32), (25, 40), (25, 45), (26, 29), (26, 31), (26, 47), (27, 31), (27, 32), (28, 33), (29, 36), (29, 37), (30, 50), (31, 37), (33, 38), (34, 35), (34, 41), (34, 44), (34, 48), (35, 44), (36, 43), (39, 40), (39, 51), (40, 42), (41, 51), (42, 51), (44, 51), (45, 50), (49, 50)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 35) (col0 44) (col0 n)
  have h : ∀ e ∈ [(0, 22), (0, 25), (0, 38), (1, 16), (1, 29), (1, 43), (2, 12), (2, 13), (2, 37), (2, 47), (3, 9), (3, 46), (3, 48), (3, 49), (4, 9), (4, 30), (4, 32), (4, 49), (5, 9), (5, 11), (5, 20), (5, 46), (6, 12), (6, 13), (6, 43), (6, 51), (7, 18), (7, 19), (7, 33), (7, 35), (8, 28), (8, 38), (8, 39), (8, 44), (9, 47), (10, 25), (10, 38), (10, 39), (11, 41), (11, 42), (11, 47), (11, 49), (12, 26), (12, 36), (13, 24), (13, 31), (14, 25), (14, 42), (14, 47), (15, 28), (15, 44), (15, 46), (15, 48), (16, 23), (16, 32), (16, 37), (16, 47), (17, 19), (17, 35), (17, 48), (17, 49), (18, 20), (18, 28), (18, 46), (19, 22), (19, 50), (20, 35), (20, 41), (21, 25), (21, 37), (21, 41), (22, 33), (22, 45), (23, 27), (23, 43), (24, 27), (24, 43), (25, 30), (25, 32), (25, 40), (25, 45), (26, 29), (26, 31), (26, 47), (27, 31), (27, 32), (28, 33), (29, 36), (29, 37), (30, 50), (31, 37), (33, 38), (34, 35), (34, 41), (34, 44), (34, 48), (35, 44), (36, 43), (39, 40), (39, 51), (40, 42), (41, 51), (42, 51), (44, 51), (45, 50), (49, 50)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 35) (col0 44) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 35 = 0 := perm_left (col0 35) (col0 44)
  have cv0 : c 44 = 1 := perm_right (col0 35) (col0 44) h_uv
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
  have e105 := (peel h).1
  have k0 : c 35 ≠ 0 → False := fun h => h cu0
  have k1 : c 44 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k14 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k15 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k16 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k18 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k19 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k20 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k21 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k22 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k23 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k24 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k25 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k26 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k27 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k28 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k29 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k30 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k31 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k32 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k33 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k34 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k35 : c 25 = 0 → c 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k36 : c 25 = 0 → c 25 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k39 : c 26 = 0 → c 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k40 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k41 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k42 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k43 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k44 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k45 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k46 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k47 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k48 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k49 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k50 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k51 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k52 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k53 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k54 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k56 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k57 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k58 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k59 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k60 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k61 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k62 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k63 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k64 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k65 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k66 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k67 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k68 : c 0 = 0 → c 22 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k69 : c 0 = 1 → c 22 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k70 : c 0 = 2 → c 22 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k71 : c 0 = 0 → c 25 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k72 : c 0 = 1 → c 25 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k73 : c 0 = 2 → c 25 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k74 : c 0 = 0 → c 38 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k75 : c 0 = 1 → c 38 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k76 : c 0 = 2 → c 38 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k77 : c 1 = 0 → c 16 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k78 : c 1 = 1 → c 16 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k79 : c 1 = 2 → c 16 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k80 : c 1 = 0 → c 29 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k81 : c 1 = 1 → c 29 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k82 : c 1 = 2 → c 29 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k83 : c 1 = 0 → c 43 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k84 : c 1 = 1 → c 43 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k85 : c 1 = 2 → c 43 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k86 : c 2 = 0 → c 12 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k87 : c 2 = 1 → c 12 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k88 : c 2 = 2 → c 12 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k89 : c 2 = 0 → c 13 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k90 : c 2 = 1 → c 13 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k91 : c 2 = 2 → c 13 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k92 : c 2 = 0 → c 37 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k93 : c 2 = 1 → c 37 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k94 : c 2 = 2 → c 37 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k95 : c 2 = 0 → c 47 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k96 : c 2 = 1 → c 47 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k97 : c 2 = 2 → c 47 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k98 : c 3 = 0 → c 9 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k99 : c 3 = 1 → c 9 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k100 : c 3 = 2 → c 9 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k101 : c 3 = 0 → c 46 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k102 : c 3 = 1 → c 46 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k103 : c 3 = 2 → c 46 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k104 : c 3 = 0 → c 48 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k105 : c 3 = 1 → c 48 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k106 : c 3 = 0 → c 49 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k107 : c 3 = 1 → c 49 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k108 : c 3 = 2 → c 49 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k109 : c 4 = 0 → c 9 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k110 : c 4 = 1 → c 9 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k111 : c 4 = 2 → c 9 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k112 : c 4 = 0 → c 30 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k113 : c 4 = 1 → c 30 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k114 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k115 : c 4 = 0 → c 32 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k116 : c 4 = 1 → c 32 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k117 : c 4 = 2 → c 32 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k118 : c 4 = 0 → c 49 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k119 : c 4 = 1 → c 49 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k120 : c 4 = 2 → c 49 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k121 : c 5 = 0 → c 9 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k122 : c 5 = 1 → c 9 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k123 : c 5 = 2 → c 9 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k124 : c 5 = 0 → c 11 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k125 : c 5 = 1 → c 11 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k126 : c 5 = 2 → c 11 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k127 : c 5 = 1 → c 20 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k128 : c 5 = 2 → c 20 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k129 : c 5 = 0 → c 46 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k130 : c 5 = 1 → c 46 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k131 : c 5 = 2 → c 46 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k132 : c 6 = 0 → c 12 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k133 : c 6 = 1 → c 12 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k134 : c 6 = 2 → c 12 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k135 : c 6 = 0 → c 13 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k136 : c 6 = 1 → c 13 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k137 : c 6 = 2 → c 13 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k138 : c 6 = 0 → c 43 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k139 : c 6 = 1 → c 43 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k140 : c 6 = 2 → c 43 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k141 : c 6 = 2 → c 51 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k142 : c 7 = 1 → c 18 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k143 : c 7 = 2 → c 18 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k144 : c 7 = 1 → c 19 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k145 : c 7 = 2 → c 19 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k146 : c 7 = 1 → c 33 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k147 : c 7 = 2 → c 33 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k148 : c 7 = 0 → c 35 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k149 : c 8 = 0 → c 28 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k150 : c 8 = 2 → c 28 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k151 : c 8 = 0 → c 38 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k152 : c 8 = 2 → c 38 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k153 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k154 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k155 : c 8 = 1 → c 44 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k156 : c 9 = 0 → c 47 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k157 : c 9 = 1 → c 47 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k158 : c 9 = 2 → c 47 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k159 : c 10 = 0 → c 25 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k160 : c 10 = 2 → c 25 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k161 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k162 : c 10 = 1 → c 38 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k163 : c 10 = 2 → c 38 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k164 : c 10 = 0 → c 39 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k165 : c 10 = 1 → c 39 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k166 : c 10 = 2 → c 39 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k167 : c 11 = 0 → c 41 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k168 : c 11 = 1 → c 41 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k169 : c 11 = 0 → c 42 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k170 : c 11 = 1 → c 42 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k171 : c 11 = 2 → c 42 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k172 : c 11 = 0 → c 47 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k173 : c 11 = 1 → c 47 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k174 : c 11 = 2 → c 47 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k175 : c 11 = 0 → c 49 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k176 : c 11 = 1 → c 49 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k177 : c 11 = 2 → c 49 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k178 : c 12 = 0 → c 26 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k179 : c 12 = 1 → c 26 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k180 : c 12 = 2 → c 26 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k181 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k182 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k183 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k184 : c 13 = 0 → c 24 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k185 : c 13 = 1 → c 24 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k186 : c 13 = 2 → c 24 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k187 : c 13 = 0 → c 31 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k188 : c 13 = 1 → c 31 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k189 : c 13 = 2 → c 31 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k190 : c 14 = 0 → c 25 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k191 : c 14 = 1 → c 25 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k192 : c 14 = 2 → c 25 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k193 : c 14 = 0 → c 42 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k194 : c 14 = 1 → c 42 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k195 : c 14 = 2 → c 42 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k196 : c 14 = 0 → c 47 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k197 : c 14 = 1 → c 47 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k198 : c 14 = 2 → c 47 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k199 : c 15 = 0 → c 28 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k200 : c 15 = 2 → c 28 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k201 : c 15 = 1 → c 44 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k202 : c 15 = 0 → c 46 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k203 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k204 : c 15 = 0 → c 48 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k205 : c 16 = 0 → c 23 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k206 : c 16 = 1 → c 23 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k207 : c 16 = 2 → c 23 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k208 : c 16 = 0 → c 32 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k209 : c 16 = 1 → c 32 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k210 : c 16 = 0 → c 37 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k211 : c 16 = 1 → c 37 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k212 : c 16 = 2 → c 37 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k213 : c 16 = 0 → c 47 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k214 : c 16 = 1 → c 47 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k215 : c 16 = 2 → c 47 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k216 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k217 : c 17 = 2 → c 19 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k218 : c 17 = 0 → c 35 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k219 : c 17 = 1 → c 48 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k220 : c 17 = 1 → c 49 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k221 : c 17 = 2 → c 49 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k222 : c 18 = 1 → c 20 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k223 : c 18 = 2 → c 20 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k224 : c 18 = 0 → c 28 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k225 : c 18 = 1 → c 28 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k226 : c 18 = 0 → c 46 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k227 : c 18 = 1 → c 46 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k228 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k229 : c 19 = 1 → c 22 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k230 : c 19 = 0 → c 50 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k231 : c 19 = 1 → c 50 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k232 : c 19 = 2 → c 50 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k233 : c 20 = 0 → c 35 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k234 : c 20 = 1 → c 41 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k235 : c 21 = 0 → c 25 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k236 : c 21 = 1 → c 25 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k237 : c 21 = 2 → c 37 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k238 : c 21 = 0 → c 41 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k239 : c 21 = 1 → c 41 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k240 : c 22 = 0 → c 33 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k241 : c 22 = 1 → c 33 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k242 : c 22 = 2 → c 33 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k243 : c 22 = 0 → c 45 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k244 : c 22 = 1 → c 45 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k245 : c 22 = 2 → c 45 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k246 : c 23 = 0 → c 27 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k247 : c 23 = 1 → c 27 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k248 : c 23 = 2 → c 27 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k249 : c 23 = 0 → c 43 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k250 : c 23 = 1 → c 43 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k251 : c 23 = 2 → c 43 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k252 : c 24 = 0 → c 27 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k253 : c 24 = 1 → c 27 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k254 : c 24 = 2 → c 27 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k255 : c 24 = 0 → c 43 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k256 : c 24 = 1 → c 43 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k257 : c 24 = 2 → c 43 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k258 : c 25 = 0 → c 30 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k259 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k260 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k261 : c 25 = 0 → c 32 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k262 : c 25 = 1 → c 32 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k263 : c 25 = 2 → c 32 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k264 : c 25 = 0 → c 40 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k265 : c 25 = 1 → c 40 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k266 : c 25 = 2 → c 40 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k267 : c 25 = 0 → c 45 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k268 : c 25 = 1 → c 45 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k269 : c 25 = 2 → c 45 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k270 : c 26 = 0 → c 29 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k271 : c 26 = 1 → c 29 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k272 : c 26 = 2 → c 29 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k273 : c 26 = 0 → c 31 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k274 : c 26 = 1 → c 31 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k275 : c 26 = 2 → c 31 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k276 : c 26 = 0 → c 47 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k277 : c 26 = 1 → c 47 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k278 : c 26 = 2 → c 47 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k279 : c 27 = 0 → c 31 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k280 : c 27 = 1 → c 31 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k281 : c 27 = 2 → c 31 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k282 : c 27 = 0 → c 32 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k283 : c 27 = 1 → c 32 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k284 : c 27 = 2 → c 32 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k285 : c 28 = 0 → c 33 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k286 : c 28 = 1 → c 33 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k287 : c 29 = 0 → c 36 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k288 : c 29 = 1 → c 36 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k289 : c 29 = 2 → c 36 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k290 : c 29 = 0 → c 37 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k291 : c 29 = 1 → c 37 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k292 : c 29 = 2 → c 37 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k293 : c 30 = 0 → c 50 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k294 : c 30 = 1 → c 50 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k295 : c 30 = 2 → c 50 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k296 : c 31 = 0 → c 37 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k297 : c 31 = 1 → c 37 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k298 : c 31 = 2 → c 37 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k299 : c 33 = 0 → c 38 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k300 : c 33 = 1 → c 38 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k301 : c 34 = 0 → c 35 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k302 : c 34 = 2 → c 41 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k303 : c 34 = 1 → c 44 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k304 : c 34 = 2 → c 48 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k305 : c 36 = 0 → c 43 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k306 : c 36 = 1 → c 43 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k307 : c 36 = 2 → c 43 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k308 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k309 : c 39 = 1 → c 40 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k310 : c 39 = 2 → c 40 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k311 : c 39 = 0 → c 51 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k312 : c 39 = 2 → c 51 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k313 : c 40 = 0 → c 42 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k314 : c 40 = 1 → c 42 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k315 : c 40 = 2 → c 42 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k316 : c 41 = 0 → c 51 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k317 : c 42 = 0 → c 51 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k318 : c 42 = 2 → c 51 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k319 : c 44 = 1 → c 51 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k320 : c 45 = 0 → c 50 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k321 : c 45 = 1 → c 50 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k322 : c 45 = 2 → c 50 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k323 : c 49 = 0 → c 50 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k324 : c 49 = 1 → c 50 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k325 : c 49 = 2 → c 50 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k326:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k148 a0 p0
  have k327:c 8 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k155 a0 p0
  have k328:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k201 a0 p0
  have k329:c 17 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k218 a0 p0
  have k330:c 20 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k233 a0 p0
  have k331:c 34 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k301 a0 p0
  have k332:c 34 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k303 a0 p0
  have k333:c 34 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k331 hu
   let p1:=fun hu=>k332 hu
   k51 p0 p1 a0
  have k334:c 41 = 2 → False :=fun a0=>
   let p0:=fun hu=>k302 hu a0
   k333 p0
  have k335:c 48 = 2 → False :=fun a0=>
   let p0:=fun hu=>k304 hu a0
   k333 p0
  have k336:c 51 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k319 p0 a0
  have k337:c 25 = 2 → c 10 ≠ 0 → c 40 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k308 hu p1
   let p3:=fun hu=>k160 hu a0
   let p4:=nn (fun hu=>k17 a1 hu p3)
   let p5:=fun hu=>k165 p4 hu
   k56 p2 p5 a3
  have k338:c 47 = 2 → c 49 = 1 → c 45 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k176 hu a1
   let p1:=fun hu=>k174 hu a0
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k169 p2 hu
   let p4:=fun hu=>k318 hu a3
   let p5:=nn (fun hu=>k59 p3 hu p4)
   let p6:=fun hu=>k194 hu p5
   let p7:=fun hu=>k198 hu a0
   let p8:=nn (fun hu=>k22 hu p6 p7)
   let p9:=fun hu=>k190 p8 hu
   let p10:=fun hu=>k124 hu p2
   let p11:=fun hu=>k330 hu
   let p12:=fun hu=>k167 p2 hu
   let p13:=fun hu=>k334 hu
   let p14:=nn (fun hu=>k58 p12 hu p13)
   let p15:=fun hu=>k234 hu p14
   let p16:=nn (fun hu=>k29 p11 p15 hu)
   let p17:=fun hu=>k128 hu p16
   let p18:=nn (fun hu=>k9 p10 hu p17)
   let p19:=fun hu=>k130 p18 hu
   let p20:=fun hu=>k122 p18 hu
   let p21:=fun hu=>k158 hu a0
   let p22:=nn (fun hu=>k14 hu p20 p21)
   let p23:=fun hu=>k98 hu p22
   let p24:=fun hu=>k107 hu a1
   let p25:=nn (fun hu=>k5 p23 p24 hu)
   let p26:=fun hu=>k103 p25 hu
   let p27:=nn (fun hu=>k62 hu p19 p26)
   let p28:=fun hu=>k226 hu p27
   let p29:=fun hu=>k223 hu p16
   let p30:=nn (fun hu=>k27 p28 hu p29)
   let p31:=fun hu=>k225 p30 hu
   let p32:=fun hu=>k202 hu p27
   let p33:=fun hu=>k328 hu
   let p34:=nn (fun hu=>k24 p32 p33 hu)
   let p35:=fun hu=>k200 p34 hu
   let p36:=nn (fun hu=>k42 hu p31 p35)
   let p37:=fun hu=>k285 p36 hu
   let p38:=fun hu=>k326 hu
   let p39:=fun hu=>k142 hu p30
   let p40:=nn (fun hu=>k12 p38 p39 hu)
   let p41:=fun hu=>k147 p40 hu
   let p42:=nn (fun hu=>k49 p37 hu p41)
   let p43:=fun hu=>k300 p42 hu
   let p44:=fun hu=>k149 hu p36
   let p45:=fun hu=>k327 hu
   let p46:=nn (fun hu=>k13 p44 p45 hu)
   let p47:=fun hu=>k152 p46 hu
   let p48:=nn (fun hu=>k55 hu p43 p47)
   let p49:=fun hu=>k161 hu p48
   let p50:=fun hu=>k314 hu p5
   let p51:=fun hu=>k312 hu a3
   let p52:=fun hu=>k337 hu p49 p50 p51
   let p53:=nn (fun hu=>k34 p9 hu p52)
   let p54:=fun hu=>k268 p53 hu
   let p55:=nn (fun hu=>k61 hu p54 a2)
   let p56:=fun hu=>k243 hu p55
   let p57:=fun hu=>k241 hu p42
   let p58:=fun hu=>k74 hu p48
   let p59:=fun hu=>k72 hu p53
   let p60:=nn (fun hu=>k2 p58 p59 hu)
   let p61:=fun hu=>k70 p60 hu
   k31 p56 p57 p61
  have k339:c 46 = 0 → c 18 ≠ 1 → c 11 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k226 hu a0
   let p2:=nn (fun hu=>k27 p1 a1 hu)
   let p3:=fun hu=>k223 p2 hu
   let p4:=nn (fun hu=>k29 p0 hu p3)
   let p5:=fun hu=>k234 p4 hu
   let p6:=fun hu=>k334 hu
   let p7:=nn (fun hu=>k58 hu p5 p6)
   let p8:=fun hu=>k167 hu p7
   let p9:=fun hu=>k129 hu a0
   let p10:=fun hu=>k127 hu p4
   let p11:=nn (fun hu=>k9 p9 p10 hu)
   let p12:=fun hu=>k126 p11 hu
   k18 p8 a2 p12
  have k340:c 13 = 0 → c 31 ≠ 1 → c 24 ≠ 2 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k184 a0 hu
   let p1:=nn (fun hu=>k33 p0 hu a2)
   let p2:=fun hu=>k253 p1 hu
   let p3:=fun hu=>k187 a0 hu
   let p4:=nn (fun hu=>k46 p3 a1 hu)
   let p5:=fun hu=>k281 hu p4
   k40 a3 p2 p5
  have k341:c 37 = 1 → c 43 = 2 → c 47 = 0 → c 27 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k297 hu a0
   let p1:=fun hu=>k257 hu a1
   let p2:=fun hu=>k340 hu p0 p1 a3
   let p3:=fun hu=>k95 hu a2
   let p4:=fun hu=>k93 hu a0
   let p5:=nn (fun hu=>k4 p3 p4 hu)
   let p6:=fun hu=>k91 p5 hu
   let p7:=nn (fun hu=>k21 p2 hu p6)
   let p8:=fun hu=>k136 hu p7
   let p9:=nn (fun hu=>k11 hu p8 a4)
   let p10:=fun hu=>k132 p9 hu
   let p11:=fun hu=>k88 p5 hu
   let p12:=nn (fun hu=>k20 p10 hu p11)
   let p13:=fun hu=>k182 p12 hu
   let p14:=fun hu=>k307 hu a1
   let p15:=nn (fun hu=>k52 hu p13 p14)
   let p16:=fun hu=>k287 hu p15
   let p17:=fun hu=>k291 hu a0
   let p18:=fun hu=>k276 hu a2
   let p19:=fun hu=>k179 p12 hu
   let p20:=nn (fun hu=>k38 p18 p19 hu)
   let p21:=fun hu=>k272 p20 hu
   k43 p16 p17 p21
  have k342:c 31 ≠ 1 → c 31 ≠ 0 → c 24 ≠ 2 → c 47 = 0 → c 27 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k340 hu a0 a2 a4
   let p1:=nn (fun hu=>k46 a1 a0 hu)
   let p2:=fun hu=>k189 hu p1
   let p3:=nn (fun hu=>k21 p0 hu p2)
   let p4:=fun hu=>k136 hu p3
   let p5:=nn (fun hu=>k11 hu p4 a5)
   let p6:=fun hu=>k132 p5 hu
   let p7:=fun hu=>k276 hu a3
   let p8:=fun hu=>k275 hu p1
   let p9:=nn (fun hu=>k38 p7 hu p8)
   let p10:=fun hu=>k179 hu p9
   let p11:=fun hu=>k95 hu a3
   let p12:=fun hu=>k90 hu p3
   let p13:=nn (fun hu=>k4 p11 p12 hu)
   let p14:=fun hu=>k88 p13 hu
   k20 p6 p10 p14
  have k343:c 43 = 2 → c 47 = 0 → c 37 ≠ 2 → c 27 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k341 hu a0 a1 a3 a4
   let p1:=nn (fun hu=>k53 hu p0 a2)
   let p2:=fun hu=>k290 hu p1
   let p3:=fun hu=>k276 hu a1
   let p4:=fun hu=>k296 hu p1
   let p5:=fun hu=>k257 hu a0
   let p6:=nn (fun hu=>k342 hu p4 p5 a1 a3 a4)
   let p7:=fun hu=>k274 hu p6
   let p8:=nn (fun hu=>k38 p3 p7 hu)
   let p9:=fun hu=>k272 p8 hu
   let p10:=nn (fun hu=>k43 p2 hu p9)
   let p11:=fun hu=>k288 p10 hu
   let p12:=fun hu=>k307 hu a0
   let p13:=nn (fun hu=>k52 hu p11 p12)
   let p14:=fun hu=>k181 hu p13
   let p15:=fun hu=>k180 hu p8
   let p16:=nn (fun hu=>k20 p14 hu p15)
   let p17:=fun hu=>k133 hu p16
   let p18:=nn (fun hu=>k11 hu p17 a4)
   let p19:=fun hu=>k135 p18 hu
   let p20:=fun hu=>k188 hu p6
   let p21:=fun hu=>k95 hu a1
   let p22:=fun hu=>k87 hu p16
   let p23:=nn (fun hu=>k4 p21 p22 hu)
   let p24:=fun hu=>k91 p23 hu
   k21 p19 p20 p24
  have k344:c 43 = 0 → c 1 ≠ 1 → c 23 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k249 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a2)
   let p2:=fun hu=>k206 hu p1
   let p3:=fun hu=>k83 hu a0
   let p4:=nn (fun hu=>k3 p3 a1 hu)
   let p5:=fun hu=>k79 p4 hu
   k25 a3 p2 p5
  have k345:c 31 = 1 → c 43 ≠ 2 → c 26 ≠ 0 → c 2 ≠ 0 → c 37 ≠ 2 → c 32 = 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k297 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a4)
   let p2:=fun hu=>k290 hu p1
   let p3:=fun hu=>k274 hu a0
   let p4:=nn (fun hu=>k38 a2 p3 hu)
   let p5:=fun hu=>k272 p4 hu
   let p6:=nn (fun hu=>k43 p2 hu p5)
   let p7:=fun hu=>k81 hu p6
   let p8:=fun hu=>k282 hu a5
   let p9:=fun hu=>k280 hu a0
   let p10:=nn (fun hu=>k40 p8 p9 hu)
   let p11:=fun hu=>k248 hu p10
   let p12:=fun hu=>k208 hu a5
   let p13:=fun hu=>k344 hu p7 p11 p12
   let p14:=nn (fun hu=>k60 p13 hu a1)
   let p15:=fun hu=>k139 hu p14
   let p16:=nn (fun hu=>k11 hu p15 a6)
   let p17:=fun hu=>k132 p16 hu
   let p18:=fun hu=>k180 hu p4
   let p19:=nn (fun hu=>k20 p17 hu p18)
   let p20:=fun hu=>k87 hu p19
   let p21:=fun hu=>k135 p16 hu
   let p22:=fun hu=>k188 hu a0
   let p23:=nn (fun hu=>k21 p21 p22 hu)
   let p24:=fun hu=>k91 hu p23
   k4 a3 p20 p24
  have k346:c 29 = 1 → c 31 ≠ 1 → c 26 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a3)
   let p2:=fun hu=>k296 hu p1
   let p3:=fun hu=>k271 hu a0
   let p4:=nn (fun hu=>k38 a2 p3 hu)
   let p5:=fun hu=>k275 p4 hu
   k46 p2 a1 p5
  have k347:c 26 = 2 → c 29 ≠ 1 → c 31 ≠ 1 → c 43 ≠ 2 → c 2 ≠ 0 → c 37 ≠ 2 → c 16 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=nn (fun hu=>k46 hu a2 p0)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k272 a0 hu
   let p4:=nn (fun hu=>k43 hu a1 p3)
   let p5:=fun hu=>k290 p4 hu
   let p6:=nn (fun hu=>k53 p5 hu a5)
   let p7:=fun hu=>k93 hu p6
   let p8:=nn (fun hu=>k4 a4 p7 hu)
   let p9:=fun hu=>k91 p8 hu
   let p10:=nn (fun hu=>k21 p2 hu p9)
   let p11:=fun hu=>k136 hu p10
   let p12:=nn (fun hu=>k11 hu p11 a7)
   let p13:=fun hu=>k80 hu p4
   let p14:=fun hu=>k211 hu p6
   let p15:=nn (fun hu=>k25 a6 p14 hu)
   let p16:=fun hu=>k79 hu p15
   let p17:=nn (fun hu=>k3 p13 hu p16)
   let p18:=fun hu=>k84 p17 hu
   let p19:=nn (fun hu=>k60 hu p18 a3)
   k138 p12 p19
  have k348:c 37 = 1 → c 12 ≠ 1 → c 31 ≠ 1 → c 43 ≠ 2 → c 2 ≠ 0 → c 32 = 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k282 hu a5
   let p1:=fun hu=>k93 hu a0
   let p2:=nn (fun hu=>k4 a4 p1 hu)
   let p3:=fun hu=>k88 p2 hu
   let p4:=nn (fun hu=>k20 hu a1 p3)
   let p5:=fun hu=>k132 hu p4
   let p6:=nn (fun hu=>k11 p5 hu a6)
   let p7:=fun hu=>k139 p6 hu
   let p8:=nn (fun hu=>k60 hu p7 a3)
   let p9:=fun hu=>k249 hu p8
   let p10:=fun hu=>k208 hu a5
   let p11:=fun hu=>k211 hu a0
   let p12:=nn (fun hu=>k25 p10 p11 hu)
   let p13:=fun hu=>k207 p12 hu
   let p14:=nn (fun hu=>k32 p9 hu p13)
   let p15:=fun hu=>k247 p14 hu
   let p16:=fun hu=>k136 p6 hu
   let p17:=fun hu=>k91 p2 hu
   let p18:=nn (fun hu=>k21 hu p16 p17)
   let p19:=nn (fun hu=>k340 p18 a2 hu p0)
   let p20:=fun hu=>k254 p19 hu
   k40 p0 p15 p20
  have k349:c 43 = 0 → c 23 ≠ 1 → c 1 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k83 hu a0
   let p1:=nn (fun hu=>k3 p0 hu a2)
   let p2:=fun hu=>k78 p1 hu
   let p3:=fun hu=>k249 hu a0
   let p4:=nn (fun hu=>k32 p3 a1 hu)
   let p5:=fun hu=>k207 hu p4
   k25 a3 p2 p5
  have k350:c 41 = 0 → c 5 ≠ 1 → c 32 = 0 → c 9 ≠ 2 → c 21 ≠ 1 → c 47 ≠ 2 → c 11 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k18 p0 a6 hu)
   let p2:=fun hu=>k126 hu p1
   let p3:=nn (fun hu=>k9 hu a1 p2)
   let p4:=fun hu=>k121 p3 hu
   let p5:=nn (fun hu=>k14 p4 hu a3)
   let p6:=fun hu=>k157 p5 hu
   let p7:=nn (fun hu=>k63 hu p6 a5)
   let p8:=fun hu=>k95 hu p7
   let p9:=fun hu=>k282 hu a2
   let p10:=fun hu=>k238 hu a0
   let p11:=nn (fun hu=>k30 p10 a4 hu)
   let p12:=fun hu=>k237 p11 hu
   let p13:=fun hu=>k343 hu p7 p12 p9 a7
   let p14:=fun hu=>k276 hu p7
   let p15:=fun hu=>k345 hu p13 p14 p8 p12 a2 a7
   let p16:=fun hu=>k346 hu p15 p14 p12
   let p17:=fun hu=>k208 hu a2
   let p18:=fun hu=>k347 hu p16 p15 p13 p8 p12 p17 a7
   let p19:=nn (fun hu=>k38 p14 hu p18)
   let p20:=fun hu=>k179 hu p19
   let p21:=fun hu=>k348 hu p20 p15 p13 p8 a2 a7
   let p22:=nn (fun hu=>k53 hu p21 p12)
   let p23:=fun hu=>k296 hu p22
   let p24:=nn (fun hu=>k342 p15 p23 hu p7 p9 a7)
   let p25:=fun hu=>k254 p24 hu
   let p26:=nn (fun hu=>k40 p9 hu p25)
   let p27:=fun hu=>k247 hu p26
   let p28:=fun hu=>k290 hu p22
   let p29:=nn (fun hu=>k43 p28 p16 hu)
   let p30:=fun hu=>k82 hu p29
   let p31:=fun hu=>k349 hu p27 p30 p17
   let p32:=nn (fun hu=>k60 p31 hu p13)
   let p33:=fun hu=>k139 hu p32
   let p34:=nn (fun hu=>k11 hu p33 a7)
   let p35:=fun hu=>k135 p34 hu
   let p36:=fun hu=>k186 hu p24
   let p37:=nn (fun hu=>k21 p35 hu p36)
   let p38:=fun hu=>k90 hu p37
   let p39:=fun hu=>k132 p34 hu
   let p40:=nn (fun hu=>k20 p39 p20 hu)
   let p41:=fun hu=>k88 hu p40
   k4 p8 p38 p41
  have k351:c 29 = 2 → c 31 ≠ 1 → c 6 = 0 → c 43 ≠ 2 → c 47 = 0 → c 32 = 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k135 a2 hu
   let p1:=fun hu=>k95 hu a4
   let p2:=fun hu=>k132 a2 hu
   let p3:=fun hu=>k276 hu a4
   let p4:=fun hu=>k272 hu a0
   let p5:=nn (fun hu=>k38 p3 hu p4)
   let p6:=fun hu=>k179 hu p5
   let p7:=nn (fun hu=>k20 p2 p6 hu)
   let p8:=fun hu=>k88 hu p7
   let p9:=nn (fun hu=>k4 p1 hu p8)
   let p10:=fun hu=>k90 p9 hu
   let p11:=fun hu=>k348 hu p6 a1 a3 p1 a5 a6
   let p12:=fun hu=>k292 a0 hu
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=fun hu=>k296 hu p13
   let p15:=fun hu=>k282 hu a5
   let p16:=nn (fun hu=>k342 a1 p14 hu a4 p15 a6)
   let p17:=fun hu=>k186 hu p16
   k21 p0 p10 p17
  have k352:c 37 = 0 → c 29 ≠ 2 → c 31 ≠ 1 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k290 hu a0
   let p1:=fun hu=>k54 a0 hu
   let p2:=fun hu=>k346 hu a2 a3 p1
   k43 p0 p2 a1
  have k353:c 37 ≠ 2 → c 37 ≠ 0 → c 31 ≠ 1 → c 43 ≠ 2 → c 47 = 0 → c 32 = 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k53 a1 hu a0)
   let p1:=fun hu=>k95 hu a4
   let p2:=nn (fun hu=>k348 p0 hu a2 a3 p1 a5 a6)
   let p3:=fun hu=>k276 hu a4
   let p4:=fun hu=>k291 hu p0
   let p5:=fun hu=>k208 hu a5
   let p6:=fun hu=>k347 hu p4 a2 a3 p1 a0 p5 a6
   let p7:=nn (fun hu=>k38 p3 hu p6)
   k179 p2 p7
  have k354:c 31 ≠ 1 → c 43 = 1 → c 43 ≠ 2 → c 47 = 0 → c 32 = 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k306 hu a1
   let p1:=fun hu=>k139 hu a1
   let p2:=nn (fun hu=>k11 hu p1 a5)
   let p3:=fun hu=>k132 p2 hu
   let p4:=fun hu=>k95 hu a3
   let p5:=fun hu=>k351 hu a0 p2 a2 a3 a4 a5
   let p6:=fun hu=>k276 hu a3
   let p7:=fun hu=>k352 hu p5 a0 p6
   let p8:=nn (fun hu=>k353 hu p7 a0 a2 a3 a4 a5)
   let p9:=fun hu=>k94 hu p8
   let p10:=nn (fun hu=>k4 p4 hu p9)
   let p11:=fun hu=>k87 p10 hu
   let p12:=nn (fun hu=>k20 p3 p11 hu)
   let p13:=fun hu=>k183 p12 hu
   let p14:=nn (fun hu=>k52 hu p0 p13)
   let p15:=fun hu=>k287 hu p14
   let p16:=fun hu=>k180 p12 hu
   let p17:=nn (fun hu=>k38 p6 hu p16)
   let p18:=fun hu=>k271 p17 hu
   k43 p15 p18 p5
  have k355:c 43 = 1 → c 43 ≠ 2 → c 47 = 0 → c 32 = 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k95 hu a2
   let p1:=fun hu=>k139 hu a0
   let p2:=nn (fun hu=>k11 hu p1 a4)
   let p3:=fun hu=>k135 p2 hu
   let p4:=nn (fun hu=>k354 hu a0 a1 a2 a3 a4)
   let p5:=fun hu=>k188 hu p4
   let p6:=nn (fun hu=>k21 p3 p5 hu)
   let p7:=fun hu=>k91 hu p6
   let p8:=nn (fun hu=>k4 p0 hu p7)
   let p9:=fun hu=>k132 p2 hu
   let p10:=fun hu=>k276 hu a2
   let p11:=fun hu=>k274 hu p4
   let p12:=nn (fun hu=>k38 p10 p11 hu)
   let p13:=fun hu=>k180 hu p12
   let p14:=nn (fun hu=>k20 p9 hu p13)
   k87 p8 p14
  have k356:c 31 = 1 → c 43 ≠ 2 → c 47 = 0 → c 32 = 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k355 hu a1 a2 a3 a4
   let p1:=nn (fun hu=>k60 hu p0 a1)
   let p2:=fun hu=>k282 hu a3
   let p3:=fun hu=>k280 hu a0
   let p4:=nn (fun hu=>k40 p2 p3 hu)
   let p5:=fun hu=>k248 hu p4
   let p6:=fun hu=>k208 hu a3
   let p7:=nn (fun hu=>k344 p1 hu p5 p6)
   let p8:=fun hu=>k276 hu a2
   let p9:=fun hu=>k95 hu a2
   let p10:=nn (fun hu=>k345 a0 a1 p8 p9 hu a3 a4)
   let p11:=fun hu=>k212 hu p10
   let p12:=nn (fun hu=>k25 p6 hu p11)
   k78 p7 p12
  have k357:c 37 = 2 → c 31 ≠ 1 → c 13 ≠ 1 → c 43 = 0 → c 32 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k255 hu a3
   let p1:=fun hu=>k298 hu a0
   let p2:=nn (fun hu=>k46 hu a1 p1)
   let p3:=fun hu=>k187 hu p2
   let p4:=nn (fun hu=>k21 p3 a2 hu)
   let p5:=fun hu=>k186 p4 hu
   let p6:=nn (fun hu=>k33 p0 hu p5)
   let p7:=fun hu=>k282 hu a4
   let p8:=fun hu=>k208 hu a4
   let p9:=fun hu=>k212 hu a0
   let p10:=nn (fun hu=>k25 p8 hu p9)
   let p11:=fun hu=>k78 hu p10
   let p12:=nn (fun hu=>k344 a3 p11 hu p8)
   let p13:=fun hu=>k248 p12 hu
   let p14:=nn (fun hu=>k40 p7 hu p13)
   k253 p6 p14
  have k358:c 43 ≠ 2 → c 47 = 0 → c 32 = 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k355 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k60 hu p0 a0)
   let p2:=fun hu=>k138 hu p1
   let p3:=nn (fun hu=>k11 p2 hu a3)
   let p4:=fun hu=>k133 p3 hu
   let p5:=fun hu=>k356 hu a0 a1 a2 a3
   let p6:=fun hu=>k95 hu a1
   let p7:=fun hu=>k348 hu p4 p5 a0 p6 a2 a3
   let p8:=fun hu=>k136 p3 hu
   let p9:=fun hu=>k357 hu p5 p8 p1 a2
   let p10:=nn (fun hu=>k53 hu p7 p9)
   let p11:=fun hu=>k276 hu a1
   let p12:=nn (fun hu=>k352 p10 hu p5 p11)
   let p13:=fun hu=>k82 hu p12
   let p14:=fun hu=>k208 hu a2
   let p15:=nn (fun hu=>k349 p1 hu p13 p14)
   let p16:=fun hu=>k282 hu a2
   let p17:=fun hu=>k296 hu p10
   let p18:=nn (fun hu=>k342 p5 p17 hu a1 p16 a3)
   let p19:=fun hu=>k254 p18 hu
   let p20:=nn (fun hu=>k40 p16 hu p19)
   k247 p15 p20
  have k359:c 47 = 0 → c 32 = 0 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k208 hu a1
   let p1:=nn (fun hu=>k358 hu a0 a1 a2)
   let p2:=fun hu=>k282 hu a1
   let p3:=nn (fun hu=>k343 p1 a0 hu p2 a2)
   let p4:=fun hu=>k212 hu p3
   let p5:=nn (fun hu=>k25 p0 hu p4)
   let p6:=fun hu=>k78 hu p5
   let p7:=fun hu=>k85 hu p1
   let p8:=nn (fun hu=>k3 hu p6 p7)
   let p9:=fun hu=>k80 p8 hu
   let p10:=fun hu=>k292 hu p3
   let p11:=nn (fun hu=>k43 p9 hu p10)
   let p12:=fun hu=>k288 p11 hu
   let p13:=fun hu=>k307 hu p1
   let p14:=nn (fun hu=>k52 hu p12 p13)
   let p15:=fun hu=>k181 hu p14
   let p16:=fun hu=>k95 hu a0
   let p17:=fun hu=>k94 hu p3
   let p18:=nn (fun hu=>k4 p16 hu p17)
   let p19:=fun hu=>k87 p18 hu
   let p20:=fun hu=>k276 hu a0
   let p21:=fun hu=>k271 hu p11
   let p22:=nn (fun hu=>k38 p20 p21 hu)
   let p23:=fun hu=>k180 hu p22
   k20 p15 p19 p23
  have k360:c 25 = 1 → c 38 = 0 → c 47 ≠ 2 → c 11 ≠ 1 → c 4 ≠ 1 → c 3 ≠ 1 → c 50 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k326 hu
   let p2:=fun hu=>k299 hu a1
   let p3:=fun hu=>k268 a0 hu
   let p4:=fun hu=>k322 hu a6
   let p5:=nn (fun hu=>k61 hu p3 p4)
   let p6:=fun hu=>k243 hu p5
   let p7:=fun hu=>k74 hu a1
   let p8:=fun hu=>k72 hu a0
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k70 p9 hu
   let p11:=nn (fun hu=>k31 p6 hu p10)
   let p12:=fun hu=>k241 p11 hu
   let p13:=nn (fun hu=>k49 p2 p12 hu)
   let p14:=fun hu=>k147 hu p13
   let p15:=nn (fun hu=>k12 p1 hu p14)
   let p16:=fun hu=>k142 p15 hu
   let p17:=fun hu=>k339 hu p16 a3
   let p18:=fun hu=>k262 a0 hu
   let p19:=fun hu=>k259 a0 hu
   let p20:=fun hu=>k295 hu a6
   let p21:=nn (fun hu=>k44 hu p19 p20)
   let p22:=fun hu=>k112 hu p21
   let p23:=nn (fun hu=>k7 p22 a4 hu)
   let p24:=fun hu=>k117 p23 hu
   let p25:=nn (fun hu=>k48 hu p18 p24)
   let p26:=fun hu=>k359 hu p25 a7
   let p27:=nn (fun hu=>k63 p26 hu a2)
   let p28:=fun hu=>k157 hu p27
   let p29:=fun hu=>k111 p23 hu
   let p30:=nn (fun hu=>k14 hu p28 p29)
   let p31:=fun hu=>k98 hu p30
   let p32:=nn (fun hu=>k5 p31 a5 hu)
   let p33:=fun hu=>k103 p32 hu
   let p34:=nn (fun hu=>k62 p17 hu p33)
   let p35:=fun hu=>k130 hu p34
   let p36:=fun hu=>k236 hu a0
   let p37:=fun hu=>k350 hu p35 p25 p29 p36 a2 a3 a7
   let p38:=fun hu=>k334 hu
   let p39:=nn (fun hu=>k58 p37 hu p38)
   let p40:=fun hu=>k234 hu p39
   let p41:=fun hu=>k121 hu p30
   let p42:=nn (fun hu=>k9 p41 p35 hu)
   let p43:=fun hu=>k128 p42 hu
   k29 p0 p40 p43
  have k361:c 33 = 2 → c 22 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k31 hu a1 p0)
   let p2:=fun hu=>k228 hu p1
   let p3:=fun hu=>k326 hu
   let p4:=fun hu=>k147 hu a0
   let p5:=nn (fun hu=>k12 p3 hu p4)
   let p6:=fun hu=>k144 p5 hu
   k28 p2 p6 a2
  have k362:c 12 = 0 → c 13 ≠ 2 → c 29 ≠ 2 → c 27 ≠ 0 → c 43 = 2 → c 37 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k132 hu a0
   let p1:=nn (fun hu=>k11 p0 hu a6)
   let p2:=fun hu=>k136 p1 hu
   let p3:=nn (fun hu=>k21 hu p2 a1)
   let p4:=fun hu=>k257 hu a4
   let p5:=nn (fun hu=>k340 p3 hu p4 a3)
   let p6:=fun hu=>k181 a0 hu
   let p7:=fun hu=>k307 hu a4
   let p8:=nn (fun hu=>k52 p6 hu p7)
   let p9:=fun hu=>k288 hu p8
   let p10:=nn (fun hu=>k43 hu p9 a2)
   let p11:=fun hu=>k290 p10 hu
   let p12:=nn (fun hu=>k53 p11 hu a5)
   k297 p5 p12
  have k363:c 13 ≠ 2 → c 29 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 0 → c 27 ≠ 0 → c 43 = 2 → c 37 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k362 hu a0 a1 a4 a5 a6 a7
   let p1:=nn (fun hu=>k20 p0 hu a2)
   let p2:=fun hu=>k182 p1 hu
   let p3:=fun hu=>k307 hu a5
   let p4:=nn (fun hu=>k52 hu p2 p3)
   let p5:=fun hu=>k287 hu p4
   let p6:=nn (fun hu=>k43 p5 hu a1)
   let p7:=fun hu=>k133 hu p1
   let p8:=nn (fun hu=>k11 hu p7 a7)
   let p9:=fun hu=>k135 p8 hu
   let p10:=nn (fun hu=>k21 p9 hu a0)
   let p11:=fun hu=>k188 p10 hu
   k346 p6 p11 a3 a6
  have k364:c 26 ≠ 0 → c 27 ≠ 0 → c 43 = 2 → c 37 ≠ 2 → c 47 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k96 hu a4
   let p1:=fun hu=>k277 hu a4
   let p2:=nn (fun hu=>k38 a0 p1 hu)
   let p3:=fun hu=>k272 p2 hu
   let p4:=fun hu=>k180 hu p2
   let p5:=nn (fun hu=>k363 hu p3 p4 a0 a1 a2 a3 a5)
   let p6:=fun hu=>k91 hu p5
   let p7:=nn (fun hu=>k4 hu p0 p6)
   let p8:=fun hu=>k92 p7 hu
   let p9:=nn (fun hu=>k53 p8 hu a3)
   let p10:=fun hu=>k291 hu p9
   let p11:=nn (fun hu=>k43 hu p10 p3)
   let p12:=fun hu=>k86 p7 hu
   let p13:=nn (fun hu=>k20 p12 hu p4)
   let p14:=fun hu=>k182 p13 hu
   let p15:=fun hu=>k307 hu a2
   let p16:=nn (fun hu=>k52 hu p14 p15)
   k287 p11 p16
  have k365:c 27 ≠ 0 → c 43 = 2 → c 37 ≠ 2 → c 27 ≠ 1 → c 47 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k364 hu a0 a1 a2 a4 a5)
   let p1:=fun hu=>k273 p0 hu
   let p2:=nn (fun hu=>k40 a0 a3 hu)
   let p3:=fun hu=>k281 p2 hu
   let p4:=nn (fun hu=>k46 p1 hu p3)
   let p5:=fun hu=>k188 hu p4
   let p6:=fun hu=>k297 p4 hu
   let p7:=nn (fun hu=>k53 hu p6 a2)
   let p8:=fun hu=>k92 hu p7
   let p9:=fun hu=>k96 hu a4
   let p10:=nn (fun hu=>k4 p8 p9 hu)
   let p11:=fun hu=>k91 p10 hu
   let p12:=nn (fun hu=>k21 hu p5 p11)
   let p13:=fun hu=>k135 hu p12
   let p14:=fun hu=>k178 hu p0
   let p15:=fun hu=>k88 p10 hu
   let p16:=nn (fun hu=>k20 p14 hu p15)
   let p17:=fun hu=>k133 hu p16
   k11 p13 p17 a5
  have k366:c 13 = 2 → c 31 ≠ 0 → c 37 ≠ 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k91 hu a0
   let p1:=nn (fun hu=>k4 hu a3 p0)
   let p2:=fun hu=>k92 p1 hu
   let p3:=fun hu=>k189 a0 hu
   let p4:=nn (fun hu=>k46 a1 hu p3)
   let p5:=fun hu=>k297 p4 hu
   k53 p2 p5 a2
  have k367:c 43 = 2 → c 37 ≠ 2 → c 27 ≠ 1 → c 47 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k365 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k252 hu p0
   let p2:=fun hu=>k257 hu a0
   let p3:=nn (fun hu=>k33 p1 hu p2)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k279 p0 hu
   let p6:=fun hu=>k96 hu a3
   let p7:=fun hu=>k366 hu p5 a1 p6
   let p8:=nn (fun hu=>k21 hu p4 p7)
   let p9:=fun hu=>k135 hu p8
   let p10:=nn (fun hu=>k11 p9 hu a4)
   let p11:=fun hu=>k133 p10 hu
   let p12:=fun hu=>k89 hu p8
   let p13:=nn (fun hu=>k4 p12 p6 hu)
   let p14:=fun hu=>k88 p13 hu
   let p15:=nn (fun hu=>k20 hu p11 p14)
   let p16:=fun hu=>k181 p15 hu
   let p17:=fun hu=>k307 hu a0
   let p18:=nn (fun hu=>k52 p16 hu p17)
   let p19:=fun hu=>k288 hu p18
   let p20:=fun hu=>k178 p15 hu
   let p21:=fun hu=>k277 hu a3
   let p22:=nn (fun hu=>k38 p20 p21 hu)
   let p23:=fun hu=>k272 p22 hu
   let p24:=nn (fun hu=>k43 hu p19 p23)
   let p25:=fun hu=>k290 p24 hu
   let p26:=fun hu=>k275 p22 hu
   let p27:=nn (fun hu=>k46 p5 hu p26)
   let p28:=fun hu=>k297 p27 hu
   k53 p25 p28 a1
  have k368:c 37 = 1 → c 12 ≠ 2 → c 27 = 0 → c 43 ≠ 2 → c 47 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k277 hu a4
   let p1:=fun hu=>k279 a2 hu
   let p2:=fun hu=>k297 hu a0
   let p3:=nn (fun hu=>k46 p1 p2 hu)
   let p4:=fun hu=>k275 hu p3
   let p5:=nn (fun hu=>k38 hu p0 p4)
   let p6:=fun hu=>k178 hu p5
   let p7:=nn (fun hu=>k20 p6 hu a1)
   let p8:=fun hu=>k133 hu p7
   let p9:=nn (fun hu=>k11 hu p8 a5)
   let p10:=fun hu=>k138 p9 hu
   let p11:=nn (fun hu=>k60 p10 hu a3)
   let p12:=fun hu=>k84 hu p11
   let p13:=fun hu=>k270 p5 hu
   let p14:=fun hu=>k291 hu a0
   let p15:=nn (fun hu=>k43 p13 p14 hu)
   let p16:=fun hu=>k82 hu p15
   let p17:=nn (fun hu=>k3 hu p12 p16)
   let p18:=fun hu=>k77 p17 hu
   let p19:=fun hu=>k211 hu a0
   let p20:=fun hu=>k246 hu a2
   let p21:=fun hu=>k250 hu p11
   let p22:=nn (fun hu=>k32 p20 p21 hu)
   let p23:=fun hu=>k207 hu p22
   k25 p18 p19 p23
  have k369:c 12 ≠ 2 → c 27 = 0 → c 43 ≠ 2 → c 37 ≠ 2 → c 47 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k246 hu a1
   let p1:=fun hu=>k368 hu a0 a1 a2 a4 a5
   let p2:=nn (fun hu=>k53 hu p1 a3)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k214 hu a4
   let p5:=nn (fun hu=>k25 p3 p4 hu)
   let p6:=fun hu=>k207 p5 hu
   let p7:=nn (fun hu=>k32 p0 hu p6)
   let p8:=fun hu=>k250 p7 hu
   let p9:=nn (fun hu=>k60 hu p8 a2)
   let p10:=fun hu=>k138 hu p9
   let p11:=nn (fun hu=>k11 p10 hu a5)
   let p12:=fun hu=>k133 p11 hu
   let p13:=nn (fun hu=>k20 hu p12 a0)
   let p14:=fun hu=>k178 p13 hu
   let p15:=fun hu=>k277 hu a4
   let p16:=fun hu=>k290 hu p2
   let p17:=nn (fun hu=>k344 p9 hu p6 p3)
   let p18:=fun hu=>k81 p17 hu
   let p19:=nn (fun hu=>k43 p16 p18 hu)
   let p20:=fun hu=>k272 hu p19
   k38 p14 p15 p20
  have k370:c 27 = 0 → c 43 ≠ 2 → c 37 ≠ 2 → c 47 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k96 hu a3
   let p1:=nn (fun hu=>k369 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k88 hu p1
   let p3:=nn (fun hu=>k4 hu p0 p2)
   let p4:=fun hu=>k89 p3 hu
   let p5:=fun hu=>k279 a0 hu
   let p6:=fun hu=>k366 hu p5 a2 p0
   let p7:=nn (fun hu=>k21 p4 hu p6)
   let p8:=fun hu=>k136 hu p7
   let p9:=nn (fun hu=>k11 hu p8 a4)
   let p10:=fun hu=>k138 p9 hu
   let p11:=nn (fun hu=>k60 p10 hu a1)
   let p12:=fun hu=>k84 hu p11
   let p13:=fun hu=>k277 hu a3
   let p14:=fun hu=>k180 p1 hu
   let p15:=nn (fun hu=>k38 hu p13 p14)
   let p16:=fun hu=>k270 p15 hu
   let p17:=fun hu=>k92 p3 hu
   let p18:=nn (fun hu=>k53 p17 hu a2)
   let p19:=fun hu=>k291 hu p18
   let p20:=nn (fun hu=>k43 p16 p19 hu)
   let p21:=fun hu=>k82 hu p20
   let p22:=nn (fun hu=>k3 hu p12 p21)
   let p23:=fun hu=>k77 p22 hu
   let p24:=fun hu=>k214 hu a3
   let p25:=fun hu=>k246 hu a0
   let p26:=fun hu=>k250 hu p11
   let p27:=nn (fun hu=>k32 p25 p26 hu)
   let p28:=fun hu=>k207 hu p27
   k25 p23 p24 p28
  have k371:c 2 = 0 → c 31 ≠ 2 → c 23 ≠ 2 → c 43 ≠ 2 → c 37 ≠ 2 → c 47 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k86 a0 hu
   let p1:=fun hu=>k92 a0 hu
   let p2:=nn (fun hu=>k53 p1 hu a4)
   let p3:=fun hu=>k297 hu p2
   let p4:=nn (fun hu=>k46 hu p3 a1)
   let p5:=fun hu=>k273 hu p4
   let p6:=fun hu=>k277 hu a5
   let p7:=nn (fun hu=>k38 p5 p6 hu)
   let p8:=fun hu=>k180 hu p7
   let p9:=nn (fun hu=>k20 p0 hu p8)
   let p10:=fun hu=>k133 hu p9
   let p11:=nn (fun hu=>k11 hu p10 a6)
   let p12:=fun hu=>k138 p11 hu
   let p13:=nn (fun hu=>k60 p12 hu a3)
   let p14:=fun hu=>k250 hu p13
   let p15:=nn (fun hu=>k32 hu p14 a2)
   let p16:=fun hu=>k205 hu p15
   let p17:=fun hu=>k214 hu a5
   let p18:=fun hu=>k291 hu p2
   let p19:=fun hu=>k272 p7 hu
   let p20:=nn (fun hu=>k43 hu p18 p19)
   let p21:=fun hu=>k80 hu p20
   let p22:=fun hu=>k84 hu p13
   let p23:=nn (fun hu=>k3 p21 p22 hu)
   let p24:=fun hu=>k79 p23 hu
   k25 p16 p17 p24
  have k372:c 37 = 1 → c 13 ≠ 2 → c 2 ≠ 0 → c 31 ≠ 2 → c 24 ≠ 2 → c 23 ≠ 2 → c 27 ≠ 0 → c 43 ≠ 2 → c 37 ≠ 2 → c 26 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k297 hu a0
   let p1:=nn (fun hu=>k46 hu p0 a3)
   let p2:=fun hu=>k273 hu p1
   let p3:=nn (fun hu=>k38 p2 a9 hu)
   let p4:=fun hu=>k291 hu a0
   let p5:=nn (fun hu=>k347 p3 p4 p0 a7 a2 a8 hu a10)
   let p6:=fun hu=>k205 p5 hu
   let p7:=fun hu=>k340 hu p0 a4 a6
   let p8:=nn (fun hu=>k21 p7 hu a1)
   let p9:=fun hu=>k136 hu p8
   let p10:=nn (fun hu=>k11 hu p9 a10)
   let p11:=fun hu=>k138 p10 hu
   let p12:=nn (fun hu=>k60 p11 hu a7)
   let p13:=fun hu=>k250 hu p12
   k32 p6 p13 a5
  have k373:c 37 ≠ 2 → c 27 ≠ 1 → c 47 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k367 hu a0 a1 a2 a3
   let p1:=fun hu=>k370 hu p0 a0 a2 a3
   let p2:=nn (fun hu=>k40 p1 a1 hu)
   let p3:=fun hu=>k281 p2 hu
   let p4:=fun hu=>k248 hu p2
   let p5:=fun hu=>k371 hu p3 p4 p0 a0 a2 a3
   let p6:=fun hu=>k96 hu a2
   let p7:=nn (fun hu=>k4 p5 p6 hu)
   let p8:=fun hu=>k91 p7 hu
   let p9:=fun hu=>k254 hu p2
   let p10:=fun hu=>k277 hu a2
   let p11:=fun hu=>k372 hu p8 p5 p3 p9 p4 p1 p0 a0 p10 a3
   let p12:=nn (fun hu=>k53 hu p11 a0)
   let p13:=fun hu=>k290 hu p12
   let p14:=fun hu=>k296 hu p12
   let p15:=nn (fun hu=>k46 p14 hu p3)
   let p16:=fun hu=>k188 hu p15
   let p17:=nn (fun hu=>k21 hu p16 p8)
   let p18:=fun hu=>k135 hu p17
   let p19:=nn (fun hu=>k11 p18 hu a3)
   let p20:=fun hu=>k139 p19 hu
   let p21:=nn (fun hu=>k60 hu p20 p0)
   let p22:=fun hu=>k210 hu p12
   let p23:=nn (fun hu=>k344 p21 hu p4 p22)
   let p24:=fun hu=>k81 p23 hu
   let p25:=fun hu=>k133 p19 hu
   let p26:=fun hu=>k88 p7 hu
   let p27:=nn (fun hu=>k20 hu p25 p26)
   let p28:=fun hu=>k178 p27 hu
   let p29:=nn (fun hu=>k38 p28 p10 hu)
   let p30:=fun hu=>k272 p29 hu
   k43 p13 p24 p30
  have k374:c 43 = 1 → c 23 ≠ 0 → c 13 ≠ 0 → c 31 ≠ 2 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k250 hu a0
   let p1:=nn (fun hu=>k32 a1 p0 hu)
   let p2:=fun hu=>k248 p1 hu
   let p3:=nn (fun hu=>k40 hu a4 p2)
   let p4:=fun hu=>k279 p3 hu
   let p5:=nn (fun hu=>k46 p4 hu a3)
   let p6:=fun hu=>k188 hu p5
   let p7:=fun hu=>k252 hu p3
   let p8:=fun hu=>k256 hu a0
   let p9:=nn (fun hu=>k33 p7 p8 hu)
   let p10:=fun hu=>k186 hu p9
   k21 a2 p6 p10
  have k375:c 43 = 0 → c 12 ≠ 0 → c 29 ≠ 2 → c 26 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k138 hu a0
   let p1:=nn (fun hu=>k11 p0 hu a4)
   let p2:=fun hu=>k133 p1 hu
   let p3:=nn (fun hu=>k20 a1 p2 hu)
   let p4:=fun hu=>k180 p3 hu
   let p5:=nn (fun hu=>k38 hu a3 p4)
   let p6:=fun hu=>k270 p5 hu
   let p7:=fun hu=>k305 hu a0
   let p8:=fun hu=>k183 p3 hu
   let p9:=nn (fun hu=>k52 p7 hu p8)
   let p10:=fun hu=>k288 hu p9
   k43 p6 p10 a2
  have k376:c 27 ≠ 1 → c 47 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k96 hu a1
   let p1:=nn (fun hu=>k373 hu a0 a1 a2)
   let p2:=fun hu=>k94 hu p1
   let p3:=nn (fun hu=>k4 hu p0 p2)
   let p4:=fun hu=>k86 p3 hu
   let p5:=fun hu=>k214 hu a1
   let p6:=fun hu=>k212 hu p1
   let p7:=nn (fun hu=>k25 hu p5 p6)
   let p8:=fun hu=>k77 hu p7
   let p9:=fun hu=>k292 hu p1
   let p10:=fun hu=>k277 hu a1
   let p11:=fun hu=>k375 hu p4 p9 p10 a2
   let p12:=fun hu=>k205 p7 hu
   let p13:=fun hu=>k89 p3 hu
   let p14:=fun hu=>k298 hu p1
   let p15:=fun hu=>k374 hu p12 p13 p14 a0
   let p16:=nn (fun hu=>k60 p11 p15 hu)
   let p17:=fun hu=>k85 hu p16
   let p18:=nn (fun hu=>k3 p8 hu p17)
   let p19:=fun hu=>k81 p18 hu
   let p20:=nn (fun hu=>k43 hu p19 p9)
   let p21:=fun hu=>k287 p20 hu
   let p22:=fun hu=>k307 hu p16
   let p23:=nn (fun hu=>k52 p21 hu p22)
   let p24:=fun hu=>k182 hu p23
   let p25:=fun hu=>k270 hu p20
   let p26:=nn (fun hu=>k38 p25 p10 hu)
   let p27:=fun hu=>k180 hu p26
   k20 p4 p24 p27
  have k377:c 47 = 1 → c 9 ≠ 2 → c 32 ≠ 0 → c 4 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k157 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a1)
   let p2:=fun hu=>k109 hu p1
   let p3:=nn (fun hu=>k7 p2 a3 hu)
   let p4:=nn (fun hu=>k376 hu a0 a4)
   let p5:=fun hu=>k283 p4 hu
   let p6:=nn (fun hu=>k48 a2 p5 hu)
   k117 p3 p6
  have k378:c 38 = 0 → c 40 ≠ 1 → c 49 = 1 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k299 hu a0
   let p1:=fun hu=>k322 hu a3
   let p2:=fun hu=>k338 hu a2 p1 a4
   let p3:=fun hu=>k176 hu a2
   let p4:=fun hu=>k119 hu a2
   let p5:=fun hu=>k107 hu a2
   let p6:=fun hu=>k141 hu a4
   let p7:=fun hu=>k360 hu a0 p2 p3 p4 p5 a3 p6
   let p8:=fun hu=>k161 hu a0
   let p9:=fun hu=>k312 hu a4
   let p10:=fun hu=>k337 hu p8 a1 p9
   let p11:=nn (fun hu=>k34 hu p7 p10)
   let p12:=fun hu=>k267 p11 hu
   let p13:=nn (fun hu=>k61 p12 hu p1)
   let p14:=fun hu=>k244 hu p13
   let p15:=fun hu=>k232 hu a3
   let p16:=fun hu=>k361 hu p14 p15
   let p17:=nn (fun hu=>k49 p0 hu p16)
   let p18:=fun hu=>k286 hu p17
   let p19:=fun hu=>k151 hu a0
   let p20:=fun hu=>k327 hu
   let p21:=nn (fun hu=>k13 p19 p20 hu)
   let p22:=fun hu=>k150 p21 hu
   let p23:=nn (fun hu=>k42 hu p18 p22)
   let p24:=fun hu=>k224 hu p23
   let p25:=fun hu=>k326 hu
   let p26:=fun hu=>k146 hu p17
   let p27:=nn (fun hu=>k12 p25 p26 hu)
   let p28:=fun hu=>k143 p27 hu
   let p29:=nn (fun hu=>k27 p24 hu p28)
   let p30:=fun hu=>k227 p29 hu
   let p31:=fun hu=>k199 hu p23
   let p32:=fun hu=>k328 hu
   let p33:=nn (fun hu=>k24 p31 p32 hu)
   let p34:=fun hu=>k203 p33 hu
   let p35:=nn (fun hu=>k62 hu p30 p34)
   let p36:=fun hu=>k129 hu p35
   let p37:=fun hu=>k330 hu
   let p38:=fun hu=>k222 p29 hu
   let p39:=nn (fun hu=>k29 p37 p38 hu)
   let p40:=fun hu=>k128 hu p39
   let p41:=nn (fun hu=>k9 p36 hu p40)
   let p42:=fun hu=>k122 p41 hu
   let p43:=fun hu=>k101 hu p35
   let p44:=nn (fun hu=>k5 p43 p5 hu)
   let p45:=fun hu=>k100 p44 hu
   let p46:=nn (fun hu=>k14 hu p42 p45)
   let p47:=fun hu=>k261 p11 hu
   let p48:=fun hu=>k377 hu p45 p47 p4 p6
   let p49:=nn (fun hu=>k63 hu p48 p2)
   k156 p46 p49
  have k379:c 38 = 2 → c 10 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k152 hu a0
   let p2:=nn (fun hu=>k13 hu p0 p1)
   let p3:=fun hu=>k153 p2 hu
   let p4:=fun hu=>k163 hu a0
   let p5:=nn (fun hu=>k17 a1 hu p4)
   let p6:=fun hu=>k165 p5 hu
   k56 p3 p6 a2
  have k380:c 25 = 0 → c 38 ≠ 0 → c 50 = 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k159 hu a0
   let p1:=fun hu=>k379 hu p0 a3
   let p2:=nn (fun hu=>k55 a1 hu p1)
   let p3:=fun hu=>k300 hu p2
   let p4:=fun hu=>k267 a0 hu
   let p5:=fun hu=>k322 hu a2
   let p6:=nn (fun hu=>k61 p4 hu p5)
   let p7:=fun hu=>k244 hu p6
   let p8:=fun hu=>k232 hu a2
   let p9:=fun hu=>k361 hu p7 p8
   let p10:=nn (fun hu=>k49 hu p3 p9)
   let p11:=fun hu=>k240 hu p10
   let p12:=fun hu=>k71 hu a0
   let p13:=fun hu=>k75 hu p2
   let p14:=nn (fun hu=>k2 p12 p13 hu)
   let p15:=fun hu=>k70 p14 hu
   k31 p11 p7 p15
  have k381:c 47 = 0 → c 25 ≠ 0 → c 14 ≠ 1 → c 4 ≠ 1 → c 30 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k22 p0 a2 hu)
   let p2:=fun hu=>k192 p1 hu
   let p3:=nn (fun hu=>k34 a1 hu p2)
   let p4:=fun hu=>k259 p3 hu
   let p5:=nn (fun hu=>k44 hu p4 a4)
   let p6:=fun hu=>k112 hu p5
   let p7:=fun hu=>k359 a0 hu a5
   let p8:=fun hu=>k262 p3 hu
   let p9:=nn (fun hu=>k48 p7 p8 hu)
   let p10:=fun hu=>k117 hu p9
   k7 p6 a3 p10
  have k382:c 32 ≠ 0 → c 47 = 1 → c 25 ≠ 0 → c 4 ≠ 1 → c 30 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k376 hu a1 a5)
   let p1:=fun hu=>k283 p0 hu
   let p2:=nn (fun hu=>k48 a0 p1 hu)
   let p3:=fun hu=>k263 hu p2
   let p4:=nn (fun hu=>k34 a2 hu p3)
   let p5:=nn (fun hu=>k377 a1 hu a0 a3 a5)
   let p6:=fun hu=>k111 hu p5
   let p7:=nn (fun hu=>k7 hu a3 p6)
   let p8:=fun hu=>k112 p7 hu
   let p9:=nn (fun hu=>k44 p8 hu a4)
   k259 p4 p9
  have k383:c 5 ≠ 1 → c 21 ≠ 1 → c 5 ≠ 0 → c 9 ≠ 2 → c 32 = 0 → c 47 ≠ 2 → c 11 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k330 hu
   let p1:=nn (fun hu=>k9 a2 a0 hu)
   let p2:=fun hu=>k128 p1 hu
   let p3:=nn (fun hu=>k29 p0 hu p2)
   let p4:=fun hu=>k350 hu a0 a4 a3 a1 a5 a6 a7
   let p5:=fun hu=>k334 hu
   let p6:=nn (fun hu=>k58 p4 hu p5)
   k234 p3 p6
  have k384:c 46 = 0 → c 38 ≠ 0 → c 11 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k339 a0 hu a2)
   let p1:=fun hu=>k225 p0 hu
   let p2:=fun hu=>k202 hu a0
   let p3:=fun hu=>k328 hu
   let p4:=nn (fun hu=>k24 p2 p3 hu)
   let p5:=fun hu=>k200 p4 hu
   let p6:=nn (fun hu=>k42 hu p1 p5)
   let p7:=fun hu=>k285 p6 hu
   let p8:=fun hu=>k326 hu
   let p9:=fun hu=>k142 hu p0
   let p10:=nn (fun hu=>k12 p8 p9 hu)
   let p11:=fun hu=>k147 p10 hu
   let p12:=nn (fun hu=>k49 p7 hu p11)
   let p13:=fun hu=>k300 p12 hu
   let p14:=fun hu=>k149 hu p6
   let p15:=fun hu=>k327 hu
   let p16:=nn (fun hu=>k13 p14 p15 hu)
   let p17:=fun hu=>k152 p16 hu
   k55 a1 p13 p17
  have k385:c 42 = 1 → c 49 = 1 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k170 hu a0
   let p1:=fun hu=>k314 hu a0
   let p2:=fun hu=>k378 hu p1 a1 a2 a3
   let p3:=fun hu=>k312 hu a3
   let p4:=fun hu=>k380 hu p2 a2 p3
   let p5:=fun hu=>k194 hu a0
   let p6:=fun hu=>k119 hu a1
   let p7:=fun hu=>k295 hu a2
   let p8:=fun hu=>k141 hu a3
   let p9:=fun hu=>k381 hu p4 p5 p6 p7 p8
   let p10:=fun hu=>k322 hu a2
   let p11:=fun hu=>k338 hu a1 p10 a3
   let p12:=nn (fun hu=>k63 p9 hu p11)
   let p13:=fun hu=>k157 hu p12
   let p14:=nn (fun hu=>k382 hu p12 p4 p6 p7 p8)
   let p15:=fun hu=>k115 hu p14
   let p16:=nn (fun hu=>k7 p15 p6 hu)
   let p17:=fun hu=>k111 p16 hu
   let p18:=nn (fun hu=>k14 hu p13 p17)
   let p19:=fun hu=>k121 hu p18
   let p20:=fun hu=>k384 hu p2 p0
   let p21:=fun hu=>k98 hu p18
   let p22:=fun hu=>k107 hu a1
   let p23:=nn (fun hu=>k5 p21 p22 hu)
   let p24:=fun hu=>k103 p23 hu
   let p25:=nn (fun hu=>k62 p20 hu p24)
   let p26:=fun hu=>k130 hu p25
   let p27:=nn (fun hu=>k9 p19 p26 hu)
   let p28:=fun hu=>k126 p27 hu
   let p29:=nn (fun hu=>k18 hu p0 p28)
   let p30:=nn (fun hu=>k383 p26 hu p19 p17 p14 p11 p0 p8)
   let p31:=fun hu=>k239 p30 hu
   let p32:=fun hu=>k334 hu
   let p33:=nn (fun hu=>k58 hu p31 p32)
   k167 p29 p33
  have k386:c 25 = 1 → c 25 ≠ 0 → c 9 ≠ 0 → c 47 ≠ 2 → c 4 ≠ 1 → c 30 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=nn (fun hu=>k44 hu p0 a5)
   let p2:=fun hu=>k112 hu p1
   let p3:=nn (fun hu=>k7 p2 a4 hu)
   let p4:=fun hu=>k191 hu a0
   let p5:=fun hu=>k381 hu a1 p4 a4 a5 a6
   let p6:=nn (fun hu=>k63 p5 hu a3)
   let p7:=fun hu=>k157 hu p6
   let p8:=nn (fun hu=>k14 a2 p7 hu)
   k111 p3 p8
  have k387:c 38 ≠ 0 → c 9 ≠ 0 → c 49 = 1 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k385 hu a2 a3 a4
   let p1:=fun hu=>k318 hu a4
   let p2:=nn (fun hu=>k59 hu p0 p1)
   let p3:=fun hu=>k313 hu p2
   let p4:=fun hu=>k312 hu a4
   let p5:=fun hu=>k380 hu a0 a3 p4
   let p6:=fun hu=>k322 hu a3
   let p7:=fun hu=>k338 hu a2 p6 a4
   let p8:=fun hu=>k119 hu a2
   let p9:=fun hu=>k295 hu a3
   let p10:=fun hu=>k141 hu a4
   let p11:=fun hu=>k386 hu p5 a1 p7 p8 p9 p10
   let p12:=nn (fun hu=>k34 p5 p11 hu)
   let p13:=fun hu=>k266 p12 hu
   let p14:=nn (fun hu=>k57 p3 hu p13)
   let p15:=fun hu=>k309 hu p14
   let p16:=nn (fun hu=>k56 hu p15 p4)
   let p17:=fun hu=>k164 hu p16
   let p18:=fun hu=>k160 hu p12
   let p19:=nn (fun hu=>k17 p17 hu p18)
   let p20:=fun hu=>k379 hu p17 p4
   let p21:=nn (fun hu=>k55 a0 hu p20)
   k162 p19 p21
  have k388:c 33 = 1 → c 28 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k286 hu a0
   let p1:=nn (fun hu=>k42 hu p0 a1)
   let p2:=fun hu=>k224 hu p1
   let p3:=fun hu=>k326 hu
   let p4:=fun hu=>k146 hu a0
   let p5:=nn (fun hu=>k12 p3 p4 hu)
   let p6:=fun hu=>k143 p5 hu
   k27 p2 a2 p6
  have k389:c 46 = 1 → c 49 = 1 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k130 hu a0
   let p1:=fun hu=>k385 hu a1 a2 a3
   let p2:=fun hu=>k318 hu a3
   let p3:=nn (fun hu=>k59 hu p1 p2)
   let p4:=fun hu=>k169 hu p3
   let p5:=fun hu=>k176 hu a1
   let p6:=nn (fun hu=>k18 p4 p5 hu)
   let p7:=fun hu=>k126 hu p6
   let p8:=nn (fun hu=>k9 hu p0 p7)
   let p9:=fun hu=>k121 p8 hu
   let p10:=nn (fun hu=>k387 hu p9 a1 a2 a3)
   let p11:=fun hu=>k299 hu p10
   let p12:=fun hu=>k151 hu p10
   let p13:=fun hu=>k327 hu
   let p14:=nn (fun hu=>k13 p12 p13 hu)
   let p15:=fun hu=>k150 p14 hu
   let p16:=fun hu=>k227 hu a0
   let p17:=fun hu=>k388 hu p15 p16
   let p18:=nn (fun hu=>k49 p11 p17 hu)
   let p19:=fun hu=>k232 hu a2
   let p20:=nn (fun hu=>k361 p18 hu p19)
   let p21:=fun hu=>k244 p20 hu
   let p22:=fun hu=>k322 hu a2
   let p23:=nn (fun hu=>k61 hu p21 p22)
   let p24:=fun hu=>k267 hu p23
   let p25:=fun hu=>k338 hu a1 p22 a3
   let p26:=fun hu=>k119 hu a1
   let p27:=fun hu=>k102 hu a0
   let p28:=fun hu=>k141 hu a3
   let p29:=fun hu=>k360 hu p10 p25 p5 p26 p27 a2 p28
   let p30:=fun hu=>k74 hu p10
   let p31:=fun hu=>k69 hu p20
   let p32:=nn (fun hu=>k2 p30 p31 hu)
   let p33:=fun hu=>k73 p32 hu
   k34 p24 p29 p33
  have k390:c 33 = 2 → c 49 = 1 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 hu a1
   let p1:=fun hu=>k326 hu
   let p2:=fun hu=>k147 hu a0
   let p3:=nn (fun hu=>k12 p1 hu p2)
   let p4:=fun hu=>k142 p3 hu
   let p5:=fun hu=>k176 hu a1
   let p6:=fun hu=>k339 hu p4 p5
   let p7:=fun hu=>k389 hu a1 a2 a3
   let p8:=nn (fun hu=>k62 p6 p7 hu)
   let p9:=fun hu=>k103 hu p8
   let p10:=nn (fun hu=>k5 hu p0 p9)
   let p11:=fun hu=>k98 p10 hu
   let p12:=nn (fun hu=>k387 hu p11 a1 a2 a3)
   let p13:=fun hu=>k74 hu p12
   let p14:=fun hu=>k232 hu a2
   let p15:=nn (fun hu=>k361 a0 hu p14)
   let p16:=fun hu=>k69 hu p15
   let p17:=fun hu=>k244 p15 hu
   let p18:=fun hu=>k322 hu a2
   let p19:=nn (fun hu=>k61 hu p17 p18)
   let p20:=fun hu=>k267 hu p19
   let p21:=fun hu=>k338 hu a1 p18 a3
   let p22:=fun hu=>k119 hu a1
   let p23:=fun hu=>k295 hu a2
   let p24:=fun hu=>k141 hu a3
   let p25:=fun hu=>k386 hu p20 p11 p21 p22 p23 p24
   let p26:=nn (fun hu=>k34 p20 p25 hu)
   let p27:=fun hu=>k73 hu p26
   k2 p13 p16 p27
  have k391:c 18 ≠ 1 → c 49 = 1 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 hu a1
   let p1:=fun hu=>k176 hu a1
   let p2:=fun hu=>k339 hu a0 p1
   let p3:=fun hu=>k389 hu a1 a2 a3
   let p4:=nn (fun hu=>k62 p2 p3 hu)
   let p5:=fun hu=>k103 hu p4
   let p6:=nn (fun hu=>k5 hu p0 p5)
   let p7:=fun hu=>k98 p6 hu
   let p8:=nn (fun hu=>k387 hu p7 a1 a2 a3)
   let p9:=fun hu=>k299 hu p8
   let p10:=fun hu=>k390 hu a1 a2 a3
   let p11:=nn (fun hu=>k49 p9 hu p10)
   let p12:=fun hu=>k151 hu p8
   let p13:=fun hu=>k327 hu
   let p14:=nn (fun hu=>k13 p12 p13 hu)
   let p15:=fun hu=>k150 p14 hu
   k388 p11 p15 a0
  have k392:c 38 = 0 → c 28 ≠ 1 → c 46 ≠ 1 → c 5 ≠ 2 → c 14 ≠ 0 → c 47 ≠ 2 → c 11 ≠ 1 → c 4 ≠ 1 → c 3 ≠ 1 → c 50 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k151 hu a0
   let p1:=fun hu=>k327 hu
   let p2:=nn (fun hu=>k13 p0 p1 hu)
   let p3:=fun hu=>k150 p2 hu
   let p4:=nn (fun hu=>k42 hu a1 p3)
   let p5:=fun hu=>k199 hu p4
   let p6:=fun hu=>k328 hu
   let p7:=nn (fun hu=>k24 p5 p6 hu)
   let p8:=fun hu=>k203 p7 hu
   let p9:=nn (fun hu=>k62 hu a2 p8)
   let p10:=fun hu=>k129 hu p9
   let p11:=nn (fun hu=>k9 p10 hu a3)
   let p12:=fun hu=>k122 p11 hu
   let p13:=fun hu=>k101 hu p9
   let p14:=nn (fun hu=>k5 p13 a8 hu)
   let p15:=fun hu=>k100 p14 hu
   let p16:=nn (fun hu=>k14 hu p12 p15)
   let p17:=fun hu=>k156 p16 hu
   let p18:=nn (fun hu=>k63 p17 hu a5)
   let p19:=nn (fun hu=>k377 p18 p15 hu a7 a10)
   let p20:=fun hu=>k261 hu p19
   let p21:=fun hu=>k360 hu a0 a5 a6 a7 a8 a9 a10
   let p22:=fun hu=>k197 hu p18
   let p23:=nn (fun hu=>k22 a4 p22 hu)
   let p24:=fun hu=>k192 p23 hu
   k34 p20 p21 p24
  have k393:c 49 = 1 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k391 hu a0 a1 a2)
   let p1:=fun hu=>k225 p0 hu
   let p2:=fun hu=>k389 hu a0 a1 a2
   let p3:=fun hu=>k385 hu a0 a1 a2
   let p4:=fun hu=>k318 hu a2
   let p5:=nn (fun hu=>k59 hu p3 p4)
   let p6:=fun hu=>k169 hu p5
   let p7:=fun hu=>k176 hu a0
   let p8:=nn (fun hu=>k18 p6 p7 hu)
   let p9:=fun hu=>k126 hu p8
   let p10:=fun hu=>k193 hu p5
   let p11:=fun hu=>k322 hu a1
   let p12:=fun hu=>k338 hu a0 p11 a2
   let p13:=fun hu=>k119 hu a0
   let p14:=fun hu=>k107 hu a0
   let p15:=fun hu=>k141 hu a2
   let p16:=fun hu=>k392 hu p1 p2 p9 p10 p12 p7 p13 p14 a1 p15
   let p17:=nn (fun hu=>k387 p16 hu a0 a1 a2)
   let p18:=fun hu=>k98 hu p17
   let p19:=fun hu=>k384 hu p16 p7
   let p20:=nn (fun hu=>k62 p19 p2 hu)
   let p21:=fun hu=>k103 hu p20
   k5 p18 p14 p21
  have k394:c 46 = 2 → c 3 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k203 hu a0
   let p2:=nn (fun hu=>k24 hu p0 p1)
   let p3:=fun hu=>k204 p2 hu
   let p4:=fun hu=>k103 hu a0
   let p5:=nn (fun hu=>k5 a1 hu p4)
   let p6:=fun hu=>k105 p5 hu
   let p7:=fun hu=>k335 hu
   k64 p3 p6 p7
  have k395:c 25 = 1 → c 0 ≠ 0 → c 22 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k61 hu p0 a3)
   let p2:=fun hu=>k243 hu p1
   let p3:=fun hu=>k72 hu a0
   let p4:=nn (fun hu=>k2 a1 p3 hu)
   let p5:=fun hu=>k70 p4 hu
   k31 p2 a2 p5
  have k396:c 25 = 2 → c 14 ≠ 1 → c 10 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k192 hu a0
   let p1:=nn (fun hu=>k22 hu a1 p0)
   let p2:=fun hu=>k193 p1 hu
   let p3:=fun hu=>k312 hu a3
   let p4:=nn (fun hu=>k337 a0 a2 hu p3)
   let p5:=fun hu=>k314 p4 hu
   let p6:=fun hu=>k318 hu a3
   k59 p2 p5 p6
  have k397:c 9 = 0 → c 25 ≠ 1 → c 10 ≠ 0 → c 47 ≠ 2 → c 30 ≠ 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=nn (fun hu=>k63 p0 hu a3)
   let p2:=fun hu=>k16 a0 hu
   let p3:=fun hu=>k197 hu p1
   let p4:=fun hu=>k396 hu p3 a2 a5
   let p5:=nn (fun hu=>k34 hu a1 p4)
   let p6:=fun hu=>k261 p5 hu
   let p7:=fun hu=>k141 hu a5
   let p8:=nn (fun hu=>k377 p1 p2 p6 hu p7)
   let p9:=fun hu=>k258 p5 hu
   let p10:=nn (fun hu=>k44 p9 hu a4)
   k113 p8 p10
  have k398:c 18 = 1 → c 9 ≠ 1 → c 46 = 0 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k393 hu a3 a4
   let p1:=fun hu=>k325 hu a3
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k129 hu a2
   let p5:=fun hu=>k330 hu
   let p6:=fun hu=>k222 a0 hu
   let p7:=nn (fun hu=>k29 p5 p6 hu)
   let p8:=fun hu=>k128 hu p7
   let p9:=nn (fun hu=>k9 p4 hu p8)
   let p10:=fun hu=>k125 p9 hu
   let p11:=nn (fun hu=>k384 a2 hu p10)
   let p12:=fun hu=>k74 hu p11
   let p13:=fun hu=>k225 a0 hu
   let p14:=fun hu=>k202 hu a2
   let p15:=fun hu=>k328 hu
   let p16:=nn (fun hu=>k24 p14 p15 hu)
   let p17:=fun hu=>k200 p16 hu
   let p18:=nn (fun hu=>k42 hu p13 p17)
   let p19:=fun hu=>k285 p18 hu
   let p20:=fun hu=>k326 hu
   let p21:=fun hu=>k142 hu a0
   let p22:=nn (fun hu=>k12 p20 p21 hu)
   let p23:=fun hu=>k147 p22 hu
   let p24:=nn (fun hu=>k49 p19 hu p23)
   let p25:=fun hu=>k241 hu p24
   let p26:=fun hu=>k322 hu a3
   let p27:=fun hu=>k395 hu p12 p25 p26
   let p28:=fun hu=>k161 hu p11
   let p29:=fun hu=>k175 hu p2
   let p30:=nn (fun hu=>k18 p29 p10 hu)
   let p31:=fun hu=>k174 p30 hu
   let p32:=fun hu=>k295 hu a3
   let p33:=fun hu=>k397 hu p27 p28 p31 p32 a4
   let p34:=nn (fun hu=>k14 p33 a1 hu)
   let p35:=fun hu=>k111 hu p34
   let p36:=nn (fun hu=>k7 p3 hu p35)
   let p37:=fun hu=>k116 p36 hu
   let p38:=fun hu=>k113 p36 hu
   let p39:=nn (fun hu=>k44 hu p38 p32)
   let p40:=fun hu=>k258 hu p39
   let p41:=nn (fun hu=>k34 p40 p27 hu)
   let p42:=fun hu=>k263 p41 hu
   let p43:=nn (fun hu=>k48 hu p37 p42)
   let p44:=fun hu=>k141 hu a4
   let p45:=fun hu=>k359 hu p43 p44
   let p46:=nn (fun hu=>k396 p41 hu p28 a4)
   let p47:=fun hu=>k197 p46 hu
   k63 p45 p47 p31
  have k399:c 38 = 0 → c 25 ≠ 1 → c 33 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu a0
   let p1:=nn (fun hu=>k49 p0 a2 hu)
   let p2:=fun hu=>k232 hu a3
   let p3:=nn (fun hu=>k361 p1 hu p2)
   let p4:=fun hu=>k244 p3 hu
   let p5:=fun hu=>k322 hu a3
   let p6:=nn (fun hu=>k61 hu p4 p5)
   let p7:=fun hu=>k267 hu p6
   let p8:=fun hu=>k74 hu a0
   let p9:=fun hu=>k69 hu p3
   let p10:=nn (fun hu=>k2 p8 p9 hu)
   let p11:=fun hu=>k73 p10 hu
   k34 p7 a1 p11
  have k400:c 9 ≠ 1 → c 46 = 0 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k339 a1 p0 hu)
   let p2:=fun hu=>k170 p1 hu
   let p3:=fun hu=>k318 hu a3
   let p4:=nn (fun hu=>k59 hu p2 p3)
   let p5:=fun hu=>k313 hu p4
   let p6:=fun hu=>k193 hu p4
   let p7:=fun hu=>k129 hu a1
   let p8:=fun hu=>k125 hu p1
   let p9:=nn (fun hu=>k9 p7 p8 hu)
   let p10:=fun hu=>k123 p9 hu
   let p11:=nn (fun hu=>k14 hu a0 p10)
   let p12:=fun hu=>k156 p11 hu
   let p13:=fun hu=>k173 p1 hu
   let p14:=nn (fun hu=>k63 p12 p13 hu)
   let p15:=fun hu=>k198 hu p14
   let p16:=nn (fun hu=>k22 p6 hu p15)
   let p17:=fun hu=>k191 p16 hu
   let p18:=fun hu=>k202 hu a1
   let p19:=fun hu=>k328 hu
   let p20:=nn (fun hu=>k24 p18 p19 hu)
   let p21:=fun hu=>k200 p20 hu
   let p22:=fun hu=>k388 hu p21 p0
   let p23:=fun hu=>k399 hu p17 p22 a2
   let p24:=fun hu=>k312 hu a3
   let p25:=fun hu=>k380 hu p23 a2 p24
   let p26:=nn (fun hu=>k34 p25 p17 hu)
   let p27:=fun hu=>k266 p26 hu
   let p28:=nn (fun hu=>k57 p5 hu p27)
   let p29:=fun hu=>k309 hu p28
   let p30:=nn (fun hu=>k56 hu p29 p24)
   let p31:=fun hu=>k164 hu p30
   let p32:=fun hu=>k160 hu p26
   let p33:=nn (fun hu=>k17 p31 hu p32)
   let p34:=fun hu=>k379 hu p31 p24
   let p35:=nn (fun hu=>k55 p23 hu p34)
   k162 p33 p35
  have k401:c 25 = 2 → c 38 ≠ 0 → c 40 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=nn (fun hu=>k57 a2 hu p0)
   let p2:=fun hu=>k309 hu p1
   let p3:=nn (fun hu=>k56 hu p2 a3)
   let p4:=fun hu=>k164 hu p3
   let p5:=fun hu=>k160 hu a0
   let p6:=nn (fun hu=>k17 p4 hu p5)
   let p7:=fun hu=>k379 hu p4 a3
   let p8:=nn (fun hu=>k55 a1 hu p7)
   k162 p6 p8
  have k402:c 38 ≠ 0 → c 46 = 0 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k384 a1 a0 hu)
   let p1:=fun hu=>k170 p0 hu
   let p2:=fun hu=>k318 hu a3
   let p3:=nn (fun hu=>k59 hu p1 p2)
   let p4:=fun hu=>k193 hu p3
   let p5:=fun hu=>k312 hu a3
   let p6:=fun hu=>k380 hu a0 a2 p5
   let p7:=fun hu=>k313 hu p3
   let p8:=fun hu=>k401 hu a0 p7 p5
   let p9:=nn (fun hu=>k34 p6 hu p8)
   let p10:=fun hu=>k191 hu p9
   let p11:=nn (fun hu=>k22 p4 p10 hu)
   let p12:=nn (fun hu=>k400 hu a1 a2 a3)
   let p13:=fun hu=>k15 hu p12
   let p14:=fun hu=>k110 hu p12
   let p15:=fun hu=>k295 hu a2
   let p16:=fun hu=>k141 hu a3
   let p17:=nn (fun hu=>k386 p9 p6 p13 hu p14 p15 p16)
   k198 p11 p17
  have k403:c 46 = 0 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k393 hu a1 a2
   let p1:=fun hu=>k325 hu a1
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k175 hu p2
   let p4:=fun hu=>k129 hu a0
   let p5:=nn (fun hu=>k400 hu a0 a1 a2)
   let p6:=fun hu=>k122 hu p5
   let p7:=nn (fun hu=>k9 p4 p6 hu)
   let p8:=fun hu=>k126 p7 hu
   let p9:=nn (fun hu=>k18 p3 hu p8)
   let p10:=fun hu=>k170 p9 hu
   let p11:=fun hu=>k318 hu a2
   let p12:=nn (fun hu=>k59 hu p10 p11)
   let p13:=fun hu=>k193 hu p12
   let p14:=nn (fun hu=>k402 hu a0 a1 a2)
   let p15:=fun hu=>k202 hu a0
   let p16:=fun hu=>k328 hu
   let p17:=nn (fun hu=>k24 p15 p16 hu)
   let p18:=fun hu=>k200 p17 hu
   let p19:=fun hu=>k330 hu
   let p20:=fun hu=>k128 p7 hu
   let p21:=nn (fun hu=>k29 p19 hu p20)
   let p22:=fun hu=>k222 hu p21
   let p23:=fun hu=>k388 hu p18 p22
   let p24:=nn (fun hu=>k399 p14 hu p23 a1)
   let p25:=fun hu=>k191 hu p24
   let p26:=nn (fun hu=>k22 p13 p25 hu)
   let p27:=fun hu=>k35 hu p24
   let p28:=fun hu=>k15 hu p5
   let p29:=fun hu=>k110 hu p5
   let p30:=fun hu=>k295 hu a1
   let p31:=fun hu=>k141 hu a2
   let p32:=nn (fun hu=>k386 p24 p27 p28 hu p29 p30 p31)
   k198 p26 p32
  have k404:c 47 = 2 → c 14 ≠ 1 → c 11 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 hu a0
   let p1:=nn (fun hu=>k22 hu a1 p0)
   let p2:=fun hu=>k193 p1 hu
   let p3:=fun hu=>k174 hu a0
   let p4:=nn (fun hu=>k18 a2 hu p3)
   let p5:=fun hu=>k170 p4 hu
   k59 p2 p5 a3
  have k405:c 9 ≠ 0 → c 47 ≠ 2 → c 25 = 1 → c 9 ≠ 2 → c 30 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k35 hu a2
   let p1:=nn (fun hu=>k14 a0 hu a3)
   let p2:=fun hu=>k110 hu p1
   k386 a2 p0 a0 a1 p2 a4 a5
  have k406:c 25 = 1 → c 50 = 2 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k393 hu a1 a2
   let p1:=fun hu=>k325 hu a1
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k175 hu p2
   let p4:=fun hu=>k191 hu a0
   let p5:=fun hu=>k318 hu a2
   let p6:=fun hu=>k404 hu p4 p3 p5
   let p7:=fun hu=>k106 hu p2
   let p8:=fun hu=>k403 hu a1 a2
   let p9:=fun hu=>k394 hu p7
   let p10:=nn (fun hu=>k62 p8 hu p9)
   let p11:=fun hu=>k102 hu p10
   let p12:=nn (fun hu=>k5 p7 p11 hu)
   let p13:=fun hu=>k100 p12 hu
   let p14:=fun hu=>k295 hu a1
   let p15:=fun hu=>k141 hu a2
   let p16:=nn (fun hu=>k405 hu p6 a0 p13 p14 p15)
   let p17:=fun hu=>k156 p16 hu
   let p18:=nn (fun hu=>k63 p17 hu p6)
   let p19:=fun hu=>k173 hu p18
   let p20:=fun hu=>k121 hu p16
   let p21:=fun hu=>k130 hu p10
   let p22:=nn (fun hu=>k9 p20 p21 hu)
   let p23:=fun hu=>k126 p22 hu
   k18 p3 p19 p23
  have k407:c 9 = 0 → c 47 ≠ 2 → c 5 ≠ 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=nn (fun hu=>k63 p0 hu a1)
   let p2:=fun hu=>k173 hu p1
   let p3:=fun hu=>k121 hu a0
   let p4:=nn (fun hu=>k9 p3 a2 hu)
   let p5:=fun hu=>k126 p4 hu
   k18 a3 p2 p5
  have k408:c 38 = 0 → c 25 ≠ 1 → c 18 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k399 a0 a1 hu a3)
   let p1:=fun hu=>k151 hu a0
   let p2:=fun hu=>k327 hu
   let p3:=nn (fun hu=>k13 p1 p2 hu)
   let p4:=fun hu=>k150 p3 hu
   k388 p0 p4 a2
  have k409:c 50 = 2 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k406 hu a0 a1
   let p1:=fun hu=>k403 hu a0 a1
   let p2:=fun hu=>k393 hu a0 a1
   let p3:=fun hu=>k325 hu a0
   let p4:=nn (fun hu=>k65 hu p2 p3)
   let p5:=fun hu=>k106 hu p4
   let p6:=fun hu=>k394 hu p5
   let p7:=nn (fun hu=>k62 p1 hu p6)
   let p8:=fun hu=>k227 hu p7
   let p9:=fun hu=>k408 hu p0 p8 a0
   let p10:=fun hu=>k312 hu a1
   let p11:=fun hu=>k380 hu p9 a0 p10
   let p12:=nn (fun hu=>k34 p11 p0 hu)
   let p13:=nn (fun hu=>k401 p12 p9 hu p10)
   let p14:=fun hu=>k313 p13 hu
   let p15:=fun hu=>k318 hu a1
   let p16:=nn (fun hu=>k59 p14 hu p15)
   let p17:=fun hu=>k194 hu p16
   let p18:=fun hu=>k192 hu p12
   let p19:=nn (fun hu=>k22 hu p17 p18)
   let p20:=fun hu=>k196 p19 hu
   let p21:=fun hu=>k175 hu p4
   let p22:=fun hu=>k404 hu p17 p21 p15
   let p23:=fun hu=>k130 hu p7
   let p24:=fun hu=>k407 hu p22 p23 p21
   let p25:=fun hu=>k102 hu p7
   let p26:=nn (fun hu=>k5 p5 p25 hu)
   let p27:=fun hu=>k100 p26 hu
   let p28:=nn (fun hu=>k14 p24 hu p27)
   let p29:=fun hu=>k157 p28 hu
   k63 p20 p29 p22
  have k410:c 47 = 1 → c 9 ≠ 0 → c 11 ≠ 1 → c 32 ≠ 2 → c 46 = 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k102 hu a4
   let p1:=fun hu=>k157 hu a0
   let p2:=nn (fun hu=>k14 a1 p1 hu)
   let p3:=fun hu=>k100 hu p2
   let p4:=nn (fun hu=>k5 hu p0 p3)
   let p5:=fun hu=>k106 p4 hu
   let p6:=nn (fun hu=>k376 hu a0 a5)
   let p7:=fun hu=>k283 p6 hu
   let p8:=nn (fun hu=>k48 hu p7 a3)
   let p9:=fun hu=>k115 hu p8
   let p10:=fun hu=>k111 hu p2
   let p11:=nn (fun hu=>k7 p9 hu p10)
   let p12:=fun hu=>k119 p11 hu
   let p13:=fun hu=>k130 hu a4
   let p14:=fun hu=>k123 hu p2
   let p15:=nn (fun hu=>k9 hu p13 p14)
   let p16:=fun hu=>k124 p15 hu
   let p17:=nn (fun hu=>k18 p16 a2 hu)
   let p18:=fun hu=>k177 p17 hu
   k65 p5 p12 p18
  have k411:c 11 = 0 → c 5 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k167 a0 hu
   let p2:=fun hu=>k334 hu
   let p3:=nn (fun hu=>k58 p1 hu p2)
   let p4:=fun hu=>k234 hu p3
   let p5:=fun hu=>k124 hu a0
   let p6:=nn (fun hu=>k9 p5 a1 hu)
   let p7:=fun hu=>k128 p6 hu
   k29 p0 p4 p7
  have k412:c 25 = 2 → c 38 ≠ 0 → c 46 = 1 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k312 hu a3
   let p1:=nn (fun hu=>k401 a0 a1 hu p0)
   let p2:=fun hu=>k313 p1 hu
   let p3:=fun hu=>k318 hu a3
   let p4:=nn (fun hu=>k59 p2 hu p3)
   let p5:=fun hu=>k194 hu p4
   let p6:=fun hu=>k192 hu a0
   let p7:=nn (fun hu=>k22 hu p5 p6)
   let p8:=fun hu=>k130 hu a2
   let p9:=fun hu=>k411 hu p8
   let p10:=fun hu=>k404 hu p5 p9 p3
   let p11:=fun hu=>k407 hu p10 p8 p9
   let p12:=fun hu=>k170 hu p4
   let p13:=fun hu=>k263 a0 hu
   let p14:=fun hu=>k141 hu a3
   let p15:=fun hu=>k410 hu p11 p12 p13 a2 p14
   let p16:=nn (fun hu=>k63 hu p15 p10)
   k196 p7 p16
  have k413:c 49 = 1 → c 22 ≠ 2 → c 33 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k324 a0 hu
   let p1:=nn (fun hu=>k66 hu p0 a3)
   let p2:=fun hu=>k230 hu p1
   let p3:=fun hu=>k329 hu
   let p4:=fun hu=>k220 hu a0
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k217 p5 hu
   let p7:=nn (fun hu=>k28 p2 hu p6)
   let p8:=fun hu=>k229 p7 hu
   let p9:=nn (fun hu=>k31 hu p8 a1)
   let p10:=fun hu=>k361 hu p8 p6
   let p11:=nn (fun hu=>k49 hu a2 p10)
   k240 p9 p11
  have k414:c 49 = 0 → c 9 ≠ 0 → c 30 ≠ 0 → c 3 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k118 hu a0
   let p1:=fun hu=>k106 hu a0
   let p2:=nn (fun hu=>k5 p1 a3 hu)
   let p3:=fun hu=>k100 p2 hu
   let p4:=nn (fun hu=>k14 a1 hu p3)
   let p5:=fun hu=>k110 hu p4
   let p6:=fun hu=>k323 a0 hu
   let p7:=nn (fun hu=>k66 p6 hu a4)
   let p8:=fun hu=>k294 hu p7
   let p9:=nn (fun hu=>k44 a2 p8 hu)
   let p10:=fun hu=>k114 hu p9
   k7 p0 p5 p10
  have k415:c 49 = 2 → c 3 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k108 hu a0
   let p1:=nn (fun hu=>k5 hu a1 p0)
   let p2:=fun hu=>k104 p1 hu
   let p3:=fun hu=>k329 hu
   let p4:=fun hu=>k221 hu a0
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k219 p5 hu
   let p7:=fun hu=>k335 hu
   k64 p2 p6 p7
  have k416:c 43 = 0 → c 37 ≠ 2 → c 27 = 1 → c 2 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k138 hu a0
   let p1:=nn (fun hu=>k11 p0 hu a4)
   let p2:=fun hu=>k136 p1 hu
   let p3:=fun hu=>k255 hu a0
   let p4:=fun hu=>k253 hu a2
   let p5:=nn (fun hu=>k33 p3 p4 hu)
   let p6:=fun hu=>k186 hu p5
   let p7:=nn (fun hu=>k21 hu p2 p6)
   let p8:=fun hu=>k89 hu p7
   let p9:=nn (fun hu=>k4 p8 hu a3)
   let p10:=fun hu=>k93 p9 hu
   let p11:=nn (fun hu=>k53 hu p10 a1)
   let p12:=fun hu=>k247 hu a2
   let p13:=fun hu=>k210 hu p11
   let p14:=nn (fun hu=>k349 a0 p12 hu p13)
   let p15:=fun hu=>k82 p14 hu
   let p16:=fun hu=>k280 a2 hu
   let p17:=nn (fun hu=>k352 p11 p15 p16 hu)
   let p18:=fun hu=>k178 hu p17
   let p19:=fun hu=>k39 p17 hu
   k375 a0 p18 p15 p19 a4
  have k417:c 2 = 1 → c 13 ≠ 0 → c 37 ≠ 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k93 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a2)
   let p2:=fun hu=>k296 hu p1
   let p3:=fun hu=>k90 a0 hu
   let p4:=nn (fun hu=>k21 a1 p3 hu)
   let p5:=fun hu=>k189 p4 hu
   k46 p2 a3 p5
  have k418:c 43 = 1 → c 37 ≠ 2 → c 31 ≠ 1 → c 47 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k139 hu a0
   let p1:=nn (fun hu=>k11 hu p0 a4)
   let p2:=fun hu=>k132 p1 hu
   let p3:=fun hu=>k135 p1 hu
   let p4:=fun hu=>k417 hu p3 a1 a2
   let p5:=fun hu=>k97 hu a3
   let p6:=nn (fun hu=>k4 hu p4 p5)
   let p7:=fun hu=>k92 p6 hu
   let p8:=nn (fun hu=>k53 p7 hu a1)
   let p9:=fun hu=>k291 hu p8
   let p10:=fun hu=>k211 hu p8
   let p11:=fun hu=>k215 hu a3
   let p12:=nn (fun hu=>k25 hu p10 p11)
   let p13:=fun hu=>k77 hu p12
   let p14:=fun hu=>k84 hu a0
   let p15:=nn (fun hu=>k3 p13 p14 hu)
   let p16:=fun hu=>k82 p15 hu
   let p17:=nn (fun hu=>k43 hu p9 p16)
   let p18:=fun hu=>k270 hu p17
   let p19:=fun hu=>k278 hu a3
   let p20:=nn (fun hu=>k38 p18 hu p19)
   let p21:=fun hu=>k179 hu p20
   let p22:=fun hu=>k287 p17 hu
   let p23:=fun hu=>k306 hu a0
   let p24:=nn (fun hu=>k52 p22 p23 hu)
   let p25:=fun hu=>k183 hu p24
   k20 p2 p21 p25
  have k419:c 37 ≠ 2 → c 27 = 1 → c 47 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 hu a1
   let p1:=fun hu=>k97 hu a2
   let p2:=fun hu=>k416 hu a0 a1 p1 a3
   let p3:=fun hu=>k280 a1 hu
   let p4:=fun hu=>k418 hu a0 p3 a2 a3
   let p5:=nn (fun hu=>k60 p2 p4 hu)
   let p6:=fun hu=>k251 hu p5
   let p7:=nn (fun hu=>k32 hu p0 p6)
   let p8:=fun hu=>k205 hu p7
   let p9:=fun hu=>k215 hu a2
   let p10:=nn (fun hu=>k25 p8 hu p9)
   let p11:=fun hu=>k257 hu p5
   let p12:=fun hu=>k41 hu a1
   let p13:=fun hu=>k340 hu p3 p11 p12
   let p14:=fun hu=>k417 hu p13 a0 p3
   let p15:=nn (fun hu=>k4 hu p14 p1)
   let p16:=fun hu=>k92 p15 hu
   let p17:=nn (fun hu=>k53 p16 hu a0)
   k211 p10 p17
  have k420:c 43 = 2 → c 1 ≠ 0 → c 23 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 hu a0
   let p1:=nn (fun hu=>k32 hu a2 p0)
   let p2:=fun hu=>k205 hu p1
   let p3:=fun hu=>k85 hu a0
   let p4:=nn (fun hu=>k3 a1 hu p3)
   let p5:=fun hu=>k78 p4 hu
   k25 p2 p5 a3
  have k421:c 43 = 0 → c 13 ≠ 0 → c 24 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k138 hu a0
   let p1:=nn (fun hu=>k11 p0 hu a3)
   let p2:=fun hu=>k136 p1 hu
   let p3:=fun hu=>k255 hu a0
   let p4:=nn (fun hu=>k33 p3 a2 hu)
   let p5:=fun hu=>k186 hu p4
   k21 a1 p2 p5
  have k422:c 27 = 1 → c 47 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k280 a0 hu
   let p1:=nn (fun hu=>k419 hu a0 a1 a2)
   let p2:=fun hu=>k298 hu p1
   let p3:=nn (fun hu=>k46 hu p0 p2)
   let p4:=fun hu=>k187 hu p3
   let p5:=fun hu=>k253 hu a0
   let p6:=fun hu=>k421 hu p4 p5 a2
   let p7:=fun hu=>k273 hu p3
   let p8:=fun hu=>k278 hu a1
   let p9:=nn (fun hu=>k38 p7 hu p8)
   let p10:=fun hu=>k271 p9 hu
   let p11:=fun hu=>k292 hu p1
   let p12:=nn (fun hu=>k43 hu p10 p11)
   let p13:=fun hu=>k80 hu p12
   let p14:=fun hu=>k247 hu a0
   let p15:=fun hu=>k215 hu a1
   let p16:=fun hu=>k420 hu p13 p14 p15
   let p17:=nn (fun hu=>k60 p6 hu p16)
   let p18:=fun hu=>k139 hu p17
   let p19:=nn (fun hu=>k11 hu p18 a2)
   let p20:=fun hu=>k132 p19 hu
   let p21:=fun hu=>k179 hu p9
   let p22:=fun hu=>k287 p12 hu
   let p23:=fun hu=>k306 hu p17
   let p24:=nn (fun hu=>k52 p22 p23 hu)
   let p25:=fun hu=>k183 hu p24
   k20 p20 p21 p25
  have k423:c 43 = 1 → c 13 ≠ 0 → c 23 ≠ 0 → c 47 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k422 hu a3 a4
   let p1:=nn (fun hu=>k374 a0 a2 a1 hu p0)
   let p2:=fun hu=>k298 p1 hu
   let p3:=fun hu=>k47 hu p1
   k418 a0 p2 p3 a3 a4
  have k424:c 13 ≠ 0 → c 43 ≠ 2 → c 31 ≠ 0 → c 23 ≠ 0 → c 47 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k423 hu a0 a3 a4 a5
   let p1:=nn (fun hu=>k60 hu p0 a1)
   let p2:=fun hu=>k138 hu p1
   let p3:=nn (fun hu=>k11 p2 hu a5)
   let p4:=fun hu=>k136 p3 hu
   let p5:=nn (fun hu=>k21 a0 p4 hu)
   let p6:=fun hu=>k189 p5 hu
   let p7:=nn (fun hu=>k46 a2 hu p6)
   let p8:=fun hu=>k297 p7 hu
   let p9:=fun hu=>k274 hu p7
   let p10:=fun hu=>k278 hu a4
   let p11:=nn (fun hu=>k38 hu p9 p10)
   let p12:=fun hu=>k178 hu p11
   let p13:=nn (fun hu=>k375 p1 p12 hu p9 a5)
   let p14:=fun hu=>k292 p13 hu
   let p15:=nn (fun hu=>k53 hu p8 p14)
   let p16:=fun hu=>k210 hu p15
   let p17:=fun hu=>k83 hu p1
   let p18:=fun hu=>k82 hu p13
   let p19:=nn (fun hu=>k3 p17 hu p18)
   let p20:=fun hu=>k78 p19 hu
   let p21:=fun hu=>k215 hu a4
   k25 p16 p20 p21
  have k425:c 37 = 0 → c 43 = 0 → c 47 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 hu a0
   let p1:=fun hu=>k215 hu a2
   let p2:=nn (fun hu=>k25 p0 hu p1)
   let p3:=fun hu=>k206 p2 hu
   let p4:=nn (fun hu=>k349 a1 p3 hu p0)
   let p5:=fun hu=>k82 p4 hu
   let p6:=fun hu=>k290 hu a0
   let p7:=nn (fun hu=>k43 p6 hu p5)
   let p8:=fun hu=>k271 hu p7
   let p9:=nn (fun hu=>k375 a1 hu p5 p8 a3)
   let p10:=fun hu=>k278 hu a2
   let p11:=nn (fun hu=>k38 hu p8 p10)
   k178 p9 p11
  have k426:c 43 ≠ 2 → c 31 ≠ 0 → c 23 ≠ 0 → c 47 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k424 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k135 hu p0
   let p2:=nn (fun hu=>k11 p1 hu a4)
   let p3:=fun hu=>k139 p2 hu
   let p4:=nn (fun hu=>k60 hu p3 a0)
   let p5:=fun hu=>k425 hu p4 a3 a4
   let p6:=fun hu=>k89 hu p0
   let p7:=fun hu=>k97 hu a3
   let p8:=nn (fun hu=>k4 p6 hu p7)
   let p9:=fun hu=>k93 p8 hu
   let p10:=nn (fun hu=>k53 p5 p9 hu)
   let p11:=fun hu=>k292 hu p10
   let p12:=fun hu=>k298 hu p10
   let p13:=nn (fun hu=>k46 a1 hu p12)
   let p14:=fun hu=>k274 hu p13
   let p15:=nn (fun hu=>k375 p4 hu p11 p14 a4)
   let p16:=fun hu=>k278 hu a3
   let p17:=nn (fun hu=>k38 hu p14 p16)
   k178 p15 p17
  have k427:c 37 = 2 → c 29 ≠ 1 → c 31 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu a0
   let p1:=nn (fun hu=>k43 hu a1 p0)
   let p2:=fun hu=>k270 hu p1
   let p3:=fun hu=>k298 hu a0
   let p4:=nn (fun hu=>k46 a2 hu p3)
   let p5:=fun hu=>k274 hu p4
   k38 p2 p5 a3
  have k428:c 38 ≠ 0 → c 25 ≠ 1 → c 46 = 1 → c 51 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k412 hu a0 a2 a3
   let p1:=nn (fun hu=>k34 hu a1 p0)
   let p2:=fun hu=>k71 hu p1
   let p3:=fun hu=>k159 hu p1
   let p4:=fun hu=>k312 hu a3
   let p5:=fun hu=>k379 hu p3 p4
   let p6:=nn (fun hu=>k55 a0 hu p5)
   let p7:=fun hu=>k75 hu p6
   let p8:=nn (fun hu=>k2 p2 p7 hu)
   let p9:=fun hu=>k70 p8 hu
   let p10:=fun hu=>k300 hu p6
   let p11:=fun hu=>k409 hu a3
   let p12:=fun hu=>k413 hu p9 p10 p11
   let p13:=fun hu=>k102 hu a2
   let p14:=fun hu=>k415 hu p13
   let p15:=nn (fun hu=>k65 hu p12 p14)
   let p16:=fun hu=>k258 p1 hu
   let p17:=nn (fun hu=>k414 p15 hu p16 p13 p11)
   let p18:=fun hu=>k130 hu a2
   let p19:=fun hu=>k411 hu p18
   let p20:=nn (fun hu=>k407 p17 hu p18 p19)
   let p21:=fun hu=>k141 hu a3
   let p22:=fun hu=>k422 hu p20 p21
   let p23:=fun hu=>k261 p1 hu
   let p24:=fun hu=>k118 hu p15
   let p25:=fun hu=>k323 p15 hu
   let p26:=nn (fun hu=>k66 p25 hu p11)
   let p27:=fun hu=>k294 hu p26
   let p28:=nn (fun hu=>k44 p16 p27 hu)
   let p29:=fun hu=>k114 hu p28
   let p30:=nn (fun hu=>k7 p24 hu p29)
   let p31:=fun hu=>k116 p30 hu
   let p32:=nn (fun hu=>k48 p23 p31 hu)
   let p33:=fun hu=>k284 hu p32
   let p34:=nn (fun hu=>k40 hu p22 p33)
   let p35:=fun hu=>k246 hu p34
   let p36:=fun hu=>k279 p34 hu
   let p37:=nn (fun hu=>k426 hu p36 p35 p20 p21)
   let p38:=fun hu=>k251 hu p37
   let p39:=nn (fun hu=>k32 p35 hu p38)
   let p40:=fun hu=>k206 hu p39
   let p41:=fun hu=>k215 hu p20
   let p42:=nn (fun hu=>k25 hu p40 p41)
   let p43:=fun hu=>k210 p42 hu
   let p44:=fun hu=>k77 hu p42
   let p45:=fun hu=>k85 hu p37
   let p46:=nn (fun hu=>k3 p44 hu p45)
   let p47:=fun hu=>k81 p46 hu
   let p48:=fun hu=>k278 hu p20
   let p49:=fun hu=>k427 hu p47 p36 p48
   let p50:=nn (fun hu=>k53 p43 hu p49)
   let p51:=fun hu=>k93 hu p50
   let p52:=fun hu=>k97 hu p20
   let p53:=nn (fun hu=>k4 hu p51 p52)
   let p54:=fun hu=>k252 hu p34
   let p55:=fun hu=>k257 hu p37
   let p56:=nn (fun hu=>k33 p54 hu p55)
   let p57:=fun hu=>k185 hu p56
   let p58:=fun hu=>k366 hu p36 p49 p51
   let p59:=nn (fun hu=>k21 hu p57 p58)
   k89 p53 p59
  have k429:c 27 = 0 → c 37 ≠ 2 → c 47 = 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 hu a0
   let p1:=fun hu=>k279 a0 hu
   let p2:=nn (fun hu=>k426 hu p1 p0 a2 a3)
   let p3:=fun hu=>k251 hu p2
   let p4:=nn (fun hu=>k32 p0 hu p3)
   let p5:=fun hu=>k206 hu p4
   let p6:=fun hu=>k215 hu a2
   let p7:=nn (fun hu=>k25 hu p5 p6)
   let p8:=fun hu=>k210 p7 hu
   let p9:=nn (fun hu=>k53 p8 hu a1)
   let p10:=fun hu=>k93 hu p9
   let p11:=fun hu=>k97 hu a2
   let p12:=nn (fun hu=>k4 hu p10 p11)
   let p13:=fun hu=>k252 hu a0
   let p14:=fun hu=>k257 hu p2
   let p15:=nn (fun hu=>k33 p13 hu p14)
   let p16:=fun hu=>k185 hu p15
   let p17:=fun hu=>k366 hu p1 a1 p10
   let p18:=nn (fun hu=>k21 hu p16 p17)
   k89 p12 p18
  have k430:c 25 = 2 → c 45 ≠ 1 → c 22 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=nn (fun hu=>k61 hu a1 p0)
   let p2:=fun hu=>k243 hu p1
   let p3:=fun hu=>k73 hu a0
   let p4:=nn (fun hu=>k2 a3 hu p3)
   let p5:=fun hu=>k69 p4 hu
   k31 p2 p5 a2
  have k431:c 47 = 2 → c 27 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k422 hu a0 a2
   let p1:=nn (fun hu=>k40 hu p0 a1)
   let p2:=nn (fun hu=>k429 p1 hu a0 a2)
   let p3:=fun hu=>k279 p1 hu
   let p4:=fun hu=>k278 hu a0
   let p5:=nn (fun hu=>k427 p2 hu p3 p4)
   let p6:=fun hu=>k81 hu p5
   let p7:=fun hu=>k246 hu p1
   let p8:=nn (fun hu=>k426 hu p3 p7 a0 a2)
   let p9:=fun hu=>k85 hu p8
   let p10:=nn (fun hu=>k3 hu p6 p9)
   let p11:=fun hu=>k251 hu p8
   let p12:=nn (fun hu=>k32 p7 hu p11)
   let p13:=fun hu=>k206 hu p12
   let p14:=fun hu=>k215 hu a0
   let p15:=nn (fun hu=>k25 hu p13 p14)
   k77 p10 p15
  have k432:c 25 ≠ 1 → c 46 = 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k428 hu a0 a1 a2)
   let p1:=fun hu=>k299 hu p0
   let p2:=fun hu=>k151 hu p0
   let p3:=fun hu=>k327 hu
   let p4:=nn (fun hu=>k13 p2 p3 hu)
   let p5:=fun hu=>k150 p4 hu
   let p6:=fun hu=>k227 hu a1
   let p7:=fun hu=>k388 hu p5 p6
   let p8:=nn (fun hu=>k49 p1 p7 hu)
   let p9:=fun hu=>k242 hu p8
   let p10:=fun hu=>k409 hu a2
   let p11:=fun hu=>k413 hu p9 p7 p10
   let p12:=fun hu=>k102 hu a1
   let p13:=fun hu=>k415 hu p12
   let p14:=nn (fun hu=>k65 hu p11 p13)
   let p15:=fun hu=>k323 p14 hu
   let p16:=nn (fun hu=>k66 p15 hu p10)
   let p17:=fun hu=>k321 hu p16
   let p18:=fun hu=>k74 hu p0
   let p19:=fun hu=>k430 hu p17 p9 p18
   let p20:=nn (fun hu=>k34 hu a0 p19)
   let p21:=fun hu=>k261 p20 hu
   let p22:=fun hu=>k118 hu p14
   let p23:=fun hu=>k258 p20 hu
   let p24:=fun hu=>k294 hu p16
   let p25:=nn (fun hu=>k44 p23 p24 hu)
   let p26:=fun hu=>k114 hu p25
   let p27:=nn (fun hu=>k7 p22 hu p26)
   let p28:=fun hu=>k116 p27 hu
   let p29:=nn (fun hu=>k414 p14 hu p23 p12 p10)
   let p30:=fun hu=>k130 hu a1
   let p31:=fun hu=>k411 hu p30
   let p32:=nn (fun hu=>k407 p29 hu p30 p31)
   let p33:=fun hu=>k141 hu a2
   let p34:=nn (fun hu=>k431 p32 hu p33)
   let p35:=fun hu=>k284 p34 hu
   k48 p21 p28 p35
  have k433:c 49 = 0 → c 46 = 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k432 hu a1 a2)
   let p1:=fun hu=>k35 hu p0
   let p2:=fun hu=>k191 hu p0
   let p3:=fun hu=>k175 hu a0
   let p4:=fun hu=>k318 hu a2
   let p5:=fun hu=>k404 hu p2 p3 p4
   let p6:=fun hu=>k130 hu a1
   let p7:=fun hu=>k407 hu p5 p6 p3
   let p8:=fun hu=>k106 hu a0
   let p9:=fun hu=>k102 hu a1
   let p10:=nn (fun hu=>k5 p8 p9 hu)
   let p11:=fun hu=>k100 p10 hu
   let p12:=nn (fun hu=>k14 p7 hu p11)
   let p13:=fun hu=>k110 hu p12
   let p14:=fun hu=>k409 hu a2
   let p15:=nn (fun hu=>k414 a0 p7 hu p9 p14)
   let p16:=fun hu=>k45 p15 hu
   let p17:=fun hu=>k141 hu a2
   k386 p0 p1 p7 p5 p13 p16 p17
  have k434:c 46 = 1 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k433 hu a0 a1
   let p2:=fun hu=>k102 hu a0
   let p3:=fun hu=>k415 hu p2
   let p4:=nn (fun hu=>k65 p1 hu p3)
   let p5:=fun hu=>k324 p4 hu
   let p6:=fun hu=>k409 hu a1
   let p7:=nn (fun hu=>k66 hu p5 p6)
   let p8:=fun hu=>k320 hu p7
   let p9:=nn (fun hu=>k432 hu a0 a1)
   let p10:=fun hu=>k268 p9 hu
   let p11:=nn (fun hu=>k61 p8 p10 hu)
   let p12:=fun hu=>k245 hu p11
   let p13:=nn (fun hu=>k413 p4 p12 hu p6)
   let p14:=fun hu=>k227 hu a0
   let p15:=nn (fun hu=>k388 p13 hu p14)
   let p16:=fun hu=>k150 hu p15
   let p17:=nn (fun hu=>k13 hu p0 p16)
   let p18:=fun hu=>k300 p13 hu
   let p19:=fun hu=>k230 hu p7
   let p20:=fun hu=>k329 hu
   let p21:=fun hu=>k220 hu p4
   let p22:=nn (fun hu=>k26 p20 p21 hu)
   let p23:=fun hu=>k217 p22 hu
   let p24:=nn (fun hu=>k28 p19 hu p23)
   let p25:=fun hu=>k229 p24 hu
   let p26:=nn (fun hu=>k31 hu p25 p12)
   let p27:=fun hu=>k68 hu p26
   let p28:=fun hu=>k72 hu p9
   let p29:=nn (fun hu=>k2 p27 p28 hu)
   let p30:=fun hu=>k76 p29 hu
   let p31:=nn (fun hu=>k55 hu p18 p30)
   k151 p17 p31
  have k435:c 49 = 1 → c 25 = 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k119 hu a0
   let p1:=fun hu=>k324 a0 hu
   let p2:=fun hu=>k409 hu a2
   let p3:=nn (fun hu=>k66 hu p1 p2)
   let p4:=fun hu=>k293 hu p3
   let p5:=fun hu=>k259 a1 hu
   let p6:=nn (fun hu=>k44 p4 p5 hu)
   let p7:=fun hu=>k114 hu p6
   let p8:=nn (fun hu=>k7 hu p0 p7)
   let p9:=fun hu=>k109 p8 hu
   let p10:=fun hu=>k434 hu a2
   let p11:=fun hu=>k320 hu p3
   let p12:=fun hu=>k268 a1 hu
   let p13:=nn (fun hu=>k61 p11 p12 hu)
   let p14:=fun hu=>k245 hu p13
   let p15:=nn (fun hu=>k413 a0 p14 hu p2)
   let p16:=fun hu=>k286 hu p15
   let p17:=fun hu=>k300 p15 hu
   let p18:=fun hu=>k230 hu p3
   let p19:=fun hu=>k329 hu
   let p20:=fun hu=>k220 hu a0
   let p21:=nn (fun hu=>k26 p19 p20 hu)
   let p22:=fun hu=>k217 p21 hu
   let p23:=nn (fun hu=>k28 p18 hu p22)
   let p24:=fun hu=>k229 p23 hu
   let p25:=nn (fun hu=>k31 hu p24 p14)
   let p26:=fun hu=>k68 hu p25
   let p27:=fun hu=>k72 hu a1
   let p28:=nn (fun hu=>k2 p26 p27 hu)
   let p29:=fun hu=>k76 p28 hu
   let p30:=nn (fun hu=>k55 hu p17 p29)
   let p31:=fun hu=>k151 hu p30
   let p32:=fun hu=>k327 hu
   let p33:=nn (fun hu=>k13 p31 p32 hu)
   let p34:=fun hu=>k150 p33 hu
   let p35:=nn (fun hu=>k42 hu p16 p34)
   let p36:=fun hu=>k199 hu p35
   let p37:=fun hu=>k328 hu
   let p38:=nn (fun hu=>k24 p36 p37 hu)
   let p39:=fun hu=>k203 p38 hu
   let p40:=nn (fun hu=>k62 hu p10 p39)
   let p41:=fun hu=>k129 hu p40
   let p42:=fun hu=>k330 hu
   let p43:=nn (fun hu=>k388 p15 p34 hu)
   let p44:=fun hu=>k222 p43 hu
   let p45:=nn (fun hu=>k29 p42 p44 hu)
   let p46:=fun hu=>k128 hu p45
   let p47:=nn (fun hu=>k9 p41 hu p46)
   let p48:=fun hu=>k122 p47 hu
   let p49:=fun hu=>k101 hu p40
   let p50:=fun hu=>k107 hu a0
   let p51:=nn (fun hu=>k5 p49 p50 hu)
   let p52:=fun hu=>k100 p51 hu
   k14 p9 p48 p52
  have k436:c 11 = 1 → c 5 ≠ 0 → c 9 ≠ 1 → c 14 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k9 a1 p0 hu)
   let p2:=fun hu=>k19 hu a0
   let p3:=fun hu=>k404 hu a3 p2 a4
   let p4:=fun hu=>k407 hu p3 p0 p2
   let p5:=nn (fun hu=>k14 p4 a2 hu)
   k123 p1 p5
  have k437:c 49 = 2 → c 25 = 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k221 hu a0
   let p2:=nn (fun hu=>k26 p0 hu p1)
   let p3:=fun hu=>k216 p2 hu
   let p4:=fun hu=>k326 hu
   let p5:=fun hu=>k434 hu a2
   let p6:=nn (fun hu=>k415 a0 hu)
   let p7:=fun hu=>k6 hu p6
   let p8:=fun hu=>k394 hu p7
   let p9:=nn (fun hu=>k62 hu p5 p8)
   let p10:=fun hu=>k129 hu p9
   let p11:=fun hu=>k99 p6 hu
   let p12:=fun hu=>k191 hu a1
   let p13:=fun hu=>k318 hu a2
   let p14:=fun hu=>k436 hu p10 p11 p12 p13
   let p15:=nn (fun hu=>k339 p9 hu p14)
   let p16:=fun hu=>k142 hu p15
   let p17:=nn (fun hu=>k12 p4 p16 hu)
   let p18:=fun hu=>k145 p17 hu
   let p19:=nn (fun hu=>k28 hu p3 p18)
   let p20:=fun hu=>k228 p19 hu
   let p21:=nn (fun hu=>k384 p9 hu p14)
   let p22:=fun hu=>k299 hu p21
   let p23:=fun hu=>k147 p17 hu
   let p24:=nn (fun hu=>k49 p22 hu p23)
   let p25:=fun hu=>k241 hu p24
   let p26:=fun hu=>k74 hu p21
   let p27:=fun hu=>k72 hu a1
   let p28:=nn (fun hu=>k2 p26 p27 hu)
   let p29:=fun hu=>k70 p28 hu
   k31 p20 p25 p29
  have k438:c 11 ≠ 1 → c 19 ≠ 1 → c 46 = 0 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k326 hu
   let p1:=nn (fun hu=>k339 a2 hu a0)
   let p2:=fun hu=>k142 hu p1
   let p3:=nn (fun hu=>k12 p0 p2 hu)
   let p4:=fun hu=>k145 p3 hu
   let p5:=nn (fun hu=>k28 hu a1 p4)
   let p6:=fun hu=>k228 p5 hu
   let p7:=nn (fun hu=>k384 a2 hu a0)
   let p8:=fun hu=>k299 hu p7
   let p9:=fun hu=>k147 p3 hu
   let p10:=nn (fun hu=>k49 p8 hu p9)
   let p11:=fun hu=>k241 hu p10
   let p12:=fun hu=>k74 hu p7
   let p13:=nn (fun hu=>k2 p12 a3 hu)
   let p14:=fun hu=>k70 p13 hu
   k31 p6 p11 p14
  have k439:c 25 = 1 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k435 hu a0 a1
   let p1:=fun hu=>k437 hu a0 a1
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k191 hu a0
   let p4:=fun hu=>k175 hu p2
   let p5:=fun hu=>k318 hu a1
   let p6:=fun hu=>k404 hu p3 p4 p5
   let p7:=fun hu=>k323 p2 hu
   let p8:=fun hu=>k409 hu a1
   let p9:=nn (fun hu=>k66 p7 hu p8)
   let p10:=fun hu=>k231 hu p9
   let p11:=fun hu=>k434 hu a1
   let p12:=fun hu=>k106 hu p2
   let p13:=fun hu=>k394 hu p12
   let p14:=nn (fun hu=>k62 hu p11 p13)
   let p15:=fun hu=>k72 hu a0
   let p16:=nn (fun hu=>k438 hu p10 p14 p15)
   let p17:=fun hu=>k125 hu p16
   let p18:=fun hu=>k407 hu p6 p17 p4
   let p19:=fun hu=>k129 hu p14
   let p20:=nn (fun hu=>k436 p16 p19 hu p3 p5)
   let p21:=fun hu=>k99 hu p20
   let p22:=nn (fun hu=>k414 p2 p18 hu p21 p8)
   let p23:=fun hu=>k173 p16 hu
   let p24:=nn (fun hu=>k63 hu p23 p6)
   let p25:=fun hu=>k35 hu a0
   let p26:=fun hu=>k110 hu p20
   let p27:=fun hu=>k141 hu a1
   let p28:=nn (fun hu=>k381 p24 p25 p3 p26 hu p27)
   k45 p22 p28
  have k440:c 5 = 2 → c 9 = 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k10 hu a0
   let p1:=fun hu=>k411 hu p0
   let p2:=fun hu=>k126 a0 hu
   let p3:=nn (fun hu=>k18 p1 hu p2)
   let p4:=fun hu=>k176 p3 hu
   let p5:=fun hu=>k99 hu a1
   let p6:=fun hu=>k415 hu p5
   let p7:=nn (fun hu=>k65 hu p4 p6)
   let p8:=fun hu=>k15 hu a1
   let p9:=fun hu=>k409 hu a2
   let p10:=nn (fun hu=>k414 p7 p8 hu p5 p9)
   let p11:=fun hu=>k258 hu p10
   let p12:=fun hu=>k439 hu a2
   let p13:=nn (fun hu=>k34 p11 p12 hu)
   let p14:=fun hu=>k323 p7 hu
   let p15:=nn (fun hu=>k66 p14 hu p9)
   let p16:=fun hu=>k321 hu p15
   let p17:=fun hu=>k170 p3 hu
   let p18:=fun hu=>k318 hu a2
   let p19:=nn (fun hu=>k59 hu p17 p18)
   let p20:=fun hu=>k313 hu p19
   let p21:=fun hu=>k312 hu a2
   let p22:=nn (fun hu=>k401 p13 hu p20 p21)
   let p23:=fun hu=>k74 hu p22
   let p24:=nn (fun hu=>k430 p13 p16 hu p23)
   let p25:=fun hu=>k299 hu p22
   let p26:=fun hu=>k434 hu a2
   let p27:=fun hu=>k131 a0 hu
   let p28:=nn (fun hu=>k62 hu p26 p27)
   let p29:=fun hu=>k202 hu p28
   let p30:=fun hu=>k328 hu
   let p31:=nn (fun hu=>k24 p29 p30 hu)
   let p32:=fun hu=>k200 p31 hu
   let p33:=fun hu=>k330 hu
   let p34:=fun hu=>k128 a0 hu
   let p35:=nn (fun hu=>k29 p33 hu p34)
   let p36:=fun hu=>k222 hu p35
   let p37:=fun hu=>k388 hu p32 p36
   let p38:=nn (fun hu=>k49 p25 p37 hu)
   k242 p24 p38
  have k441:c 38 = 0 → c 33 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k299 hu a0
   let p1:=nn (fun hu=>k49 p0 hu a1)
   let p2:=fun hu=>k286 hu p1
   let p3:=fun hu=>k151 hu a0
   let p4:=fun hu=>k327 hu
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k150 p5 hu
   k42 a2 p2 p6
  have k442:c 25 = 2 → c 9 = 1 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k122 hu a1
   let p1:=fun hu=>k440 hu a1 a2
   let p2:=nn (fun hu=>k9 hu p0 p1)
   let p3:=fun hu=>k129 p2 hu
   let p4:=fun hu=>k434 hu a2
   let p5:=nn (fun hu=>k62 p3 p4 hu)
   let p6:=nn (fun hu=>k394 p5 hu)
   let p7:=fun hu=>k106 p6 hu
   let p8:=fun hu=>k99 hu a1
   let p9:=fun hu=>k415 hu p8
   let p10:=nn (fun hu=>k65 p7 hu p9)
   let p11:=fun hu=>k324 p10 hu
   let p12:=fun hu=>k409 hu a2
   let p13:=nn (fun hu=>k66 hu p11 p12)
   let p14:=fun hu=>k230 hu p13
   let p15:=fun hu=>k329 hu
   let p16:=fun hu=>k104 p6 hu
   let p17:=fun hu=>k335 hu
   let p18:=nn (fun hu=>k64 p16 hu p17)
   let p19:=fun hu=>k219 hu p18
   let p20:=nn (fun hu=>k26 p15 p19 hu)
   let p21:=fun hu=>k217 p20 hu
   let p22:=nn (fun hu=>k28 p14 hu p21)
   let p23:=fun hu=>k229 p22 hu
   let p24:=fun hu=>k361 hu p23 p21
   let p25:=fun hu=>k328 hu
   let p26:=fun hu=>k203 hu p5
   let p27:=nn (fun hu=>k24 hu p25 p26)
   let p28:=fun hu=>k199 p27 hu
   let p29:=fun hu=>k441 hu p24 p28
   let p30:=fun hu=>k157 a1 hu
   let p31:=fun hu=>k269 a0 hu
   let p32:=fun hu=>k338 hu p10 p31 a2
   let p33:=nn (fun hu=>k63 hu p30 p32)
   let p34:=fun hu=>k36 hu a0
   let p35:=fun hu=>k110 hu a1
   let p36:=fun hu=>k260 a0 hu
   let p37:=fun hu=>k141 hu a2
   let p38:=nn (fun hu=>k381 p33 p34 hu p35 p36 p37)
   let p39:=fun hu=>k194 p38 hu
   let p40:=fun hu=>k318 hu a2
   let p41:=nn (fun hu=>k59 hu p39 p40)
   let p42:=fun hu=>k313 hu p41
   let p43:=fun hu=>k312 hu a2
   k401 a0 p29 p42 p43
  have k443:c 9 = 1 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k439 hu a1
   let p1:=fun hu=>k442 hu a0 a1
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k71 hu p2
   let p4:=fun hu=>k15 hu a0
   let p5:=fun hu=>k258 p2 hu
   let p6:=fun hu=>k99 hu a0
   let p7:=fun hu=>k409 hu a1
   let p8:=fun hu=>k414 hu p4 p5 p6 p7
   let p9:=fun hu=>k415 hu p6
   let p10:=nn (fun hu=>k65 p8 hu p9)
   let p11:=fun hu=>k324 p10 hu
   let p12:=nn (fun hu=>k66 hu p11 p7)
   let p13:=fun hu=>k230 hu p12
   let p14:=fun hu=>k329 hu
   let p15:=fun hu=>k220 hu p10
   let p16:=nn (fun hu=>k26 p14 p15 hu)
   let p17:=fun hu=>k217 p16 hu
   let p18:=nn (fun hu=>k28 p13 hu p17)
   let p19:=fun hu=>k229 p18 hu
   let p20:=fun hu=>k361 hu p19 p17
   let p21:=fun hu=>k328 hu
   let p22:=fun hu=>k122 hu a0
   let p23:=fun hu=>k440 hu a0 a1
   let p24:=nn (fun hu=>k9 hu p22 p23)
   let p25:=fun hu=>k129 p24 hu
   let p26:=fun hu=>k434 hu a1
   let p27:=nn (fun hu=>k62 p25 p26 hu)
   let p28:=fun hu=>k203 hu p27
   let p29:=nn (fun hu=>k24 hu p21 p28)
   let p30:=fun hu=>k199 p29 hu
   let p31:=fun hu=>k441 hu p20 p30
   let p32:=fun hu=>k159 hu p2
   let p33:=fun hu=>k312 hu a1
   let p34:=fun hu=>k379 hu p32 p33
   let p35:=nn (fun hu=>k55 p31 hu p34)
   let p36:=fun hu=>k75 hu p35
   let p37:=nn (fun hu=>k2 p3 p36 hu)
   let p38:=fun hu=>k300 hu p35
   let p39:=nn (fun hu=>k413 p10 hu p38 p7)
   k70 p37 p39
  have k444:c 15 = 0 → c 49 ≠ 1 → c 46 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k202 a0 hu
   let p1:=nn (fun hu=>k62 p0 a2 hu)
   let p2:=nn (fun hu=>k394 p1 hu)
   let p3:=fun hu=>k204 a0 hu
   let p4:=fun hu=>k335 hu
   let p5:=nn (fun hu=>k64 p3 hu p4)
   let p6:=fun hu=>k105 hu p5
   let p7:=fun hu=>k415 hu p6
   let p8:=nn (fun hu=>k65 hu a1 p7)
   k106 p2 p8
  have k445:c 25 = 0 → c 38 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k71 hu a0
   let p1:=fun hu=>k159 hu a0
   let p2:=fun hu=>k312 hu a2
   let p3:=fun hu=>k379 hu p1 p2
   let p4:=nn (fun hu=>k55 a1 hu p3)
   let p5:=fun hu=>k75 hu p4
   let p6:=nn (fun hu=>k2 p0 p5 hu)
   let p7:=fun hu=>k70 p6 hu
   let p8:=fun hu=>k300 hu p4
   let p9:=fun hu=>k380 a0 a1 hu p2
   let p10:=fun hu=>k413 hu p7 p8 p9
   let p11:=fun hu=>k443 hu a2
   let p12:=fun hu=>k434 hu a2
   let p13:=fun hu=>k444 hu p10 p12
   let p14:=fun hu=>k328 hu
   let p15:=nn (fun hu=>k24 p13 p14 hu)
   let p16:=fun hu=>k203 p15 hu
   let p17:=nn (fun hu=>k62 hu p12 p16)
   let p18:=fun hu=>k129 hu p17
   let p19:=nn (fun hu=>k384 p17 a1 hu)
   let p20:=fun hu=>k125 hu p19
   let p21:=nn (fun hu=>k9 p18 p20 hu)
   let p22:=fun hu=>k123 p21 hu
   let p23:=nn (fun hu=>k14 hu p11 p22)
   let p24:=fun hu=>k109 hu p23
   let p25:=fun hu=>k261 a0 hu
   let p26:=fun hu=>k19 hu p19
   let p27:=nn (fun hu=>k407 p23 hu p20 p26)
   let p28:=fun hu=>k141 hu a2
   let p29:=nn (fun hu=>k431 p27 hu p28)
   let p30:=fun hu=>k284 p29 hu
   let p31:=nn (fun hu=>k48 p25 hu p30)
   let p32:=fun hu=>k116 hu p31
   let p33:=nn (fun hu=>k7 p24 p32 hu)
   let p34:=fun hu=>k120 p33 hu
   let p35:=nn (fun hu=>k65 hu p10 p34)
   let p36:=fun hu=>k323 p35 hu
   let p37:=fun hu=>k258 a0 hu
   let p38:=fun hu=>k114 p33 hu
   let p39:=nn (fun hu=>k44 p37 hu p38)
   let p40:=fun hu=>k294 p39 hu
   k66 p36 p40 p9
  have k446:c 38 ≠ 0 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k445 hu a0 a1
   let p2:=fun hu=>k439 hu a1
   let p3:=nn (fun hu=>k34 p1 p2 hu)
   let p4:=fun hu=>k312 hu a1
   let p5:=nn (fun hu=>k401 p3 a0 hu p4)
   let p6:=fun hu=>k313 p5 hu
   let p7:=fun hu=>k318 hu a1
   let p8:=nn (fun hu=>k59 p6 hu p7)
   let p9:=fun hu=>k170 hu p8
   let p10:=fun hu=>k384 hu a0 p9
   let p11:=fun hu=>k434 hu a1
   let p12:=nn (fun hu=>k62 p10 p11 hu)
   let p13:=fun hu=>k203 hu p12
   let p14:=nn (fun hu=>k24 hu p0 p13)
   let p15:=nn (fun hu=>k444 p14 hu p11)
   let p16:=fun hu=>k119 hu p15
   let p17:=nn (fun hu=>k394 p12 hu)
   let p18:=fun hu=>k98 p17 hu
   let p19:=fun hu=>k443 hu a1
   let p20:=nn (fun hu=>k14 p18 p19 hu)
   let p21:=fun hu=>k111 hu p20
   let p22:=nn (fun hu=>k7 hu p16 p21)
   let p23:=fun hu=>k115 p22 hu
   let p24:=fun hu=>k194 hu p8
   let p25:=fun hu=>k192 hu p3
   let p26:=nn (fun hu=>k22 hu p24 p25)
   let p27:=fun hu=>k196 p26 hu
   let p28:=fun hu=>k158 p20 hu
   let p29:=nn (fun hu=>k63 p27 hu p28)
   let p30:=fun hu=>k260 p3 hu
   let p31:=fun hu=>k141 hu a1
   k382 p23 p29 p1 p16 p30 p31
  have k447:c 15 = 0 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k434 hu a1
   let p1:=nn (fun hu=>k444 a0 hu p0)
   let p2:=nn (fun hu=>k446 hu a1)
   let p3:=fun hu=>k199 a0 hu
   let p4:=nn (fun hu=>k441 p2 hu p3)
   let p5:=fun hu=>k242 hu p4
   let p6:=fun hu=>k50 hu p4
   let p7:=fun hu=>k409 hu a1
   k413 p1 p5 p6 p7
  have k448:c 49 = 1 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k439 hu a1
   let p1:=fun hu=>k443 hu a1
   let p2:=fun hu=>k434 hu a1
   let p3:=fun hu=>k447 hu a1
   let p4:=fun hu=>k328 hu
   let p5:=nn (fun hu=>k24 p3 p4 hu)
   let p6:=fun hu=>k203 p5 hu
   let p7:=nn (fun hu=>k62 hu p2 p6)
   let p8:=fun hu=>k101 hu p7
   let p9:=fun hu=>k107 hu a0
   let p10:=nn (fun hu=>k5 p8 p9 hu)
   let p11:=fun hu=>k100 p10 hu
   let p12:=nn (fun hu=>k14 hu p1 p11)
   let p13:=nn (fun hu=>k446 hu a1)
   let p14:=fun hu=>k161 hu p13
   let p15:=fun hu=>k109 hu p12
   let p16:=fun hu=>k119 hu a0
   let p17:=nn (fun hu=>k7 p15 p16 hu)
   let p18:=fun hu=>k114 p17 hu
   let p19:=nn (fun hu=>k397 p12 p0 p14 hu p18 a1)
   let p20:=nn (fun hu=>k338 p19 a0 hu a1)
   let p21:=fun hu=>k269 hu p20
   let p22:=nn (fun hu=>k34 hu p0 p21)
   let p23:=fun hu=>k190 hu p22
   let p24:=fun hu=>k176 hu a0
   let p25:=fun hu=>k174 hu p19
   let p26:=nn (fun hu=>k18 hu p24 p25)
   let p27:=fun hu=>k169 p26 hu
   let p28:=fun hu=>k318 hu a1
   let p29:=nn (fun hu=>k59 p27 hu p28)
   let p30:=fun hu=>k194 hu p29
   let p31:=fun hu=>k198 hu p19
   k22 p23 p30 p31
  have k449:c 47 = 2 → c 11 ≠ 1 → c 14 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k18 hu a1 p0)
   let p2:=fun hu=>k169 p1 hu
   let p3:=fun hu=>k198 hu a0
   let p4:=nn (fun hu=>k22 a2 hu p3)
   let p5:=fun hu=>k194 p4 hu
   k59 p2 p5 a3
  have k450:c 50 = 1 → c 22 ≠ 1 → c 19 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k231 hu a0
   let p1:=nn (fun hu=>k28 hu p0 a2)
   let p2:=fun hu=>k228 p1 hu
   let p3:=fun hu=>k321 hu a0
   let p4:=nn (fun hu=>k61 a3 p3 hu)
   let p5:=fun hu=>k245 hu p4
   k31 p2 a1 p5
  have k451:c 7 = 2 → c 45 ≠ 0 → c 51 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu
   let p1:=nn (fun hu=>k446 hu a2)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k147 a0 hu
   let p4:=nn (fun hu=>k49 p2 hu p3)
   let p5:=fun hu=>k241 hu p4
   let p6:=fun hu=>k145 a0 hu
   let p7:=fun hu=>k450 hu p5 p6 a1
   let p8:=fun hu=>k409 hu a2
   let p9:=nn (fun hu=>k66 hu p7 p8)
   let p10:=fun hu=>k230 hu p9
   let p11:=nn (fun hu=>k28 p10 hu p6)
   let p12:=fun hu=>k216 hu p11
   let p13:=fun hu=>k323 hu p9
   let p14:=fun hu=>k448 hu a2
   let p15:=nn (fun hu=>k65 p13 p14 hu)
   let p16:=fun hu=>k221 hu p15
   k26 p0 p12 p16
  have k452:c 25 = 0 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k448 hu a1
   let p1:=fun hu=>k443 hu a1
   let p2:=fun hu=>k434 hu a1
   let p3:=fun hu=>k447 hu a1
   let p4:=fun hu=>k328 hu
   let p5:=nn (fun hu=>k24 p3 p4 hu)
   let p6:=fun hu=>k203 p5 hu
   let p7:=nn (fun hu=>k62 hu p2 p6)
   let p8:=fun hu=>k129 hu p7
   let p9:=fun hu=>k326 hu
   let p10:=fun hu=>k267 a0 hu
   let p11:=fun hu=>k451 hu p10 a1
   let p12:=nn (fun hu=>k12 p9 hu p11)
   let p13:=fun hu=>k142 p12 hu
   let p14:=nn (fun hu=>k339 p7 p13 hu)
   let p15:=fun hu=>k125 hu p14
   let p16:=nn (fun hu=>k9 p8 p15 hu)
   let p17:=fun hu=>k123 p16 hu
   let p18:=nn (fun hu=>k14 hu p1 p17)
   let p19:=fun hu=>k109 hu p18
   let p20:=fun hu=>k261 a0 hu
   let p21:=fun hu=>k19 hu p14
   let p22:=nn (fun hu=>k407 p18 hu p15 p21)
   let p23:=fun hu=>k141 hu a1
   let p24:=nn (fun hu=>k431 p22 hu p23)
   let p25:=fun hu=>k284 p24 hu
   let p26:=nn (fun hu=>k48 p20 hu p25)
   let p27:=fun hu=>k116 hu p26
   let p28:=nn (fun hu=>k7 p19 p27 hu)
   let p29:=fun hu=>k120 p28 hu
   let p30:=nn (fun hu=>k65 hu p0 p29)
   let p31:=fun hu=>k323 p30 hu
   let p32:=fun hu=>k258 a0 hu
   let p33:=fun hu=>k114 p28 hu
   let p34:=nn (fun hu=>k44 p32 hu p33)
   let p35:=fun hu=>k294 p34 hu
   let p36:=fun hu=>k409 hu a1
   k66 p31 p35 p36
  have k453:c 50 = 0 → c 51 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k434 hu a1
   let p1:=fun hu=>k447 hu a1
   let p2:=fun hu=>k328 hu
   let p3:=nn (fun hu=>k24 p1 p2 hu)
   let p4:=fun hu=>k203 p3 hu
   let p5:=nn (fun hu=>k62 hu p0 p4)
   let p6:=fun hu=>k129 hu p5
   let p7:=fun hu=>k326 hu
   let p8:=fun hu=>k320 hu a0
   let p9:=fun hu=>k451 hu p8 a1
   let p10:=nn (fun hu=>k12 p7 hu p9)
   let p11:=fun hu=>k142 p10 hu
   let p12:=nn (fun hu=>k339 p5 p11 hu)
   let p13:=fun hu=>k125 hu p12
   let p14:=nn (fun hu=>k9 p6 p13 hu)
   let p15:=fun hu=>k293 hu a0
   let p16:=fun hu=>k452 hu a1
   let p17:=fun hu=>k439 hu a1
   let p18:=nn (fun hu=>k34 p16 p17 hu)
   let p19:=fun hu=>k260 p18 hu
   let p20:=nn (fun hu=>k44 p15 hu p19)
   let p21:=fun hu=>k113 hu p20
   let p22:=fun hu=>k323 hu a0
   let p23:=fun hu=>k448 hu a1
   let p24:=nn (fun hu=>k65 p22 p23 hu)
   let p25:=fun hu=>k120 hu p24
   let p26:=nn (fun hu=>k7 hu p21 p25)
   let p27:=fun hu=>k109 p26 hu
   let p28:=fun hu=>k443 hu a1
   let p29:=nn (fun hu=>k14 p27 p28 hu)
   k123 p14 p29
  have k454:c 51 = 2 → False :=fun a0=>
   let p0:=fun hu=>k453 hu a0
   let p1:=fun hu=>k409 hu a0
   let p2:=nn (fun hu=>k66 p0 hu p1)
   let p3:=fun hu=>k294 hu p2
   let p4:=fun hu=>k452 hu a0
   let p5:=fun hu=>k439 hu a0
   let p6:=nn (fun hu=>k34 p4 p5 hu)
   let p7:=fun hu=>k260 p6 hu
   let p8:=nn (fun hu=>k44 hu p3 p7)
   let p9:=fun hu=>k112 hu p8
   let p10:=nn (fun hu=>k446 hu a0)
   let p11:=fun hu=>k161 hu p10
   let p12:=nn (fun hu=>k396 p6 hu p11 a0)
   let p13:=fun hu=>k197 p12 hu
   let p14:=fun hu=>k434 hu a0
   let p15:=fun hu=>k447 hu a0
   let p16:=fun hu=>k328 hu
   let p17:=nn (fun hu=>k24 p15 p16 hu)
   let p18:=fun hu=>k203 p17 hu
   let p19:=nn (fun hu=>k62 hu p14 p18)
   let p20:=fun hu=>k129 hu p19
   let p21:=fun hu=>k330 hu
   let p22:=fun hu=>k299 hu p10
   let p23:=fun hu=>k321 hu p2
   let p24:=fun hu=>k74 hu p10
   let p25:=nn (fun hu=>k430 p6 p23 hu p24)
   let p26:=fun hu=>k242 p25 hu
   let p27:=nn (fun hu=>k49 p22 hu p26)
   let p28:=fun hu=>k200 p17 hu
   let p29:=nn (fun hu=>k388 p27 p28 hu)
   let p30:=fun hu=>k222 p29 hu
   let p31:=nn (fun hu=>k29 p21 p30 hu)
   let p32:=fun hu=>k128 hu p31
   let p33:=nn (fun hu=>k9 p20 hu p32)
   let p34:=fun hu=>k125 p33 hu
   let p35:=fun hu=>k23 hu p12
   let p36:=fun hu=>k318 hu a0
   let p37:=fun hu=>k449 hu p34 p35 p36
   let p38:=nn (fun hu=>k63 hu p13 p37)
   let p39:=fun hu=>k141 hu a0
   let p40:=fun hu=>k359 p38 hu p39
   let p41:=fun hu=>k263 p6 hu
   let p42:=nn (fun hu=>k48 p40 hu p41)
   let p43:=fun hu=>k116 hu p42
   let p44:=fun hu=>k156 hu p38
   let p45:=fun hu=>k443 hu a0
   let p46:=nn (fun hu=>k14 p44 p45 hu)
   let p47:=fun hu=>k111 hu p46
   k7 p9 p43 p47
  have k455:c 51 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k336 hu
   let p1:=fun hu=>k454 hu
   k67 a0 p0 p1
  have k456:c 39 = 0 → False :=fun a0=>
   let p0:=fun hu=>k311 a0 hu
   k455 p0
  have k457:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k316 a0 hu
   k455 p0
  have k458:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k317 a0 hu
   k455 p0
  have k459:c 41 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k457 hu
   let p1:=fun hu=>k334 hu
   k58 p0 a0 p1
  have k460:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k168 a0 hu
   k459 p0
  have k461:c 20 = 1 → False :=fun a0=>
   let p0:=fun hu=>k234 a0 hu
   k459 p0
  have k462:c 21 = 1 → False :=fun a0=>
   let p0:=fun hu=>k239 a0 hu
   k459 p0
  have k463:c 20 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k461 hu
   k29 p0 p1 a0
  have k464:c 5 = 2 → False :=fun a0=>
   let p0:=fun hu=>k128 a0 hu
   k463 p0
  have k465:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k223 a0 hu
   k463 p0
  have k466:c 46 = 0 → c 40 ≠ 1 → c 50 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k460 hu
   let p1:=fun hu=>k231 hu a2
   let p2:=nn (fun hu=>k438 p0 p1 a0 hu)
   let p3:=fun hu=>k69 p2 hu
   let p4:=fun hu=>k326 hu
   let p5:=fun hu=>k226 hu a0
   let p6:=fun hu=>k465 hu
   let p7:=nn (fun hu=>k27 p5 hu p6)
   let p8:=fun hu=>k142 hu p7
   let p9:=nn (fun hu=>k12 p4 p8 hu)
   let p10:=fun hu=>k145 p9 hu
   let p11:=nn (fun hu=>k450 a2 p3 p10 hu)
   let p12:=fun hu=>k267 hu p11
   let p13:=fun hu=>k72 p2 hu
   let p14:=nn (fun hu=>k384 a0 hu p0)
   let p15:=fun hu=>k161 hu p14
   let p16:=fun hu=>k225 p7 hu
   let p17:=fun hu=>k202 hu a0
   let p18:=fun hu=>k328 hu
   let p19:=nn (fun hu=>k24 p17 p18 hu)
   let p20:=fun hu=>k200 p19 hu
   let p21:=nn (fun hu=>k42 hu p16 p20)
   let p22:=fun hu=>k149 hu p21
   let p23:=fun hu=>k327 hu
   let p24:=nn (fun hu=>k13 p22 p23 hu)
   let p25:=fun hu=>k154 p24 hu
   let p26:=fun hu=>k337 hu p15 a1 p25
   k34 p12 p13 p26
  have k467:c 31 = 1 → c 37 ≠ 2 → c 27 = 2 → c 43 ≠ 2 → c 13 ≠ 2 → c 26 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k297 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a1)
   let p2:=fun hu=>k290 hu p1
   let p3:=fun hu=>k274 hu a0
   let p4:=nn (fun hu=>k38 a5 p3 hu)
   let p5:=fun hu=>k272 p4 hu
   let p6:=nn (fun hu=>k43 p2 hu p5)
   let p7:=fun hu=>k81 hu p6
   let p8:=fun hu=>k248 hu a2
   let p9:=fun hu=>k344 hu p7 p8 a6
   let p10:=fun hu=>k188 hu a0
   let p11:=nn (fun hu=>k21 hu p10 a4)
   let p12:=fun hu=>k184 p11 hu
   let p13:=fun hu=>k254 hu a2
   let p14:=nn (fun hu=>k33 p12 hu p13)
   let p15:=fun hu=>k256 p14 hu
   k60 p9 p15 a3
  have k468:c 37 ≠ 2 → c 27 = 2 → c 27 ≠ 0 → c 43 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k467 hu a0 a1 a3 a4 a6 a7
   let p1:=fun hu=>k281 a1 hu
   let p2:=nn (fun hu=>k46 hu p0 p1)
   let p3:=fun hu=>k187 hu p2
   let p4:=nn (fun hu=>k21 p3 hu a4)
   let p5:=fun hu=>k185 p4 hu
   let p6:=fun hu=>k254 hu a1
   let p7:=nn (fun hu=>k33 hu p5 p6)
   let p8:=fun hu=>k255 p7 hu
   let p9:=nn (fun hu=>k60 p8 hu a3)
   let p10:=fun hu=>k306 hu p9
   let p11:=fun hu=>k84 hu p9
   let p12:=fun hu=>k296 p2 hu
   let p13:=nn (fun hu=>k53 p12 hu a0)
   let p14:=fun hu=>k211 hu p13
   let p15:=nn (fun hu=>k25 a7 p14 hu)
   let p16:=fun hu=>k79 hu p15
   let p17:=nn (fun hu=>k3 hu p11 p16)
   let p18:=fun hu=>k80 p17 hu
   let p19:=fun hu=>k346 hu p0 a6 a0
   let p20:=nn (fun hu=>k43 p18 p19 hu)
   let p21:=fun hu=>k289 p20 hu
   let p22:=nn (fun hu=>k52 hu p10 p21)
   let p23:=fun hu=>k181 hu p22
   let p24:=fun hu=>k272 hu p20
   let p25:=nn (fun hu=>k38 a6 hu p24)
   let p26:=fun hu=>k179 hu p25
   k20 p23 p26 a5
  have k469:c 27 = 2 → c 27 ≠ 0 → c 43 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 0 → c 16 ≠ 0 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k468 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k94 hu p0
   let p2:=nn (fun hu=>k4 a7 hu p1)
   let p3:=fun hu=>k90 p2 hu
   let p4:=nn (fun hu=>k21 hu p3 a3)
   let p5:=fun hu=>k184 p4 hu
   let p6:=fun hu=>k212 hu p0
   let p7:=nn (fun hu=>k25 a6 hu p6)
   let p8:=fun hu=>k78 hu p7
   let p9:=fun hu=>k248 hu a0
   let p10:=fun hu=>k344 hu p8 p9 a6
   let p11:=nn (fun hu=>k60 p10 hu a2)
   let p12:=fun hu=>k256 hu p11
   let p13:=fun hu=>k254 hu a0
   k33 p5 p12 p13
  have k470:c 37 = 2 → c 31 ≠ 1 → c 13 ≠ 2 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k298 hu a0
   let p1:=nn (fun hu=>k46 hu a1 p0)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k94 hu a0
   let p4:=nn (fun hu=>k4 a3 hu p3)
   let p5:=fun hu=>k90 p4 hu
   k21 p2 p5 a2
  have k471:c 1 ≠ 2 → c 29 ≠ 1 → c 23 ≠ 1 → c 43 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k349 hu a2 a0 a6
   let p1:=nn (fun hu=>k60 p0 hu a3)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k84 hu p1
   let p4:=nn (fun hu=>k3 hu p3 a0)
   let p5:=fun hu=>k80 p4 hu
   let p6:=nn (fun hu=>k43 p5 a1 hu)
   let p7:=fun hu=>k289 p6 hu
   let p8:=nn (fun hu=>k52 hu p2 p7)
   let p9:=fun hu=>k181 hu p8
   let p10:=fun hu=>k272 hu p6
   let p11:=nn (fun hu=>k38 a5 hu p10)
   let p12:=fun hu=>k179 hu p11
   k20 p9 p12 a4
  have k472:c 27 ≠ 0 → c 2 ≠ 0 → c 43 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k469 hu a0 a2 a3 a4 a5 a6 a1
   let p1:=nn (fun hu=>k40 a0 hu p0)
   let p2:=fun hu=>k280 p1 hu
   let p3:=fun hu=>k470 hu p2 a3 a1
   let p4:=fun hu=>k346 hu p2 a5 p3
   let p5:=fun hu=>k247 hu p1
   let p6:=nn (fun hu=>k471 hu p4 p5 a2 a4 a5 a6)
   let p7:=fun hu=>k79 p6 hu
   let p8:=nn (fun hu=>k25 a6 hu p7)
   let p9:=fun hu=>k82 p6 hu
   let p10:=fun hu=>k352 hu p9 p2 a5
   let p11:=nn (fun hu=>k53 p10 hu p3)
   k211 p8 p11
  have k473:c 49 = 0 → c 50 = 1 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k175 hu a0
   let p1:=fun hu=>k460 hu
   let p2:=nn (fun hu=>k18 p0 p1 hu)
   let p3:=fun hu=>k174 p2 hu
   let p4:=fun hu=>k458 hu
   let p5:=fun hu=>k171 p2 hu
   let p6:=nn (fun hu=>k59 p4 hu p5)
   let p7:=fun hu=>k314 hu p6
   let p8:=fun hu=>k466 hu p7 a1
   let p9:=fun hu=>k106 hu a0
   let p10:=fun hu=>k394 hu p9
   let p11:=nn (fun hu=>k62 p8 hu p10)
   let p12:=fun hu=>k130 hu p11
   let p13:=fun hu=>k407 hu p3 p12 p0
   let p14:=fun hu=>k102 hu p11
   let p15:=nn (fun hu=>k5 p9 p14 hu)
   let p16:=fun hu=>k100 p15 hu
   let p17:=nn (fun hu=>k14 p13 hu p16)
   let p18:=fun hu=>k157 p17 hu
   let p19:=nn (fun hu=>k63 hu p18 p3)
   let p20:=fun hu=>k95 hu p19
   let p21:=nn (fun hu=>k414 a0 p13 hu p14 a2)
   let p22:=fun hu=>k258 hu p21
   let p23:=fun hu=>k194 hu p6
   let p24:=fun hu=>k110 hu p17
   let p25:=fun hu=>k45 p21 hu
   let p26:=nn (fun hu=>k381 p19 p22 p23 p24 p25 hu)
   let p27:=fun hu=>k140 p26 hu
   let p28:=fun hu=>k137 p26 hu
   let p29:=fun hu=>k134 p26 hu
   let p30:=fun hu=>k276 hu p19
   let p31:=fun hu=>k213 hu p19
   let p32:=nn (fun hu=>k472 hu p20 p27 p28 p29 p30 p31)
   let p33:=fun hu=>k282 p32 hu
   let p34:=fun hu=>k196 hu p19
   let p35:=nn (fun hu=>k22 p34 p23 hu)
   let p36:=fun hu=>k192 p35 hu
   let p37:=nn (fun hu=>k34 p22 hu p36)
   let p38:=fun hu=>k262 p37 hu
   let p39:=fun hu=>k118 hu a0
   let p40:=nn (fun hu=>k7 p39 p24 hu)
   let p41:=fun hu=>k117 p40 hu
   k48 p33 p38 p41
  have k474:c 50 = 1 → c 50 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k473 hu a0 a1
   let p1:=fun hu=>k324 hu a0
   let p2:=nn (fun hu=>k65 p0 p1 hu)
   let p3:=nn (fun hu=>k415 p2 hu)
   let p4:=fun hu=>k102 p3 hu
   let p5:=fun hu=>k6 hu p3
   let p6:=fun hu=>k394 hu p5
   let p7:=nn (fun hu=>k62 hu p4 p6)
   let p8:=fun hu=>k460 hu
   let p9:=nn (fun hu=>k384 p7 hu p8)
   let p10:=fun hu=>k151 hu p9
   let p11:=fun hu=>k327 hu
   let p12:=nn (fun hu=>k13 p10 p11 hu)
   let p13:=fun hu=>k456 hu
   let p14:=nn (fun hu=>k466 p7 hu a0)
   let p15:=fun hu=>k309 hu p14
   let p16:=nn (fun hu=>k56 p13 p15 hu)
   k154 p12 p16
  have k475:c 27 = 0 → c 26 = 2 → c 23 ≠ 2 → c 16 ≠ 0 → c 43 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k246 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a2)
   let p2:=fun hu=>k250 p1 hu
   let p3:=nn (fun hu=>k60 hu p2 a4)
   let p4:=nn (fun hu=>k344 p3 hu a2 a3)
   let p5:=fun hu=>k279 a0 hu
   let p6:=fun hu=>k275 a1 hu
   let p7:=nn (fun hu=>k46 p5 hu p6)
   let p8:=fun hu=>k297 p7 hu
   let p9:=nn (fun hu=>k53 hu p8 a5)
   let p10:=fun hu=>k290 hu p9
   let p11:=fun hu=>k272 a1 hu
   let p12:=nn (fun hu=>k43 p10 hu p11)
   k81 p4 p12
  have k476:c 26 ≠ 0 → c 23 ≠ 2 → c 16 ≠ 0 → c 43 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 1 → c 27 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k38 a0 a6 hu)
   let p1:=fun hu=>k475 hu p0 a1 a2 a3 a8
   let p2:=nn (fun hu=>k40 p1 a7 hu)
   k468 a8 p2 p1 a3 a4 a5 a0 a2
  have k477:c 43 = 0 → c 36 ≠ 1 → c 29 ≠ 0 → c 23 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k344 a0 hu a3 a4)
   let p1:=fun hu=>k81 p0 hu
   let p2:=fun hu=>k305 hu a0
   let p3:=nn (fun hu=>k52 p2 a1 hu)
   let p4:=fun hu=>k289 hu p3
   k43 a2 p1 p4
  have k478:c 23 ≠ 2 → c 16 ≠ 0 → c 37 ≠ 2 → c 43 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k476 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p1:=fun hu=>k178 hu p0
   let p2:=nn (fun hu=>k20 p1 hu a5)
   let p3:=fun hu=>k182 p2 hu
   let p4:=fun hu=>k270 p0 hu
   let p5:=fun hu=>k477 hu p3 p4 a0 a1
   let p6:=nn (fun hu=>k60 p5 hu a3)
   let p7:=fun hu=>k256 hu p6
   let p8:=fun hu=>k250 hu p6
   let p9:=nn (fun hu=>k32 hu p8 a0)
   let p10:=fun hu=>k246 p9 hu
   let p11:=nn (fun hu=>k40 p10 a7 hu)
   let p12:=fun hu=>k254 hu p11
   let p13:=nn (fun hu=>k33 hu p7 p12)
   let p14:=fun hu=>k184 hu p13
   let p15:=fun hu=>k273 p0 hu
   let p16:=fun hu=>k281 p11 hu
   let p17:=nn (fun hu=>k46 p15 hu p16)
   let p18:=fun hu=>k188 hu p17
   k21 p14 p18 a4
  have k479:c 16 ≠ 0 → c 43 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 1 → c 27 ≠ 1 → c 16 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k25 a0 a6 hu)
   let p1:=fun hu=>k207 p0 hu
   k478 p1 a0 a7 a1 a2 a3 a4 a5
  have k480:c 26 = 0 → c 36 ≠ 0 → c 29 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a0
   let p1:=nn (fun hu=>k20 p0 hu a3)
   let p2:=fun hu=>k182 p1 hu
   let p3:=fun hu=>k270 a0 hu
   let p4:=nn (fun hu=>k43 p3 a2 hu)
   let p5:=fun hu=>k289 p4 hu
   k52 a1 p2 p5
  have k481:c 43 = 0 → c 31 ≠ 1 → c 29 ≠ 1 → c 13 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 1 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k255 hu a0
   let p1:=fun hu=>k305 hu a0
   let p2:=fun hu=>k480 hu p1 a2 a4
   let p3:=nn (fun hu=>k38 p2 a5 hu)
   let p4:=fun hu=>k275 p3 hu
   let p5:=nn (fun hu=>k46 hu a1 p4)
   let p6:=fun hu=>k187 hu p5
   let p7:=nn (fun hu=>k21 p6 hu a3)
   let p8:=fun hu=>k185 p7 hu
   let p9:=fun hu=>k279 hu p5
   let p10:=nn (fun hu=>k40 p9 a6 hu)
   let p11:=fun hu=>k254 hu p10
   k33 p0 p8 p11
  have k482:c 43 ≠ 2 → c 37 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 26 ≠ 1 → c 27 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k479 hu a0 a2 a3 a4 a5 a6 a1)
   let p1:=fun hu=>k210 p0 hu
   let p2:=nn (fun hu=>k53 p1 hu a1)
   let p3:=fun hu=>k291 hu p2
   let p4:=fun hu=>k77 hu p0
   let p5:=fun hu=>k297 hu p2
   let p6:=fun hu=>k481 hu p5 p3 a2 a3 a4 a5
   let p7:=nn (fun hu=>k60 p6 hu a0)
   let p8:=fun hu=>k84 hu p7
   let p9:=nn (fun hu=>k3 p4 p8 hu)
   let p10:=fun hu=>k82 p9 hu
   let p11:=nn (fun hu=>k43 hu p3 p10)
   let p12:=fun hu=>k270 hu p11
   let p13:=nn (fun hu=>k38 p12 a4 hu)
   let p14:=fun hu=>k205 p0 hu
   let p15:=fun hu=>k250 hu p7
   let p16:=nn (fun hu=>k32 p14 p15 hu)
   let p17:=fun hu=>k248 p16 hu
   let p18:=nn (fun hu=>k40 hu a5 p17)
   let p19:=fun hu=>k279 p18 hu
   let p20:=nn (fun hu=>k46 p19 p5 hu)
   k275 p13 p20
  have k483:c 46 = 0 → c 50 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k293 hu a1
   let p1:=fun hu=>k129 hu a0
   let p2:=fun hu=>k464 hu
   let p3:=nn (fun hu=>k9 p1 hu p2)
   let p4:=fun hu=>k122 p3 hu
   let p5:=fun hu=>k101 hu a0
   let p6:=fun hu=>k323 hu a1
   let p7:=fun hu=>k329 hu
   let p8:=fun hu=>k230 hu a1
   let p9:=fun hu=>k326 hu
   let p10:=fun hu=>k226 hu a0
   let p11:=fun hu=>k465 hu
   let p12:=nn (fun hu=>k27 p10 hu p11)
   let p13:=fun hu=>k142 hu p12
   let p14:=nn (fun hu=>k12 p9 p13 hu)
   let p15:=fun hu=>k145 p14 hu
   let p16:=nn (fun hu=>k28 p8 hu p15)
   let p17:=fun hu=>k216 hu p16
   let p18:=nn (fun hu=>k26 p7 p17 hu)
   let p19:=fun hu=>k221 p18 hu
   let p20:=nn (fun hu=>k65 p6 hu p19)
   let p21:=fun hu=>k107 hu p20
   let p22:=nn (fun hu=>k5 p5 p21 hu)
   let p23:=fun hu=>k100 p22 hu
   let p24:=nn (fun hu=>k14 hu p4 p23)
   let p25:=fun hu=>k109 hu p24
   let p26:=fun hu=>k119 hu p20
   let p27:=nn (fun hu=>k7 p25 p26 hu)
   let p28:=fun hu=>k114 p27 hu
   let p29:=nn (fun hu=>k44 p0 hu p28)
   let p30:=fun hu=>k259 hu p29
   let p31:=fun hu=>k460 hu
   let p32:=nn (fun hu=>k384 a0 hu p31)
   let p33:=fun hu=>k161 hu p32
   let p34:=fun hu=>k456 hu
   let p35:=fun hu=>k225 p12 hu
   let p36:=fun hu=>k202 hu a0
   let p37:=fun hu=>k328 hu
   let p38:=nn (fun hu=>k24 p36 p37 hu)
   let p39:=fun hu=>k200 p38 hu
   let p40:=nn (fun hu=>k42 hu p35 p39)
   let p41:=fun hu=>k149 hu p40
   let p42:=fun hu=>k327 hu
   let p43:=nn (fun hu=>k13 p41 p42 hu)
   let p44:=fun hu=>k154 p43 hu
   let p45:=nn (fun hu=>k56 p34 hu p44)
   let p46:=fun hu=>k309 p45 hu
   let p47:=fun hu=>k337 hu p33 p46 p44
   let p48:=nn (fun hu=>k34 hu p30 p47)
   let p49:=fun hu=>k261 p48 hu
   let p50:=fun hu=>k117 p27 hu
   let p51:=nn (fun hu=>k48 p49 hu p50)
   let p52:=fun hu=>k283 hu p51
   let p53:=fun hu=>k156 p24 hu
   let p54:=fun hu=>k190 hu p48
   let p55:=fun hu=>k264 p48 hu
   let p56:=nn (fun hu=>k57 p55 p46 hu)
   let p57:=fun hu=>k315 p56 hu
   let p58:=fun hu=>k449 hu p31 p54 p57
   let p59:=nn (fun hu=>k63 p53 hu p58)
   let p60:=nn (fun hu=>k376 p52 p59 hu)
   let p61:=fun hu=>k140 p60 hu
   let p62:=fun hu=>k235 hu p48
   let p63:=fun hu=>k462 hu
   let p64:=nn (fun hu=>k30 p62 p63 hu)
   let p65:=fun hu=>k237 p64 hu
   let p66:=fun hu=>k137 p60 hu
   let p67:=fun hu=>k134 p60 hu
   let p68:=fun hu=>k277 hu p59
   let p69:=fun hu=>k209 hu p51
   k482 p61 p65 p66 p67 p68 p52 p69
  have k484:c 8 = 2 → c 46 = 1 → c 25 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k474 hu a3
   let p1:=nn (fun hu=>k66 hu p0 a3)
   let p2:=fun hu=>k323 hu p1
   let p3:=fun hu=>k102 hu a1
   let p4:=fun hu=>k415 hu p3
   let p5:=nn (fun hu=>k65 p2 hu p4)
   let p6:=fun hu=>k150 a0 hu
   let p7:=fun hu=>k227 hu a1
   let p8:=fun hu=>k388 hu p6 p7
   let p9:=nn (fun hu=>k413 p5 hu p8 a3)
   let p10:=fun hu=>k242 p9 hu
   let p11:=fun hu=>k465 hu
   let p12:=nn (fun hu=>k27 hu p7 p11)
   let p13:=fun hu=>k224 p12 hu
   let p14:=fun hu=>k441 hu p10 p13
   let p15:=fun hu=>k152 a0 hu
   let p16:=nn (fun hu=>k55 p14 hu p15)
   let p17:=fun hu=>k75 hu p16
   let p18:=fun hu=>k70 hu p9
   let p19:=nn (fun hu=>k2 hu p17 p18)
   let p20:=fun hu=>k320 hu p1
   let p21:=fun hu=>k245 p9 hu
   let p22:=nn (fun hu=>k61 p20 hu p21)
   let p23:=fun hu=>k268 hu p22
   let p24:=nn (fun hu=>k34 hu p23 a2)
   k71 p19 p24
  have k485:c 25 = 1 → c 46 = 1 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k474 hu a2
   let p1:=nn (fun hu=>k66 hu p0 a2)
   let p2:=fun hu=>k323 hu p1
   let p3:=fun hu=>k102 hu a1
   let p4:=fun hu=>k415 hu p3
   let p5:=nn (fun hu=>k65 p2 hu p4)
   let p6:=fun hu=>k320 hu p1
   let p7:=fun hu=>k268 a0 hu
   let p8:=nn (fun hu=>k61 p6 p7 hu)
   let p9:=fun hu=>k245 hu p8
   let p10:=nn (fun hu=>k413 p5 p9 hu a2)
   let p11:=fun hu=>k241 hu p10
   let p12:=nn (fun hu=>k31 hu p11 p9)
   let p13:=fun hu=>k68 hu p12
   let p14:=fun hu=>k72 hu a0
   let p15:=fun hu=>k327 hu
   let p16:=fun hu=>k37 a0 hu
   let p17:=fun hu=>k484 hu a1 p16 a2
   let p18:=nn (fun hu=>k13 hu p15 p17)
   let p19:=fun hu=>k151 p18 hu
   let p20:=fun hu=>k300 p10 hu
   let p21:=nn (fun hu=>k55 p19 p20 hu)
   let p22:=fun hu=>k76 hu p21
   k2 p13 p14 p22
  have k486:c 39 ≠ 2 → c 10 ≠ 0 → c 0 ≠ 0 → c 28 ≠ 0 → c 49 = 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k324 a4 hu
   let p1:=nn (fun hu=>k66 hu p0 a5)
   let p2:=fun hu=>k230 hu p1
   let p3:=fun hu=>k329 hu
   let p4:=fun hu=>k220 hu a4
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k217 p5 hu
   let p7:=nn (fun hu=>k28 p2 hu p6)
   let p8:=fun hu=>k229 p7 hu
   let p9:=fun hu=>k361 hu p8 p6
   let p10:=fun hu=>k441 hu p9 a3
   let p11:=fun hu=>k379 hu a1 a0
   let p12:=nn (fun hu=>k55 p10 hu p11)
   let p13:=fun hu=>k75 hu p12
   let p14:=nn (fun hu=>k2 a2 p13 hu)
   let p15:=fun hu=>k300 hu p12
   let p16:=nn (fun hu=>k413 a4 hu p15 a5)
   k70 p14 p16
  have k487:c 46 = 1 → c 40 ≠ 1 → c 25 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k485 hu a0 a3
   let p1:=nn (fun hu=>k34 hu p0 a2)
   let p2:=fun hu=>k264 p1 hu
   let p3:=nn (fun hu=>k57 p2 a1 hu)
   let p4:=fun hu=>k310 hu p3
   let p5:=fun hu=>k159 hu p1
   let p6:=fun hu=>k71 hu p1
   let p7:=fun hu=>k327 hu
   let p8:=fun hu=>k484 hu a0 a2 a3
   let p9:=nn (fun hu=>k13 hu p7 p8)
   let p10:=fun hu=>k149 p9 hu
   let p11:=fun hu=>k474 hu a3
   let p12:=nn (fun hu=>k66 hu p11 a3)
   let p13:=fun hu=>k323 hu p12
   let p14:=fun hu=>k102 hu a0
   let p15:=fun hu=>k415 hu p14
   let p16:=nn (fun hu=>k65 p13 hu p15)
   k486 p4 p5 p6 p10 p16 a3
  have k488:c 25 = 0 → c 49 = 1 → c 28 ≠ 0 → c 40 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k159 hu a0
   let p1:=fun hu=>k71 hu a0
   let p2:=nn (fun hu=>k486 hu p0 p1 a2 a1 a4)
   let p3:=fun hu=>k264 a0 hu
   let p4:=nn (fun hu=>k57 p3 a3 hu)
   k310 p2 p4
  have k489:c 40 ≠ 1 → c 25 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k474 hu a2
   let p1:=nn (fun hu=>k66 hu p0 a2)
   let p2:=fun hu=>k230 hu p1
   let p3:=fun hu=>k329 hu
   let p4:=fun hu=>k483 hu p1
   let p5:=fun hu=>k487 hu a0 a1 a2
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=nn (fun hu=>k394 p6 hu)
   let p8:=fun hu=>k104 p7 hu
   let p9:=fun hu=>k335 hu
   let p10:=nn (fun hu=>k64 p8 hu p9)
   let p11:=fun hu=>k219 hu p10
   let p12:=nn (fun hu=>k26 p3 p11 hu)
   let p13:=fun hu=>k217 p12 hu
   let p14:=nn (fun hu=>k28 p2 hu p13)
   let p15:=fun hu=>k229 p14 hu
   let p16:=fun hu=>k320 hu p1
   let p17:=fun hu=>k328 hu
   let p18:=fun hu=>k203 hu p6
   let p19:=nn (fun hu=>k24 hu p17 p18)
   let p20:=nn (fun hu=>k444 p19 hu p5)
   let p21:=fun hu=>k199 p19 hu
   let p22:=fun hu=>k488 hu p20 p21 a0 a2
   let p23:=nn (fun hu=>k34 p22 hu a1)
   let p24:=fun hu=>k268 p23 hu
   let p25:=nn (fun hu=>k61 p16 p24 hu)
   let p26:=fun hu=>k245 hu p25
   let p27:=nn (fun hu=>k31 hu p15 p26)
   let p28:=fun hu=>k68 hu p27
   let p29:=fun hu=>k72 hu p23
   let p30:=nn (fun hu=>k413 p20 p26 hu a2)
   let p31:=fun hu=>k50 p30 hu
   let p32:=fun hu=>k441 hu p31 p21
   let p33:=fun hu=>k300 p30 hu
   let p34:=nn (fun hu=>k55 p32 p33 hu)
   let p35:=fun hu=>k76 hu p34
   k2 p28 p29 p35
  have k490:c 47 = 1 → c 31 ≠ 2 → c 16 ≠ 2 → c 2 ≠ 2 → c 27 ≠ 1 → c 13 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k96 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a3)
   let p2:=fun hu=>k89 p1 hu
   let p3:=nn (fun hu=>k21 p2 hu a5)
   let p4:=fun hu=>k188 p3 hu
   let p5:=nn (fun hu=>k46 hu p4 a1)
   let p6:=fun hu=>k279 hu p5
   let p7:=fun hu=>k214 hu a0
   let p8:=nn (fun hu=>k25 hu p7 a2)
   let p9:=fun hu=>k205 p8 hu
   let p10:=fun hu=>k374 hu p9 p2 a1 a4
   let p11:=nn (fun hu=>k60 hu p10 a6)
   let p12:=fun hu=>k255 hu p11
   let p13:=fun hu=>k185 p3 hu
   let p14:=nn (fun hu=>k33 p12 p13 hu)
   let p15:=fun hu=>k254 p14 hu
   k40 p6 a4 p15
  have k491:c 47 = 2 → c 9 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k460 hu
   let p1:=fun hu=>k174 hu a0
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k158 hu a0
   let p4:=nn (fun hu=>k14 a1 hu p3)
   let p5:=fun hu=>k122 hu p4
   k411 p2 p5
  have k492:c 47 = 0 → c 16 ≠ 2 → c 13 ≠ 2 → c 43 ≠ 2 → c 12 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k458 hu
   let p1:=fun hu=>k172 hu a0
   let p2:=fun hu=>k460 hu
   let p3:=nn (fun hu=>k18 p1 p2 hu)
   let p4:=fun hu=>k171 p3 hu
   let p5:=nn (fun hu=>k59 p0 hu p4)
   let p6:=fun hu=>k314 hu p5
   let p7:=fun hu=>k95 hu a0
   let p8:=fun hu=>k276 hu a0
   let p9:=fun hu=>k213 hu a0
   let p10:=nn (fun hu=>k472 hu p7 a3 a2 a4 p8 p9)
   let p11:=fun hu=>k282 p10 hu
   let p12:=nn (fun hu=>k25 p9 hu a1)
   let p13:=fun hu=>k209 p12 hu
   let p14:=nn (fun hu=>k48 p11 p13 hu)
   let p15:=fun hu=>k263 hu p14
   k489 p6 p15 a5
  have k493:c 47 = 2 → c 46 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k460 hu
   let p1:=fun hu=>k174 hu a0
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=nn (fun hu=>k411 p2 hu)
   let p4:=nn (fun hu=>k491 a0 hu)
   let p5:=fun hu=>k98 hu p4
   let p6:=fun hu=>k394 hu p5
   let p7:=nn (fun hu=>k62 a1 hu p6)
   k130 p3 p7
  have k494:c 47 = 0 → c 26 ≠ 1 → c 13 ≠ 2 → c 43 ≠ 2 → c 12 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k95 hu a0
   let p1:=fun hu=>k276 hu a0
   let p2:=fun hu=>k213 hu a0
   let p3:=nn (fun hu=>k472 hu p0 a3 a2 a4 p1 p2)
   let p4:=nn (fun hu=>k38 p1 a1 hu)
   let p5:=nn (fun hu=>k492 a0 hu a2 a3 a4 a5)
   let p6:=fun hu=>k207 p5 hu
   let p7:=fun hu=>k212 p5 hu
   k475 p3 p4 p6 p2 a3 p7
  have k495:c 11 ≠ 0 → c 4 ≠ 0 → c 9 ≠ 1 → c 50 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 hu a3
   let p1:=fun hu=>k460 hu
   let p2:=nn (fun hu=>k18 a0 p1 hu)
   let p3:=fun hu=>k177 p2 hu
   let p4:=nn (fun hu=>k65 p0 hu p3)
   let p5:=fun hu=>k119 hu p4
   let p6:=nn (fun hu=>k7 a1 p5 hu)
   let p7:=fun hu=>k111 p6 hu
   let p8:=nn (fun hu=>k14 hu a2 p7)
   let p9:=fun hu=>k483 hu a3
   let p10:=fun hu=>k493 hu p9
   let p11:=nn (fun hu=>k407 p8 p10 hu a0)
   let p12:=fun hu=>k98 hu p8
   let p13:=fun hu=>k394 hu p12
   let p14:=nn (fun hu=>k62 p9 hu p13)
   k130 p11 p14
  have k496:c 4 ≠ 0 → c 9 ≠ 1 → c 50 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k483 hu a2
   let p2:=nn (fun hu=>k495 hu a0 a1 a2)
   let p3:=nn (fun hu=>k411 p2 hu)
   let p4:=fun hu=>k130 p3 hu
   let p5:=nn (fun hu=>k62 p1 p4 hu)
   let p6:=fun hu=>k203 hu p5
   let p7:=nn (fun hu=>k24 hu p0 p6)
   let p8:=nn (fun hu=>k444 p7 hu p4)
   let p9:=fun hu=>k119 hu p8
   let p10:=nn (fun hu=>k394 p5 hu)
   let p11:=fun hu=>k98 p10 hu
   let p12:=nn (fun hu=>k14 p11 a1 hu)
   let p13:=fun hu=>k111 hu p12
   k7 a0 p9 p13
  have k497:c 25 ≠ 2 → c 14 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k489 hu a0 a2)
   let p1:=fun hu=>k265 hu p0
   let p2:=nn (fun hu=>k34 hu p1 a0)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k458 hu
   let p5:=fun hu=>k314 p0 hu
   let p6:=nn (fun hu=>k59 p4 p5 hu)
   let p7:=fun hu=>k195 hu p6
   k22 p3 a1 p7
  have k498:c 26 ≠ 1 → c 13 ≠ 2 → c 43 ≠ 2 → c 12 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k494 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k474 hu a4
   let p2:=nn (fun hu=>k66 hu p1 a4)
   let p3:=fun hu=>k483 hu p2
   let p4:=fun hu=>k493 hu p3
   let p5:=nn (fun hu=>k63 p0 hu p4)
   let p6:=fun hu=>k157 hu p5
   let p7:=nn (fun hu=>k496 hu p6 p2)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k197 hu p5
   let p10:=nn (fun hu=>k497 hu p9 a4)
   let p11:=fun hu=>k263 p10 hu
   let p12:=nn (fun hu=>k48 p8 hu p11)
   let p13:=fun hu=>k283 hu p12
   let p14:=fun hu=>k214 hu p5
   let p15:=nn (fun hu=>k482 a2 hu a1 a3 a0 p13 p14)
   let p16:=fun hu=>k298 hu p15
   let p17:=fun hu=>k212 hu p15
   let p18:=fun hu=>k94 hu p15
   k490 p5 p16 p17 p18 p13 a1 a2
  have k499:c 47 = 0 → c 50 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k196 hu a0
   let p1:=fun hu=>k458 hu
   let p2:=fun hu=>k172 hu a0
   let p3:=fun hu=>k460 hu
   let p4:=nn (fun hu=>k18 p2 p3 hu)
   let p5:=fun hu=>k171 p4 hu
   let p6:=nn (fun hu=>k59 p1 hu p5)
   let p7:=fun hu=>k194 hu p6
   let p8:=nn (fun hu=>k22 p0 p7 hu)
   let p9:=fun hu=>k314 hu p6
   let p10:=nn (fun hu=>k489 p9 hu a1)
   k192 p8 p10
  have k500:c 50 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k499 hu a1
   let p1:=nn (fun hu=>k66 hu a0 a1)
   let p2:=fun hu=>k483 hu p1
   let p3:=fun hu=>k493 hu p2
   let p4:=nn (fun hu=>k63 p0 hu p3)
   let p5:=fun hu=>k277 hu p4
   let p6:=fun hu=>k157 hu p4
   let p7:=nn (fun hu=>k496 hu p6 p1)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k197 hu p4
   let p10:=nn (fun hu=>k497 hu p9 a1)
   let p11:=fun hu=>k36 hu p10
   let p12:=fun hu=>k8 p7 hu
   let p13:=fun hu=>k260 p10 hu
   let p14:=nn (fun hu=>k382 p8 p4 p11 p12 p13 hu)
   let p15:=fun hu=>k137 p14 hu
   let p16:=fun hu=>k140 p14 hu
   let p17:=fun hu=>k134 p14 hu
   k498 p5 p15 p16 p17 a1
  have k501:c 50 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k474 hu a0
   k500 p0 a0
  have k502:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=fun hu=>k474 hu p0
   k500 p1 p0
  have k503:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k295 a0 hu
   let p1:=fun hu=>k474 hu p0
   k500 p1 p0
  have k504:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k322 a0 hu
   let p1:=fun hu=>k474 hu p0
   k500 p1 p0
  have k505:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k325 a0 hu
   let p1:=fun hu=>k474 hu p0
   k500 p1 p0
  have k506:c 32 ≠ 0 → c 25 = 2 → c 47 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k263 a1 hu
   let p1:=nn (fun hu=>k48 a0 hu p0)
   let p2:=fun hu=>k283 hu p1
   let p3:=nn (fun hu=>k376 p2 a2 hu)
   let p4:=fun hu=>k140 p3 hu
   let p5:=fun hu=>k137 p3 hu
   let p6:=fun hu=>k134 p3 hu
   let p7:=fun hu=>k277 hu a2
   let p8:=fun hu=>k214 hu a2
   let p9:=nn (fun hu=>k482 p4 hu p5 p6 p7 p2 p8)
   let p10:=fun hu=>k298 hu p9
   let p11:=fun hu=>k212 hu p9
   let p12:=fun hu=>k94 hu p9
   k490 a2 p10 p11 p12 p2 p5 p4
  have k507:c 38 = 0 → c 10 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k456 hu
   let p1:=fun hu=>k161 hu a0
   let p2:=nn (fun hu=>k17 p1 hu a1)
   let p3:=fun hu=>k165 p2 hu
   let p4:=fun hu=>k151 hu a0
   let p5:=fun hu=>k327 hu
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k154 p6 hu
   k56 p0 p3 p7
  have k508:c 9 = 0 → c 46 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k121 hu a0
   let p1:=fun hu=>k464 hu
   let p2:=nn (fun hu=>k9 p0 hu p1)
   let p3:=fun hu=>k98 hu a0
   let p4:=fun hu=>k394 hu p3
   let p5:=nn (fun hu=>k62 a1 hu p4)
   k130 p2 p5
  have k509:c 25 = 2 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k506 hu a0 a1)
   let p1:=fun hu=>k115 hu p0
   let p2:=fun hu=>k160 hu a0
   let p3:=fun hu=>k507 hu p2
   let p4:=fun hu=>k173 hu a1
   let p5:=fun hu=>k384 hu p3 p4
   let p6:=fun hu=>k508 hu p5
   let p7:=fun hu=>k157 hu a1
   let p8:=nn (fun hu=>k14 p6 p7 hu)
   let p9:=fun hu=>k111 hu p8
   let p10:=nn (fun hu=>k7 p1 hu p9)
   let p11:=fun hu=>k119 p10 hu
   let p12:=fun hu=>k505 hu
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=fun hu=>k106 hu p13
   let p15:=fun hu=>k100 hu p8
   let p16:=nn (fun hu=>k5 p14 hu p15)
   let p17:=fun hu=>k394 hu p14
   let p18:=nn (fun hu=>k62 p5 hu p17)
   k102 p16 p18
  have k510:c 3 ≠ 0 → c 3 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k5 a0 hu a1)
   let p1:=fun hu=>k102 p0 hu
   let p2:=fun hu=>k394 hu a0
   k62 a2 p1 p2
  have k511:c 46 ≠ 0 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k508 hu a0
   let p1:=fun hu=>k157 hu a1
   let p2:=nn (fun hu=>k14 p0 p1 hu)
   let p3:=fun hu=>k100 hu p2
   let p4:=nn (fun hu=>k510 hu p3 a0)
   let p5:=fun hu=>k106 p4 hu
   let p6:=fun hu=>k505 hu
   let p7:=nn (fun hu=>k65 p5 hu p6)
   let p8:=fun hu=>k119 hu p7
   let p9:=fun hu=>k111 hu p2
   let p10:=nn (fun hu=>k7 hu p8 p9)
   let p11:=fun hu=>k112 p10 hu
   let p12:=fun hu=>k503 hu
   let p13:=nn (fun hu=>k44 p11 hu p12)
   let p14:=fun hu=>k259 hu p13
   let p15:=fun hu=>k509 hu a1
   let p16:=nn (fun hu=>k34 hu p14 p15)
   let p17:=nn (fun hu=>k501 hu)
   let p18:=fun hu=>k264 p16 hu
   let p19:=fun hu=>k458 hu
   let p20:=fun hu=>k190 hu p16
   let p21:=fun hu=>k197 hu a1
   let p22:=nn (fun hu=>k22 p20 p21 hu)
   let p23:=fun hu=>k195 p22 hu
   let p24:=nn (fun hu=>k59 p19 hu p23)
   let p25:=fun hu=>k314 hu p24
   let p26:=nn (fun hu=>k57 p18 p25 hu)
   let p27:=fun hu=>k310 hu p26
   let p28:=nn (fun hu=>k380 p16 hu p17 p27)
   let p29:=fun hu=>k267 p16 hu
   let p30:=fun hu=>k504 hu
   let p31:=nn (fun hu=>k61 p29 hu p30)
   let p32:=fun hu=>k244 hu p31
   let p33:=fun hu=>k502 hu
   let p34:=fun hu=>k361 hu p32 p33
   let p35:=nn (fun hu=>k441 p28 p34 hu)
   let p36:=fun hu=>k199 hu p35
   let p37:=fun hu=>k328 hu
   let p38:=nn (fun hu=>k24 p36 p37 hu)
   let p39:=nn (fun hu=>k408 p28 p14 hu p17)
   let p40:=fun hu=>k227 p39 hu
   let p41:=nn (fun hu=>k62 a0 p40 hu)
   k203 p38 p41
  have k512:c 9 = 2 → c 47 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k511 hu a1)
   let p1:=fun hu=>k173 hu a1
   let p2:=nn (fun hu=>k384 p0 hu p1)
   let p3:=fun hu=>k74 hu p2
   let p4:=fun hu=>k299 hu p2
   let p5:=fun hu=>k326 hu
   let p6:=nn (fun hu=>k339 p0 hu p1)
   let p7:=fun hu=>k142 hu p6
   let p8:=nn (fun hu=>k12 p5 p7 hu)
   let p9:=fun hu=>k147 p8 hu
   let p10:=nn (fun hu=>k49 p4 hu p9)
   let p11:=fun hu=>k241 hu p10
   let p12:=fun hu=>k504 hu
   let p13:=fun hu=>k395 hu p3 p11 p12
   let p14:=fun hu=>k509 hu a1
   let p15:=nn (fun hu=>k34 hu p13 p14)
   let p16:=fun hu=>k101 hu p0
   let p17:=fun hu=>k100 hu a0
   let p18:=nn (fun hu=>k5 p16 hu p17)
   let p19:=fun hu=>k107 p18 hu
   let p20:=fun hu=>k505 hu
   let p21:=nn (fun hu=>k65 hu p19 p20)
   let p22:=fun hu=>k118 hu p21
   let p23:=fun hu=>k111 hu a0
   let p24:=nn (fun hu=>k7 p22 hu p23)
   let p25:=fun hu=>k113 p24 hu
   let p26:=fun hu=>k503 hu
   let p27:=nn (fun hu=>k44 hu p25 p26)
   k258 p15 p27
  have k513:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k512 hu a0
   let p1:=nn (fun hu=>k511 hu a0)
   let p2:=fun hu=>k173 hu a0
   let p3:=nn (fun hu=>k384 p1 hu p2)
   let p4:=fun hu=>k74 hu p3
   let p5:=fun hu=>k299 hu p3
   let p6:=fun hu=>k326 hu
   let p7:=nn (fun hu=>k339 p1 hu p2)
   let p8:=fun hu=>k142 hu p7
   let p9:=nn (fun hu=>k12 p6 p8 hu)
   let p10:=fun hu=>k147 p9 hu
   let p11:=nn (fun hu=>k49 p5 hu p10)
   let p12:=fun hu=>k241 hu p11
   let p13:=fun hu=>k504 hu
   let p14:=fun hu=>k395 hu p4 p12 p13
   let p15:=fun hu=>k509 hu a0
   let p16:=nn (fun hu=>k34 hu p14 p15)
   let p17:=fun hu=>k261 p16 hu
   let p18:=fun hu=>k258 p16 hu
   let p19:=fun hu=>k503 hu
   let p20:=nn (fun hu=>k44 p18 hu p19)
   let p21:=fun hu=>k113 hu p20
   let p22:=nn (fun hu=>k377 a0 p0 p17 p21 hu)
   let p23:=fun hu=>k140 p22 hu
   let p24:=fun hu=>k235 hu p16
   let p25:=fun hu=>k462 hu
   let p26:=nn (fun hu=>k30 p24 p25 hu)
   let p27:=fun hu=>k237 p26 hu
   let p28:=fun hu=>k137 p22 hu
   let p29:=fun hu=>k134 p22 hu
   let p30:=fun hu=>k277 hu a0
   let p31:=fun hu=>k214 hu a0
   let p32:=nn (fun hu=>k482 p23 p27 p28 p29 p30 hu p31)
   let p33:=fun hu=>k157 hu a0
   let p34:=nn (fun hu=>k14 hu p33 p0)
   let p35:=fun hu=>k109 hu p34
   let p36:=nn (fun hu=>k7 p35 p21 hu)
   let p37:=fun hu=>k117 p36 hu
   let p38:=nn (fun hu=>k48 p17 hu p37)
   k283 p32 p38
  have k514:c 25 = 1 → c 32 ≠ 2 → c 4 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=nn (fun hu=>k48 hu p0 a1)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k513 hu
   let p4:=nn (fun hu=>k63 hu p3 a3)
   let p5:=fun hu=>k95 hu p4
   let p6:=nn (fun hu=>k359 p4 p1 hu)
   let p7:=fun hu=>k140 p6 hu
   let p8:=fun hu=>k137 p6 hu
   let p9:=fun hu=>k134 p6 hu
   let p10:=fun hu=>k276 hu p4
   let p11:=fun hu=>k208 hu p1
   k472 p2 p5 p7 p8 p9 p10 p11
  have k515:c 25 ≠ 1 → c 25 ≠ 2 → c 40 ≠ 1 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k34 hu a0 a1)
   let p1:=nn (fun hu=>k489 a2 a1 hu)
   let p2:=fun hu=>k264 p0 hu
   let p3:=nn (fun hu=>k57 p2 a2 hu)
   let p4:=fun hu=>k310 hu p3
   let p5:=nn (fun hu=>k380 p0 hu p1 p4)
   k408 p5 a0 a3 p1
  have k516:c 9 = 1 → c 4 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=fun hu=>k15 hu a0
   let p2:=fun hu=>k491 hu p1
   let p3:=nn (fun hu=>k63 hu p0 p2)
   let p4:=fun hu=>k196 hu p3
   let p5:=fun hu=>k458 hu
   let p6:=fun hu=>k122 hu a0
   let p7:=fun hu=>k411 hu p6
   let p8:=fun hu=>k460 hu
   let p9:=nn (fun hu=>k18 p7 p8 hu)
   let p10:=fun hu=>k171 p9 hu
   let p11:=nn (fun hu=>k59 p5 hu p10)
   let p12:=fun hu=>k194 hu p11
   let p13:=nn (fun hu=>k22 p4 p12 hu)
   let p14:=fun hu=>k192 p13 hu
   let p15:=fun hu=>k314 hu p11
   let p16:=fun hu=>k464 hu
   let p17:=nn (fun hu=>k9 hu p6 p16)
   let p18:=fun hu=>k129 p17 hu
   let p19:=nn (fun hu=>k62 p18 hu a2)
   let p20:=fun hu=>k227 hu p19
   let p21:=nn (fun hu=>k515 hu p14 p15 p20)
   let p22:=fun hu=>k259 p21 hu
   let p23:=fun hu=>k503 hu
   let p24:=nn (fun hu=>k44 hu p22 p23)
   let p25:=fun hu=>k112 hu p24
   let p26:=nn (fun hu=>k514 p21 hu a1 p2)
   let p27:=fun hu=>k117 hu p26
   k7 p25 a1 p27
  have k517:c 9 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k508 a0 hu)
   let p1:=fun hu=>k460 hu
   let p2:=nn (fun hu=>k384 p0 hu p1)
   let p3:=fun hu=>k74 hu p2
   let p4:=fun hu=>k299 hu p2
   let p5:=fun hu=>k326 hu
   let p6:=nn (fun hu=>k339 p0 hu p1)
   let p7:=fun hu=>k142 hu p6
   let p8:=nn (fun hu=>k12 p5 p7 hu)
   let p9:=fun hu=>k147 p8 hu
   let p10:=nn (fun hu=>k49 p4 hu p9)
   let p11:=fun hu=>k241 hu p10
   let p12:=fun hu=>k504 hu
   let p13:=fun hu=>k395 hu p3 p11 p12
   let p14:=nn (fun hu=>k507 p2 hu)
   let p15:=fun hu=>k160 p14 hu
   let p16:=nn (fun hu=>k34 hu p13 p15)
   let p17:=fun hu=>k264 p16 hu
   let p18:=fun hu=>k456 hu
   let p19:=fun hu=>k166 p14 hu
   let p20:=nn (fun hu=>k56 p18 hu p19)
   let p21:=fun hu=>k309 p20 hu
   let p22:=nn (fun hu=>k57 p17 p21 hu)
   let p23:=fun hu=>k156 a0 hu
   let p24:=fun hu=>k513 hu
   let p25:=nn (fun hu=>k63 p23 p24 hu)
   let p26:=fun hu=>k190 hu p16
   let p27:=nn (fun hu=>k449 p25 p1 p26 hu)
   k315 p22 p27
  have k518:c 47 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k491 a0 hu)
   k517 p0
  have k519:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k513 hu
   let p1:=fun hu=>k518 hu
   k63 a0 p0 p1
  have k520:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k95 a0 hu
   k519 p0
  have k521:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k172 a0 hu
   k519 p0
  have k522:c 14 = 0 → False :=fun a0=>
   let p0:=fun hu=>k196 a0 hu
   k519 p0
  have k523:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k213 a0 hu
   k519 p0
  have k524:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k276 a0 hu
   k519 p0
  have k525:c 11 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k521 hu
   let p1:=fun hu=>k460 hu
   k18 p0 p1 a0
  have k526:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k171 hu a0
   k525 p0
  have k527:c 42 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k458 hu
   let p1:=fun hu=>k526 hu
   k59 p0 a0 p1
  have k528:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k194 a0 hu
   k527 p0
  have k529:c 40 = 1 → False :=fun a0=>
   let p0:=fun hu=>k314 a0 hu
   k527 p0
  have k530:c 14 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k522 hu
   let p1:=fun hu=>k528 hu
   k22 p0 p1 a0
  have k531:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k192 hu a0
   k530 p0
  have k532:c 4 ≠ 1 → c 3 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k517 hu
   let p1:=fun hu=>k394 hu a1
   let p2:=fun hu=>k516 hu a0 p1
   let p3:=nn (fun hu=>k14 p0 p2 hu)
   let p4:=fun hu=>k111 hu p3
   let p5:=nn (fun hu=>k7 hu a0 p4)
   let p6:=fun hu=>k118 p5 hu
   let p7:=fun hu=>k100 hu p3
   let p8:=nn (fun hu=>k5 a1 hu p7)
   let p9:=fun hu=>k107 p8 hu
   let p10:=fun hu=>k505 hu
   k65 p6 p9 p10
  have k533:c 3 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k532 hu a0)
   let p1:=fun hu=>k113 p0 hu
   let p2:=fun hu=>k503 hu
   let p3:=nn (fun hu=>k44 hu p1 p2)
   let p4:=fun hu=>k258 hu p3
   let p5:=fun hu=>k531 hu
   let p6:=nn (fun hu=>k34 p4 hu p5)
   let p7:=fun hu=>k517 hu
   let p8:=fun hu=>k110 p0 hu
   let p9:=nn (fun hu=>k14 p7 p8 hu)
   let p10:=fun hu=>k100 hu p9
   let p11:=nn (fun hu=>k510 a0 p10 hu)
   let p12:=fun hu=>k460 hu
   let p13:=nn (fun hu=>k384 p11 hu p12)
   let p14:=fun hu=>k74 hu p13
   let p15:=fun hu=>k72 hu p6
   let p16:=nn (fun hu=>k438 p12 hu p11 p15)
   let p17:=fun hu=>k229 p16 hu
   let p18:=fun hu=>k504 hu
   k395 p6 p14 p17 p18
  have k534:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k101 hu a0
   k533 p0
  have k535:c 49 = 0 → False :=fun a0=>
   let p0:=fun hu=>k106 hu a0
   k533 p0
  have k536:c 49 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k535 hu
   let p1:=fun hu=>k505 hu
   k65 p0 a0 p1
  have k537:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k119 a0 hu
   k536 p0
  have k538:c 25 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k531 hu
   let p1:=nn (fun hu=>k34 hu a0 p0)
   let p2:=nn (fun hu=>k501 hu)
   let p3:=fun hu=>k264 p1 hu
   let p4:=fun hu=>k529 hu
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k310 hu p5
   let p7:=nn (fun hu=>k380 p1 hu p2 p6)
   let p8:=fun hu=>k267 p1 hu
   let p9:=fun hu=>k504 hu
   let p10:=nn (fun hu=>k61 p8 hu p9)
   let p11:=fun hu=>k244 hu p10
   let p12:=fun hu=>k502 hu
   let p13:=fun hu=>k361 hu p11 p12
   let p14:=nn (fun hu=>k441 p7 p13 hu)
   let p15:=fun hu=>k199 hu p14
   let p16:=fun hu=>k328 hu
   let p17:=fun hu=>k534 hu
   let p18:=nn (fun hu=>k515 a0 p0 p4 hu)
   let p19:=fun hu=>k227 p18 hu
   let p20:=nn (fun hu=>k62 p17 p19 hu)
   let p21:=fun hu=>k203 hu p20
   k24 p15 p16 p21
  have k539:c 25 = 0 → False :=fun a0=>
   let p0:=fun hu=>k35 a0 hu
   k538 p0
  have k540:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k259 hu a0
   k538 p0
  have k541:c 32 = 1 → False :=fun a0=>
   let p0:=fun hu=>k262 hu a0
   k538 p0
  have k542:c 6 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k519 hu)
   let p1:=fun hu=>k539 hu
   let p2:=fun hu=>k528 hu
   let p3:=fun hu=>k537 hu
   let p4:=fun hu=>k503 hu
   k381 p0 p1 p2 p3 p4 a0
  have k543:c 32 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k541 hu
   let p1:=nn (fun hu=>k48 hu p0 a0)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k520 hu
   let p4:=nn (fun hu=>k542 hu)
   let p5:=fun hu=>k140 p4 hu
   let p6:=fun hu=>k137 p4 hu
   let p7:=fun hu=>k134 p4 hu
   let p8:=fun hu=>k524 hu
   let p9:=fun hu=>k523 hu
   k472 p2 p3 p5 p6 p7 p8 p9
  have k544:c 30 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k503 hu
   k44 a0 p0 p1
  have k545:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k117 a0 hu
   k543 p0
  have k546:c 4 = 0 → False :=fun a0=>
   let p0:=fun hu=>k112 a0 hu
   k544 p0
  have k547:False :=
   let p0:=fun hu=>k546 hu
   let p1:=fun hu=>k537 hu
   let p2:=fun hu=>k545 hu
   k7 p0 p1 p2
  exact k547
