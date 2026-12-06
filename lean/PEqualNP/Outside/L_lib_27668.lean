import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27668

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

end PEqualNP.Outside.L_lib_27668

open PEqualNP.Outside.L_lib_27668 in
theorem PEqualNP.Outside.L_lib_27668 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 25), (0, 34), (0, 46), (1, 23), (1, 26), (1, 28), (1, 30), (1, 50), (2, 19), (2, 20), (2, 33), (2, 43), (3, 8), (3, 32), (3, 48), (4, 9), (4, 13), (4, 17), (4, 34), (4, 37), (5, 24), (5, 33), (5, 43), (5, 45), (5, 52), (6, 16), (6, 24), (6, 32), (6, 45), (7, 10), (7, 28), (7, 44), (7, 51), (8, 14), (8, 18), (8, 21), (8, 39), (8, 40), (8, 49), (8, 52), (8, 53), (9, 20), (9, 43), (9, 51), (10, 37), (10, 48), (10, 54), (11, 33), (11, 42), (11, 45), (11, 52), (11, 54), (12, 14), (12, 19), (12, 20), (12, 21), (13, 18), (13, 20), (13, 21), (14, 23), (15, 25), (15, 27), (15, 28), (15, 31), (16, 36), (16, 40), (16, 52), (17, 28), (17, 31), (17, 46), (17, 51), (18, 37), (18, 43), (19, 23), (19, 26), (22, 36), (22, 39), (22, 41), (22, 47), (22, 52), (23, 33), (23, 53), (24, 29), (24, 36), (25, 46), (26, 33), (26, 42), (27, 31), (27, 34), (28, 31), (29, 38), (29, 43), (29, 51), (30, 39), (30, 41), (30, 53), (32, 40), (32, 55), (35, 38), (35, 44), (35, 50), (35, 51), (36, 38), (37, 49), (38, 41), (41, 50), (42, 44), (42, 50), (44, 54), (45, 55), (46, 47), (48, 49), (48, 55), (54, 55)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 28) (col0 31) (col0 n)
  have h : ∀ e ∈ [(0, 25), (0, 34), (0, 46), (1, 23), (1, 26), (1, 28), (1, 30), (1, 50), (2, 19), (2, 20), (2, 33), (2, 43), (3, 8), (3, 32), (3, 48), (4, 9), (4, 13), (4, 17), (4, 34), (4, 37), (5, 24), (5, 33), (5, 43), (5, 45), (5, 52), (6, 16), (6, 24), (6, 32), (6, 45), (7, 10), (7, 28), (7, 44), (7, 51), (8, 14), (8, 18), (8, 21), (8, 39), (8, 40), (8, 49), (8, 52), (8, 53), (9, 20), (9, 43), (9, 51), (10, 37), (10, 48), (10, 54), (11, 33), (11, 42), (11, 45), (11, 52), (11, 54), (12, 14), (12, 19), (12, 20), (12, 21), (13, 18), (13, 20), (13, 21), (14, 23), (15, 25), (15, 27), (15, 28), (15, 31), (16, 36), (16, 40), (16, 52), (17, 28), (17, 31), (17, 46), (17, 51), (18, 37), (18, 43), (19, 23), (19, 26), (22, 36), (22, 39), (22, 41), (22, 47), (22, 52), (23, 33), (23, 53), (24, 29), (24, 36), (25, 46), (26, 33), (26, 42), (27, 31), (27, 34), (28, 31), (29, 38), (29, 43), (29, 51), (30, 39), (30, 41), (30, 53), (32, 40), (32, 55), (35, 38), (35, 44), (35, 50), (35, 51), (36, 38), (37, 49), (38, 41), (41, 50), (42, 44), (42, 50), (44, 54), (45, 55), (46, 47), (48, 49), (48, 55), (54, 55)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 28) (col0 31) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 28 = 0 := perm_left (col0 28) (col0 31)
  have cv0 : c 31 = 1 := perm_right (col0 28) (col0 31) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
  have ⟨e111, h⟩ := peel h
  have ⟨e112, h⟩ := peel h
  have e113 := (peel h).1
  have k0 : c 28 ≠ 0 → False := fun h => h cu0
  have k1 : c 31 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k12 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k13 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k14 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k15 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k19 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k20 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k21 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k22 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k23 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k24 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k25 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k26 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k27 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k28 : c 16 = 1 → c 16 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k30 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k31 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k33 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k34 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k35 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k36 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k37 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k38 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k39 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k40 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k41 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k42 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k43 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k44 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k45 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k46 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k48 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k49 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k50 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k51 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k52 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k53 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k54 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k55 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k56 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k57 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k58 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k59 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k60 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k61 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k62 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k63 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k64 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k65 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k66 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k67 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k68 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k69 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k70 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k71 : c 49 = 1 → c 49 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k73 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k74 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k75 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k76 : c 52 = 0 → c 52 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k77 : c 52 = 1 → c 52 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k78 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k79 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k80 : c 54 = 0 → c 54 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k81 : c 54 = 0 → c 54 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k82 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k83 : c 55 = 0 → c 55 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k84 : c 0 = 0 → c 25 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k85 : c 0 = 1 → c 25 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k86 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k87 : c 0 = 0 → c 46 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k88 : c 0 = 1 → c 46 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k89 : c 1 = 1 → c 23 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k90 : c 1 = 2 → c 23 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k91 : c 1 = 1 → c 26 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k92 : c 1 = 2 → c 26 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k93 : c 1 = 0 → c 28 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k94 : c 1 = 1 → c 30 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k95 : c 1 = 2 → c 30 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k96 : c 1 = 1 → c 50 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k97 : c 1 = 2 → c 50 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k98 : c 2 = 0 → c 19 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k99 : c 2 = 1 → c 19 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k100 : c 2 = 2 → c 19 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k101 : c 2 = 0 → c 20 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k102 : c 2 = 1 → c 20 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k103 : c 2 = 2 → c 20 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k104 : c 2 = 0 → c 33 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k105 : c 2 = 1 → c 33 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k106 : c 2 = 2 → c 33 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k107 : c 2 = 0 → c 43 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k108 : c 2 = 1 → c 43 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k109 : c 2 = 2 → c 43 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k110 : c 3 = 0 → c 8 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k111 : c 3 = 1 → c 8 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k112 : c 3 = 2 → c 8 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k113 : c 3 = 0 → c 32 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k114 : c 3 = 1 → c 32 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k115 : c 3 = 2 → c 32 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k116 : c 3 = 0 → c 48 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k117 : c 3 = 1 → c 48 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k118 : c 3 = 2 → c 48 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k119 : c 4 = 0 → c 9 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k120 : c 4 = 0 → c 13 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k121 : c 4 = 1 → c 13 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k122 : c 4 = 2 → c 17 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k123 : c 4 = 1 → c 34 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k124 : c 4 = 0 → c 37 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k125 : c 4 = 1 → c 37 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k126 : c 5 = 0 → c 24 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k127 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k128 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k129 : c 5 = 0 → c 33 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k130 : c 5 = 1 → c 33 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k131 : c 5 = 2 → c 33 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k132 : c 5 = 0 → c 43 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k133 : c 5 = 1 → c 43 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k134 : c 5 = 2 → c 43 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k135 : c 5 = 0 → c 45 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k136 : c 5 = 1 → c 45 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k137 : c 5 = 2 → c 45 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k138 : c 5 = 0 → c 52 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k139 : c 5 = 1 → c 52 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k140 : c 5 = 2 → c 52 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k141 : c 6 = 0 → c 16 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k142 : c 6 = 1 → c 16 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k143 : c 6 = 2 → c 16 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k144 : c 6 = 0 → c 24 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k145 : c 6 = 1 → c 24 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k146 : c 6 = 2 → c 24 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k147 : c 6 = 0 → c 32 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k148 : c 6 = 1 → c 32 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k149 : c 6 = 2 → c 32 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k150 : c 6 = 0 → c 45 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k151 : c 6 = 1 → c 45 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k152 : c 6 = 2 → c 45 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k153 : c 7 = 1 → c 10 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k154 : c 7 = 2 → c 10 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k155 : c 7 = 0 → c 28 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k156 : c 7 = 1 → c 44 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k157 : c 7 = 2 → c 44 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k158 : c 7 = 1 → c 51 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k159 : c 8 = 0 → c 14 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k160 : c 8 = 1 → c 14 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k161 : c 8 = 2 → c 14 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k162 : c 8 = 0 → c 18 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k163 : c 8 = 1 → c 18 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k164 : c 8 = 2 → c 18 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k165 : c 8 = 0 → c 21 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k166 : c 8 = 1 → c 21 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k167 : c 8 = 2 → c 21 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k168 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k169 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k170 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k171 : c 8 = 0 → c 40 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k172 : c 8 = 1 → c 40 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k173 : c 8 = 2 → c 40 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k174 : c 8 = 0 → c 49 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k175 : c 8 = 1 → c 49 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k176 : c 8 = 2 → c 49 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k177 : c 8 = 0 → c 52 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k178 : c 8 = 1 → c 52 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k179 : c 8 = 2 → c 52 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k180 : c 8 = 0 → c 53 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k181 : c 8 = 1 → c 53 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k182 : c 8 = 2 → c 53 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k183 : c 9 = 0 → c 20 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k184 : c 9 = 1 → c 20 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k185 : c 9 = 2 → c 20 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k186 : c 9 = 1 → c 43 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k187 : c 9 = 2 → c 43 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k188 : c 9 = 1 → c 51 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k189 : c 10 = 0 → c 37 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k190 : c 10 = 1 → c 37 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k191 : c 10 = 2 → c 37 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k192 : c 10 = 0 → c 48 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k193 : c 10 = 1 → c 48 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k194 : c 10 = 2 → c 48 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k195 : c 10 = 0 → c 54 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k196 : c 10 = 1 → c 54 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k197 : c 10 = 2 → c 54 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k198 : c 11 = 0 → c 33 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k199 : c 11 = 1 → c 33 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k200 : c 11 = 2 → c 33 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k201 : c 11 = 0 → c 42 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k202 : c 11 = 1 → c 42 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k203 : c 11 = 2 → c 42 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k204 : c 11 = 0 → c 45 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k205 : c 11 = 1 → c 45 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k206 : c 11 = 2 → c 45 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k207 : c 11 = 0 → c 52 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k208 : c 11 = 1 → c 52 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k209 : c 11 = 2 → c 52 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k210 : c 11 = 0 → c 54 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k211 : c 11 = 1 → c 54 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k212 : c 11 = 2 → c 54 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k213 : c 12 = 0 → c 14 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k214 : c 12 = 1 → c 14 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k215 : c 12 = 2 → c 14 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k216 : c 12 = 0 → c 19 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k217 : c 12 = 1 → c 19 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k218 : c 12 = 2 → c 19 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k219 : c 12 = 0 → c 20 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k220 : c 12 = 1 → c 20 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k221 : c 12 = 2 → c 20 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k222 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k223 : c 12 = 1 → c 21 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k224 : c 12 = 2 → c 21 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k225 : c 13 = 0 → c 18 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k226 : c 13 = 1 → c 18 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k227 : c 13 = 2 → c 18 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k228 : c 13 = 1 → c 20 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k229 : c 13 = 2 → c 20 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k230 : c 13 = 0 → c 21 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k231 : c 13 = 1 → c 21 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k232 : c 13 = 2 → c 21 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k233 : c 14 = 0 → c 23 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k234 : c 14 = 1 → c 23 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k235 : c 14 = 2 → c 23 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k236 : c 15 = 2 → c 25 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k237 : c 15 = 2 → c 27 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k238 : c 15 = 0 → c 28 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k239 : c 15 = 1 → c 31 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k240 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k241 : c 16 = 1 → c 36 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k242 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k243 : c 16 = 0 → c 40 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k244 : c 16 = 1 → c 40 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k245 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k246 : c 16 = 0 → c 52 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k247 : c 16 = 1 → c 52 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k248 : c 16 = 2 → c 52 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k249 : c 17 = 0 → c 28 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k250 : c 17 = 1 → c 31 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k251 : c 17 = 2 → c 46 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k252 : c 17 = 2 → c 51 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k253 : c 18 = 1 → c 37 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k254 : c 18 = 2 → c 37 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k255 : c 18 = 0 → c 43 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k256 : c 18 = 1 → c 43 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k257 : c 18 = 2 → c 43 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k258 : c 19 = 0 → c 23 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k259 : c 19 = 1 → c 23 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k260 : c 19 = 2 → c 23 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k261 : c 19 = 0 → c 26 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k262 : c 19 = 1 → c 26 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k263 : c 22 = 0 → c 36 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k264 : c 22 = 1 → c 36 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k265 : c 22 = 2 → c 36 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k266 : c 22 = 0 → c 39 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k267 : c 22 = 1 → c 39 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k268 : c 22 = 2 → c 39 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k269 : c 22 = 0 → c 41 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k270 : c 22 = 1 → c 41 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k271 : c 22 = 2 → c 41 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k272 : c 22 = 0 → c 52 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k273 : c 22 = 1 → c 52 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k274 : c 22 = 2 → c 52 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k275 : c 23 = 0 → c 33 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k276 : c 23 = 1 → c 33 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k277 : c 23 = 2 → c 33 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k278 : c 23 = 0 → c 53 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k279 : c 23 = 1 → c 53 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k280 : c 23 = 2 → c 53 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k281 : c 24 = 0 → c 29 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k282 : c 24 = 1 → c 29 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k283 : c 24 = 2 → c 29 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k284 : c 24 = 0 → c 36 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k285 : c 24 = 1 → c 36 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k286 : c 24 = 2 → c 36 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k287 : c 25 = 0 → c 46 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k288 : c 25 = 1 → c 46 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k289 : c 26 = 0 → c 33 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k290 : c 26 = 1 → c 33 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k291 : c 26 = 2 → c 33 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k292 : c 26 = 0 → c 42 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k293 : c 26 = 1 → c 42 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k294 : c 26 = 2 → c 42 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k295 : c 27 = 1 → c 31 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k296 : c 27 = 0 → c 34 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k297 : c 29 = 0 → c 38 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k298 : c 29 = 1 → c 38 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k299 : c 29 = 2 → c 38 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k300 : c 29 = 0 → c 43 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k301 : c 29 = 1 → c 43 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k302 : c 29 = 2 → c 43 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k303 : c 29 = 0 → c 51 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k304 : c 29 = 1 → c 51 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k305 : c 30 = 0 → c 39 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k306 : c 30 = 1 → c 39 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k307 : c 30 = 2 → c 39 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k308 : c 30 = 0 → c 41 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k309 : c 30 = 1 → c 41 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k310 : c 30 = 2 → c 41 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k311 : c 30 = 0 → c 53 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k312 : c 30 = 1 → c 53 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k313 : c 30 = 2 → c 53 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k314 : c 32 = 0 → c 40 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k315 : c 32 = 1 → c 40 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k316 : c 32 = 2 → c 40 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k317 : c 32 = 0 → c 55 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k318 : c 32 = 1 → c 55 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k319 : c 32 = 2 → c 55 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k320 : c 35 = 0 → c 38 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k321 : c 35 = 1 → c 38 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k322 : c 35 = 2 → c 38 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k323 : c 35 = 0 → c 44 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k324 : c 35 = 1 → c 44 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k325 : c 35 = 2 → c 44 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k326 : c 35 = 0 → c 50 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k327 : c 35 = 1 → c 50 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k328 : c 35 = 2 → c 50 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k329 : c 35 = 0 → c 51 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k330 : c 35 = 1 → c 51 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k331 : c 36 = 0 → c 38 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k332 : c 36 = 1 → c 38 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k333 : c 36 = 2 → c 38 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k334 : c 37 = 1 → c 49 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k335 : c 37 = 2 → c 49 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k336 : c 38 = 0 → c 41 = 0 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k337 : c 38 = 1 → c 41 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k338 : c 38 = 2 → c 41 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k339 : c 41 = 0 → c 50 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k340 : c 41 = 1 → c 50 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k341 : c 41 = 2 → c 50 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k342 : c 42 = 0 → c 44 = 0 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k343 : c 42 = 1 → c 44 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k344 : c 42 = 2 → c 44 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k345 : c 42 = 0 → c 50 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k346 : c 42 = 1 → c 50 = 1 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k347 : c 42 = 2 → c 50 = 2 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k348 : c 44 = 0 → c 54 = 0 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k349 : c 44 = 1 → c 54 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k350 : c 44 = 2 → c 54 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k351 : c 45 = 0 → c 55 = 0 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k352 : c 45 = 1 → c 55 = 1 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k353 : c 45 = 2 → c 55 = 2 → False := fun hu hv => e109 (hu.trans hv.symm)
  have k354 : c 48 = 0 → c 49 = 0 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k355 : c 48 = 1 → c 49 = 1 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k356 : c 48 = 2 → c 49 = 2 → False := fun hu hv => e111 (hu.trans hv.symm)
  have k357 : c 48 = 0 → c 55 = 0 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k358 : c 48 = 1 → c 55 = 1 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k359 : c 48 = 2 → c 55 = 2 → False := fun hu hv => e112 (hu.trans hv.symm)
  have k360 : c 54 = 0 → c 55 = 0 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k361 : c 54 = 1 → c 55 = 1 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k362 : c 54 = 2 → c 55 = 2 → False := fun hu hv => e113 (hu.trans hv.symm)
  have k363:c 1 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k93 a0 p0
  have k364:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k155 a0 p0
  have k365:c 15 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k238 a0 p0
  have k366:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k239 a0 p0
  have k367:c 15 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k366 hu
   k24 p0 p1 a0
  have k368:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k236 hu a0
   k367 p0
  have k369:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k237 hu a0
   k367 p0
  have k370:c 17 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k249 a0 p0
  have k371:c 17 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k250 a0 p0
  have k372:c 17 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k371 hu
   k29 p0 p1 a0
  have k373:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k122 a0 hu
   k372 p0
  have k374:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k251 hu a0
   k372 p0
  have k375:c 51 = 2 → False :=fun a0=>
   let p0:=fun hu=>k252 hu a0
   k372 p0
  have k376:c 27 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k295 a0 p0
  have k377:c 27 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k369 hu
   k43 a0 p0 p1
  have k378:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k296 hu a0
   k377 p0
  have k379:c 2 = 0 → c 20 ≠ 2 → c 13 ≠ 0 → c 18 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k101 a0 hu
   let p1:=nn (fun hu=>k33 p0 hu a1)
   let p2:=fun hu=>k228 hu p1
   let p3:=nn (fun hu=>k22 a2 p2 hu)
   let p4:=fun hu=>k227 p3 hu
   let p5:=nn (fun hu=>k30 hu a3 p4)
   let p6:=fun hu=>k162 hu p5
   let p7:=fun hu=>k182 hu a4
   let p8:=nn (fun hu=>k10 p6 hu p7)
   let p9:=fun hu=>k160 p8 hu
   let p10:=fun hu=>k166 p8 hu
   let p11:=fun hu=>k232 p3 hu
   let p12:=nn (fun hu=>k34 hu p10 p11)
   let p13:=fun hu=>k222 hu p12
   let p14:=fun hu=>k220 hu p1
   let p15:=nn (fun hu=>k20 p13 p14 hu)
   let p16:=fun hu=>k215 p15 hu
   let p17:=nn (fun hu=>k23 hu p9 p16)
   let p18:=fun hu=>k233 p17 hu
   let p19:=fun hu=>k98 a0 hu
   let p20:=fun hu=>k218 p15 hu
   let p21:=nn (fun hu=>k32 p19 hu p20)
   let p22:=fun hu=>k259 p21 hu
   let p23:=fun hu=>k280 hu a4
   k37 p18 p22 p23
  have k380:c 21 = 0 → c 12 ≠ 1 → c 14 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k165 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a3)
   let p2:=fun hu=>k160 p1 hu
   let p3:=fun hu=>k222 hu a0
   let p4:=nn (fun hu=>k20 p3 a1 hu)
   let p5:=fun hu=>k215 p4 hu
   k23 a2 p2 p5
  have k381:c 21 = 1 → c 37 = 1 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k125 hu a1
   let p1:=fun hu=>k373 hu
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k120 p2 hu
   let p4:=fun hu=>k231 hu a0
   let p5:=nn (fun hu=>k22 p3 p4 hu)
   let p6:=fun hu=>k166 hu a0
   let p7:=nn (fun hu=>k10 hu p6 a2)
   let p8:=fun hu=>k162 p7 hu
   let p9:=fun hu=>k253 hu a1
   let p10:=nn (fun hu=>k30 p8 p9 hu)
   k227 p5 p10
  have k382:c 37 = 1 → c 9 ≠ 1 → c 43 ≠ 0 → c 33 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k125 hu a0
   let p1:=fun hu=>k373 hu
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k119 p2 hu
   let p4:=nn (fun hu=>k13 p3 a1 hu)
   let p5:=fun hu=>k185 p4 hu
   let p6:=fun hu=>k120 p2 hu
   let p7:=fun hu=>k253 hu a0
   let p8:=fun hu=>k379 hu p5 p6 p7 a4
   let p9:=fun hu=>k187 p4 hu
   let p10:=nn (fun hu=>k63 a2 hu p9)
   let p11:=fun hu=>k108 hu p10
   let p12:=nn (fun hu=>k4 p8 p11 hu)
   let p13:=fun hu=>k106 p12 hu
   let p14:=nn (fun hu=>k49 a3 hu p13)
   let p15:=fun hu=>k276 hu p14
   let p16:=fun hu=>k280 hu a4
   let p17:=nn (fun hu=>k37 hu p15 p16)
   let p18:=fun hu=>k258 hu p17
   let p19:=fun hu=>k100 p12 hu
   let p20:=nn (fun hu=>k32 p18 hu p19)
   let p21:=fun hu=>k217 hu p20
   let p22:=fun hu=>k233 hu p17
   let p23:=fun hu=>k182 hu a4
   let p24:=fun hu=>k380 hu p21 p22 p23
   let p25:=fun hu=>k381 hu a0 p23
   let p26:=nn (fun hu=>k34 p24 p25 hu)
   let p27:=fun hu=>k224 hu p26
   let p28:=nn (fun hu=>k20 hu p21 p27)
   let p29:=fun hu=>k219 p28 hu
   let p30:=fun hu=>k232 hu p26
   let p31:=nn (fun hu=>k22 p6 hu p30)
   let p32:=fun hu=>k228 p31 hu
   k33 p29 p32 p5
  have k383:c 21 = 2 → c 13 ≠ 0 → c 18 ≠ 1 → c 9 ≠ 1 → c 43 ≠ 0 → c 33 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k232 hu a0
   let p1:=nn (fun hu=>k22 a1 hu p0)
   let p2:=fun hu=>k228 p1 hu
   let p3:=fun hu=>k121 hu p1
   let p4:=fun hu=>k373 hu
   let p5:=nn (fun hu=>k6 hu p3 p4)
   let p6:=fun hu=>k119 p5 hu
   let p7:=nn (fun hu=>k13 p6 a3 hu)
   let p8:=fun hu=>k185 p7 hu
   let p9:=nn (fun hu=>k33 hu p2 p8)
   let p10:=fun hu=>k219 hu p9
   let p11:=fun hu=>k224 hu a0
   let p12:=nn (fun hu=>k20 p10 hu p11)
   let p13:=fun hu=>k217 p12 hu
   let p14:=fun hu=>k379 hu p8 a1 a2 a6
   let p15:=fun hu=>k187 p7 hu
   let p16:=nn (fun hu=>k63 a4 hu p15)
   let p17:=fun hu=>k108 hu p16
   let p18:=nn (fun hu=>k4 p14 p17 hu)
   let p19:=fun hu=>k100 p18 hu
   let p20:=nn (fun hu=>k32 hu p13 p19)
   let p21:=fun hu=>k258 p20 hu
   let p22:=fun hu=>k106 p18 hu
   let p23:=nn (fun hu=>k49 a5 hu p22)
   let p24:=fun hu=>k276 hu p23
   let p25:=fun hu=>k280 hu a6
   k37 p21 p24 p25
  have k384:c 2 = 2 → c 21 = 0 → c 33 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=nn (fun hu=>k49 a2 hu p0)
   let p2:=fun hu=>k276 hu p1
   let p3:=fun hu=>k280 hu a3
   let p4:=nn (fun hu=>k37 hu p2 p3)
   let p5:=fun hu=>k233 hu p4
   let p6:=fun hu=>k182 hu a3
   let p7:=nn (fun hu=>k380 a1 hu p5 p6)
   let p8:=fun hu=>k258 hu p4
   let p9:=fun hu=>k100 a0 hu
   let p10:=nn (fun hu=>k32 p8 hu p9)
   k217 p7 p10
  have k385:c 20 = 2 → c 13 ≠ 0 → c 9 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k185 hu a0
   let p1:=nn (fun hu=>k13 hu a2 p0)
   let p2:=fun hu=>k119 hu p1
   let p3:=fun hu=>k229 hu a0
   let p4:=nn (fun hu=>k22 a1 hu p3)
   let p5:=fun hu=>k121 hu p4
   let p6:=fun hu=>k373 hu
   k6 p2 p5 p6
  have k386:c 51 = 1 → c 43 ≠ 0 → c 33 ≠ 0 → c 53 = 2 → c 10 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k158 hu a0
   let p2:=nn (fun hu=>k9 p0 p1 hu)
   let p3:=fun hu=>k154 p2 hu
   let p4:=nn (fun hu=>k14 hu a4 p3)
   let p5:=fun hu=>k192 p4 hu
   let p6:=nn (fun hu=>k69 p5 hu a5)
   let p7:=fun hu=>k355 p6 hu
   let p8:=fun hu=>k189 p4 hu
   let p9:=fun hu=>k188 hu a0
   let p10:=fun hu=>k382 hu p9 a1 a2 a3
   let p11:=nn (fun hu=>k55 p8 p10 hu)
   let p12:=fun hu=>k335 p11 hu
   let p13:=nn (fun hu=>k70 hu p7 p12)
   let p14:=fun hu=>k174 hu p13
   let p15:=fun hu=>k182 hu a3
   let p16:=nn (fun hu=>k10 p14 hu p15)
   let p17:=fun hu=>k163 p16 hu
   let p18:=fun hu=>k254 hu p11
   let p19:=nn (fun hu=>k30 hu p17 p18)
   let p20:=fun hu=>k225 hu p19
   let p21:=fun hu=>k385 hu p20 p9
   let p22:=fun hu=>k379 hu p21 p20 p17 a3
   let p23:=fun hu=>k166 p16 hu
   let p24:=fun hu=>k383 hu p20 p17 p9 a1 a2 a3
   let p25:=nn (fun hu=>k34 hu p23 p24)
   let p26:=fun hu=>k384 hu p25 a2 a3
   let p27:=nn (fun hu=>k4 p22 hu p26)
   let p28:=fun hu=>k102 p27 hu
   let p29:=nn (fun hu=>k33 hu p28 p21)
   let p30:=fun hu=>k183 hu p29
   let p31:=fun hu=>k108 p27 hu
   let p32:=nn (fun hu=>k63 a1 p31 hu)
   let p33:=fun hu=>k187 hu p32
   k13 p30 p9 p33
  have k387:c 29 = 1 → c 35 ≠ 0 → c 24 ≠ 0 → c 6 ≠ 1 → c 22 ≠ 2 → c 16 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k282 hu a0
   let p2:=nn (fun hu=>k39 a2 p1 hu)
   let p3:=fun hu=>k146 hu p2
   let p4:=nn (fun hu=>k8 hu a3 p3)
   let p5:=fun hu=>k141 p4 hu
   let p6:=nn (fun hu=>k25 p5 hu a5)
   let p7:=fun hu=>k241 p6 hu
   let p8:=fun hu=>k286 p2 hu
   let p9:=nn (fun hu=>k54 hu p7 p8)
   let p10:=fun hu=>k263 hu p9
   let p11:=nn (fun hu=>k35 p10 hu a4)
   let p12:=fun hu=>k270 p11 hu
   let p13:=fun hu=>k331 p9 hu
   let p14:=fun hu=>k298 a0 hu
   let p15:=nn (fun hu=>k56 p13 p14 hu)
   let p16:=fun hu=>k338 p15 hu
   let p17:=nn (fun hu=>k60 hu p12 p16)
   let p18:=fun hu=>k308 hu p17
   let p19:=nn (fun hu=>k45 p18 hu a6)
   let p20:=fun hu=>k94 hu p19
   let p21:=fun hu=>k339 p17 hu
   let p22:=fun hu=>k322 hu p15
   let p23:=nn (fun hu=>k53 a1 hu p22)
   let p24:=fun hu=>k327 p23 hu
   let p25:=nn (fun hu=>k72 p21 p24 hu)
   let p26:=fun hu=>k97 hu p25
   k3 p0 p20 p26
  have k388:c 13 ≠ 0 → c 18 ≠ 1 → c 21 ≠ 0 → c 9 ≠ 1 → c 43 ≠ 0 → c 33 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k383 hu a0 a1 a3 a4 a5 a6
   let p1:=nn (fun hu=>k34 a2 hu p0)
   let p2:=fun hu=>k166 hu p1
   let p3:=fun hu=>k182 hu a6
   let p4:=nn (fun hu=>k10 hu p2 p3)
   let p5:=fun hu=>k162 p4 hu
   let p6:=fun hu=>k231 hu p1
   let p7:=nn (fun hu=>k22 a0 p6 hu)
   let p8:=fun hu=>k227 p7 hu
   k30 p5 a1 p8
  have k389:c 46 = 1 → c 0 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k88 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a1)
   let p2:=fun hu=>k288 hu a0
   let p3:=fun hu=>k368 hu
   let p4:=nn (fun hu=>k40 hu p2 p3)
   k84 p1 p4
  have k390:c 0 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k389 hu a0
   let p1:=fun hu=>k374 hu
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k87 hu p2
   let p4:=nn (fun hu=>k2 p3 hu a0)
   let p5:=fun hu=>k287 hu p2
   let p6:=fun hu=>k368 hu
   let p7:=nn (fun hu=>k40 p5 hu p6)
   k85 p4 p7
  have k391:c 34 = 2 → False :=fun a0=>
   let p0:=fun hu=>k86 hu a0
   k390 p0
  have k392:c 34 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k378 hu
   let p1:=fun hu=>k391 hu
   k52 p0 a0 p1
  have k393:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k123 a0 hu
   k392 p0
  have k394:c 4 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k393 hu
   let p1:=fun hu=>k373 hu
   k6 a0 p0 p1
  have k395:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k120 hu a0
   k394 p0
  have k396:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k124 hu a0
   k394 p0
  have k397:c 52 = 2 → c 53 = 2 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k211 hu a2
   let p2:=fun hu=>k209 hu a0
   let p3:=nn (fun hu=>k16 hu p1 p2)
   let p4:=fun hu=>k204 p3 hu
   let p5:=fun hu=>k353 hu a3
   let p6:=nn (fun hu=>k65 p4 hu p5)
   let p7:=fun hu=>k136 hu p6
   let p8:=fun hu=>k140 hu a0
   let p9:=nn (fun hu=>k7 hu p7 p8)
   let p10:=fun hu=>k132 p9 hu
   let p11:=fun hu=>k198 p3 hu
   let p12:=fun hu=>k196 hu a2
   let p13:=fun hu=>k359 hu a3
   let p14:=fun hu=>k386 hu p10 p11 a1 p12 p13
   let p15:=fun hu=>k375 hu
   let p16:=nn (fun hu=>k74 hu p14 p15)
   let p17:=fun hu=>k303 hu p16
   let p18:=fun hu=>k329 hu p16
   let p19:=fun hu=>k126 p9 hu
   let p20:=fun hu=>k151 hu p6
   let p21:=fun hu=>k274 hu a0
   let p22:=fun hu=>k248 hu a0
   let p23:=fun hu=>k313 hu a1
   let p24:=fun hu=>k387 hu p18 p19 p20 p21 p22 p23
   let p25:=nn (fun hu=>k44 p17 p24 hu)
   let p26:=fun hu=>k302 p25 hu
   let p27:=nn (fun hu=>k63 p10 hu p26)
   let p28:=fun hu=>k186 hu p27
   let p29:=fun hu=>k385 hu p0 p28
   let p30:=fun hu=>k256 hu p27
   let p31:=fun hu=>k379 hu p29 p0 p30 a1
   let p32:=fun hu=>k108 hu p27
   let p33:=nn (fun hu=>k388 p0 p30 hu p28 p10 p11 a1)
   let p34:=fun hu=>k384 hu p33 p11 a1
   k4 p31 p32 p34
  have k398:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k119 hu a0
   k394 p0
  have k399:c 18 ≠ 1 → c 21 ≠ 0 → c 18 ≠ 0 → c 43 ≠ 0 → c 33 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k396 hu
   let p1:=nn (fun hu=>k30 a2 a0 hu)
   let p2:=fun hu=>k254 p1 hu
   let p3:=nn (fun hu=>k55 p0 hu p2)
   let p4:=fun hu=>k257 p1 hu
   let p5:=nn (fun hu=>k63 a3 hu p4)
   let p6:=fun hu=>k186 hu p5
   k382 p3 p6 a3 a4 a5
  have k400:c 5 = 0 → c 52 ≠ 2 → c 53 = 2 → c 10 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k138 a0 hu
   let p2:=nn (fun hu=>k75 p1 hu a1)
   let p3:=fun hu=>k178 hu p2
   let p4:=fun hu=>k182 hu a2
   let p5:=nn (fun hu=>k10 hu p3 p4)
   let p6:=fun hu=>k165 p5 hu
   let p7:=fun hu=>k162 p5 hu
   let p8:=fun hu=>k132 a0 hu
   let p9:=fun hu=>k129 a0 hu
   let p10:=nn (fun hu=>k399 hu p6 p7 p8 p9 a2)
   let p11:=fun hu=>k253 p10 hu
   let p12:=nn (fun hu=>k55 p0 p11 hu)
   let p13:=fun hu=>k191 hu p12
   let p14:=nn (fun hu=>k14 hu a3 p13)
   let p15:=fun hu=>k192 p14 hu
   let p16:=fun hu=>k174 p5 hu
   let p17:=fun hu=>k335 p12 hu
   let p18:=nn (fun hu=>k70 p16 hu p17)
   let p19:=fun hu=>k355 hu p18
   k69 p15 p19 a4
  have k401:c 18 = 1 → c 8 ≠ 2 → c 10 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k253 a0 hu
   let p2:=nn (fun hu=>k55 p0 p1 hu)
   let p3:=fun hu=>k191 hu p2
   let p4:=nn (fun hu=>k14 hu a2 p3)
   let p5:=fun hu=>k192 p4 hu
   let p6:=fun hu=>k163 hu a0
   let p7:=nn (fun hu=>k10 hu p6 a1)
   let p8:=fun hu=>k174 p7 hu
   let p9:=fun hu=>k335 p2 hu
   let p10:=nn (fun hu=>k70 p8 hu p9)
   let p11:=fun hu=>k355 hu p10
   k69 p5 p11 a3
  have k402:c 33 ≠ 0 → c 33 ≠ 2 → c 21 ≠ 0 → c 18 ≠ 0 → c 18 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k395 hu
   let p1:=nn (fun hu=>k30 a3 a4 hu)
   let p2:=fun hu=>k227 hu p1
   let p3:=nn (fun hu=>k22 p0 hu p2)
   let p4:=fun hu=>k228 p3 hu
   let p5:=nn (fun hu=>k399 a4 a2 a3 hu a0 a5)
   let p6:=fun hu=>k107 hu p5
   let p7:=nn (fun hu=>k49 a0 hu a1)
   let p8:=fun hu=>k105 hu p7
   let p9:=nn (fun hu=>k4 p6 p8 hu)
   let p10:=fun hu=>k103 p9 hu
   let p11:=nn (fun hu=>k33 hu p4 p10)
   let p12:=fun hu=>k219 hu p11
   let p13:=fun hu=>k276 hu p7
   let p14:=fun hu=>k280 hu a5
   let p15:=nn (fun hu=>k37 hu p13 p14)
   let p16:=fun hu=>k258 hu p15
   let p17:=fun hu=>k100 p9 hu
   let p18:=nn (fun hu=>k32 p16 hu p17)
   let p19:=fun hu=>k217 hu p18
   let p20:=fun hu=>k231 p3 hu
   let p21:=nn (fun hu=>k34 a2 p20 hu)
   let p22:=fun hu=>k224 hu p21
   k20 p12 p19 p22
  have k403:c 33 = 0 → c 23 ≠ 2 → c 54 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k289 hu a0
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k275 hu a0
   let p3:=nn (fun hu=>k37 p2 hu a1)
   let p4:=fun hu=>k89 hu p3
   let p5:=nn (fun hu=>k3 p1 p4 hu)
   let p6:=fun hu=>k92 p5 hu
   let p7:=nn (fun hu=>k41 p0 hu p6)
   let p8:=fun hu=>k293 p7 hu
   let p9:=fun hu=>k198 hu a0
   let p10:=fun hu=>k211 hu a2
   let p11:=nn (fun hu=>k16 p9 p10 hu)
   let p12:=fun hu=>k203 p11 hu
   let p13:=nn (fun hu=>k61 hu p8 p12)
   let p14:=fun hu=>k345 p13 hu
   let p15:=fun hu=>k97 p5 hu
   let p16:=nn (fun hu=>k72 p14 hu p15)
   let p17:=fun hu=>k327 hu p16
   let p18:=fun hu=>k342 p13 hu
   let p19:=fun hu=>k349 hu a2
   let p20:=nn (fun hu=>k64 p18 p19 hu)
   let p21:=fun hu=>k325 hu p20
   let p22:=nn (fun hu=>k53 hu p17 p21)
   let p23:=fun hu=>k329 p22 hu
   let p24:=fun hu=>k364 hu
   let p25:=fun hu=>k157 hu p20
   let p26:=nn (fun hu=>k9 p24 hu p25)
   let p27:=fun hu=>k158 p26 hu
   let p28:=fun hu=>k375 hu
   k74 p23 p27 p28
  have k404:c 33 = 2 → c 5 ≠ 0 → c 11 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k16 hu a2 p0)
   let p2:=fun hu=>k204 p1 hu
   let p3:=fun hu=>k131 hu a0
   let p4:=nn (fun hu=>k7 a1 hu p3)
   let p5:=fun hu=>k136 p4 hu
   k65 p2 p5 a3
  have k405:c 21 ≠ 0 → c 43 ≠ 2 → c 33 ≠ 2 → c 33 ≠ 0 → c 18 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k395 hu
   let p1:=nn (fun hu=>k402 a3 a2 a0 hu a4 a5)
   let p2:=fun hu=>k255 p1 hu
   let p3:=nn (fun hu=>k388 p0 a4 a0 hu p2 a3 a5)
   let p4:=nn (fun hu=>k63 p2 hu a1)
   k186 p3 p4
  have k406:c 53 = 2 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k280 hu a0
   let p1:=fun hu=>k403 hu p0 a1
   let p2:=fun hu=>k397 hu a0 a1 a2
   let p3:=fun hu=>k196 hu a1
   let p4:=fun hu=>k359 hu a2
   let p5:=fun hu=>k400 hu p2 a0 p3 p4
   let p6:=fun hu=>k211 hu a1
   let p7:=fun hu=>k353 hu a2
   let p8:=fun hu=>k404 hu p5 p6 p7
   let p9:=nn (fun hu=>k49 p1 hu p8)
   let p10:=fun hu=>k105 hu p9
   let p11:=fun hu=>k130 hu p9
   let p12:=nn (fun hu=>k7 p5 p11 hu)
   let p13:=fun hu=>k134 p12 hu
   let p14:=fun hu=>k182 hu a0
   let p15:=fun hu=>k401 hu p14 p3 p4
   let p16:=nn (fun hu=>k405 hu p13 p8 p1 p15 a0)
   let p17:=fun hu=>k384 hu p16 p1 a0
   let p18:=nn (fun hu=>k4 hu p10 p17)
   let p19:=fun hu=>k395 hu
   let p20:=nn (fun hu=>k379 p18 hu p19 p15 a0)
   let p21:=nn (fun hu=>k385 p20 p19 hu)
   let p22:=fun hu=>k107 p18 hu
   let p23:=nn (fun hu=>k63 p22 hu p13)
   k186 p21 p23
  have k407:c 50 = 1 → c 42 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k346 hu a0
   let p1:=nn (fun hu=>k61 hu p0 a1)
   let p2:=fun hu=>k292 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k96 hu a0
   let p5:=nn (fun hu=>k3 p3 p4 hu)
   let p6:=fun hu=>k92 p5 hu
   k41 p2 a2 p6
  have k408:c 16 = 1 → c 22 ≠ 1 → c 41 ≠ 0 → c 38 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=fun hu=>k247 a0 hu
   let p2:=nn (fun hu=>k75 hu p1 a4)
   let p3:=fun hu=>k272 hu p2
   let p4:=nn (fun hu=>k35 p3 a1 hu)
   let p5:=fun hu=>k265 p4 hu
   let p6:=nn (fun hu=>k54 hu p0 p5)
   let p7:=fun hu=>k331 p6 hu
   let p8:=fun hu=>k271 p4 hu
   let p9:=nn (fun hu=>k60 a2 hu p8)
   let p10:=fun hu=>k337 hu p9
   k56 p7 p10 a3
  have k409:c 48 = 0 → c 49 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k354 a0 hu
   let p2:=nn (fun hu=>k70 p1 hu a1)
   let p3:=fun hu=>k334 hu p2
   let p4:=fun hu=>k192 hu a0
   let p5:=nn (fun hu=>k14 p4 a2 hu)
   let p6:=fun hu=>k191 p5 hu
   k55 p0 p3 p6
  have k410:c 41 ≠ 0 → c 38 ≠ 2 → c 16 = 1 → c 39 ≠ 2 → c 30 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k408 a2 hu a0 a1 a5)
   let p1:=fun hu=>k267 p0 hu
   let p2:=nn (fun hu=>k57 hu p1 a3)
   let p3:=fun hu=>k305 hu p2
   let p4:=fun hu=>k270 p0 hu
   let p5:=nn (fun hu=>k60 a0 p4 hu)
   let p6:=fun hu=>k310 hu p5
   k45 p3 a4 p6
  have k411:c 51 = 0 → c 16 = 1 → c 50 ≠ 1 → c 29 ≠ 1 → c 39 ≠ 2 → c 30 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k329 hu a0
   let p1:=fun hu=>k303 hu a0
   let p2:=nn (fun hu=>k44 p1 a3 hu)
   let p3:=fun hu=>k299 p2 hu
   let p4:=nn (fun hu=>k410 hu p3 a1 a4 a5 a6)
   let p5:=fun hu=>k336 hu p4
   let p6:=nn (fun hu=>k56 p5 hu p3)
   let p7:=fun hu=>k321 hu p6
   let p8:=fun hu=>k339 p4 hu
   let p9:=nn (fun hu=>k72 p8 a2 hu)
   let p10:=fun hu=>k328 hu p9
   k53 p0 p7 p10
  have k412:c 16 = 1 → c 50 ≠ 1 → c 29 ≠ 1 → c 39 ≠ 2 → c 30 ≠ 1 → c 52 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k411 hu a0 a1 a2 a3 a4 a5
   let p2:=fun hu=>k375 hu
   let p3:=nn (fun hu=>k74 p1 hu p2)
   let p4:=fun hu=>k158 hu p3
   let p5:=nn (fun hu=>k9 p0 p4 hu)
   let p6:=fun hu=>k157 p5 hu
   let p7:=nn (fun hu=>k64 hu a6 p6)
   let p8:=fun hu=>k323 hu p7
   let p9:=fun hu=>k330 hu p3
   let p10:=nn (fun hu=>k53 p8 p9 hu)
   let p11:=fun hu=>k322 p10 hu
   let p12:=nn (fun hu=>k410 hu p11 a0 a3 a4 a5)
   let p13:=fun hu=>k328 p10 hu
   let p14:=nn (fun hu=>k72 hu a1 p13)
   k339 p12 p14
  have k413:c 41 = 2 → c 22 ≠ 0 → c 39 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k310 hu a0
   let p1:=nn (fun hu=>k45 hu a3 p0)
   let p2:=fun hu=>k305 p1 hu
   let p3:=fun hu=>k271 hu a0
   let p4:=nn (fun hu=>k35 a1 hu p3)
   let p5:=fun hu=>k267 p4 hu
   k57 p2 p5 a2
  have k414:c 50 = 0 → c 41 ≠ 2 → c 38 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 hu a0
   let p1:=nn (fun hu=>k60 p0 hu a1)
   let p2:=fun hu=>k337 hu p1
   let p3:=nn (fun hu=>k56 a2 p2 hu)
   let p4:=fun hu=>k299 hu p3
   let p5:=nn (fun hu=>k44 hu a3 p4)
   let p6:=fun hu=>k303 p5 hu
   let p7:=fun hu=>k326 hu a0
   let p8:=fun hu=>k322 hu p3
   let p9:=nn (fun hu=>k53 p7 hu p8)
   let p10:=fun hu=>k330 p9 hu
   let p11:=fun hu=>k375 hu
   k74 p6 p10 p11
  have k415:c 51 = 1 → c 35 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a1)
   let p2:=fun hu=>k323 p1 hu
   let p3:=fun hu=>k364 hu
   let p4:=fun hu=>k158 hu a0
   let p5:=nn (fun hu=>k9 p3 p4 hu)
   let p6:=fun hu=>k157 p5 hu
   k64 p2 a2 p6
  have k416:c 50 ≠ 1 → c 16 ≠ 0 → c 6 ≠ 1 → c 29 ≠ 1 → c 39 ≠ 2 → c 30 ≠ 1 → c 5 = 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k140 a6 hu
   let p1:=fun hu=>k412 hu a0 a3 a4 a5 p0 a7
   let p2:=nn (fun hu=>k25 a1 p1 hu)
   let p3:=fun hu=>k143 hu p2
   let p4:=nn (fun hu=>k8 hu a2 p3)
   let p5:=fun hu=>k144 p4 hu
   let p6:=fun hu=>k128 a6 hu
   let p7:=nn (fun hu=>k39 p5 hu p6)
   let p8:=fun hu=>k285 p7 hu
   let p9:=fun hu=>k242 p2 hu
   let p10:=nn (fun hu=>k54 hu p8 p9)
   let p11:=fun hu=>k331 p10 hu
   let p12:=fun hu=>k263 hu p10
   let p13:=fun hu=>k413 hu p12 a4 a5
   let p14:=fun hu=>k414 hu p13 p11 a3
   let p15:=nn (fun hu=>k72 p14 a0 hu)
   let p16:=fun hu=>k328 hu p15
   let p17:=fun hu=>k415 hu p16 a7
   let p18:=fun hu=>k375 hu
   let p19:=nn (fun hu=>k74 hu p17 p18)
   let p20:=fun hu=>k329 hu p19
   let p21:=nn (fun hu=>k53 p20 hu p16)
   let p22:=fun hu=>k321 p21 hu
   let p23:=fun hu=>k303 hu p19
   let p24:=nn (fun hu=>k44 p23 a3 hu)
   let p25:=fun hu=>k299 p24 hu
   k56 p11 p22 p25
  have k417:c 53 = 1 → c 5 = 2 → c 26 ≠ 1 → c 8 ≠ 0 → c 18 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k181 hu a0
   let p1:=nn (fun hu=>k10 a3 p0 hu)
   let p2:=fun hu=>k176 p1 hu
   let p3:=fun hu=>k196 hu a5
   let p4:=fun hu=>k409 hu p2 p3
   let p5:=fun hu=>k359 hu a6
   let p6:=nn (fun hu=>k69 p4 hu p5)
   let p7:=fun hu=>k117 hu p6
   let p8:=fun hu=>k112 hu p1
   let p9:=nn (fun hu=>k5 hu p7 p8)
   let p10:=fun hu=>k113 p9 hu
   let p11:=fun hu=>k319 hu a6
   let p12:=nn (fun hu=>k47 p10 hu p11)
   let p13:=fun hu=>k148 hu p12
   let p14:=fun hu=>k315 p12 hu
   let p15:=fun hu=>k173 p1 hu
   let p16:=nn (fun hu=>k59 hu p14 p15)
   let p17:=fun hu=>k243 hu p16
   let p18:=fun hu=>k211 hu a5
   let p19:=fun hu=>k164 p1 hu
   let p20:=nn (fun hu=>k30 hu a4 p19)
   let p21:=fun hu=>k255 p20 hu
   let p22:=fun hu=>k134 a1 hu
   let p23:=nn (fun hu=>k63 p21 hu p22)
   let p24:=fun hu=>k301 hu p23
   let p25:=fun hu=>k170 p1 hu
   let p26:=fun hu=>k312 hu a0
   let p27:=fun hu=>k349 hu a5
   let p28:=nn (fun hu=>k416 hu p17 p13 p24 p25 p26 a1 p27)
   let p29:=nn (fun hu=>k407 p28 hu a2)
   let p30:=fun hu=>k203 hu p29
   let p31:=nn (fun hu=>k16 hu p18 p30)
   let p32:=fun hu=>k207 p31 hu
   let p33:=fun hu=>k140 a1 hu
   let p34:=nn (fun hu=>k75 p32 hu p33)
   let p35:=fun hu=>k247 hu p34
   let p36:=nn (fun hu=>k25 p17 p35 hu)
   let p37:=fun hu=>k143 hu p36
   let p38:=nn (fun hu=>k8 hu p13 p37)
   let p39:=fun hu=>k144 p38 hu
   let p40:=fun hu=>k363 hu
   let p41:=fun hu=>k96 hu p28
   let p42:=nn (fun hu=>k3 p40 p41 hu)
   let p43:=fun hu=>k95 p42 hu
   let p44:=nn (fun hu=>k45 hu p26 p43)
   let p45:=fun hu=>k308 p44 hu
   let p46:=fun hu=>k340 hu p28
   let p47:=nn (fun hu=>k60 p45 p46 hu)
   let p48:=nn (fun hu=>k413 p47 hu p25 p26)
   let p49:=fun hu=>k263 p48 hu
   let p50:=fun hu=>k242 p36 hu
   let p51:=nn (fun hu=>k54 p49 hu p50)
   let p52:=fun hu=>k285 hu p51
   let p53:=fun hu=>k128 a1 hu
   k39 p39 p52 p53
  have k418:c 8 = 2 → c 39 ≠ 2 → c 50 ≠ 1 → c 30 ≠ 1 → c 5 = 2 → c 18 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=fun hu=>k196 hu a6
   let p2:=fun hu=>k409 hu p0 p1
   let p3:=fun hu=>k359 hu a7
   let p4:=nn (fun hu=>k69 p2 hu p3)
   let p5:=fun hu=>k117 hu p4
   let p6:=fun hu=>k112 hu a0
   let p7:=nn (fun hu=>k5 hu p5 p6)
   let p8:=fun hu=>k113 p7 hu
   let p9:=fun hu=>k319 hu a7
   let p10:=nn (fun hu=>k47 p8 hu p9)
   let p11:=fun hu=>k148 hu p10
   let p12:=fun hu=>k164 a0 hu
   let p13:=nn (fun hu=>k30 hu a5 p12)
   let p14:=fun hu=>k255 p13 hu
   let p15:=fun hu=>k134 a4 hu
   let p16:=nn (fun hu=>k63 p14 hu p15)
   let p17:=fun hu=>k301 hu p16
   let p18:=fun hu=>k349 hu a6
   let p19:=nn (fun hu=>k416 a2 hu p11 p17 a1 a3 a4 p18)
   let p20:=fun hu=>k315 p10 hu
   let p21:=fun hu=>k173 a0 hu
   let p22:=nn (fun hu=>k59 hu p20 p21)
   k243 p19 p22
  have k419:c 29 ≠ 1 → c 16 ≠ 0 → c 40 ≠ 1 → c 39 ≠ 2 → c 50 ≠ 1 → c 30 ≠ 1 → c 5 = 2 → c 44 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k416 a4 a1 hu a0 a3 a5 a6 a7)
   let p1:=fun hu=>k148 p0 hu
   let p2:=nn (fun hu=>k47 hu p1 a8)
   let p3:=fun hu=>k140 a6 hu
   let p4:=fun hu=>k412 hu a4 a0 a3 a5 p3 a7
   let p5:=nn (fun hu=>k25 a1 p4 hu)
   let p6:=fun hu=>k245 p5 hu
   let p7:=nn (fun hu=>k59 hu a2 p6)
   k314 p2 p7
  have k420:c 6 = 1 → c 16 ≠ 0 → c 40 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k47 hu p0 a3)
   let p2:=fun hu=>k314 p1 hu
   let p3:=fun hu=>k142 a0 hu
   let p4:=nn (fun hu=>k25 a1 p3 hu)
   let p5:=fun hu=>k245 p4 hu
   k59 p2 a2 p5
  have k421:c 38 ≠ 2 → c 16 = 1 → c 38 ≠ 1 → c 39 ≠ 2 → c 30 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k56 hu a2 a0)
   let p1:=fun hu=>k336 p0 hu
   k410 p1 a0 a1 a3 a4 a5
  have k422:c 5 = 2 → c 33 = 1 → c 8 ≠ 0 → c 18 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k290 hu a1
   let p1:=fun hu=>k417 hu a0 p0 a2 a3 a4 a5
   let p2:=fun hu=>k406 hu a4 a5
   let p3:=nn (fun hu=>k78 hu p1 p2)
   let p4:=fun hu=>k311 hu p3
   let p5:=fun hu=>k363 hu
   let p6:=fun hu=>k278 hu p3
   let p7:=fun hu=>k276 hu a1
   let p8:=nn (fun hu=>k37 p6 p7 hu)
   let p9:=fun hu=>k90 hu p8
   let p10:=nn (fun hu=>k3 p5 hu p9)
   let p11:=fun hu=>k94 p10 hu
   let p12:=nn (fun hu=>k45 p4 p11 hu)
   let p13:=fun hu=>k307 p12 hu
   let p14:=fun hu=>k96 p10 hu
   let p15:=fun hu=>k418 hu p13 p14 p11 a0 a3 a4 a5
   let p16:=nn (fun hu=>k10 a2 hu p15)
   let p17:=fun hu=>k178 p16 hu
   let p18:=fun hu=>k140 a0 hu
   let p19:=nn (fun hu=>k75 hu p17 p18)
   let p20:=fun hu=>k246 hu p19
   let p21:=fun hu=>k172 p16 hu
   let p22:=fun hu=>k349 hu a4
   let p23:=fun hu=>k319 hu a5
   let p24:=nn (fun hu=>k419 hu p20 p21 p13 p14 p11 a0 p22 p23)
   let p25:=fun hu=>k282 hu p24
   let p26:=fun hu=>k128 a0 hu
   let p27:=nn (fun hu=>k39 hu p25 p26)
   let p28:=fun hu=>k284 p27 hu
   let p29:=fun hu=>k144 hu p27
   let p30:=fun hu=>k420 hu p20 p21 p23
   let p31:=nn (fun hu=>k8 p29 p30 hu)
   let p32:=fun hu=>k143 p31 hu
   let p33:=nn (fun hu=>k25 p20 hu p32)
   let p34:=fun hu=>k241 p33 hu
   let p35:=nn (fun hu=>k54 p28 p34 hu)
   let p36:=fun hu=>k298 p24 hu
   let p37:=nn (fun hu=>k421 hu p33 p36 p13 p11 p18)
   k333 p35 p37
  have k423:c 52 = 2 → c 43 ≠ 0 → c 23 ≠ 1 → c 2 ≠ 1 → c 21 = 0 → c 53 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k222 hu a4
   let p1:=fun hu=>k165 hu a4
   let p2:=fun hu=>k179 hu a0
   let p3:=nn (fun hu=>k10 p1 hu p2)
   let p4:=fun hu=>k169 p3 hu
   let p5:=fun hu=>k181 p3 hu
   let p6:=nn (fun hu=>k78 hu p5 a5)
   let p7:=fun hu=>k311 hu p6
   let p8:=fun hu=>k363 hu
   let p9:=fun hu=>k278 hu p6
   let p10:=nn (fun hu=>k37 p9 a2 hu)
   let p11:=fun hu=>k90 hu p10
   let p12:=nn (fun hu=>k3 p8 hu p11)
   let p13:=fun hu=>k94 p12 hu
   let p14:=nn (fun hu=>k45 p7 p13 hu)
   let p15:=fun hu=>k307 p14 hu
   let p16:=nn (fun hu=>k57 hu p4 p15)
   let p17:=fun hu=>k266 hu p16
   let p18:=fun hu=>k274 hu a0
   let p19:=nn (fun hu=>k35 p17 hu p18)
   let p20:=fun hu=>k270 p19 hu
   let p21:=fun hu=>k310 p14 hu
   let p22:=nn (fun hu=>k60 hu p20 p21)
   let p23:=fun hu=>k339 p22 hu
   let p24:=fun hu=>k96 p12 hu
   let p25:=nn (fun hu=>k72 p23 p24 hu)
   let p26:=fun hu=>k328 hu p25
   let p27:=fun hu=>k415 hu p26 a6
   let p28:=fun hu=>k375 hu
   let p29:=nn (fun hu=>k74 hu p27 p28)
   let p30:=fun hu=>k303 hu p29
   let p31:=fun hu=>k336 hu p22
   let p32:=fun hu=>k329 hu p29
   let p33:=nn (fun hu=>k53 p32 hu p26)
   let p34:=fun hu=>k321 p33 hu
   let p35:=nn (fun hu=>k56 p31 p34 hu)
   let p36:=fun hu=>k299 hu p35
   let p37:=nn (fun hu=>k44 p30 hu p36)
   let p38:=fun hu=>k301 p37 hu
   let p39:=nn (fun hu=>k63 a1 p38 hu)
   let p40:=fun hu=>k109 hu p39
   let p41:=nn (fun hu=>k4 hu a3 p40)
   let p42:=fun hu=>k98 p41 hu
   let p43:=fun hu=>k260 hu p10
   let p44:=nn (fun hu=>k32 p42 hu p43)
   let p45:=fun hu=>k217 hu p44
   let p46:=fun hu=>k101 p41 hu
   let p47:=fun hu=>k398 hu
   let p48:=fun hu=>k187 hu p39
   let p49:=nn (fun hu=>k13 p47 hu p48)
   let p50:=fun hu=>k184 p49 hu
   let p51:=nn (fun hu=>k33 p46 p50 hu)
   let p52:=fun hu=>k221 hu p51
   k20 p0 p45 p52
  have k424:c 43 = 2 → c 14 ≠ 2 → c 23 ≠ 1 → c 2 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k109 hu a0
   let p1:=nn (fun hu=>k4 hu a3 p0)
   let p2:=fun hu=>k101 p1 hu
   let p3:=fun hu=>k398 hu
   let p4:=fun hu=>k187 hu a0
   let p5:=nn (fun hu=>k13 p3 hu p4)
   let p6:=fun hu=>k184 p5 hu
   let p7:=nn (fun hu=>k33 p2 p6 hu)
   let p8:=fun hu=>k221 hu p7
   let p9:=nn (fun hu=>k20 a4 hu p8)
   let p10:=fun hu=>k214 p9 hu
   let p11:=nn (fun hu=>k23 hu p10 a1)
   let p12:=fun hu=>k233 p11 hu
   let p13:=fun hu=>k98 p1 hu
   let p14:=fun hu=>k217 p9 hu
   let p15:=nn (fun hu=>k32 p13 p14 hu)
   let p16:=fun hu=>k260 p15 hu
   k37 p12 a2 p16
  have k425:c 38 = 2 → c 29 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k299 hu a0
   let p1:=nn (fun hu=>k44 hu a1 p0)
   let p2:=fun hu=>k322 hu a0
   let p3:=fun hu=>k415 hu p2 a2
   let p4:=fun hu=>k375 hu
   let p5:=nn (fun hu=>k74 hu p3 p4)
   k303 p1 p5
  have k426:c 38 ≠ 0 → c 50 ≠ 2 → c 36 ≠ 2 → c 38 ≠ 2 → c 29 ≠ 1 → c 22 ≠ 1 → c 23 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k363 hu
   let p1:=nn (fun hu=>k56 a0 hu a3)
   let p2:=fun hu=>k332 hu p1
   let p3:=nn (fun hu=>k54 hu p2 a2)
   let p4:=fun hu=>k263 hu p3
   let p5:=nn (fun hu=>k35 p4 a5 hu)
   let p6:=fun hu=>k271 p5 hu
   let p7:=fun hu=>k414 hu p6 a0 a4
   let p8:=nn (fun hu=>k72 p7 hu a1)
   let p9:=fun hu=>k96 hu p8
   let p10:=nn (fun hu=>k3 p0 p9 hu)
   let p11:=fun hu=>k90 p10 hu
   let p12:=nn (fun hu=>k37 hu a6 p11)
   let p13:=fun hu=>k278 p12 hu
   let p14:=fun hu=>k337 p1 hu
   let p15:=nn (fun hu=>k60 hu p14 p6)
   let p16:=fun hu=>k308 hu p15
   let p17:=fun hu=>k95 p10 hu
   let p18:=nn (fun hu=>k45 p16 hu p17)
   let p19:=fun hu=>k312 p18 hu
   k78 p13 p19 a7
  have k427:c 38 = 0 → c 36 ≠ 2 → c 29 ≠ 1 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k331 hu a0
   let p1:=nn (fun hu=>k54 p0 hu a1)
   let p2:=fun hu=>k285 hu p1
   let p3:=fun hu=>k297 hu a0
   let p4:=nn (fun hu=>k44 p3 a2 hu)
   let p5:=fun hu=>k283 hu p4
   k39 a3 p2 p5
  have k428:c 36 ≠ 2 → c 29 ≠ 1 → c 22 ≠ 1 → c 24 ≠ 0 → c 23 ≠ 1 → c 53 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k427 hu a0 a1 a3
   let p1:=fun hu=>k425 hu a1 a6
   let p2:=nn (fun hu=>k56 p0 hu p1)
   let p3:=fun hu=>k321 hu p2
   let p4:=nn (fun hu=>k426 p0 hu a0 p1 a1 a2 a4 a5)
   let p5:=fun hu=>k328 hu p4
   let p6:=nn (fun hu=>k53 hu p3 p5)
   let p7:=fun hu=>k415 hu p5 a6
   let p8:=fun hu=>k375 hu
   let p9:=nn (fun hu=>k74 hu p7 p8)
   k329 p6 p9
  have k429:c 33 = 1 → c 21 = 0 → c 18 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k130 hu a0
   let p1:=fun hu=>k165 hu a1
   let p2:=fun hu=>k422 hu a0 p1 a2 a3 a4
   let p3:=nn (fun hu=>k7 hu p0 p2)
   let p4:=fun hu=>k138 p3 hu
   let p5:=fun hu=>k132 p3 hu
   let p6:=fun hu=>k276 hu a0
   let p7:=fun hu=>k105 hu a0
   let p8:=fun hu=>k406 hu a3 a4
   let p9:=fun hu=>k349 hu a3
   let p10:=fun hu=>k423 hu p5 p6 p7 a1 p8 p9
   let p11:=nn (fun hu=>k75 p4 hu p10)
   let p12:=fun hu=>k247 hu p11
   let p13:=fun hu=>k178 hu p11
   let p14:=nn (fun hu=>k10 p1 p13 hu)
   let p15:=fun hu=>k161 p14 hu
   let p16:=fun hu=>k222 hu a1
   let p17:=fun hu=>k424 hu p15 p6 p7 p16
   let p18:=nn (fun hu=>k63 p5 hu p17)
   let p19:=fun hu=>k301 hu p18
   let p20:=fun hu=>k273 hu p11
   let p21:=fun hu=>k126 p3 hu
   let p22:=nn (fun hu=>k428 hu p19 p20 p21 p6 p8 p9)
   let p23:=fun hu=>k242 hu p22
   let p24:=nn (fun hu=>k25 hu p12 p23)
   let p25:=fun hu=>k243 p24 hu
   let p26:=fun hu=>k176 p14 hu
   let p27:=fun hu=>k196 hu a3
   let p28:=fun hu=>k409 hu p26 p27
   let p29:=fun hu=>k359 hu a4
   let p30:=nn (fun hu=>k69 p28 hu p29)
   let p31:=fun hu=>k117 hu p30
   let p32:=fun hu=>k112 hu p14
   let p33:=nn (fun hu=>k5 hu p31 p32)
   let p34:=fun hu=>k113 p33 hu
   let p35:=fun hu=>k319 hu a4
   let p36:=nn (fun hu=>k47 p34 hu p35)
   let p37:=fun hu=>k315 p36 hu
   let p38:=fun hu=>k173 p14 hu
   k59 p25 p37 p38
  have k430:c 43 = 1 → c 52 ≠ 0 → c 43 ≠ 0 → c 24 ≠ 0 → c 23 ≠ 2 → c 2 ≠ 2 → c 21 = 0 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k108 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a5)
   let p2:=fun hu=>k101 p1 hu
   let p3:=fun hu=>k230 hu a6
   let p4:=fun hu=>k186 hu a0
   let p5:=fun hu=>k385 hu p3 p4
   let p6:=nn (fun hu=>k33 p2 hu p5)
   let p7:=fun hu=>k220 hu p6
   let p8:=fun hu=>k98 p1 hu
   let p9:=fun hu=>k222 hu a6
   let p10:=nn (fun hu=>k20 p9 p7 hu)
   let p11:=fun hu=>k218 p10 hu
   let p12:=nn (fun hu=>k32 p8 hu p11)
   let p13:=fun hu=>k259 p12 hu
   let p14:=nn (fun hu=>k37 hu p13 a4)
   let p15:=fun hu=>k233 hu p14
   let p16:=nn (fun hu=>k380 a6 p7 p15 hu)
   let p17:=fun hu=>k176 p16 hu
   let p18:=fun hu=>k196 hu a7
   let p19:=fun hu=>k409 hu p17 p18
   let p20:=fun hu=>k359 hu a8
   let p21:=nn (fun hu=>k69 p19 hu p20)
   let p22:=fun hu=>k117 hu p21
   let p23:=fun hu=>k112 hu p16
   let p24:=nn (fun hu=>k5 hu p22 p23)
   let p25:=fun hu=>k113 p24 hu
   let p26:=fun hu=>k406 hu a7 a8
   let p27:=fun hu=>k349 hu a7
   let p28:=fun hu=>k423 hu a2 p13 p0 a6 p26 p27
   let p29:=nn (fun hu=>k75 a1 hu p28)
   let p30:=fun hu=>k247 hu p29
   let p31:=fun hu=>k301 hu a0
   let p32:=fun hu=>k273 hu p29
   let p33:=nn (fun hu=>k428 hu p31 p32 a3 p13 p26 p27)
   let p34:=fun hu=>k242 hu p33
   let p35:=nn (fun hu=>k25 hu p30 p34)
   let p36:=fun hu=>k243 p35 hu
   let p37:=fun hu=>k173 p16 hu
   let p38:=nn (fun hu=>k59 p36 hu p37)
   let p39:=fun hu=>k315 hu p38
   let p40:=fun hu=>k319 hu a8
   k47 p25 p39 p40
  have k431:c 23 ≠ 1 → c 43 = 2 → c 23 ≠ 2 → c 12 ≠ 0 → c 8 ≠ 0 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k37 hu a0 a2)
   let p1:=fun hu=>k233 hu p0
   let p2:=fun hu=>k278 p0 hu
   let p3:=nn (fun hu=>k78 p2 hu a5)
   let p4:=fun hu=>k181 hu p3
   let p5:=nn (fun hu=>k10 a4 p4 hu)
   let p6:=fun hu=>k161 p5 hu
   let p7:=nn (fun hu=>k23 p1 hu p6)
   let p8:=fun hu=>k214 hu p7
   let p9:=nn (fun hu=>k20 a3 p8 hu)
   let p10:=fun hu=>k258 hu p0
   let p11:=nn (fun hu=>k424 a1 p6 a0 hu a3)
   let p12:=fun hu=>k99 p11 hu
   let p13:=nn (fun hu=>k32 p10 p12 hu)
   k218 p9 p13
  have k432:c 41 = 0 → c 50 ≠ 2 → c 38 ≠ 1 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k339 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a1)
   let p2:=fun hu=>k327 hu p1
   let p3:=fun hu=>k336 hu a0
   let p4:=nn (fun hu=>k56 p3 a2 hu)
   let p5:=fun hu=>k322 hu p4
   k53 a3 p2 p5
  have k433:c 21 = 0 → c 33 ≠ 0 → c 18 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k429 hu a0 a2 a3 a4
   let p2:=nn (fun hu=>k49 a1 p1 hu)
   let p3:=fun hu=>k211 hu a3
   let p4:=fun hu=>k353 hu a4
   let p5:=nn (fun hu=>k404 p2 hu p3 p4)
   let p6:=fun hu=>k132 p5 hu
   let p7:=fun hu=>k138 p5 hu
   let p8:=fun hu=>k126 p5 hu
   let p9:=fun hu=>k277 hu p2
   let p10:=fun hu=>k106 hu p2
   let p11:=fun hu=>k430 hu p7 p6 p8 p9 p10 a0 a3 a4
   let p12:=nn (fun hu=>k63 p6 p11 hu)
   let p13:=fun hu=>k187 hu p12
   let p14:=nn (fun hu=>k13 p0 hu p13)
   let p15:=fun hu=>k188 p14 hu
   let p16:=fun hu=>k375 hu
   let p17:=nn (fun hu=>k74 hu p15 p16)
   let p18:=fun hu=>k303 hu p17
   let p19:=fun hu=>k302 hu p12
   let p20:=nn (fun hu=>k44 p18 hu p19)
   let p21:=fun hu=>k298 p20 hu
   let p22:=fun hu=>k363 hu
   let p23:=fun hu=>k222 hu a0
   let p24:=fun hu=>k165 hu a0
   let p25:=fun hu=>k406 hu a3 a4
   let p26:=nn (fun hu=>k431 hu p12 p9 p23 p24 p25)
   let p27:=fun hu=>k89 hu p26
   let p28:=nn (fun hu=>k3 p22 p27 hu)
   let p29:=fun hu=>k97 p28 hu
   let p30:=fun hu=>k329 hu p17
   let p31:=fun hu=>k432 hu p29 p21 p30
   let p32:=fun hu=>k279 p26 hu
   let p33:=nn (fun hu=>k78 hu p32 p25)
   let p34:=fun hu=>k311 hu p33
   let p35:=fun hu=>k95 p28 hu
   let p36:=nn (fun hu=>k45 p34 hu p35)
   let p37:=fun hu=>k309 p36 hu
   let p38:=nn (fun hu=>k60 p31 p37 hu)
   let p39:=fun hu=>k338 hu p38
   let p40:=nn (fun hu=>k56 hu p21 p39)
   let p41:=fun hu=>k331 hu p40
   let p42:=fun hu=>k282 hu p20
   let p43:=nn (fun hu=>k39 p8 p42 hu)
   let p44:=fun hu=>k286 p43 hu
   let p45:=nn (fun hu=>k54 p41 hu p44)
   let p46:=fun hu=>k264 hu p45
   let p47:=fun hu=>k271 hu p38
   let p48:=nn (fun hu=>k35 hu p46 p47)
   let p49:=fun hu=>k266 p48 hu
   let p50:=fun hu=>k306 p36 hu
   let p51:=fun hu=>k135 p5 hu
   let p52:=nn (fun hu=>k65 p51 hu p4)
   let p53:=fun hu=>k151 hu p52
   let p54:=nn (fun hu=>k387 p20 p30 p8 p53 p47 hu p35)
   let p55:=fun hu=>k248 p54 hu
   let p56:=nn (fun hu=>k75 p7 hu p55)
   let p57:=fun hu=>k178 hu p56
   let p58:=nn (fun hu=>k10 p24 p57 hu)
   let p59:=fun hu=>k170 p58 hu
   k57 p49 p50 p59
  have k434:c 23 = 1 → c 41 = 2 → c 30 ≠ 2 → c 29 = 1 → c 33 ≠ 0 → c 53 ≠ 2 → c 11 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k279 a0 hu
   let p1:=nn (fun hu=>k78 hu p0 a5)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k276 a0 hu
   let p4:=nn (fun hu=>k49 a4 p3 hu)
   let p5:=nn (fun hu=>k404 p4 hu a6 a7)
   let p6:=fun hu=>k138 p5 hu
   let p7:=fun hu=>k298 a3 hu
   let p8:=fun hu=>k338 hu a1
   let p9:=nn (fun hu=>k56 hu p7 p8)
   let p10:=fun hu=>k320 hu p9
   let p11:=fun hu=>k126 p5 hu
   let p12:=fun hu=>k135 p5 hu
   let p13:=nn (fun hu=>k65 p12 hu a7)
   let p14:=fun hu=>k151 hu p13
   let p15:=fun hu=>k271 hu a1
   let p16:=nn (fun hu=>k387 a3 p10 p11 p14 p15 hu a2)
   let p17:=fun hu=>k248 p16 hu
   let p18:=nn (fun hu=>k75 p6 hu p17)
   let p19:=fun hu=>k178 hu p18
   let p20:=nn (fun hu=>k10 p2 p19 hu)
   let p21:=fun hu=>k331 hu p9
   let p22:=fun hu=>k282 hu a3
   let p23:=nn (fun hu=>k39 p11 p22 hu)
   let p24:=fun hu=>k286 p23 hu
   let p25:=nn (fun hu=>k54 p21 hu p24)
   let p26:=fun hu=>k264 hu p25
   let p27:=nn (fun hu=>k35 hu p26 p15)
   let p28:=fun hu=>k266 p27 hu
   let p29:=fun hu=>k311 hu p1
   let p30:=nn (fun hu=>k45 p29 hu a2)
   let p31:=fun hu=>k306 p30 hu
   let p32:=nn (fun hu=>k57 p28 p31 hu)
   k170 p20 p32
  have k435:c 8 = 2 → c 23 ≠ 1 → c 23 ≠ 2 → c 43 ≠ 1 → c 21 ≠ 0 → c 18 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=nn (fun hu=>k30 hu a5 p0)
   let p2:=fun hu=>k255 p1 hu
   let p3:=nn (fun hu=>k63 p2 a3 hu)
   let p4:=fun hu=>k11 hu a0
   let p5:=nn (fun hu=>k431 a1 p3 a2 hu p4 a6)
   let p6:=fun hu=>k219 p5 hu
   let p7:=fun hu=>k398 hu
   let p8:=fun hu=>k187 hu p3
   let p9:=nn (fun hu=>k13 p7 hu p8)
   let p10:=fun hu=>k184 p9 hu
   let p11:=fun hu=>k395 hu
   let p12:=fun hu=>k167 a0 hu
   let p13:=nn (fun hu=>k34 a4 hu p12)
   let p14:=fun hu=>k231 hu p13
   let p15:=nn (fun hu=>k22 p11 p14 hu)
   let p16:=fun hu=>k229 p15 hu
   k33 p6 p10 p16
  have k436:c 23 ≠ 1 → c 23 ≠ 2 → c 43 ≠ 1 → c 21 ≠ 0 → c 33 ≠ 0 → c 18 ≠ 1 → c 53 ≠ 2 → c 11 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k395 hu
   let p1:=nn (fun hu=>k37 hu a0 a1)
   let p2:=fun hu=>k278 p1 hu
   let p3:=nn (fun hu=>k78 p2 hu a6)
   let p4:=fun hu=>k181 hu p3
   let p5:=fun hu=>k435 hu a0 a1 a2 a3 a5 a6
   let p6:=nn (fun hu=>k10 hu p4 p5)
   let p7:=fun hu=>k162 p6 hu
   let p8:=nn (fun hu=>k30 p7 a5 hu)
   let p9:=fun hu=>k227 hu p8
   let p10:=nn (fun hu=>k22 p0 hu p9)
   let p11:=fun hu=>k228 p10 hu
   let p12:=fun hu=>k257 p8 hu
   let p13:=nn (fun hu=>k63 hu a2 p12)
   let p14:=fun hu=>k107 hu p13
   let p15:=fun hu=>k132 hu p13
   let p16:=fun hu=>k404 hu p15 a7 a8
   let p17:=nn (fun hu=>k49 a4 hu p16)
   let p18:=fun hu=>k105 hu p17
   let p19:=nn (fun hu=>k4 p14 p18 hu)
   let p20:=fun hu=>k103 p19 hu
   let p21:=nn (fun hu=>k33 hu p11 p20)
   let p22:=fun hu=>k219 hu p21
   let p23:=fun hu=>k258 hu p1
   let p24:=fun hu=>k100 p19 hu
   let p25:=nn (fun hu=>k32 p23 hu p24)
   let p26:=fun hu=>k217 hu p25
   let p27:=fun hu=>k231 p10 hu
   let p28:=nn (fun hu=>k34 a3 p27 hu)
   let p29:=fun hu=>k224 hu p28
   k20 p22 p26 p29
  have k437:c 1 = 2 → c 41 ≠ 0 → c 29 = 1 → c 21 ≠ 0 → c 33 ≠ 0 → c 18 ≠ 1 → c 53 ≠ 2 → c 11 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k90 a0 hu
   let p1:=fun hu=>k301 a2 hu
   let p2:=nn (fun hu=>k436 hu p0 p1 a3 a4 a5 a6 a7 a8)
   let p3:=fun hu=>k279 p2 hu
   let p4:=nn (fun hu=>k78 hu p3 a6)
   let p5:=fun hu=>k311 hu p4
   let p6:=fun hu=>k95 a0 hu
   let p7:=fun hu=>k434 p2 hu p6 a2 a4 a6 a7 a8
   let p8:=nn (fun hu=>k60 a1 hu p7)
   let p9:=fun hu=>k309 hu p8
   k45 p5 p9 p6
  have k438:c 8 = 0 → c 2 ≠ 1 → c 14 ≠ 2 → c 43 ≠ 1 → c 21 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k159 a0 hu
   let p1:=nn (fun hu=>k23 p0 hu a2)
   let p2:=fun hu=>k214 hu p1
   let p3:=fun hu=>k395 hu
   let p4:=fun hu=>k162 a0 hu
   let p5:=nn (fun hu=>k30 p4 a5 hu)
   let p6:=fun hu=>k227 hu p5
   let p7:=nn (fun hu=>k22 p3 hu p6)
   let p8:=fun hu=>k231 p7 hu
   let p9:=nn (fun hu=>k34 a4 p8 hu)
   let p10:=fun hu=>k224 hu p9
   let p11:=nn (fun hu=>k20 hu p2 p10)
   let p12:=fun hu=>k228 p7 hu
   let p13:=fun hu=>k257 p5 hu
   let p14:=nn (fun hu=>k63 hu a3 p13)
   let p15:=fun hu=>k107 hu p14
   let p16:=nn (fun hu=>k4 p15 a1 hu)
   let p17:=fun hu=>k103 p16 hu
   let p18:=nn (fun hu=>k33 hu p12 p17)
   k219 p11 p18
  have k439:c 23 ≠ 1 → c 43 ≠ 1 → c 33 ≠ 0 → c 18 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k433 hu a2 a3 a4 a5
   let p1:=fun hu=>k395 hu
   let p2:=fun hu=>k406 hu a4 a5
   let p3:=fun hu=>k211 hu a4
   let p4:=fun hu=>k353 hu a5
   let p5:=nn (fun hu=>k436 a0 hu a1 p0 a2 a3 p2 p3 p4)
   let p6:=fun hu=>k277 p5 hu
   let p7:=nn (fun hu=>k49 a2 hu p6)
   let p8:=fun hu=>k105 hu p7
   let p9:=fun hu=>k130 hu p7
   let p10:=fun hu=>k235 hu p5
   let p11:=fun hu=>k438 hu p8 p10 a1 p0 a3
   let p12:=fun hu=>k422 hu p7 p11 a3 a4 a5
   let p13:=nn (fun hu=>k7 hu p9 p12)
   let p14:=fun hu=>k132 p13 hu
   let p15:=nn (fun hu=>k63 p14 a1 hu)
   let p16:=fun hu=>k109 hu p15
   let p17:=nn (fun hu=>k4 hu p8 p16)
   let p18:=fun hu=>k101 p17 hu
   let p19:=fun hu=>k398 hu
   let p20:=fun hu=>k187 hu p15
   let p21:=nn (fun hu=>k13 p19 hu p20)
   let p22:=fun hu=>k184 p21 hu
   let p23:=nn (fun hu=>k33 p18 p22 hu)
   let p24:=fun hu=>k229 hu p23
   let p25:=nn (fun hu=>k22 p1 hu p24)
   let p26:=fun hu=>k231 p25 hu
   let p27:=nn (fun hu=>k424 p15 p10 a0 p8 hu)
   let p28:=fun hu=>k213 p27 hu
   let p29:=nn (fun hu=>k23 p28 hu p10)
   let p30:=fun hu=>k160 hu p29
   let p31:=nn (fun hu=>k10 p11 p30 hu)
   let p32:=fun hu=>k167 p31 hu
   k34 p0 p26 p32
  have k440:c 29 = 1 → c 33 ≠ 0 → c 18 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k301 a0 hu
   let p2:=nn (fun hu=>k439 hu p1 a1 a2 a3 a4)
   let p3:=fun hu=>k89 hu p2
   let p4:=nn (fun hu=>k3 p0 p3 hu)
   let p5:=fun hu=>k97 p4 hu
   let p6:=fun hu=>k298 a0 hu
   let p7:=fun hu=>k304 a0 hu
   let p8:=fun hu=>k375 hu
   let p9:=nn (fun hu=>k74 hu p7 p8)
   let p10:=fun hu=>k329 hu p9
   let p11:=fun hu=>k432 hu p5 p6 p10
   let p12:=fun hu=>k433 hu a1 a2 a3 a4
   let p13:=fun hu=>k406 hu a3 a4
   let p14:=fun hu=>k211 hu a3
   let p15:=fun hu=>k353 hu a4
   k437 p4 p11 a0 p12 a1 a2 p13 p14 p15
  have k441:c 43 = 2 → c 29 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k302 hu a0
   let p1:=nn (fun hu=>k44 hu a1 p0)
   let p2:=fun hu=>k303 p1 hu
   let p3:=fun hu=>k398 hu
   let p4:=fun hu=>k187 hu a0
   let p5:=nn (fun hu=>k13 p3 hu p4)
   let p6:=fun hu=>k188 p5 hu
   let p7:=fun hu=>k375 hu
   k74 p2 p6 p7
  have k442:c 1 = 2 → c 16 ≠ 0 → c 6 ≠ 1 → c 39 ≠ 2 → c 52 ≠ 2 → c 23 ≠ 1 → c 29 ≠ 1 → c 53 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k90 a0 hu
   let p1:=nn (fun hu=>k37 hu a5 p0)
   let p2:=fun hu=>k278 p1 hu
   let p3:=nn (fun hu=>k78 p2 hu a7)
   let p4:=fun hu=>k312 hu p3
   let p5:=fun hu=>k95 a0 hu
   let p6:=nn (fun hu=>k45 hu p4 p5)
   let p7:=fun hu=>k308 p6 hu
   let p8:=fun hu=>k425 hu a6 a8
   let p9:=fun hu=>k410 p7 p8 hu a3 p4 a4
   let p10:=nn (fun hu=>k25 a1 p9 hu)
   let p11:=fun hu=>k143 hu p10
   let p12:=nn (fun hu=>k8 hu a2 p11)
   let p13:=fun hu=>k97 a0 hu
   let p14:=fun hu=>k242 p10 hu
   let p15:=fun hu=>k305 p6 hu
   let p16:=nn (fun hu=>k57 p15 hu a3)
   let p17:=fun hu=>k267 hu p16
   let p18:=nn (fun hu=>k426 hu p13 p14 p8 a6 p17 a5 a7)
   let p19:=nn (fun hu=>k427 p18 p14 a6 hu)
   k144 p12 p19
  have k443:c 43 ≠ 1 → c 33 ≠ 0 → c 29 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k441 hu a2
   let p2:=nn (fun hu=>k63 hu a0 p1)
   let p3:=fun hu=>k132 hu p2
   let p4:=fun hu=>k211 hu a3
   let p5:=fun hu=>k353 hu a4
   let p6:=fun hu=>k404 hu p3 p4 p5
   let p7:=nn (fun hu=>k49 a1 hu p6)
   let p8:=fun hu=>k276 hu p7
   let p9:=nn (fun hu=>k439 p8 a0 a1 hu a3 a4)
   let p10:=fun hu=>k196 hu a3
   let p11:=fun hu=>k359 hu a4
   let p12:=nn (fun hu=>k401 p9 hu p10 p11)
   let p13:=fun hu=>k176 p12 hu
   let p14:=fun hu=>k409 hu p13 p10
   let p15:=nn (fun hu=>k69 p14 hu p11)
   let p16:=fun hu=>k117 hu p15
   let p17:=fun hu=>k112 hu p12
   let p18:=nn (fun hu=>k5 hu p16 p17)
   let p19:=fun hu=>k113 p18 hu
   let p20:=fun hu=>k319 hu a4
   let p21:=nn (fun hu=>k47 p19 hu p20)
   let p22:=fun hu=>k315 p21 hu
   let p23:=fun hu=>k173 p12 hu
   let p24:=nn (fun hu=>k59 hu p22 p23)
   let p25:=fun hu=>k243 hu p24
   let p26:=fun hu=>k148 hu p21
   let p27:=fun hu=>k170 p12 hu
   let p28:=fun hu=>k130 hu p7
   let p29:=nn (fun hu=>k7 p3 p28 hu)
   let p30:=fun hu=>k140 p29 hu
   let p31:=fun hu=>k406 hu a3 a4
   let p32:=fun hu=>k349 hu a3
   let p33:=fun hu=>k442 hu p25 p26 p27 p30 p8 a2 p31 p32
   let p34:=nn (fun hu=>k3 p0 hu p33)
   let p35:=fun hu=>k96 p34 hu
   let p36:=fun hu=>k94 p34 hu
   k416 p35 p25 p26 a2 p27 p36 p29 p32
  have k444:c 8 = 2 → c 1 = 1 → c 23 ≠ 1 → c 29 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=fun hu=>k196 hu a4
   let p2:=fun hu=>k409 hu p0 p1
   let p3:=fun hu=>k359 hu a5
   let p4:=nn (fun hu=>k69 p2 hu p3)
   let p5:=fun hu=>k117 hu p4
   let p6:=fun hu=>k112 hu a0
   let p7:=nn (fun hu=>k5 hu p5 p6)
   let p8:=fun hu=>k113 p7 hu
   let p9:=fun hu=>k319 hu a5
   let p10:=nn (fun hu=>k47 p8 hu p9)
   let p11:=fun hu=>k148 hu p10
   let p12:=fun hu=>k315 p10 hu
   let p13:=fun hu=>k173 a0 hu
   let p14:=nn (fun hu=>k59 hu p12 p13)
   let p15:=fun hu=>k243 hu p14
   let p16:=fun hu=>k96 a1 hu
   let p17:=fun hu=>k170 a0 hu
   let p18:=fun hu=>k94 a1 hu
   let p19:=fun hu=>k179 a0 hu
   let p20:=fun hu=>k349 hu a4
   let p21:=fun hu=>k412 hu p16 a3 p17 p18 p19 p20
   let p22:=nn (fun hu=>k25 p15 p21 hu)
   let p23:=fun hu=>k143 hu p22
   let p24:=nn (fun hu=>k8 hu p11 p23)
   let p25:=fun hu=>k150 p24 hu
   let p26:=fun hu=>k353 hu a5
   let p27:=nn (fun hu=>k65 p25 hu p26)
   let p28:=fun hu=>k136 hu p27
   let p29:=fun hu=>k416 p16 p15 p11 a3 p17 p18 hu p20
   let p30:=nn (fun hu=>k7 hu p28 p29)
   let p31:=fun hu=>k242 p22 hu
   let p32:=fun hu=>k144 p24 hu
   let p33:=fun hu=>k182 a0 hu
   let p34:=nn (fun hu=>k428 p31 a3 hu p32 a2 p33 p20)
   let p35:=fun hu=>k273 p34 hu
   let p36:=nn (fun hu=>k75 hu p35 p19)
   k138 p30 p36
  have k445:c 16 = 2 → c 6 ≠ 1 → c 52 ≠ 2 → c 5 ≠ 2 → c 23 ≠ 1 → c 29 ≠ 1 → c 53 ≠ 2 → c 44 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k143 hu a0
   let p1:=nn (fun hu=>k8 hu a1 p0)
   let p2:=fun hu=>k150 p1 hu
   let p3:=nn (fun hu=>k65 p2 hu a8)
   let p4:=fun hu=>k136 hu p3
   let p5:=nn (fun hu=>k7 hu p4 a3)
   let p6:=fun hu=>k242 a0 hu
   let p7:=fun hu=>k144 p1 hu
   let p8:=nn (fun hu=>k428 p6 a5 hu p7 a4 a6 a7)
   let p9:=fun hu=>k273 p8 hu
   let p10:=nn (fun hu=>k75 hu p9 a2)
   k138 p5 p10
  have k446:c 52 = 1 → c 5 ≠ 2 → c 8 ≠ 2 → c 23 ≠ 1 → c 29 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k178 hu a0
   let p2:=nn (fun hu=>k10 hu p1 a2)
   let p3:=fun hu=>k162 p2 hu
   let p4:=fun hu=>k196 hu a5
   let p5:=fun hu=>k359 hu a6
   let p6:=fun hu=>k401 hu a2 p4 p5
   let p7:=nn (fun hu=>k30 p3 p6 hu)
   let p8:=fun hu=>k227 hu p7
   let p9:=nn (fun hu=>k22 p0 hu p8)
   let p10:=fun hu=>k228 p9 hu
   let p11:=fun hu=>k139 hu a0
   let p12:=nn (fun hu=>k7 hu p11 a1)
   let p13:=fun hu=>k129 p12 hu
   let p14:=nn (fun hu=>k439 a3 hu p13 p6 a5 a6)
   let p15:=fun hu=>k186 hu p14
   let p16:=fun hu=>k385 hu p0 p15
   let p17:=nn (fun hu=>k33 hu p10 p16)
   let p18:=fun hu=>k219 hu p17
   let p19:=fun hu=>k165 p2 hu
   let p20:=fun hu=>k231 p9 hu
   let p21:=nn (fun hu=>k34 p19 p20 hu)
   let p22:=fun hu=>k224 hu p21
   let p23:=nn (fun hu=>k20 p18 hu p22)
   let p24:=fun hu=>k217 p23 hu
   let p25:=fun hu=>k101 hu p17
   let p26:=fun hu=>k108 hu p14
   let p27:=nn (fun hu=>k4 p25 p26 hu)
   let p28:=fun hu=>k100 p27 hu
   let p29:=nn (fun hu=>k32 hu p24 p28)
   let p30:=fun hu=>k258 p29 hu
   let p31:=fun hu=>k159 p2 hu
   let p32:=fun hu=>k214 p23 hu
   let p33:=nn (fun hu=>k23 p31 p32 hu)
   let p34:=fun hu=>k235 p33 hu
   k37 p30 a3 p34
  have k447:c 52 ≠ 2 → c 5 ≠ 2 → c 1 = 1 → c 23 ≠ 1 → c 29 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k444 hu a2 a3 a4 a5 a6
   let p1:=fun hu=>k446 hu a1 p0 a3 a4 a5 a6
   let p2:=nn (fun hu=>k75 hu p1 a0)
   let p3:=fun hu=>k177 hu p2
   let p4:=nn (fun hu=>k10 p3 hu p0)
   let p5:=fun hu=>k181 p4 hu
   let p6:=fun hu=>k406 hu a5 a6
   let p7:=nn (fun hu=>k78 hu p5 p6)
   let p8:=fun hu=>k311 hu p7
   let p9:=fun hu=>k94 a2 hu
   let p10:=nn (fun hu=>k45 p8 p9 hu)
   let p11:=fun hu=>k246 hu p2
   let p12:=fun hu=>k172 p4 hu
   let p13:=fun hu=>k319 hu a6
   let p14:=fun hu=>k420 hu p11 p12 p13
   let p15:=fun hu=>k349 hu a5
   let p16:=fun hu=>k353 hu a6
   let p17:=fun hu=>k445 hu p14 a0 a1 a3 a4 p6 p15 p16
   let p18:=nn (fun hu=>k25 p11 hu p17)
   let p19:=fun hu=>k96 a2 hu
   let p20:=nn (fun hu=>k412 p18 p19 a4 hu p9 a0 p15)
   k307 p10 p20
  have k448:c 41 = 0 → c 50 ≠ 1 → c 38 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k336 hu a0
   let p1:=nn (fun hu=>k56 p0 hu a2)
   let p2:=fun hu=>k321 hu p1
   let p3:=fun hu=>k339 a0 hu
   let p4:=nn (fun hu=>k72 p3 a1 hu)
   let p5:=fun hu=>k328 hu p4
   let p6:=nn (fun hu=>k53 hu p2 p5)
   let p7:=fun hu=>k415 hu p5 a3
   let p8:=fun hu=>k375 hu
   let p9:=nn (fun hu=>k74 hu p7 p8)
   k329 p6 p9
  have k449:c 8 = 1 → c 39 ≠ 0 → c 30 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k181 a0 hu
   let p1:=nn (fun hu=>k78 hu p0 a3)
   let p2:=fun hu=>k311 hu p1
   let p3:=fun hu=>k169 a0 hu
   let p4:=nn (fun hu=>k57 a1 p3 hu)
   let p5:=fun hu=>k307 hu p4
   k45 p2 a2 p5
  have k450:c 8 = 0 → c 20 ≠ 2 → c 2 ≠ 1 → c 21 ≠ 0 → c 18 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k162 a0 hu
   let p2:=nn (fun hu=>k30 p1 a4 hu)
   let p3:=fun hu=>k227 hu p2
   let p4:=nn (fun hu=>k22 p0 hu p3)
   let p5:=fun hu=>k228 p4 hu
   let p6:=nn (fun hu=>k33 hu p5 a1)
   let p7:=fun hu=>k219 hu p6
   let p8:=fun hu=>k231 p4 hu
   let p9:=nn (fun hu=>k34 a3 p8 hu)
   let p10:=fun hu=>k224 hu p9
   let p11:=nn (fun hu=>k20 p7 hu p10)
   let p12:=fun hu=>k217 p11 hu
   let p13:=fun hu=>k101 hu p6
   let p14:=nn (fun hu=>k4 p13 a2 hu)
   let p15:=fun hu=>k100 p14 hu
   let p16:=nn (fun hu=>k32 hu p12 p15)
   let p17:=fun hu=>k258 p16 hu
   let p18:=fun hu=>k159 a0 hu
   let p19:=fun hu=>k214 p11 hu
   let p20:=nn (fun hu=>k23 p18 p19 hu)
   let p21:=fun hu=>k235 p20 hu
   k37 p17 a5 p21
  have k451:c 52 = 2 → c 1 = 1 → c 23 ≠ 1 → c 29 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k211 hu a4
   let p2:=fun hu=>k209 hu a0
   let p3:=nn (fun hu=>k16 hu p1 p2)
   let p4:=fun hu=>k198 p3 hu
   let p5:=fun hu=>k179 hu a0
   let p6:=fun hu=>k196 hu a4
   let p7:=fun hu=>k359 hu a5
   let p8:=fun hu=>k401 hu p5 p6 p7
   let p9:=nn (fun hu=>k439 a2 hu p4 p8 a4 a5)
   let p10:=fun hu=>k186 hu p9
   let p11:=fun hu=>k385 hu p0 p10
   let p12:=fun hu=>k108 hu p9
   let p13:=fun hu=>k433 hu p4 p8 a4 a5
   let p14:=fun hu=>k450 hu p11 p12 p13 p8 a2
   let p15:=nn (fun hu=>k10 p14 hu p5)
   let p16:=fun hu=>k94 a1 hu
   let p17:=fun hu=>k406 hu a4 a5
   let p18:=nn (fun hu=>k449 p15 hu p16 p17)
   let p19:=fun hu=>k266 hu p18
   let p20:=fun hu=>k274 hu a0
   let p21:=nn (fun hu=>k35 p19 hu p20)
   let p22:=fun hu=>k96 a1 hu
   let p23:=fun hu=>k349 hu a4
   let p24:=fun hu=>k425 hu a3 p23
   let p25:=fun hu=>k448 hu p22 p24 p23
   let p26:=fun hu=>k58 p18 hu
   let p27:=fun hu=>k413 hu p19 p26 p16
   let p28:=nn (fun hu=>k60 p25 hu p27)
   k270 p21 p28
  have k452:c 29 ≠ 1 → c 23 ≠ 1 → c 8 = 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k181 a2 hu
   let p2:=fun hu=>k406 hu a3 a4
   let p3:=nn (fun hu=>k78 hu p1 p2)
   let p4:=fun hu=>k278 hu p3
   let p5:=nn (fun hu=>k37 p4 a1 hu)
   let p6:=fun hu=>k90 hu p5
   let p7:=nn (fun hu=>k3 p0 hu p6)
   let p8:=fun hu=>k451 hu p7 a1 a0 a3 a4
   let p9:=fun hu=>k178 a2 hu
   let p10:=nn (fun hu=>k75 hu p9 p8)
   let p11:=fun hu=>k246 hu p10
   let p12:=fun hu=>k172 a2 hu
   let p13:=fun hu=>k94 p7 hu
   let p14:=nn (fun hu=>k449 a2 hu p13 p2)
   let p15:=fun hu=>k58 p14 hu
   let p16:=fun hu=>k96 p7 hu
   let p17:=fun hu=>k349 hu a3
   let p18:=fun hu=>k319 hu a4
   let p19:=fun hu=>k419 a0 p11 p12 p15 p16 p13 hu p17 p18
   k447 p8 p19 p7 a1 a0 a3 a4
  have k453:c 24 = 0 → c 6 ≠ 1 → c 16 ≠ 0 → c 52 ≠ 2 → c 38 ≠ 1 → c 39 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k284 a0 hu
   let p1:=fun hu=>k144 hu a0
   let p2:=nn (fun hu=>k8 p1 a1 hu)
   let p3:=fun hu=>k143 p2 hu
   let p4:=nn (fun hu=>k25 a2 hu p3)
   let p5:=fun hu=>k241 p4 hu
   let p6:=nn (fun hu=>k54 p0 p5 hu)
   let p7:=nn (fun hu=>k421 hu p4 a4 a5 a6 a3)
   k333 p6 p7
  have k454:c 23 ≠ 1 → c 8 = 1 → c 18 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k178 a1 hu
   let p1:=nn (fun hu=>k452 hu a0 a1 a3 a4)
   let p2:=fun hu=>k301 p1 hu
   let p3:=nn (fun hu=>k439 a0 p2 hu a2 a3 a4)
   let p4:=fun hu=>k198 hu p3
   let p5:=fun hu=>k211 hu a3
   let p6:=nn (fun hu=>k16 p4 p5 hu)
   let p7:=fun hu=>k209 p6 hu
   let p8:=nn (fun hu=>k75 hu p0 p7)
   let p9:=fun hu=>k246 hu p8
   let p10:=fun hu=>k172 a1 hu
   let p11:=fun hu=>k319 hu a4
   let p12:=fun hu=>k420 hu p9 p10 p11
   let p13:=fun hu=>k298 p1 hu
   let p14:=fun hu=>k363 hu
   let p15:=fun hu=>k181 a1 hu
   let p16:=fun hu=>k406 hu a3 a4
   let p17:=nn (fun hu=>k78 hu p15 p16)
   let p18:=fun hu=>k278 hu p17
   let p19:=nn (fun hu=>k37 p18 a0 hu)
   let p20:=fun hu=>k90 hu p19
   let p21:=nn (fun hu=>k3 p14 hu p20)
   let p22:=fun hu=>k94 p21 hu
   let p23:=nn (fun hu=>k449 a1 hu p22 p16)
   let p24:=fun hu=>k58 p23 hu
   let p25:=fun hu=>k453 hu p12 p9 p7 p13 p24 p22
   let p26:=fun hu=>k282 hu p1
   let p27:=nn (fun hu=>k39 p25 p26 hu)
   let p28:=fun hu=>k146 hu p27
   let p29:=nn (fun hu=>k8 hu p12 p28)
   let p30:=fun hu=>k150 p29 hu
   let p31:=fun hu=>k129 hu p3
   let p32:=fun hu=>k128 hu p27
   let p33:=nn (fun hu=>k7 p31 hu p32)
   let p34:=fun hu=>k136 p33 hu
   let p35:=fun hu=>k353 hu a4
   k65 p30 p34 p35
  have k455:c 8 = 1 → c 18 ≠ 1 → c 54 = 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k454 hu a0 a1 a2 a3)
   let p1:=fun hu=>k38 p0 hu
   let p2:=fun hu=>k403 hu p1 a2
   let p3:=fun hu=>k440 hu p2 a1 a2 a3
   let p4:=nn (fun hu=>k443 hu p2 p3 a2 a3)
   let p5:=fun hu=>k108 hu p4
   let p6:=fun hu=>k276 p0 hu
   let p7:=nn (fun hu=>k49 p2 p6 hu)
   let p8:=fun hu=>k106 hu p7
   let p9:=nn (fun hu=>k4 hu p5 p8)
   let p10:=fun hu=>k101 p9 hu
   let p11:=fun hu=>k395 hu
   let p12:=fun hu=>k433 hu p2 a1 a2 a3
   let p13:=fun hu=>k166 a0 hu
   let p14:=nn (fun hu=>k34 p12 p13 hu)
   let p15:=fun hu=>k232 hu p14
   let p16:=nn (fun hu=>k22 p11 hu p15)
   let p17:=fun hu=>k228 p16 hu
   let p18:=fun hu=>k186 hu p4
   let p19:=fun hu=>k385 hu p11 p18
   k33 p10 p17 p19
  have k456:c 43 = 1 → c 23 ≠ 1 → c 8 = 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k186 hu a0
   let p2:=nn (fun hu=>k13 p0 p1 hu)
   let p3:=fun hu=>k108 hu a0
   let p4:=fun hu=>k165 a2 hu
   let p5:=nn (fun hu=>k450 a2 hu p3 p4 a3 a1)
   k185 p2 p5
  have k457:c 8 ≠ 2 → c 55 = 2 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 hu a2
   let p1:=fun hu=>k359 hu a1
   let p2:=fun hu=>k401 hu a0 p0 p1
   let p3:=fun hu=>k455 hu p2 a2 a1
   let p4:=nn (fun hu=>k10 hu p3 a0)
   let p5:=fun hu=>k159 p4 hu
   let p6:=fun hu=>k180 p4 hu
   let p7:=fun hu=>k406 hu a2 a1
   let p8:=nn (fun hu=>k78 p6 hu p7)
   let p9:=fun hu=>k279 hu p8
   let p10:=fun hu=>k456 hu p9 p4 p2
   let p11:=nn (fun hu=>k439 p9 p10 hu p2 a2 a1)
   let p12:=nn (fun hu=>k403 p11 hu a2)
   let p13:=fun hu=>k235 hu p12
   let p14:=nn (fun hu=>k23 p5 hu p13)
   let p15:=fun hu=>k214 hu p14
   let p16:=fun hu=>k165 p4 hu
   let p17:=fun hu=>k395 hu
   let p18:=fun hu=>k162 p4 hu
   let p19:=nn (fun hu=>k30 p18 p2 hu)
   let p20:=fun hu=>k227 hu p19
   let p21:=nn (fun hu=>k22 p17 hu p20)
   let p22:=fun hu=>k231 p21 hu
   let p23:=nn (fun hu=>k34 p16 p22 hu)
   let p24:=fun hu=>k224 hu p23
   let p25:=nn (fun hu=>k20 hu p15 p24)
   let p26:=nn (fun hu=>k438 p4 hu p13 p10 p16 p2)
   let p27:=fun hu=>k99 p26 hu
   let p28:=fun hu=>k260 hu p12
   let p29:=nn (fun hu=>k32 hu p27 p28)
   k216 p25 p29
  have k458:c 23 ≠ 1 → c 55 = 2 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=nn (fun hu=>k457 hu a1 a2 a3)
   let p2:=fun hu=>k444 p1 hu a0 a3 a2 a1
   let p3:=nn (fun hu=>k3 p0 p2 hu)
   let p4:=fun hu=>k176 p1 hu
   let p5:=fun hu=>k196 hu a2
   let p6:=fun hu=>k409 hu p4 p5
   let p7:=fun hu=>k359 hu a1
   let p8:=nn (fun hu=>k69 p6 hu p7)
   let p9:=fun hu=>k117 hu p8
   let p10:=fun hu=>k112 hu p1
   let p11:=nn (fun hu=>k5 hu p9 p10)
   let p12:=fun hu=>k113 p11 hu
   let p13:=fun hu=>k319 hu a1
   let p14:=nn (fun hu=>k47 p12 hu p13)
   let p15:=fun hu=>k148 hu p14
   let p16:=fun hu=>k170 p1 hu
   let p17:=fun hu=>k179 p1 hu
   let p18:=fun hu=>k406 hu a2 a1
   let p19:=fun hu=>k349 hu a2
   let p20:=nn (fun hu=>k442 p3 hu p15 p16 p17 a0 a3 p18 p19)
   let p21:=fun hu=>k315 p14 hu
   let p22:=fun hu=>k173 p1 hu
   let p23:=nn (fun hu=>k59 hu p21 p22)
   k243 p20 p23
  have k459:c 55 = 2 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k458 hu a0 a1 a2)
   let p1:=fun hu=>k234 hu p0
   let p2:=nn (fun hu=>k457 hu a0 a1 a2)
   let p3:=fun hu=>k161 p2 hu
   let p4:=nn (fun hu=>k23 hu p1 p3)
   let p5:=fun hu=>k213 hu p4
   let p6:=fun hu=>k38 p0 hu
   let p7:=fun hu=>k403 hu p6 a1
   let p8:=nn (fun hu=>k443 hu p7 a2 a1 a0)
   let p9:=fun hu=>k256 hu p8
   let p10:=fun hu=>k433 hu p7 p9 a1 a0
   let p11:=fun hu=>k167 p2 hu
   let p12:=nn (fun hu=>k34 p10 hu p11)
   let p13:=fun hu=>k223 hu p12
   let p14:=nn (fun hu=>k20 p5 p13 hu)
   let p15:=fun hu=>k108 hu p8
   let p16:=fun hu=>k276 p0 hu
   let p17:=nn (fun hu=>k49 p7 p16 hu)
   let p18:=fun hu=>k106 hu p17
   let p19:=nn (fun hu=>k4 hu p15 p18)
   let p20:=fun hu=>k98 p19 hu
   let p21:=fun hu=>k259 hu p0
   let p22:=nn (fun hu=>k32 p20 p21 hu)
   k218 p14 p22
  have k460:c 23 = 1 → c 8 = 2 → c 54 = 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 hu a0
   let p1:=fun hu=>k161 a1 hu
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k213 hu p2
   let p4:=fun hu=>k211 hu a2
   let p5:=fun hu=>k38 a0 hu
   let p6:=fun hu=>k403 hu p5 a2
   let p7:=fun hu=>k276 a0 hu
   let p8:=nn (fun hu=>k49 p6 p7 hu)
   let p9:=fun hu=>k200 hu p8
   let p10:=nn (fun hu=>k16 hu p4 p9)
   let p11:=fun hu=>k207 p10 hu
   let p12:=fun hu=>k179 a1 hu
   let p13:=nn (fun hu=>k75 p11 hu p12)
   let p14:=fun hu=>k139 hu p13
   let p15:=fun hu=>k131 hu p8
   let p16:=nn (fun hu=>k7 hu p14 p15)
   let p17:=fun hu=>k132 p16 hu
   let p18:=nn (fun hu=>k63 p17 hu a3)
   let p19:=fun hu=>k108 hu p18
   let p20:=fun hu=>k106 hu p8
   let p21:=nn (fun hu=>k4 hu p19 p20)
   let p22:=fun hu=>k101 p21 hu
   let p23:=fun hu=>k395 hu
   let p24:=fun hu=>k186 hu p18
   let p25:=fun hu=>k385 hu p23 p24
   let p26:=nn (fun hu=>k33 p22 hu p25)
   let p27:=fun hu=>k220 hu p26
   let p28:=fun hu=>k98 p21 hu
   let p29:=fun hu=>k259 hu a0
   let p30:=nn (fun hu=>k32 p28 p29 hu)
   let p31:=fun hu=>k218 hu p30
   k20 p3 p27 p31
  have k461:c 5 = 0 → c 8 = 2 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k361 a2 hu
   let p1:=fun hu=>k459 hu a2 a3
   let p2:=nn (fun hu=>k82 hu p0 p1)
   let p3:=fun hu=>k317 hu p2
   let p4:=fun hu=>k138 a0 hu
   let p5:=fun hu=>k179 a1 hu
   let p6:=nn (fun hu=>k75 p4 hu p5)
   let p7:=fun hu=>k247 hu p6
   let p8:=fun hu=>k273 hu p6
   let p9:=fun hu=>k126 a0 hu
   let p10:=fun hu=>k441 hu a3
   let p11:=fun hu=>k460 hu a1 a2 p10
   let p12:=fun hu=>k182 a1 hu
   let p13:=fun hu=>k349 hu a2
   let p14:=nn (fun hu=>k428 hu a3 p8 p9 p11 p12 p13)
   let p15:=fun hu=>k242 hu p14
   let p16:=nn (fun hu=>k25 hu p7 p15)
   let p17:=fun hu=>k243 p16 hu
   let p18:=fun hu=>k173 a1 hu
   let p19:=nn (fun hu=>k59 p17 hu p18)
   let p20:=fun hu=>k315 hu p19
   let p21:=fun hu=>k141 hu p16
   let p22:=fun hu=>k286 hu p14
   let p23:=nn (fun hu=>k39 p9 hu p22)
   let p24:=fun hu=>k145 hu p23
   let p25:=nn (fun hu=>k8 p21 p24 hu)
   let p26:=fun hu=>k149 p25 hu
   k47 p3 p20 p26
  have k462:c 16 = 0 → c 6 ≠ 1 → c 40 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k59 p0 hu a2)
   let p2:=fun hu=>k315 hu p1
   let p3:=fun hu=>k141 hu a0
   let p4:=nn (fun hu=>k8 p3 a1 hu)
   let p5:=fun hu=>k149 p4 hu
   k47 a3 p2 p5
  have k463:c 5 = 2 → c 8 = 2 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k361 a2 hu
   let p2:=fun hu=>k459 hu a2 a3
   let p3:=nn (fun hu=>k82 hu p1 p2)
   let p4:=fun hu=>k351 hu p3
   let p5:=fun hu=>k137 a0 hu
   let p6:=nn (fun hu=>k65 p4 hu p5)
   let p7:=fun hu=>k151 hu p6
   let p8:=fun hu=>k173 a1 hu
   let p9:=fun hu=>k317 hu p3
   let p10:=fun hu=>k462 hu p7 p8 p9
   let p11:=fun hu=>k170 a1 hu
   let p12:=fun hu=>k140 a0 hu
   let p13:=fun hu=>k134 a0 hu
   let p14:=fun hu=>k460 hu a1 a2 p13
   let p15:=fun hu=>k182 a1 hu
   let p16:=fun hu=>k349 hu a2
   let p17:=fun hu=>k442 hu p10 p7 p11 p12 p14 a3 p15 p16
   let p18:=nn (fun hu=>k3 p0 hu p17)
   let p19:=fun hu=>k96 p18 hu
   let p20:=fun hu=>k94 p18 hu
   k416 p19 p10 p7 a3 p11 p20 a0 p16
  have k464:c 8 = 2 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k461 hu a0 a1 a2
   let p1:=fun hu=>k463 hu a0 a1 a2
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k139 p2 hu
   let p4:=fun hu=>k179 a0 hu
   let p5:=nn (fun hu=>k75 hu p3 p4)
   let p6:=fun hu=>k207 hu p5
   let p7:=fun hu=>k211 hu a1
   let p8:=fun hu=>k361 a1 hu
   let p9:=fun hu=>k459 hu a1 a2
   let p10:=nn (fun hu=>k82 hu p8 p9)
   let p11:=fun hu=>k351 hu p10
   let p12:=fun hu=>k136 p2 hu
   let p13:=nn (fun hu=>k65 p11 p12 hu)
   let p14:=fun hu=>k206 hu p13
   k16 p6 p7 p14
  have k465:c 52 = 1 → c 33 ≠ 0 → c 5 ≠ 2 → c 8 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k178 hu a0
   let p1:=nn (fun hu=>k10 hu p0 a3)
   let p2:=fun hu=>k395 hu
   let p3:=fun hu=>k139 hu a0
   let p4:=nn (fun hu=>k7 hu p3 a2)
   let p5:=fun hu=>k132 p4 hu
   let p6:=nn (fun hu=>k63 p5 hu a4)
   let p7:=fun hu=>k186 hu p6
   let p8:=fun hu=>k385 hu p2 p7
   let p9:=fun hu=>k108 hu p6
   let p10:=fun hu=>k165 p1 hu
   let p11:=fun hu=>k256 hu p6
   let p12:=nn (fun hu=>k450 p1 p8 p9 p10 p11 hu)
   let p13:=fun hu=>k180 p1 hu
   let p14:=fun hu=>k388 p2 p11 p10 p7 p5 a1 hu
   let p15:=nn (fun hu=>k78 p13 hu p14)
   k279 p12 p15
  have k466:c 23 = 1 → c 43 = 1 → c 33 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 hu a1
   let p1:=fun hu=>k276 a0 hu
   let p2:=nn (fun hu=>k49 a2 p1 hu)
   let p3:=fun hu=>k106 hu p2
   let p4:=nn (fun hu=>k4 hu p0 p3)
   let p5:=fun hu=>k101 p4 hu
   let p6:=fun hu=>k398 hu
   let p7:=fun hu=>k186 hu a1
   let p8:=nn (fun hu=>k13 p6 p7 hu)
   let p9:=fun hu=>k185 p8 hu
   let p10:=nn (fun hu=>k33 p5 hu p9)
   let p11:=fun hu=>k220 hu p10
   let p12:=fun hu=>k98 p4 hu
   let p13:=fun hu=>k259 hu a0
   let p14:=nn (fun hu=>k32 p12 p13 hu)
   let p15:=fun hu=>k218 hu p14
   let p16:=nn (fun hu=>k20 hu p11 p15)
   let p17:=fun hu=>k222 p16 hu
   let p18:=fun hu=>k279 a0 hu
   let p19:=fun hu=>k395 hu
   let p20:=fun hu=>k256 hu a1
   let p21:=fun hu=>k379 p4 p9 p19 p20 hu
   let p22:=nn (fun hu=>k78 hu p18 p21)
   let p23:=fun hu=>k180 hu p22
   let p24:=nn (fun hu=>k10 p23 hu a3)
   let p25:=fun hu=>k166 p24 hu
   let p26:=fun hu=>k228 hu p10
   let p27:=nn (fun hu=>k22 p19 p26 hu)
   let p28:=fun hu=>k232 p27 hu
   k34 p17 p25 p28
  have k467:c 53 ≠ 2 → c 8 = 1 → c 23 ≠ 1 → c 22 ≠ 2 → c 38 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k181 a1 hu
   let p2:=nn (fun hu=>k78 hu p1 a0)
   let p3:=fun hu=>k278 hu p2
   let p4:=nn (fun hu=>k37 p3 a2 hu)
   let p5:=fun hu=>k90 hu p4
   let p6:=nn (fun hu=>k3 p0 hu p5)
   let p7:=fun hu=>k94 p6 hu
   let p8:=nn (fun hu=>k449 a1 hu p7 a0)
   let p9:=fun hu=>k266 hu p8
   let p10:=nn (fun hu=>k35 p9 hu a3)
   let p11:=fun hu=>k96 p6 hu
   let p12:=fun hu=>k448 hu p11 a4 a5
   let p13:=fun hu=>k311 hu p2
   let p14:=nn (fun hu=>k45 p13 p7 hu)
   let p15:=fun hu=>k310 p14 hu
   let p16:=nn (fun hu=>k60 p12 hu p15)
   k270 p10 p16
  have k468:c 43 ≠ 0 → c 22 ≠ 2 → c 33 ≠ 0 → c 8 ≠ 2 → c 38 ≠ 2 → c 44 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k398 hu
   let p1:=nn (fun hu=>k63 a0 hu a6)
   let p2:=fun hu=>k186 hu p1
   let p3:=nn (fun hu=>k13 p0 p2 hu)
   let p4:=fun hu=>k185 p3 hu
   let p5:=fun hu=>k395 hu
   let p6:=fun hu=>k256 hu p1
   let p7:=fun hu=>k466 hu p1 a2 a3
   let p8:=fun hu=>k456 p1 p7 hu p6
   let p9:=nn (fun hu=>k10 p8 hu a3)
   let p10:=nn (fun hu=>k467 hu p9 p7 a1 a4 a5)
   let p11:=fun hu=>k379 hu p4 p5 p6 p10
   let p12:=fun hu=>k108 hu p1
   let p13:=nn (fun hu=>k4 p11 p12 hu)
   let p14:=nn (fun hu=>k388 p5 p6 hu p2 a0 a2 p10)
   k384 p13 p14 a2 p10
  have k469:c 45 = 2 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k211 hu a1
   let p1:=fun hu=>k206 hu a0
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k207 p2 hu
   let p4:=fun hu=>k198 p2 hu
   let p5:=fun hu=>k137 hu a0
   let p6:=fun hu=>k464 hu a1 a2
   let p7:=fun hu=>k441 hu a2
   let p8:=fun hu=>k465 hu p4 p5 p6 p7
   let p9:=nn (fun hu=>k75 p3 p8 hu)
   let p10:=fun hu=>k274 hu p9
   let p11:=fun hu=>k349 hu a1
   let p12:=fun hu=>k425 hu a2 p11
   let p13:=nn (fun hu=>k468 hu p10 p4 p6 p12 p11 p7)
   let p14:=fun hu=>k107 hu p13
   let p15:=fun hu=>k132 hu p13
   let p16:=nn (fun hu=>k7 p15 hu p5)
   let p17:=fun hu=>k130 p16 hu
   let p18:=nn (fun hu=>k49 p4 p17 hu)
   let p19:=fun hu=>k106 hu p18
   let p20:=nn (fun hu=>k4 p14 hu p19)
   let p21:=fun hu=>k99 p20 hu
   let p22:=fun hu=>k102 p20 hu
   let p23:=fun hu=>k395 hu
   let p24:=fun hu=>k255 hu p13
   let p25:=fun hu=>k396 hu
   let p26:=fun hu=>k127 p16 hu
   let p27:=fun hu=>k300 hu p13
   let p28:=nn (fun hu=>k44 p27 a2 hu)
   let p29:=fun hu=>k283 hu p28
   let p30:=nn (fun hu=>k39 hu p26 p29)
   let p31:=fun hu=>k144 hu p30
   let p32:=fun hu=>k152 hu a0
   let p33:=nn (fun hu=>k8 p31 hu p32)
   let p34:=fun hu=>k142 p33 hu
   let p35:=fun hu=>k248 hu p9
   let p36:=nn (fun hu=>k25 hu p34 p35)
   let p37:=fun hu=>k243 p36 hu
   let p38:=fun hu=>k361 a1 hu
   let p39:=fun hu=>k353 a0 hu
   let p40:=nn (fun hu=>k82 hu p38 p39)
   let p41:=fun hu=>k317 hu p40
   let p42:=fun hu=>k148 p33 hu
   let p43:=nn (fun hu=>k47 p41 p42 hu)
   let p44:=fun hu=>k316 p43 hu
   let p45:=nn (fun hu=>k59 p37 hu p44)
   let p46:=fun hu=>k172 hu p45
   let p47:=nn (fun hu=>k10 hu p46 p6)
   let p48:=fun hu=>k174 p47 hu
   let p49:=fun hu=>k357 hu p40
   let p50:=fun hu=>k110 hu p47
   let p51:=fun hu=>k115 hu p43
   let p52:=nn (fun hu=>k5 p50 hu p51)
   let p53:=fun hu=>k117 p52 hu
   let p54:=nn (fun hu=>k69 p49 p53 hu)
   let p55:=fun hu=>k356 p54 hu
   let p56:=nn (fun hu=>k70 p48 hu p55)
   let p57:=fun hu=>k334 hu p56
   let p58:=nn (fun hu=>k55 p25 p57 hu)
   let p59:=fun hu=>k254 hu p58
   let p60:=nn (fun hu=>k30 p24 hu p59)
   let p61:=fun hu=>k226 hu p60
   let p62:=nn (fun hu=>k22 p23 p61 hu)
   let p63:=fun hu=>k229 p62 hu
   let p64:=nn (fun hu=>k33 hu p22 p63)
   let p65:=fun hu=>k219 hu p64
   let p66:=fun hu=>k165 p47 hu
   let p67:=fun hu=>k232 p62 hu
   let p68:=nn (fun hu=>k34 p66 hu p67)
   let p69:=fun hu=>k223 hu p68
   let p70:=nn (fun hu=>k20 p65 p69 hu)
   let p71:=fun hu=>k218 p70 hu
   let p72:=nn (fun hu=>k32 hu p21 p71)
   let p73:=fun hu=>k258 p72 hu
   let p74:=fun hu=>k159 p47 hu
   let p75:=fun hu=>k215 p70 hu
   let p76:=nn (fun hu=>k23 p74 hu p75)
   let p77:=fun hu=>k234 p76 hu
   let p78:=fun hu=>k277 hu p18
   k37 p73 p77 p78
  have k470:c 52 = 2 → c 33 ≠ 0 → c 5 ≠ 1 → c 8 ≠ 2 → c 38 ≠ 2 → c 44 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k140 hu a0
   let p1:=nn (fun hu=>k7 hu a2 p0)
   let p2:=fun hu=>k274 hu a0
   let p3:=nn (fun hu=>k468 hu p2 a1 a3 a4 a5 a6)
   k132 p1 p3
  have k471:c 22 ≠ 2 → c 2 ≠ 1 → c 24 ≠ 2 → c 22 ≠ 1 → c 16 ≠ 1 → c 8 = 0 → c 33 ≠ 0 → c 23 ≠ 1 → c 6 ≠ 1 → c 8 ≠ 2 → c 32 ≠ 0 → c 38 ≠ 2 → c 44 ≠ 1 → c 10 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
   let p0:=fun hu=>k110 hu a5
   let p1:=nn (fun hu=>k468 hu a0 a6 a9 a11 a12 a14)
   let p2:=fun hu=>k107 hu p1
   let p3:=nn (fun hu=>k4 p2 a1 hu)
   let p4:=fun hu=>k103 p3 hu
   let p5:=fun hu=>k165 a5 hu
   let p6:=nn (fun hu=>k450 a5 p4 a1 p5 hu a7)
   let p7:=nn (fun hu=>k401 p6 a9 a13 hu)
   let p8:=fun hu=>k118 hu p7
   let p9:=nn (fun hu=>k5 p0 hu p8)
   let p10:=fun hu=>k114 p9 hu
   let p11:=nn (fun hu=>k47 a10 p10 hu)
   let p12:=fun hu=>k149 hu p11
   let p13:=nn (fun hu=>k8 hu a8 p12)
   let p14:=fun hu=>k144 p13 hu
   let p15:=nn (fun hu=>k39 p14 hu a2)
   let p16:=nn (fun hu=>k35 hu a3 a0)
   let p17:=fun hu=>k263 p16 hu
   let p18:=fun hu=>k316 p11 hu
   let p19:=fun hu=>k462 hu a8 p18 a10
   let p20:=nn (fun hu=>k25 p19 a4 hu)
   let p21:=fun hu=>k242 p20 hu
   let p22:=nn (fun hu=>k54 p17 hu p21)
   k285 p15 p22
  have k472:c 32 = 2 → c 30 ≠ 1 → c 41 ≠ 2 → c 39 ≠ 2 → c 36 ≠ 2 → c 5 = 2 → c 22 ≠ 1 → c 23 ≠ 1 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k361 a8 hu
   let p1:=fun hu=>k319 a0 hu
   let p2:=nn (fun hu=>k82 hu p0 p1)
   let p3:=fun hu=>k351 hu p2
   let p4:=fun hu=>k137 a5 hu
   let p5:=nn (fun hu=>k65 p3 hu p4)
   let p6:=fun hu=>k151 hu p5
   let p7:=fun hu=>k149 hu a0
   let p8:=nn (fun hu=>k8 hu p6 p7)
   let p9:=fun hu=>k144 p8 hu
   let p10:=fun hu=>k349 hu a8
   let p11:=nn (fun hu=>k428 a4 a9 a6 p9 a7 hu p10)
   let p12:=fun hu=>k313 hu p11
   let p13:=nn (fun hu=>k45 hu a1 p12)
   let p14:=fun hu=>k427 hu a4 a9 p9
   let p15:=fun hu=>k425 hu a9 p10
   let p16:=nn (fun hu=>k56 p14 hu p15)
   let p17:=fun hu=>k337 p16 hu
   let p18:=nn (fun hu=>k60 hu p17 a2)
   k308 p13 p18
  have k473:c 8 = 0 → c 33 ≠ 0 → c 23 ≠ 1 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k11 a0 hu
   let p1:=fun hu=>k196 hu a3
   let p2:=fun hu=>k110 hu a0
   let p3:=fun hu=>k361 a3 hu
   let p4:=fun hu=>k458 a2 hu a3 a4
   let p5:=nn (fun hu=>k82 hu p3 p4)
   let p6:=fun hu=>k317 hu p5
   let p7:=fun hu=>k168 a0 hu
   let p8:=fun hu=>k177 a0 hu
   let p9:=fun hu=>k351 hu p5
   let p10:=fun hu=>k469 hu a3 a4
   let p11:=nn (fun hu=>k65 p9 hu p10)
   let p12:=fun hu=>k136 hu p11
   let p13:=fun hu=>k349 hu a3
   let p14:=fun hu=>k425 hu a4 p13
   let p15:=fun hu=>k441 hu a4
   let p16:=fun hu=>k470 hu a1 p12 p0 p14 p13 p15
   let p17:=nn (fun hu=>k75 p8 hu p16)
   let p18:=nn (fun hu=>k465 p17 a1 hu p0 p15)
   let p19:=fun hu=>k131 p18 hu
   let p20:=nn (fun hu=>k49 a1 hu p19)
   let p21:=fun hu=>k105 hu p20
   let p22:=fun hu=>k128 p18 hu
   let p23:=fun hu=>k273 hu p17
   let p24:=fun hu=>k247 hu p17
   let p25:=fun hu=>k151 hu p11
   let p26:=nn (fun hu=>k471 hu p21 p22 p23 p24 a0 a1 a2 p25 p0 p6 p14 p13 p1 p15)
   let p27:=fun hu=>k268 p26 hu
   let p28:=nn (fun hu=>k57 p7 hu p27)
   let p29:=fun hu=>k306 hu p28
   let p30:=fun hu=>k271 p26 hu
   let p31:=fun hu=>k265 p26 hu
   let p32:=fun hu=>k472 hu p29 p30 p27 p31 p18 p23 a2 a3 a4
   let p33:=nn (fun hu=>k47 p6 hu p32)
   let p34:=fun hu=>k114 hu p33
   let p35:=nn (fun hu=>k5 p2 p34 hu)
   let p36:=fun hu=>k118 p35 hu
   let p37:=fun hu=>k401 hu p0 p1 p36
   let p38:=fun hu=>k456 hu a2 a0 p37
   let p39:=nn (fun hu=>k63 hu p38 p15)
   let p40:=fun hu=>k107 hu p39
   let p41:=fun hu=>k165 a0 hu
   let p42:=nn (fun hu=>k450 a0 hu p21 p41 p37 a2)
   let p43:=fun hu=>k103 hu p42
   k4 p40 p21 p43
  have k474:c 22 = 2 → c 50 ≠ 1 → c 5 = 2 → c 16 ≠ 0 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=fun hu=>k349 hu a4
   let p2:=fun hu=>k425 hu a5 p1
   let p3:=fun hu=>k448 hu a1 p2 p1
   let p4:=fun hu=>k271 a0 hu
   let p5:=nn (fun hu=>k60 p3 hu p4)
   let p6:=fun hu=>k309 hu p5
   let p7:=nn (fun hu=>k416 a1 a3 hu a5 p0 p6 a2 p1)
   let p8:=fun hu=>k361 a4 hu
   let p9:=fun hu=>k459 hu a4 a5
   let p10:=nn (fun hu=>k82 hu p8 p9)
   let p11:=fun hu=>k351 hu p10
   let p12:=fun hu=>k137 a2 hu
   let p13:=nn (fun hu=>k65 p11 hu p12)
   k151 p7 p13
  have k475:c 33 ≠ 0 → c 23 ≠ 1 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k473 hu a0 a1 a2 a3
   let p1:=fun hu=>k464 hu a2 a3
   let p2:=nn (fun hu=>k10 p0 hu p1)
   let p3:=fun hu=>k178 p2 hu
   let p4:=fun hu=>k361 a2 hu
   let p5:=fun hu=>k458 a1 hu a2 a3
   let p6:=nn (fun hu=>k82 hu p4 p5)
   let p7:=fun hu=>k351 hu p6
   let p8:=fun hu=>k469 hu a2 a3
   let p9:=nn (fun hu=>k65 p7 hu p8)
   let p10:=fun hu=>k136 hu p9
   let p11:=fun hu=>k349 hu a2
   let p12:=fun hu=>k425 hu a3 p11
   let p13:=fun hu=>k441 hu a3
   let p14:=fun hu=>k470 hu a0 p10 p1 p12 p11 p13
   let p15:=nn (fun hu=>k75 hu p3 p14)
   let p16:=fun hu=>k207 hu p15
   let p17:=fun hu=>k211 hu a2
   let p18:=nn (fun hu=>k16 p16 p17 hu)
   let p19:=fun hu=>k203 p18 hu
   let p20:=fun hu=>k138 hu p15
   let p21:=fun hu=>k404 hu p20 p17 p8
   let p22:=nn (fun hu=>k49 a0 hu p21)
   let p23:=fun hu=>k290 hu p22
   let p24:=fun hu=>k407 hu p19 p23
   let p25:=nn (fun hu=>k7 p20 p10 hu)
   let p26:=fun hu=>k246 hu p15
   let p27:=fun hu=>k474 hu p24 p25 p26 a2 a3
   let p28:=nn (fun hu=>k468 hu p27 a0 p1 p12 p11 p13)
   let p29:=fun hu=>k107 hu p28
   let p30:=fun hu=>k105 hu p22
   let p31:=nn (fun hu=>k4 p29 p30 hu)
   let p32:=fun hu=>k255 hu p28
   let p33:=fun hu=>k163 p2 hu
   let p34:=nn (fun hu=>k467 hu p2 a1 p27 p12 p11)
   let p35:=nn (fun hu=>k402 a0 p21 hu p32 p33 p34)
   k384 p31 p35 a0 p34
  have k476:c 16 = 2 → c 22 ≠ 1 → c 23 ≠ 1 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k361 a3 hu
   let p1:=fun hu=>k458 a2 hu a3 a4
   let p2:=nn (fun hu=>k82 hu p0 p1)
   let p3:=fun hu=>k351 hu p2
   let p4:=fun hu=>k469 hu a3 a4
   let p5:=nn (fun hu=>k65 p3 hu p4)
   let p6:=fun hu=>k151 hu p5
   let p7:=fun hu=>k143 hu a0
   let p8:=nn (fun hu=>k8 hu p6 p7)
   let p9:=fun hu=>k242 a0 hu
   let p10:=nn (fun hu=>k475 hu a2 a3 a4)
   let p11:=nn (fun hu=>k403 p10 hu a3)
   let p12:=fun hu=>k280 p11 hu
   let p13:=fun hu=>k349 hu a3
   let p14:=nn (fun hu=>k428 p9 a4 a1 hu a2 p12 p13)
   k144 p8 p14
  have k477:c 8 = 0 → c 23 ≠ 1 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k475 hu a1 a2 a3)
   let p1:=nn (fun hu=>k403 p0 hu a2)
   let p2:=fun hu=>k235 hu p1
   let p3:=fun hu=>k11 a0 hu
   let p4:=fun hu=>k196 hu a2
   let p5:=fun hu=>k110 hu a0
   let p6:=fun hu=>k361 a2 hu
   let p7:=fun hu=>k458 a1 hu a2 a3
   let p8:=nn (fun hu=>k82 hu p6 p7)
   let p9:=fun hu=>k317 hu p8
   let p10:=fun hu=>k177 a0 hu
   let p11:=fun hu=>k198 hu p0
   let p12:=fun hu=>k211 hu a2
   let p13:=nn (fun hu=>k16 p11 p12 hu)
   let p14:=fun hu=>k209 p13 hu
   let p15:=nn (fun hu=>k75 p10 hu p14)
   let p16:=fun hu=>k247 hu p15
   let p17:=fun hu=>k273 hu p15
   let p18:=fun hu=>k476 hu p17 a1 a2 a3
   let p19:=nn (fun hu=>k25 hu p16 p18)
   let p20:=fun hu=>k141 hu p19
   let p21:=fun hu=>k351 hu p8
   let p22:=fun hu=>k469 hu a2 a3
   let p23:=nn (fun hu=>k65 p21 hu p22)
   let p24:=fun hu=>k151 hu p23
   let p25:=nn (fun hu=>k8 p20 p24 hu)
   let p26:=fun hu=>k149 p25 hu
   let p27:=nn (fun hu=>k47 p9 hu p26)
   let p28:=fun hu=>k114 hu p27
   let p29:=nn (fun hu=>k5 p5 p28 hu)
   let p30:=fun hu=>k118 p29 hu
   let p31:=fun hu=>k401 hu p3 p4 p30
   let p32:=fun hu=>k456 hu a1 a0 p31
   let p33:=fun hu=>k165 a0 hu
   let p34:=nn (fun hu=>k438 a0 hu p2 p32 p33 p31)
   let p35:=fun hu=>k99 p34 hu
   let p36:=fun hu=>k260 hu p1
   let p37:=nn (fun hu=>k32 hu p35 p36)
   let p38:=fun hu=>k216 hu p37
   let p39:=fun hu=>k159 a0 hu
   let p40:=nn (fun hu=>k23 p39 hu p2)
   let p41:=fun hu=>k214 hu p40
   let p42:=fun hu=>k395 hu
   let p43:=fun hu=>k162 a0 hu
   let p44:=nn (fun hu=>k30 p43 p31 hu)
   let p45:=fun hu=>k227 hu p44
   let p46:=nn (fun hu=>k22 p42 hu p45)
   let p47:=fun hu=>k231 p46 hu
   let p48:=nn (fun hu=>k34 p33 p47 hu)
   let p49:=fun hu=>k224 hu p48
   k20 p38 p41 p49
  have k478:c 23 ≠ 1 → c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=nn (fun hu=>k475 hu a0 a1 a2)
   let p2:=nn (fun hu=>k403 p1 hu a1)
   let p3:=fun hu=>k90 hu p2
   let p4:=nn (fun hu=>k3 p0 hu p3)
   let p5:=fun hu=>k96 p4 hu
   let p6:=fun hu=>k477 hu a0 a1 a2
   let p7:=fun hu=>k464 hu a1 a2
   let p8:=nn (fun hu=>k10 p6 hu p7)
   let p9:=fun hu=>k178 p8 hu
   let p10:=fun hu=>k198 hu p1
   let p11:=fun hu=>k211 hu a1
   let p12:=nn (fun hu=>k16 p10 p11 hu)
   let p13:=fun hu=>k209 p12 hu
   let p14:=nn (fun hu=>k75 hu p9 p13)
   let p15:=fun hu=>k246 hu p14
   let p16:=fun hu=>k361 a1 hu
   let p17:=fun hu=>k458 a0 hu a1 a2
   let p18:=nn (fun hu=>k82 hu p16 p17)
   let p19:=fun hu=>k351 hu p18
   let p20:=fun hu=>k469 hu a1 a2
   let p21:=nn (fun hu=>k65 p19 hu p20)
   let p22:=fun hu=>k151 hu p21
   let p23:=fun hu=>k280 p2 hu
   let p24:=fun hu=>k349 hu a1
   let p25:=fun hu=>k425 hu a2 p24
   let p26:=nn (fun hu=>k467 p23 p8 a0 hu p25 p24)
   let p27:=fun hu=>k268 p26 hu
   let p28:=fun hu=>k94 p4 hu
   let p29:=fun hu=>k129 hu p1
   let p30:=fun hu=>k136 hu p21
   let p31:=nn (fun hu=>k7 p29 p30 hu)
   k416 p5 p15 p22 a2 p27 p28 p31 p24
  have k479:c 54 = 1 → c 29 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k478 hu a0 a1)
   let p1:=fun hu=>k38 p0 hu
   let p2:=fun hu=>k403 hu p1 a0
   let p3:=fun hu=>k276 p0 hu
   let p4:=nn (fun hu=>k49 p2 p3 hu)
   let p5:=fun hu=>k464 hu a0 a1
   let p6:=fun hu=>k466 p0 hu p2 p5
   let p7:=fun hu=>k441 hu a1
   let p8:=nn (fun hu=>k63 hu p6 p7)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k211 hu a0
   let p11:=fun hu=>k469 hu a0 a1
   k404 p4 p9 p10 p11
  have k480:c 5 = 0 → c 8 ≠ 2 → c 23 = 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 a0 hu
   let p1:=fun hu=>k129 a0 hu
   let p2:=fun hu=>k466 a2 hu p1 a1
   k63 p0 p2 a3
  have k481:c 54 = 2 → c 10 ≠ 1 → c 32 ≠ 2 → c 3 ≠ 1 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=nn (fun hu=>k82 a4 hu p0)
   let p2:=fun hu=>k318 hu p1
   let p3:=nn (fun hu=>k47 hu p2 a2)
   let p4:=fun hu=>k113 hu p3
   let p5:=fun hu=>k197 hu a0
   let p6:=nn (fun hu=>k14 hu a1 p5)
   let p7:=fun hu=>k192 p6 hu
   let p8:=fun hu=>k358 hu p1
   let p9:=nn (fun hu=>k69 p7 p8 hu)
   let p10:=fun hu=>k118 hu p9
   k5 p4 a3 p10
  have k482:c 44 ≠ 1 → c 44 ≠ 0 → c 42 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k64 a1 a0 hu)
   let p1:=fun hu=>k325 hu p0
   let p2:=fun hu=>k415 hu p1 a0
   let p3:=fun hu=>k375 hu
   let p4:=nn (fun hu=>k74 hu p2 p3)
   let p5:=fun hu=>k329 hu p4
   let p6:=nn (fun hu=>k53 p5 hu p1)
   let p7:=fun hu=>k344 hu p0
   let p8:=nn (fun hu=>k61 hu a2 p7)
   let p9:=fun hu=>k345 p8 hu
   let p10:=nn (fun hu=>k72 p9 hu a3)
   k327 p6 p10
  have k483:c 8 = 1 → c 40 ≠ 0 → c 42 ≠ 1 → c 55 ≠ 0 → c 18 ≠ 0 → c 50 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k396 hu
   let p2:=fun hu=>k163 a0 hu
   let p3:=nn (fun hu=>k30 a4 p2 hu)
   let p4:=fun hu=>k254 p3 hu
   let p5:=nn (fun hu=>k55 p1 hu p4)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k172 a0 hu
   let p8:=nn (fun hu=>k59 a1 p7 hu)
   let p9:=fun hu=>k316 hu p8
   let p10:=fun hu=>k111 hu a0
   let p11:=fun hu=>k481 hu p6 p9 p10 a3
   let p12:=nn (fun hu=>k79 hu a6 p11)
   let p13:=fun hu=>k348 hu p12
   let p14:=nn (fun hu=>k482 hu p13 a2 a5)
   let p15:=fun hu=>k156 hu p14
   let p16:=fun hu=>k195 hu p12
   let p17:=nn (fun hu=>k14 p16 p6 hu)
   let p18:=fun hu=>k154 hu p17
   k9 p0 p15 p18
  have k484:c 13 = 2 → c 12 ≠ 2 → c 21 ≠ 0 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k33 hu a3 p0)
   let p2:=fun hu=>k219 hu p1
   let p3:=fun hu=>k232 a0 hu
   let p4:=nn (fun hu=>k34 a2 hu p3)
   let p5:=fun hu=>k223 hu p4
   k20 p2 p5 a1
  have k485:c 54 = 0 → c 10 ≠ 1 → c 42 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k348 hu a0
   let p2:=nn (fun hu=>k482 hu p1 a2 a3)
   let p3:=fun hu=>k156 hu p2
   let p4:=fun hu=>k195 hu a0
   let p5:=nn (fun hu=>k14 p4 a1 hu)
   let p6:=fun hu=>k154 hu p5
   k9 p0 p3 p6
  have k486:c 8 = 0 → c 42 ≠ 1 → c 55 ≠ 0 → c 20 ≠ 1 → c 18 ≠ 0 → c 23 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k395 hu
   let p2:=fun hu=>k159 a0 hu
   let p3:=fun hu=>k234 hu a5
   let p4:=nn (fun hu=>k23 p2 p3 hu)
   let p5:=fun hu=>k215 hu p4
   let p6:=fun hu=>k165 a0 hu
   let p7:=fun hu=>k484 hu p5 p6 a3
   let p8:=nn (fun hu=>k22 p1 hu p7)
   let p9:=fun hu=>k226 p8 hu
   let p10:=nn (fun hu=>k30 a4 p9 hu)
   let p11:=fun hu=>k254 p10 hu
   let p12:=nn (fun hu=>k55 p0 hu p11)
   let p13:=fun hu=>k190 hu p12
   let p14:=fun hu=>k363 hu
   let p15:=fun hu=>k89 hu a5
   let p16:=nn (fun hu=>k3 p14 p15 hu)
   let p17:=fun hu=>k97 p16 hu
   let p18:=fun hu=>k485 hu p13 a1 p17
   let p19:=nn (fun hu=>k79 p18 a6 hu)
   let p20:=fun hu=>k197 hu p19
   let p21:=nn (fun hu=>k14 hu p13 p20)
   let p22:=fun hu=>k192 p21 hu
   let p23:=fun hu=>k362 p19 hu
   let p24:=nn (fun hu=>k82 a2 hu p23)
   let p25:=fun hu=>k358 hu p24
   let p26:=fun hu=>k174 a0 hu
   let p27:=fun hu=>k334 p12 hu
   let p28:=nn (fun hu=>k70 p26 p27 hu)
   let p29:=fun hu=>k356 hu p28
   k69 p22 p25 p29
  have k487:c 45 ≠ 2 → c 36 ≠ 0 → c 6 ≠ 0 → c 38 ≠ 2 → c 20 ≠ 1 → c 52 ≠ 1 → c 18 ≠ 0 → c 33 = 2 → c 5 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k404 a7 a8 hu a0)
   let p1:=fun hu=>k202 p0 hu
   let p2:=fun hu=>k131 hu a7
   let p3:=nn (fun hu=>k7 a8 hu p2)
   let p4:=fun hu=>k136 p3 hu
   let p5:=nn (fun hu=>k65 hu p4 a0)
   let p6:=fun hu=>k351 p5 hu
   let p7:=fun hu=>k486 hu p1 p6 a4 a6 a10 a11
   let p8:=nn (fun hu=>k10 p7 hu a9)
   let p9:=fun hu=>k169 p8 hu
   let p10:=fun hu=>k363 hu
   let p11:=fun hu=>k89 hu a10
   let p12:=nn (fun hu=>k3 p10 p11 hu)
   let p13:=fun hu=>k97 p12 hu
   let p14:=nn (fun hu=>k483 p8 hu p1 p6 a6 p13 a11)
   let p15:=fun hu=>k243 hu p14
   let p16:=fun hu=>k396 hu
   let p17:=fun hu=>k163 p8 hu
   let p18:=nn (fun hu=>k30 a6 p17 hu)
   let p19:=fun hu=>k254 p18 hu
   let p20:=nn (fun hu=>k55 p16 hu p19)
   let p21:=fun hu=>k190 hu p20
   let p22:=fun hu=>k485 hu p21 p1 p13
   let p23:=nn (fun hu=>k79 p22 a11 hu)
   let p24:=fun hu=>k111 hu p8
   let p25:=nn (fun hu=>k481 p23 p21 hu p24 p6)
   let p26:=fun hu=>k149 hu p25
   let p27:=nn (fun hu=>k8 a2 hu p26)
   let p28:=fun hu=>k142 p27 hu
   let p29:=nn (fun hu=>k25 p15 p28 hu)
   let p30:=fun hu=>k248 p29 hu
   let p31:=nn (fun hu=>k75 hu a5 p30)
   let p32:=fun hu=>k272 hu p31
   let p33:=fun hu=>k242 p29 hu
   let p34:=nn (fun hu=>k54 a1 hu p33)
   let p35:=fun hu=>k264 hu p34
   let p36:=nn (fun hu=>k35 p32 p35 hu)
   let p37:=fun hu=>k268 p36 hu
   let p38:=nn (fun hu=>k57 hu p9 p37)
   let p39:=fun hu=>k305 hu p38
   let p40:=fun hu=>k332 p34 hu
   let p41:=nn (fun hu=>k56 hu p40 a3)
   let p42:=fun hu=>k336 p41 hu
   let p43:=fun hu=>k271 p36 hu
   let p44:=nn (fun hu=>k60 p42 hu p43)
   let p45:=fun hu=>k309 hu p44
   let p46:=fun hu=>k95 p12 hu
   k45 p39 p45 p46
  have k488:c 16 = 2 → c 39 ≠ 1 → c 36 ≠ 0 → c 38 ≠ 2 → c 52 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k75 hu a4 p0)
   let p2:=fun hu=>k272 hu p1
   let p3:=fun hu=>k242 a0 hu
   let p4:=nn (fun hu=>k54 a2 hu p3)
   let p5:=fun hu=>k264 hu p4
   let p6:=nn (fun hu=>k35 p2 p5 hu)
   let p7:=fun hu=>k268 p6 hu
   let p8:=nn (fun hu=>k57 hu a1 p7)
   let p9:=fun hu=>k305 hu p8
   let p10:=fun hu=>k332 p4 hu
   let p11:=nn (fun hu=>k56 hu p10 a3)
   let p12:=fun hu=>k336 p11 hu
   let p13:=fun hu=>k271 p6 hu
   let p14:=nn (fun hu=>k60 p12 hu p13)
   let p15:=fun hu=>k309 hu p14
   k45 p9 p15 a5
  have k489:c 8 = 1 → c 42 ≠ 1 → c 32 ≠ 1 → c 16 ≠ 1 → c 36 ≠ 0 → c 38 ≠ 2 → c 52 ≠ 1 → c 18 ≠ 0 → c 1 = 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=fun hu=>k95 a8 hu
   let p2:=fun hu=>k488 hu p0 a4 a5 a6 p1
   let p3:=nn (fun hu=>k25 hu a3 p2)
   let p4:=fun hu=>k243 p3 hu
   let p5:=fun hu=>k97 a8 hu
   let p6:=nn (fun hu=>k483 a0 p4 a1 hu a7 p5 a9)
   let p7:=fun hu=>k317 hu p6
   let p8:=fun hu=>k172 a0 hu
   let p9:=nn (fun hu=>k59 p4 p8 hu)
   let p10:=fun hu=>k316 hu p9
   k47 p7 a2 p10
  have k490:c 42 ≠ 1 → c 32 ≠ 1 → c 16 ≠ 1 → c 36 ≠ 0 → c 38 ≠ 2 → c 20 ≠ 1 → c 52 ≠ 1 → c 18 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k89 hu a9
   let p2:=nn (fun hu=>k3 p0 p1 hu)
   let p3:=fun hu=>k489 hu a0 a1 a2 a3 a4 a6 a7 p2 a10
   let p4:=nn (fun hu=>k10 hu p3 a8)
   let p5:=fun hu=>k174 p4 hu
   let p6:=fun hu=>k396 hu
   let p7:=fun hu=>k395 hu
   let p8:=fun hu=>k159 p4 hu
   let p9:=fun hu=>k234 hu a9
   let p10:=nn (fun hu=>k23 p8 p9 hu)
   let p11:=fun hu=>k215 hu p10
   let p12:=fun hu=>k165 p4 hu
   let p13:=fun hu=>k484 hu p11 p12 a5
   let p14:=nn (fun hu=>k22 p7 hu p13)
   let p15:=fun hu=>k226 p14 hu
   let p16:=nn (fun hu=>k30 a7 p15 hu)
   let p17:=fun hu=>k254 p16 hu
   let p18:=nn (fun hu=>k55 p6 hu p17)
   let p19:=fun hu=>k334 p18 hu
   let p20:=nn (fun hu=>k486 p4 a0 hu a5 a7 a9 a10)
   let p21:=fun hu=>k357 hu p20
   let p22:=fun hu=>k110 hu p4
   let p23:=fun hu=>k317 hu p20
   let p24:=nn (fun hu=>k47 p23 a1 hu)
   let p25:=fun hu=>k115 hu p24
   let p26:=nn (fun hu=>k5 p22 hu p25)
   let p27:=fun hu=>k117 p26 hu
   let p28:=nn (fun hu=>k69 p21 p27 hu)
   let p29:=fun hu=>k356 p28 hu
   k70 p5 p19 p29
  have k491:c 8 = 0 → c 10 ≠ 2 → c 12 ≠ 2 → c 32 ≠ 1 → c 55 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k395 hu
   let p2:=fun hu=>k165 a0 hu
   let p3:=fun hu=>k484 hu a2 p2 a5
   let p4:=nn (fun hu=>k22 p1 hu p3)
   let p5:=fun hu=>k226 p4 hu
   let p6:=nn (fun hu=>k30 a6 p5 hu)
   let p7:=fun hu=>k254 p6 hu
   let p8:=nn (fun hu=>k55 p0 hu p7)
   let p9:=fun hu=>k190 hu p8
   let p10:=nn (fun hu=>k14 hu p9 a1)
   let p11:=fun hu=>k192 p10 hu
   let p12:=fun hu=>k174 a0 hu
   let p13:=fun hu=>k334 p8 hu
   let p14:=nn (fun hu=>k70 p12 p13 hu)
   let p15:=fun hu=>k356 hu p14
   let p16:=nn (fun hu=>k69 p11 hu p15)
   let p17:=fun hu=>k358 p16 hu
   let p18:=nn (fun hu=>k82 hu p17 a4)
   let p19:=fun hu=>k317 hu p18
   let p20:=fun hu=>k110 hu a0
   let p21:=fun hu=>k117 hu p16
   let p22:=nn (fun hu=>k5 p20 p21 hu)
   let p23:=fun hu=>k115 p22 hu
   k47 p19 a3 p23
  have k492:c 54 = 2 → c 40 ≠ 0 → c 12 ≠ 2 → c 32 ≠ 1 → c 55 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k197 hu a0
   let p2:=fun hu=>k491 hu p1 a2 a3 a4 a5 a6
   let p3:=nn (fun hu=>k10 p2 hu a7)
   let p4:=fun hu=>k163 p3 hu
   let p5:=nn (fun hu=>k30 a6 p4 hu)
   let p6:=fun hu=>k254 p5 hu
   let p7:=nn (fun hu=>k55 p0 hu p6)
   let p8:=fun hu=>k190 hu p7
   let p9:=fun hu=>k172 p3 hu
   let p10:=nn (fun hu=>k59 a1 p9 hu)
   let p11:=fun hu=>k316 hu p10
   let p12:=fun hu=>k111 hu p3
   let p13:=nn (fun hu=>k47 hu a3 p11)
   let p14:=fun hu=>k317 p13 hu
   k481 a0 p8 p11 p12 p14
  have k493:c 33 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k441 hu a3
   let p1:=fun hu=>k480 hu a1 a2 p0
   let p2:=fun hu=>k276 a2 hu
   let p3:=nn (fun hu=>k49 a0 p2 hu)
   let p4:=fun hu=>k131 hu p3
   let p5:=nn (fun hu=>k7 p1 hu p4)
   let p6:=fun hu=>k127 p5 hu
   let p7:=fun hu=>k466 a2 hu a0 a1
   let p8:=nn (fun hu=>k63 hu p7 p0)
   let p9:=fun hu=>k300 hu p8
   let p10:=nn (fun hu=>k44 p9 a3 hu)
   let p11:=fun hu=>k283 hu p10
   let p12:=nn (fun hu=>k39 hu p6 p11)
   let p13:=fun hu=>k144 hu p12
   let p14:=fun hu=>k284 p12 hu
   let p15:=fun hu=>k299 p10 hu
   let p16:=fun hu=>k107 hu p8
   let p17:=fun hu=>k106 hu p3
   let p18:=nn (fun hu=>k4 p16 hu p17)
   let p19:=fun hu=>k102 p18 hu
   let p20:=fun hu=>k465 hu a0 p4 a1 p0
   let p21:=fun hu=>k255 hu p8
   let p22:=fun hu=>k479 hu a3
   let p23:=nn (fun hu=>k487 hu p14 p13 p15 p19 p20 p21 p3 p1 a1 a2 p22)
   let p24:=fun hu=>k152 hu p23
   let p25:=nn (fun hu=>k8 p13 hu p24)
   let p26:=fun hu=>k142 p25 hu
   let p27:=fun hu=>k148 p25 hu
   let p28:=nn (fun hu=>k490 hu p27 p26 p14 p15 p19 p20 p21 a1 a2 p22)
   let p29:=fun hu=>k202 hu p28
   let p30:=fun hu=>k200 hu p3
   let p31:=nn (fun hu=>k16 hu p29 p30)
   let p32:=fun hu=>k207 p31 hu
   let p33:=nn (fun hu=>k75 p32 p20 hu)
   let p34:=fun hu=>k248 hu p33
   let p35:=nn (fun hu=>k25 hu p26 p34)
   let p36:=fun hu=>k210 p31 hu
   let p37:=nn (fun hu=>k79 p36 p22 hu)
   let p38:=fun hu=>k293 hu p28
   let p39:=fun hu=>k363 hu
   let p40:=fun hu=>k89 hu a2
   let p41:=nn (fun hu=>k3 p39 p40 hu)
   let p42:=fun hu=>k92 p41 hu
   let p43:=nn (fun hu=>k41 hu p38 p42)
   let p44:=fun hu=>k261 hu p43
   let p45:=fun hu=>k259 hu a2
   let p46:=nn (fun hu=>k32 p44 p45 hu)
   let p47:=fun hu=>k218 hu p46
   let p48:=fun hu=>k353 p23 hu
   let p49:=nn (fun hu=>k492 p37 hu p47 p27 p48 p19 p21 a1)
   k243 p35 p49
  have k494:c 20 ≠ 1 → c 36 ≠ 0 → c 45 ≠ 1 → c 32 ≠ 1 → c 16 ≠ 1 → c 38 ≠ 2 → c 18 ≠ 0 → c 42 ≠ 1 → c 5 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k490 a7 a3 a4 a1 a5 a0 hu a6 a9 a10 a11)
   let p1:=fun hu=>k139 hu p0
   let p2:=nn (fun hu=>k7 a8 p1 hu)
   let p3:=fun hu=>k137 p2 hu
   let p4:=nn (fun hu=>k65 hu a2 p3)
   let p5:=fun hu=>k178 hu p0
   let p6:=nn (fun hu=>k10 hu p5 a9)
   let p7:=nn (fun hu=>k486 p6 a7 hu a0 a6 a10 a11)
   k351 p4 p7
  have k495:c 20 = 1 → c 18 ≠ 0 → c 2 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k228 hu a0
   let p2:=nn (fun hu=>k22 p0 p1 hu)
   let p3:=fun hu=>k227 p2 hu
   let p4:=nn (fun hu=>k30 a1 hu p3)
   let p5:=fun hu=>k163 hu p4
   let p6:=nn (fun hu=>k10 hu p5 a3)
   let p7:=fun hu=>k159 p6 hu
   let p8:=fun hu=>k234 hu a4
   let p9:=fun hu=>k259 hu a4
   let p10:=fun hu=>k102 hu a0
   let p11:=nn (fun hu=>k4 a2 p10 hu)
   let p12:=fun hu=>k100 p11 hu
   let p13:=nn (fun hu=>k32 hu p9 p12)
   let p14:=fun hu=>k216 hu p13
   let p15:=fun hu=>k220 hu a0
   let p16:=nn (fun hu=>k20 p14 p15 hu)
   let p17:=fun hu=>k215 p16 hu
   k23 p7 p8 p17
  have k496:c 36 ≠ 0 → c 16 ≠ 1 → c 32 ≠ 1 → c 20 ≠ 1 → c 38 ≠ 2 → c 18 ≠ 0 → c 42 ≠ 1 → c 11 ≠ 0 → c 5 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k494 a3 a0 hu a2 a1 a4 a5 a6 a8 a9 a10 a11)
   let p1:=fun hu=>k205 hu p0
   let p2:=nn (fun hu=>k16 a7 p1 hu)
   let p3:=fun hu=>k212 p2 hu
   let p4:=nn (fun hu=>k79 hu a11 p3)
   let p5:=nn (fun hu=>k490 a6 a2 a1 a0 a4 a3 hu a5 a9 a10 a11)
   let p6:=fun hu=>k178 hu p5
   let p7:=nn (fun hu=>k10 hu p6 a9)
   let p8:=nn (fun hu=>k486 p7 a6 hu a3 a5 a10 a11)
   k360 p4 p8
  have k497:c 16 ≠ 1 → c 32 ≠ 1 → c 20 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 2 → c 18 ≠ 0 → c 42 ≠ 1 → c 11 ≠ 0 → c 5 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k496 hu a0 a1 a2 a3 a5 a6 a7 a8 a9 a10 a11)
   let p1:=fun hu=>k284 hu p0
   let p2:=nn (fun hu=>k39 p1 hu a4)
   let p3:=fun hu=>k145 hu p2
   let p4:=fun hu=>k240 hu p0
   let p5:=nn (fun hu=>k25 p4 a0 hu)
   let p6:=fun hu=>k143 hu p5
   let p7:=nn (fun hu=>k8 hu p3 p6)
   let p8:=fun hu=>k150 p7 hu
   let p9:=fun hu=>k127 hu p2
   let p10:=nn (fun hu=>k7 a8 p9 hu)
   let p11:=fun hu=>k137 p10 hu
   let p12:=nn (fun hu=>k65 p8 hu p11)
   let p13:=fun hu=>k352 p12 hu
   let p14:=fun hu=>k147 p7 hu
   let p15:=nn (fun hu=>k47 p14 a1 hu)
   let p16:=fun hu=>k319 p15 hu
   let p17:=nn (fun hu=>k82 hu p13 p16)
   let p18:=fun hu=>k360 hu p17
   let p19:=fun hu=>k205 hu p12
   let p20:=nn (fun hu=>k16 a7 p19 hu)
   let p21:=fun hu=>k212 p20 hu
   k79 p18 a11 p21
  have k498:c 5 = 2 → c 16 = 1 → c 18 ≠ 0 → c 42 ≠ 1 → c 11 ≠ 0 → c 8 ≠ 2 → c 50 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k247 a1 hu
   let p2:=fun hu=>k140 a0 hu
   let p3:=nn (fun hu=>k75 hu p1 p2)
   let p4:=fun hu=>k177 hu p3
   let p5:=nn (fun hu=>k10 p4 hu a5)
   let p6:=fun hu=>k163 p5 hu
   let p7:=nn (fun hu=>k30 a2 p6 hu)
   let p8:=fun hu=>k254 p7 hu
   let p9:=nn (fun hu=>k55 p0 hu p8)
   let p10:=fun hu=>k190 hu p9
   let p11:=fun hu=>k485 hu p10 a3 a6
   let p12:=nn (fun hu=>k79 p11 a7 hu)
   let p13:=fun hu=>k212 hu p12
   let p14:=nn (fun hu=>k16 a4 hu p13)
   let p15:=fun hu=>k205 p14 hu
   let p16:=fun hu=>k137 a0 hu
   let p17:=nn (fun hu=>k65 hu p15 p16)
   let p18:=fun hu=>k150 hu p17
   let p19:=fun hu=>k142 hu a1
   let p20:=nn (fun hu=>k8 p18 p19 hu)
   let p21:=fun hu=>k111 hu p5
   let p22:=fun hu=>k351 p17 hu
   let p23:=nn (fun hu=>k481 p12 p10 hu p21 p22)
   k149 p20 p23
  have k499:c 32 = 0 → c 20 ≠ 1 → c 18 ≠ 0 → c 42 ≠ 1 → c 8 ≠ 2 → c 23 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k317 a0 hu
   let p1:=fun hu=>k486 hu a3 p0 a1 a2 a5 a6
   let p2:=nn (fun hu=>k10 p1 hu a4)
   let p3:=fun hu=>k314 a0 hu
   let p4:=fun hu=>k363 hu
   let p5:=fun hu=>k89 hu a5
   let p6:=nn (fun hu=>k3 p4 p5 hu)
   let p7:=fun hu=>k97 p6 hu
   k483 p2 p3 a3 p0 a2 p7 a6
  have k500:c 32 ≠ 1 → c 20 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 2 → c 18 ≠ 0 → c 42 ≠ 1 → c 11 ≠ 0 → c 5 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k497 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
   let p1:=fun hu=>k142 hu p0
   let p2:=fun hu=>k499 hu a1 a4 a5 a8 a9 a10
   let p3:=nn (fun hu=>k47 p2 a0 hu)
   let p4:=fun hu=>k149 hu p3
   let p5:=nn (fun hu=>k8 hu p1 p4)
   let p6:=fun hu=>k144 p5 hu
   let p7:=fun hu=>k363 hu
   let p8:=fun hu=>k89 hu a9
   let p9:=nn (fun hu=>k3 p7 p8 hu)
   let p10:=fun hu=>k97 p9 hu
   let p11:=fun hu=>k498 hu p0 a4 a5 a6 a8 p10 a10
   let p12:=nn (fun hu=>k7 a7 hu p11)
   let p13:=fun hu=>k127 p12 hu
   k39 p6 p13 a3
  have k501:c 55 ≠ 0 → c 55 ≠ 1 → c 20 ≠ 1 → c 18 ≠ 0 → c 42 ≠ 1 → c 8 ≠ 2 → c 23 = 1 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k396 hu
   let p1:=nn (fun hu=>k82 a0 a1 hu)
   let p2:=fun hu=>k362 hu p1
   let p3:=nn (fun hu=>k79 hu a7 p2)
   let p4:=fun hu=>k363 hu
   let p5:=fun hu=>k89 hu a6
   let p6:=nn (fun hu=>k3 p4 p5 hu)
   let p7:=fun hu=>k97 p6 hu
   let p8:=nn (fun hu=>k485 p3 hu a4 p7)
   let p9:=fun hu=>k190 p8 hu
   let p10:=fun hu=>k486 hu a4 a0 a2 a3 a6 a7
   let p11:=nn (fun hu=>k10 p10 hu a5)
   let p12:=fun hu=>k163 p11 hu
   let p13:=nn (fun hu=>k30 a3 p12 hu)
   let p14:=fun hu=>k254 p13 hu
   k55 p0 p9 p14
  have k502:c 20 ≠ 1 → c 38 ≠ 2 → c 54 ≠ 1 → c 24 ≠ 2 → c 18 ≠ 0 → c 42 ≠ 1 → c 11 ≠ 0 → c 5 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k500 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a2)
   let p1:=fun hu=>k148 hu p0
   let p2:=fun hu=>k318 p0 hu
   let p3:=nn (fun hu=>k501 hu p2 a0 a4 a5 a8 a9 a2)
   let p4:=fun hu=>k351 hu p3
   let p5:=fun hu=>k360 hu p3
   let p6:=nn (fun hu=>k79 p5 a2 hu)
   let p7:=fun hu=>k212 hu p6
   let p8:=nn (fun hu=>k16 a6 hu p7)
   let p9:=fun hu=>k205 p8 hu
   let p10:=nn (fun hu=>k65 p4 p9 hu)
   let p11:=fun hu=>k152 hu p10
   let p12:=nn (fun hu=>k8 hu p1 p11)
   let p13:=fun hu=>k144 p12 hu
   let p14:=fun hu=>k137 hu p10
   let p15:=nn (fun hu=>k7 a7 hu p14)
   let p16:=fun hu=>k127 p15 hu
   k39 p13 p16 a3
  have k503:c 43 = 0 → c 8 ≠ 2 → c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k493 hu a1 a2 a3)
   let p1:=fun hu=>k289 hu p0
   let p2:=fun hu=>k363 hu
   let p3:=fun hu=>k89 hu a2
   let p4:=nn (fun hu=>k3 p2 p3 hu)
   let p5:=fun hu=>k92 p4 hu
   let p6:=nn (fun hu=>k41 p1 hu p5)
   let p7:=fun hu=>k255 hu a0
   let p8:=fun hu=>k107 hu a0
   let p9:=fun hu=>k495 hu p7 p8 a1 a2
   let p10:=fun hu=>k300 hu a0
   let p11:=nn (fun hu=>k44 p10 a3 hu)
   let p12:=fun hu=>k299 p11 hu
   let p13:=fun hu=>k479 hu a3
   let p14:=fun hu=>k283 hu p11
   let p15:=fun hu=>k198 hu p0
   let p16:=fun hu=>k132 hu a0
   let p17:=nn (fun hu=>k502 p9 p12 p13 p14 p7 hu p15 p16 a1 a2)
   k293 p6 p17
  have k504:c 18 ≠ 0 → c 8 ≠ 2 → c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k493 hu a1 a2 a3)
   let p1:=fun hu=>k198 hu p0
   let p2:=fun hu=>k396 hu
   let p3:=fun hu=>k503 hu a1 a2 a3
   let p4:=fun hu=>k441 hu a3
   let p5:=nn (fun hu=>k63 p3 hu p4)
   let p6:=fun hu=>k256 hu p5
   let p7:=nn (fun hu=>k30 a0 p6 hu)
   let p8:=fun hu=>k254 p7 hu
   let p9:=nn (fun hu=>k55 p2 hu p8)
   let p10:=fun hu=>k190 hu p9
   let p11:=fun hu=>k289 hu p0
   let p12:=fun hu=>k363 hu
   let p13:=fun hu=>k89 hu a2
   let p14:=nn (fun hu=>k3 p12 p13 hu)
   let p15:=fun hu=>k92 p14 hu
   let p16:=nn (fun hu=>k41 p11 hu p15)
   let p17:=fun hu=>k293 p16 hu
   let p18:=fun hu=>k97 p14 hu
   let p19:=fun hu=>k485 hu p10 p17 p18
   let p20:=fun hu=>k479 hu a3
   let p21:=nn (fun hu=>k79 p19 p20 hu)
   let p22:=fun hu=>k212 hu p21
   let p23:=nn (fun hu=>k16 p1 hu p22)
   let p24:=fun hu=>k205 p23 hu
   let p25:=fun hu=>k480 hu a1 a2 p4
   let p26:=fun hu=>k133 hu p5
   let p27:=nn (fun hu=>k7 p25 p26 hu)
   let p28:=fun hu=>k137 p27 hu
   let p29:=nn (fun hu=>k65 hu p24 p28)
   let p30:=fun hu=>k150 hu p29
   let p31:=fun hu=>k104 hu p0
   let p32:=fun hu=>k495 hu a0 p31 a1 a2
   let p33:=fun hu=>k128 p27 hu
   let p34:=nn (fun hu=>k502 p32 hu p20 p33 a0 p17 p1 p25 a1 a2)
   let p35:=fun hu=>k299 hu p34
   let p36:=nn (fun hu=>k44 hu a3 p35)
   let p37:=fun hu=>k281 hu p36
   let p38:=nn (fun hu=>k39 p37 hu p33)
   let p39:=fun hu=>k145 hu p38
   let p40:=nn (fun hu=>k8 p30 p39 hu)
   let p41:=fun hu=>k285 p38 hu
   let p42:=fun hu=>k333 hu p34
   let p43:=nn (fun hu=>k54 hu p41 p42)
   let p44:=fun hu=>k240 hu p43
   let p45:=fun hu=>k498 p27 hu a0 p17 p1 a1 p18 p20
   let p46:=nn (fun hu=>k25 p44 p45 hu)
   k143 p40 p46
  have k505:c 54 = 2 → c 6 ≠ 1 → c 49 ≠ 1 → c 3 ≠ 1 → c 45 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k212 hu a0
   let p1:=nn (fun hu=>k16 a5 hu p0)
   let p2:=fun hu=>k205 p1 hu
   let p3:=nn (fun hu=>k65 hu p2 a4)
   let p4:=fun hu=>k351 p3 hu
   let p5:=fun hu=>k362 a0 hu
   let p6:=nn (fun hu=>k82 p4 hu p5)
   let p7:=fun hu=>k358 hu p6
   let p8:=fun hu=>k318 hu p6
   let p9:=fun hu=>k150 hu p3
   let p10:=nn (fun hu=>k8 p9 a1 hu)
   let p11:=fun hu=>k149 p10 hu
   let p12:=nn (fun hu=>k47 hu p8 p11)
   let p13:=fun hu=>k113 hu p12
   let p14:=nn (fun hu=>k5 p13 a3 hu)
   let p15:=fun hu=>k118 p14 hu
   let p16:=nn (fun hu=>k69 hu p7 p15)
   let p17:=fun hu=>k396 hu
   let p18:=nn (fun hu=>k481 a0 hu p11 a3 p4)
   let p19:=fun hu=>k190 p18 hu
   let p20:=nn (fun hu=>k55 p17 p19 hu)
   let p21:=fun hu=>k335 p20 hu
   let p22:=nn (fun hu=>k70 hu a2 p21)
   k354 p16 p22
  have k506:c 6 ≠ 1 → c 49 ≠ 1 → c 3 ≠ 1 → c 45 ≠ 2 → c 42 ≠ 1 → c 11 ≠ 0 → c 50 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k505 hu a0 a1 a2 a3 a5
   let p1:=nn (fun hu=>k79 hu a7 p0)
   let p2:=fun hu=>k360 p1 hu
   let p3:=fun hu=>k396 hu
   let p4:=nn (fun hu=>k485 p1 hu a4 a6)
   let p5:=fun hu=>k190 p4 hu
   let p6:=nn (fun hu=>k55 p3 p5 hu)
   let p7:=fun hu=>k335 p6 hu
   let p8:=nn (fun hu=>k70 hu a1 p7)
   let p9:=fun hu=>k354 hu p8
   let p10:=fun hu=>k193 p4 hu
   let p11:=nn (fun hu=>k69 p9 p10 hu)
   let p12:=fun hu=>k359 p11 hu
   let p13:=nn (fun hu=>k82 p2 hu p12)
   let p14:=fun hu=>k352 hu p13
   let p15:=nn (fun hu=>k65 hu p14 a3)
   let p16:=fun hu=>k150 hu p15
   let p17:=fun hu=>k118 hu p11
   let p18:=nn (fun hu=>k5 hu a2 p17)
   let p19:=fun hu=>k113 p18 hu
   let p20:=fun hu=>k318 hu p13
   let p21:=nn (fun hu=>k47 p19 p20 hu)
   let p22:=fun hu=>k149 hu p21
   k8 p16 a0 p22
  have k507:c 8 ≠ 2 → c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k504 hu a0 a1 a2)
   let p1:=fun hu=>k162 hu p0
   let p2:=nn (fun hu=>k10 p1 hu a0)
   let p3:=fun hu=>k175 p2 hu
   let p4:=fun hu=>k111 hu p2
   let p5:=fun hu=>k441 hu a2
   let p6:=fun hu=>k480 hu a0 a1 p5
   let p7:=fun hu=>k503 hu a0 a1 a2
   let p8:=nn (fun hu=>k63 p7 hu p5)
   let p9:=fun hu=>k133 hu p8
   let p10:=nn (fun hu=>k7 p6 p9 hu)
   let p11:=fun hu=>k137 p10 hu
   let p12:=nn (fun hu=>k493 hu a0 a1 a2)
   let p13:=fun hu=>k289 hu p12
   let p14:=fun hu=>k363 hu
   let p15:=fun hu=>k89 hu a1
   let p16:=nn (fun hu=>k3 p14 p15 hu)
   let p17:=fun hu=>k92 p16 hu
   let p18:=nn (fun hu=>k41 p13 hu p17)
   let p19:=fun hu=>k293 p18 hu
   let p20:=fun hu=>k198 hu p12
   let p21:=fun hu=>k97 p16 hu
   let p22:=fun hu=>k479 hu a2
   let p23:=nn (fun hu=>k506 hu p3 p4 p11 p19 p20 p21 p22)
   let p24:=fun hu=>k145 p23 hu
   let p25:=fun hu=>k128 p10 hu
   let p26:=nn (fun hu=>k39 hu p24 p25)
   let p27:=fun hu=>k281 p26 hu
   let p28:=nn (fun hu=>k44 p27 a2 hu)
   let p29:=fun hu=>k178 p2 hu
   let p30:=fun hu=>k140 p10 hu
   let p31:=nn (fun hu=>k75 hu p29 p30)
   let p32:=fun hu=>k246 hu p31
   let p33:=fun hu=>k142 p23 hu
   let p34:=nn (fun hu=>k25 p32 p33 hu)
   let p35:=fun hu=>k169 p2 hu
   let p36:=fun hu=>k284 p26 hu
   let p37:=fun hu=>k95 p16 hu
   let p38:=nn (fun hu=>k488 p34 p35 p36 hu p29 p37)
   k299 p28 p38
  have k508:c 16 = 2 → c 38 ≠ 2 → c 36 ≠ 0 → c 22 ≠ 0 → c 41 ≠ 1 → c 39 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k54 a2 hu p0)
   let p2:=fun hu=>k332 p1 hu
   let p3:=nn (fun hu=>k56 hu p2 a1)
   let p4:=fun hu=>k336 p3 hu
   let p5:=fun hu=>k264 hu p1
   let p6:=nn (fun hu=>k35 a3 p5 hu)
   let p7:=fun hu=>k271 p6 hu
   k60 p4 a4 p7
  have k509:c 24 = 0 → c 16 ≠ 1 → c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k279 a2 hu
   let p1:=nn (fun hu=>k507 hu a2 a3)
   let p2:=fun hu=>k182 p1 hu
   let p3:=nn (fun hu=>k78 hu p0 p2)
   let p4:=fun hu=>k311 hu p3
   let p5:=fun hu=>k363 hu
   let p6:=fun hu=>k89 hu a2
   let p7:=nn (fun hu=>k3 p5 p6 hu)
   let p8:=fun hu=>k95 p7 hu
   let p9:=nn (fun hu=>k45 p4 hu p8)
   let p10:=fun hu=>k309 p9 hu
   let p11:=fun hu=>k306 p9 hu
   let p12:=fun hu=>k170 p1 hu
   let p13:=nn (fun hu=>k57 hu p11 p12)
   let p14:=fun hu=>k266 hu p13
   let p15:=fun hu=>k281 a0 hu
   let p16:=nn (fun hu=>k44 p15 a3 hu)
   let p17:=fun hu=>k299 p16 hu
   let p18:=fun hu=>k284 a0 hu
   let p19:=fun hu=>k508 hu p17 p18 p14 p10 p11 p8
   let p20:=nn (fun hu=>k25 hu a1 p19)
   let p21:=fun hu=>k246 p20 hu
   let p22:=fun hu=>k179 p1 hu
   let p23:=nn (fun hu=>k75 p21 hu p22)
   let p24:=fun hu=>k273 hu p23
   let p25:=nn (fun hu=>k35 p14 p24 hu)
   let p26:=fun hu=>k271 p25 hu
   let p27:=nn (fun hu=>k60 hu p10 p26)
   let p28:=fun hu=>k336 hu p27
   let p29:=fun hu=>k265 p25 hu
   let p30:=nn (fun hu=>k54 p18 hu p29)
   let p31:=fun hu=>k332 p30 hu
   k56 p28 p31 p17
  have k510:c 5 = 0 → c 11 ≠ 0 → c 52 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=nn (fun hu=>k75 p0 hu a2)
   let p2:=fun hu=>k208 hu p1
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k49 p3 a3 hu)
   let p5:=fun hu=>k200 hu p4
   k16 a1 p2 p5
  have k511:c 52 = 1 → c 11 ≠ 0 → c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k479 hu a3
   let p1:=fun hu=>k208 hu a0
   let p2:=nn (fun hu=>k16 a1 p1 hu)
   let p3:=fun hu=>k212 p2 hu
   let p4:=nn (fun hu=>k79 hu p0 p3)
   let p5:=fun hu=>k276 a2 hu
   let p6:=fun hu=>k77 a0 hu
   let p7:=fun hu=>k510 hu a1 p6 p5
   let p8:=fun hu=>k139 hu a0
   let p9:=nn (fun hu=>k7 p7 p8 hu)
   let p10:=fun hu=>k131 p9 hu
   let p11:=nn (fun hu=>k49 hu p5 p10)
   let p12:=fun hu=>k289 hu p11
   let p13:=fun hu=>k363 hu
   let p14:=fun hu=>k89 hu a2
   let p15:=nn (fun hu=>k3 p13 p14 hu)
   let p16:=fun hu=>k92 p15 hu
   let p17:=nn (fun hu=>k41 p12 hu p16)
   let p18:=fun hu=>k293 p17 hu
   let p19:=fun hu=>k97 p15 hu
   let p20:=nn (fun hu=>k485 p4 hu p18 p19)
   let p21:=fun hu=>k193 p20 hu
   let p22:=fun hu=>k360 p4 hu
   let p23:=fun hu=>k247 hu a0
   let p24:=fun hu=>k509 hu p23 a2 a3
   let p25:=fun hu=>k128 p9 hu
   let p26:=nn (fun hu=>k39 p24 hu p25)
   let p27:=fun hu=>k145 hu p26
   let p28:=fun hu=>k285 p26 hu
   let p29:=fun hu=>k279 a2 hu
   let p30:=nn (fun hu=>k507 hu a2 a3)
   let p31:=fun hu=>k182 p30 hu
   let p32:=nn (fun hu=>k78 hu p29 p31)
   let p33:=fun hu=>k311 hu p32
   let p34:=fun hu=>k95 p15 hu
   let p35:=nn (fun hu=>k45 p33 hu p34)
   let p36:=fun hu=>k306 p35 hu
   let p37:=fun hu=>k170 p30 hu
   let p38:=nn (fun hu=>k57 hu p36 p37)
   let p39:=fun hu=>k266 hu p38
   let p40:=fun hu=>k273 hu a0
   let p41:=nn (fun hu=>k35 p39 p40 hu)
   let p42:=fun hu=>k265 p41 hu
   let p43:=nn (fun hu=>k54 hu p28 p42)
   let p44:=fun hu=>k240 hu p43
   let p45:=nn (fun hu=>k25 p44 p23 hu)
   let p46:=fun hu=>k143 hu p45
   let p47:=nn (fun hu=>k8 hu p27 p46)
   let p48:=fun hu=>k150 p47 hu
   let p49:=fun hu=>k137 p9 hu
   let p50:=nn (fun hu=>k65 p48 hu p49)
   let p51:=fun hu=>k352 p50 hu
   let p52:=nn (fun hu=>k82 p22 p51 hu)
   let p53:=fun hu=>k359 hu p52
   let p54:=nn (fun hu=>k69 hu p21 p53)
   let p55:=fun hu=>k116 hu p54
   let p56:=fun hu=>k147 p47 hu
   let p57:=fun hu=>k319 hu p52
   let p58:=nn (fun hu=>k47 p56 hu p57)
   let p59:=fun hu=>k114 hu p58
   let p60:=fun hu=>k112 hu p30
   k5 p55 p59 p60
  have k512:c 6 = 0 → c 48 ≠ 1 → c 55 ≠ 0 → c 45 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k65 p0 hu a3)
   let p2:=fun hu=>k352 p1 hu
   let p3:=nn (fun hu=>k82 a2 p2 hu)
   let p4:=fun hu=>k359 hu p3
   let p5:=nn (fun hu=>k69 hu a1 p4)
   let p6:=fun hu=>k116 hu p5
   let p7:=fun hu=>k147 a0 hu
   let p8:=fun hu=>k319 hu p3
   let p9:=nn (fun hu=>k47 p7 hu p8)
   let p10:=fun hu=>k114 hu p9
   k5 p6 p10 a4
  have k513:c 32 = 1 → c 48 ≠ 1 → c 55 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 hu a0
   let p1:=nn (fun hu=>k5 hu p0 a3)
   let p2:=fun hu=>k116 p1 hu
   let p3:=fun hu=>k318 a0 hu
   let p4:=nn (fun hu=>k82 a2 p3 hu)
   let p5:=fun hu=>k359 hu p4
   k69 p2 a1 p5
  have k514:c 6 = 1 → c 24 ≠ 2 → c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=fun hu=>k509 hu p0 a2 a3
   let p2:=fun hu=>k145 a0 hu
   k39 p1 p2 a1
  have k515:c 54 = 0 → c 6 ≠ 1 → c 42 ≠ 1 → c 45 ≠ 2 → c 16 ≠ 0 → c 40 ≠ 2 → c 3 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k485 a0 hu a2 a7)
   let p1:=fun hu=>k193 p0 hu
   let p2:=fun hu=>k360 a0 hu
   let p3:=fun hu=>k513 hu p1 p2 a6
   let p4:=fun hu=>k512 hu p1 p2 a3 a6
   let p5:=nn (fun hu=>k8 p4 a1 hu)
   let p6:=fun hu=>k149 p5 hu
   let p7:=nn (fun hu=>k47 hu p3 p6)
   let p8:=fun hu=>k314 p7 hu
   let p9:=fun hu=>k143 p5 hu
   let p10:=nn (fun hu=>k25 a4 hu p9)
   let p11:=fun hu=>k244 p10 hu
   k59 p8 p11 a5
  have k516:c 5 = 2 → c 11 ≠ 0 → c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k128 a0 hu
   let p1:=fun hu=>k514 hu p0 a2 a3
   let p2:=fun hu=>k276 a2 hu
   let p3:=fun hu=>k131 a0 hu
   let p4:=nn (fun hu=>k49 hu p2 p3)
   let p5:=fun hu=>k289 hu p4
   let p6:=fun hu=>k363 hu
   let p7:=fun hu=>k89 hu a2
   let p8:=nn (fun hu=>k3 p6 p7 hu)
   let p9:=fun hu=>k92 p8 hu
   let p10:=nn (fun hu=>k41 p5 hu p9)
   let p11:=fun hu=>k293 p10 hu
   let p12:=fun hu=>k137 a0 hu
   let p13:=fun hu=>k511 hu a1 a2 a3
   let p14:=fun hu=>k140 a0 hu
   let p15:=nn (fun hu=>k75 hu p13 p14)
   let p16:=fun hu=>k246 hu p15
   let p17:=nn (fun hu=>k507 hu a2 a3)
   let p18:=fun hu=>k173 p17 hu
   let p19:=fun hu=>k112 hu p17
   let p20:=fun hu=>k97 p8 hu
   let p21:=fun hu=>k515 hu p1 p11 p12 p16 p18 p19 p20
   let p22:=fun hu=>k479 hu a3
   let p23:=nn (fun hu=>k79 p21 p22 hu)
   let p24:=fun hu=>k212 hu p23
   let p25:=nn (fun hu=>k16 a1 hu p24)
   let p26:=fun hu=>k205 p25 hu
   let p27:=nn (fun hu=>k65 hu p26 p12)
   let p28:=fun hu=>k351 p27 hu
   let p29:=fun hu=>k362 p23 hu
   let p30:=nn (fun hu=>k82 p28 hu p29)
   let p31:=fun hu=>k318 hu p30
   let p32:=fun hu=>k150 hu p27
   let p33:=nn (fun hu=>k8 p32 p1 hu)
   let p34:=fun hu=>k149 p33 hu
   let p35:=nn (fun hu=>k47 hu p31 p34)
   let p36:=fun hu=>k314 p35 hu
   let p37:=fun hu=>k143 p33 hu
   let p38:=nn (fun hu=>k25 p16 hu p37)
   let p39:=fun hu=>k244 p38 hu
   k59 p36 p39 p18
  have k517:c 5 = 1 → c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k127 a0 hu
   let p1:=fun hu=>k133 a0 hu
   let p2:=fun hu=>k441 hu a2
   let p3:=nn (fun hu=>k63 hu p1 p2)
   let p4:=fun hu=>k300 hu p3
   let p5:=nn (fun hu=>k44 p4 a2 hu)
   let p6:=fun hu=>k283 hu p5
   let p7:=nn (fun hu=>k39 hu p0 p6)
   let p8:=nn (fun hu=>k509 p7 hu a1 a2)
   let p9:=fun hu=>k244 p8 hu
   let p10:=nn (fun hu=>k507 hu a1 a2)
   let p11:=fun hu=>k173 p10 hu
   let p12:=nn (fun hu=>k59 hu p9 p11)
   let p13:=fun hu=>k314 hu p12
   let p14:=fun hu=>k144 hu p7
   let p15:=fun hu=>k514 hu p6 a1 a2
   let p16:=nn (fun hu=>k8 p14 p15 hu)
   let p17:=fun hu=>k149 p16 hu
   let p18:=nn (fun hu=>k47 p13 hu p17)
   let p19:=fun hu=>k136 a0 hu
   let p20:=fun hu=>k152 p16 hu
   let p21:=nn (fun hu=>k65 hu p19 p20)
   let p22:=fun hu=>k351 p21 hu
   let p23:=fun hu=>k112 hu p10
   let p24:=nn (fun hu=>k513 p18 hu p22 p23)
   let p25:=fun hu=>k193 hu p24
   let p26:=fun hu=>k396 hu
   let p27:=fun hu=>k255 hu p3
   let p28:=fun hu=>k164 p10 hu
   let p29:=nn (fun hu=>k30 p27 hu p28)
   let p30:=fun hu=>k253 p29 hu
   let p31:=nn (fun hu=>k55 p26 p30 hu)
   let p32:=fun hu=>k191 hu p31
   let p33:=nn (fun hu=>k14 hu p25 p32)
   let p34:=fun hu=>k479 hu a2
   let p35:=fun hu=>k318 p18 hu
   let p36:=nn (fun hu=>k82 p22 p35 hu)
   let p37:=fun hu=>k362 hu p36
   let p38:=nn (fun hu=>k79 hu p34 p37)
   k195 p33 p38
  have k518:c 5 = 0 → c 12 ≠ 0 → c 33 ≠ 1 → c 19 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k132 a0 hu
   let p1:=nn (fun hu=>k63 p0 hu a4)
   let p2:=fun hu=>k108 hu p1
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k49 p3 a2 hu)
   let p5:=fun hu=>k106 hu p4
   let p6:=nn (fun hu=>k4 hu p2 p5)
   let p7:=fun hu=>k101 p6 hu
   let p8:=fun hu=>k395 hu
   let p9:=fun hu=>k186 hu p1
   let p10:=fun hu=>k385 hu p8 p9
   let p11:=nn (fun hu=>k33 p7 hu p10)
   let p12:=fun hu=>k220 hu p11
   let p13:=fun hu=>k98 p6 hu
   let p14:=nn (fun hu=>k32 p13 a3 hu)
   let p15:=fun hu=>k218 hu p14
   k20 a1 p12 p15
  have k519:c 23 = 1 → c 29 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k234 hu a0
   let p1:=nn (fun hu=>k507 hu a0 a1)
   let p2:=fun hu=>k161 p1 hu
   let p3:=nn (fun hu=>k23 hu p0 p2)
   let p4:=fun hu=>k213 hu p3
   let p5:=fun hu=>k276 a0 hu
   let p6:=fun hu=>k259 hu a0
   let p7:=fun hu=>k441 hu a1
   let p8:=fun hu=>k518 hu p4 p5 p6 p7
   let p9:=fun hu=>k517 hu a0 a1
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=nn (fun hu=>k516 p10 hu a0 a1)
   let p12:=fun hu=>k131 p10 hu
   let p13:=nn (fun hu=>k49 hu p5 p12)
   k198 p11 p13
  have k520:c 36 = 2 → c 38 ≠ 0 → c 41 ≠ 2 → c 22 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k265 hu a0
   let p1:=nn (fun hu=>k35 hu a3 p0)
   let p2:=fun hu=>k269 p1 hu
   let p3:=fun hu=>k333 a0 hu
   let p4:=nn (fun hu=>k56 a1 hu p3)
   let p5:=fun hu=>k337 p4 hu
   k60 p2 p5 a2
  have k521:c 44 = 1 → c 22 ≠ 1 → c 36 ≠ 0 → c 33 = 0 → c 24 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k324 hu a0
   let p1:=fun hu=>k343 hu a0
   let p2:=fun hu=>k289 hu a3
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k275 hu a3
   let p5:=fun hu=>k519 hu a5
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k90 hu p6
   let p8:=nn (fun hu=>k3 p3 hu p7)
   let p9:=fun hu=>k91 p8 hu
   let p10:=nn (fun hu=>k41 p2 p9 hu)
   let p11:=fun hu=>k294 p10 hu
   let p12:=nn (fun hu=>k61 hu p1 p11)
   let p13:=fun hu=>k345 p12 hu
   let p14:=fun hu=>k96 p8 hu
   let p15:=nn (fun hu=>k72 p13 p14 hu)
   let p16:=fun hu=>k328 hu p15
   let p17:=nn (fun hu=>k53 hu p0 p16)
   let p18:=fun hu=>k320 p17 hu
   let p19:=fun hu=>k341 hu p15
   let p20:=fun hu=>k520 hu p18 p19 a1
   let p21:=nn (fun hu=>k54 a2 hu p20)
   let p22:=fun hu=>k285 hu p21
   let p23:=nn (fun hu=>k39 hu p22 a4)
   let p24:=fun hu=>k281 p23 hu
   let p25:=fun hu=>k332 p21 hu
   let p26:=nn (fun hu=>k56 p18 p25 hu)
   let p27:=fun hu=>k299 hu p26
   k44 p24 a5 p27
  have k522:c 16 = 0 → c 6 ≠ 1 → c 8 = 2 → c 33 = 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k479 hu a5
   let p1:=fun hu=>k198 hu a3
   let p2:=fun hu=>k246 a0 hu
   let p3:=fun hu=>k140 a4 hu
   let p4:=nn (fun hu=>k75 p2 hu p3)
   let p5:=fun hu=>k208 hu p4
   let p6:=nn (fun hu=>k16 p1 p5 hu)
   let p7:=fun hu=>k212 p6 hu
   let p8:=nn (fun hu=>k79 hu p0 p7)
   let p9:=fun hu=>k195 hu p8
   let p10:=fun hu=>k364 hu
   let p11:=fun hu=>k348 hu p8
   let p12:=fun hu=>k273 hu p4
   let p13:=fun hu=>k240 a0 hu
   let p14:=fun hu=>k128 a4 hu
   let p15:=fun hu=>k521 hu p12 p13 a3 p14 a5
   let p16:=nn (fun hu=>k64 p11 p15 hu)
   let p17:=fun hu=>k157 hu p16
   let p18:=nn (fun hu=>k9 p10 hu p17)
   let p19:=fun hu=>k153 p18 hu
   let p20:=nn (fun hu=>k14 p9 p19 hu)
   let p21:=fun hu=>k176 a2 hu
   let p22:=fun hu=>k409 hu p21 p19
   let p23:=fun hu=>k173 a2 hu
   let p24:=nn (fun hu=>k462 a0 a1 p23 hu)
   let p25:=fun hu=>k113 hu p24
   let p26:=fun hu=>k112 hu a2
   let p27:=nn (fun hu=>k5 p25 hu p26)
   let p28:=fun hu=>k117 p27 hu
   let p29:=nn (fun hu=>k69 p22 p28 hu)
   k194 p20 p29
  have k523:c 54 = 0 → c 32 = 1 → c 10 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k195 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a2)
   let p2:=fun hu=>k360 a0 hu
   let p3:=nn (fun hu=>k513 a1 hu p2 a3)
   k193 p1 p3
  have k524:c 32 = 1 → c 10 ≠ 2 → c 3 ≠ 2 → c 11 ≠ 0 → c 45 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k318 a0 hu
   let p1:=fun hu=>k523 hu a0 a1 a2
   let p2:=nn (fun hu=>k79 p1 a5 hu)
   let p3:=fun hu=>k362 p2 hu
   let p4:=nn (fun hu=>k82 hu p0 p3)
   let p5:=fun hu=>k351 hu p4
   let p6:=fun hu=>k212 hu p2
   let p7:=nn (fun hu=>k16 a3 hu p6)
   let p8:=fun hu=>k205 p7 hu
   k65 p5 p8 a4
  have k525:c 32 = 2 → c 6 ≠ 1 → c 11 ≠ 0 → c 45 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k149 hu a0
   let p1:=nn (fun hu=>k8 hu a1 p0)
   let p2:=fun hu=>k150 p1 hu
   let p3:=nn (fun hu=>k65 p2 hu a3)
   let p4:=fun hu=>k352 p3 hu
   let p5:=fun hu=>k319 a0 hu
   let p6:=nn (fun hu=>k82 hu p4 p5)
   let p7:=fun hu=>k360 hu p6
   let p8:=fun hu=>k205 hu p3
   let p9:=nn (fun hu=>k16 a2 p8 hu)
   let p10:=fun hu=>k212 p9 hu
   k79 p7 a4 p10
  have k526:c 6 ≠ 1 → c 8 = 2 → c 33 = 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k522 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k364 hu
   let p2:=fun hu=>k363 hu
   let p3:=fun hu=>k275 hu a2
   let p4:=fun hu=>k519 hu a4
   let p5:=nn (fun hu=>k37 p3 p4 hu)
   let p6:=fun hu=>k90 hu p5
   let p7:=nn (fun hu=>k3 p2 hu p6)
   let p8:=fun hu=>k96 p7 hu
   let p9:=fun hu=>k170 a1 hu
   let p10:=fun hu=>k94 p7 hu
   let p11:=nn (fun hu=>k416 p8 p0 a0 a4 p9 p10 a3 hu)
   let p12:=fun hu=>k156 hu p11
   let p13:=nn (fun hu=>k9 p1 p12 hu)
   let p14:=fun hu=>k154 p13 hu
   let p15:=fun hu=>k112 hu a1
   let p16:=fun hu=>k198 hu a2
   let p17:=fun hu=>k137 a3 hu
   let p18:=fun hu=>k479 hu a4
   let p19:=fun hu=>k524 hu p14 p15 p16 p17 p18
   let p20:=fun hu=>k525 hu a0 p16 p17 p18
   let p21:=nn (fun hu=>k47 hu p19 p20)
   let p22:=fun hu=>k314 p21 hu
   let p23:=fun hu=>k173 a1 hu
   let p24:=nn (fun hu=>k59 p22 hu p23)
   let p25:=fun hu=>k244 hu p24
   let p26:=fun hu=>k147 hu p21
   let p27:=nn (fun hu=>k8 p26 a0 hu)
   let p28:=fun hu=>k143 p27 hu
   k25 p0 p25 p28
  have k527:c 44 = 0 → c 42 ≠ 2 → c 11 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k342 hu a0
   let p1:=nn (fun hu=>k61 p0 hu a1)
   let p2:=fun hu=>k202 hu p1
   let p3:=fun hu=>k348 a0 hu
   let p4:=nn (fun hu=>k79 p3 a3 hu)
   let p5:=fun hu=>k212 hu p4
   k16 a2 p2 p5
  have k528:c 22 = 1 → c 36 ≠ 0 → c 16 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a3)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k264 a0 hu
   let p4:=nn (fun hu=>k54 a1 p3 hu)
   let p5:=fun hu=>k242 hu p4
   k25 p2 a2 p5
  have k529:c 8 = 2 → c 33 = 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=fun hu=>k364 hu
   let p2:=fun hu=>k289 hu a1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k275 hu a1
   let p5:=fun hu=>k519 hu a3
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k90 hu p6
   let p8:=nn (fun hu=>k3 p3 hu p7)
   let p9:=fun hu=>k91 p8 hu
   let p10:=nn (fun hu=>k41 p2 p9 hu)
   let p11:=fun hu=>k294 p10 hu
   let p12:=fun hu=>k198 hu a1
   let p13:=fun hu=>k479 hu a3
   let p14:=fun hu=>k527 hu p11 p12 p13
   let p15:=nn (fun hu=>k526 hu a0 a1 a2 a3)
   let p16:=fun hu=>k145 p15 hu
   let p17:=fun hu=>k128 a2 hu
   let p18:=nn (fun hu=>k39 hu p16 p17)
   let p19:=fun hu=>k284 p18 hu
   let p20:=fun hu=>k142 p15 hu
   let p21:=fun hu=>k140 a2 hu
   let p22:=fun hu=>k528 hu p19 p20 p21
   let p23:=fun hu=>k521 hu p22 p19 a1 p17 a3
   let p24:=nn (fun hu=>k64 p14 p23 hu)
   let p25:=fun hu=>k157 hu p24
   let p26:=nn (fun hu=>k9 p1 hu p25)
   let p27:=fun hu=>k153 p26 hu
   let p28:=fun hu=>k409 hu p0 p27
   let p29:=fun hu=>k350 p24 hu
   let p30:=nn (fun hu=>k79 hu p13 p29)
   let p31:=fun hu=>k195 hu p30
   let p32:=nn (fun hu=>k14 p31 p27 hu)
   let p33:=fun hu=>k194 p32 hu
   let p34:=nn (fun hu=>k69 p28 hu p33)
   let p35:=fun hu=>k117 hu p34
   let p36:=fun hu=>k112 hu a0
   let p37:=nn (fun hu=>k5 hu p35 p36)
   let p38:=fun hu=>k113 p37 hu
   let p39:=fun hu=>k148 p15 hu
   let p40:=fun hu=>k151 p15 hu
   let p41:=fun hu=>k137 a2 hu
   let p42:=nn (fun hu=>k65 hu p40 p41)
   let p43:=fun hu=>k351 p42 hu
   let p44:=fun hu=>k358 p34 hu
   let p45:=nn (fun hu=>k82 p43 p44 hu)
   let p46:=fun hu=>k319 hu p45
   k47 p38 p39 p46
  have k530:c 44 ≠ 1 → c 8 = 1 → c 33 = 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k479 hu a4
   let p1:=fun hu=>k289 hu a2
   let p2:=fun hu=>k363 hu
   let p3:=fun hu=>k275 hu a2
   let p4:=fun hu=>k519 hu a4
   let p5:=nn (fun hu=>k37 p3 p4 hu)
   let p6:=fun hu=>k90 hu p5
   let p7:=nn (fun hu=>k3 p2 hu p6)
   let p8:=fun hu=>k91 p7 hu
   let p9:=nn (fun hu=>k41 p1 p8 hu)
   let p10:=fun hu=>k294 p9 hu
   let p11:=fun hu=>k198 hu a2
   let p12:=fun hu=>k527 hu p10 p11 p0
   let p13:=nn (fun hu=>k64 p12 a0 hu)
   let p14:=fun hu=>k350 p13 hu
   let p15:=nn (fun hu=>k79 hu p0 p14)
   let p16:=fun hu=>k195 hu p15
   let p17:=fun hu=>k364 hu
   let p18:=fun hu=>k157 hu p13
   let p19:=nn (fun hu=>k9 p17 hu p18)
   let p20:=fun hu=>k153 p19 hu
   let p21:=nn (fun hu=>k14 p16 p20 hu)
   let p22:=fun hu=>k111 hu a1
   let p23:=fun hu=>k178 a1 hu
   let p24:=fun hu=>k140 a3 hu
   let p25:=nn (fun hu=>k75 hu p23 p24)
   let p26:=fun hu=>k246 hu p25
   let p27:=fun hu=>k172 a1 hu
   let p28:=fun hu=>k280 p5 hu
   let p29:=fun hu=>k425 hu a4 a0
   let p30:=nn (fun hu=>k467 p28 a1 p4 hu p29 a0)
   let p31:=fun hu=>k268 p30 hu
   let p32:=fun hu=>k96 p7 hu
   let p33:=fun hu=>k94 p7 hu
   let p34:=nn (fun hu=>k419 a4 p26 p27 p31 p32 p33 a3 a0 hu)
   let p35:=fun hu=>k115 hu p34
   let p36:=nn (fun hu=>k5 hu p22 p35)
   let p37:=fun hu=>k116 p36 hu
   let p38:=nn (fun hu=>k416 p32 p26 hu a4 p31 p33 a3 a0)
   let p39:=fun hu=>k151 p38 hu
   let p40:=fun hu=>k137 a3 hu
   let p41:=nn (fun hu=>k65 hu p39 p40)
   let p42:=fun hu=>k351 p41 hu
   let p43:=fun hu=>k319 p34 hu
   let p44:=nn (fun hu=>k82 p42 hu p43)
   let p45:=fun hu=>k358 hu p44
   let p46:=nn (fun hu=>k69 p37 p45 hu)
   k194 p21 p46
  have k531:c 6 = 1 → c 44 = 1 → c 33 = 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k145 a0 hu
   let p1:=fun hu=>k128 a3 hu
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k284 p2 hu
   let p4:=nn (fun hu=>k521 a1 hu p3 a2 p1 a4)
   let p5:=fun hu=>k142 a0 hu
   let p6:=fun hu=>k140 a3 hu
   k528 p4 p3 p5 p6
  have k532:c 8 = 1 → c 33 = 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k111 hu a0
   let p1:=fun hu=>k175 a0 hu
   let p2:=fun hu=>k396 hu
   let p3:=fun hu=>k479 hu a3
   let p4:=nn (fun hu=>k530 hu a0 a1 a2 a3)
   let p5:=fun hu=>k531 hu p4 a1 a2 a3
   let p6:=fun hu=>k137 a2 hu
   let p7:=fun hu=>k198 hu a1
   let p8:=fun hu=>k505 hu p5 p1 p0 p6 p7
   let p9:=nn (fun hu=>k79 hu p3 p8)
   let p10:=fun hu=>k195 hu p9
   let p11:=fun hu=>k364 hu
   let p12:=fun hu=>k156 hu p4
   let p13:=nn (fun hu=>k9 p11 p12 hu)
   let p14:=fun hu=>k154 p13 hu
   let p15:=nn (fun hu=>k14 p10 hu p14)
   let p16:=fun hu=>k190 p15 hu
   let p17:=nn (fun hu=>k55 p2 p16 hu)
   let p18:=fun hu=>k335 p17 hu
   let p19:=nn (fun hu=>k70 hu p1 p18)
   let p20:=fun hu=>k354 hu p19
   let p21:=fun hu=>k193 p15 hu
   let p22:=nn (fun hu=>k69 p20 p21 hu)
   let p23:=fun hu=>k118 hu p22
   let p24:=nn (fun hu=>k5 hu p0 p23)
   let p25:=fun hu=>k360 p9 hu
   let p26:=fun hu=>k513 hu p21 p25 p23
   let p27:=fun hu=>k525 hu p5 p7 p6 p3
   let p28:=nn (fun hu=>k47 hu p26 p27)
   k113 p24 p28
  have k533:c 44 = 1 → c 33 = 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k531 hu a0 a1 a2 a3
   let p1:=fun hu=>k532 hu a1 a2 a3
   let p2:=fun hu=>k529 hu a1 a2 a3
   let p3:=nn (fun hu=>k10 hu p1 p2)
   let p4:=fun hu=>k177 p3 hu
   let p5:=fun hu=>k140 a2 hu
   let p6:=nn (fun hu=>k75 p4 hu p5)
   let p7:=fun hu=>k273 hu p6
   let p8:=fun hu=>k128 a2 hu
   let p9:=nn (fun hu=>k521 a0 p7 hu a1 p8 a3)
   let p10:=fun hu=>k240 hu p9
   let p11:=fun hu=>k247 hu p6
   let p12:=nn (fun hu=>k25 p10 p11 hu)
   let p13:=fun hu=>k143 hu p12
   let p14:=nn (fun hu=>k8 hu p0 p13)
   let p15:=fun hu=>k147 p14 hu
   let p16:=fun hu=>k171 p3 hu
   let p17:=fun hu=>k245 p12 hu
   let p18:=nn (fun hu=>k59 p16 hu p17)
   let p19:=fun hu=>k315 hu p18
   let p20:=fun hu=>k198 hu a1
   let p21:=fun hu=>k137 a2 hu
   let p22:=fun hu=>k349 a0 hu
   let p23:=fun hu=>k525 hu p0 p20 p21 p22
   k47 p15 p19 p23
  have k534:c 33 = 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k532 hu a0 a1 a2
   let p1:=fun hu=>k529 hu a0 a1 a2
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k159 p2 hu
   let p4:=fun hu=>k275 hu a0
   let p5:=fun hu=>k519 hu a2
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k235 hu p6
   let p8:=nn (fun hu=>k23 p3 hu p7)
   let p9:=fun hu=>k214 hu p8
   let p10:=fun hu=>k165 p2 hu
   let p11:=fun hu=>k396 hu
   let p12:=fun hu=>k479 hu a2
   let p13:=fun hu=>k198 hu a0
   let p14:=fun hu=>k177 p2 hu
   let p15:=fun hu=>k140 a1 hu
   let p16:=nn (fun hu=>k75 p14 hu p15)
   let p17:=fun hu=>k208 hu p16
   let p18:=nn (fun hu=>k16 p13 p17 hu)
   let p19:=fun hu=>k212 p18 hu
   let p20:=nn (fun hu=>k79 hu p12 p19)
   let p21:=fun hu=>k195 hu p20
   let p22:=fun hu=>k364 hu
   let p23:=fun hu=>k203 p18 hu
   let p24:=fun hu=>k527 hu p23 p13 p12
   let p25:=fun hu=>k533 hu a0 a1 a2
   let p26:=nn (fun hu=>k64 p24 p25 hu)
   let p27:=fun hu=>k157 hu p26
   let p28:=nn (fun hu=>k9 p22 hu p27)
   let p29:=fun hu=>k153 p28 hu
   let p30:=nn (fun hu=>k14 p21 p29 hu)
   let p31:=fun hu=>k191 p30 hu
   let p32:=nn (fun hu=>k55 p11 hu p31)
   let p33:=fun hu=>k381 hu p32 p1
   let p34:=nn (fun hu=>k34 p10 p33 hu)
   let p35:=fun hu=>k224 hu p34
   let p36:=nn (fun hu=>k20 hu p9 p35)
   let p37:=fun hu=>k194 p30 hu
   let p38:=fun hu=>k401 hu p1 p29 p37
   let p39:=fun hu=>k456 hu p5 p2 p38
   let p40:=nn (fun hu=>k438 p2 hu p7 p39 p10 p38)
   let p41:=fun hu=>k99 p40 hu
   let p42:=fun hu=>k260 hu p6
   let p43:=nn (fun hu=>k32 hu p41 p42)
   k216 p36 p43
  have k535:c 8 = 0 → c 18 ≠ 1 → c 33 ≠ 0 → c 45 ≠ 2 → c 33 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k49 a2 hu a4)
   let p1:=fun hu=>k105 hu p0
   let p2:=fun hu=>k165 a0 hu
   let p3:=nn (fun hu=>k450 a0 hu p1 p2 a1 a5)
   let p4:=fun hu=>k103 hu p3
   let p5:=nn (fun hu=>k4 hu p1 p4)
   let p6:=fun hu=>k456 hu a5 a0 a1
   let p7:=fun hu=>k162 a0 hu
   let p8:=nn (fun hu=>k30 p7 a1 hu)
   let p9:=fun hu=>k257 p8 hu
   let p10:=nn (fun hu=>k63 hu p6 p9)
   k107 p5 p10
  have k536:c 8 = 2 → c 11 ≠ 0 → c 44 ≠ 1 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k176 a0 hu
   let p2:=fun hu=>k364 hu
   let p3:=fun hu=>k534 hu a3 a4
   let p4:=fun hu=>k131 a3 hu
   let p5:=nn (fun hu=>k49 p3 hu p4)
   let p6:=fun hu=>k199 hu p5
   let p7:=nn (fun hu=>k16 a1 p6 hu)
   let p8:=fun hu=>k203 p7 hu
   let p9:=fun hu=>k479 hu a4
   let p10:=fun hu=>k527 hu p8 a1 p9
   let p11:=nn (fun hu=>k64 p10 a2 hu)
   let p12:=fun hu=>k157 hu p11
   let p13:=nn (fun hu=>k9 p2 hu p12)
   let p14:=fun hu=>k153 p13 hu
   let p15:=fun hu=>k409 hu p1 p14
   let p16:=fun hu=>k212 p7 hu
   let p17:=nn (fun hu=>k79 hu p9 p16)
   let p18:=fun hu=>k195 hu p17
   let p19:=nn (fun hu=>k14 p18 p14 hu)
   let p20:=fun hu=>k194 p19 hu
   let p21:=nn (fun hu=>k69 p15 hu p20)
   let p22:=fun hu=>k117 hu p21
   let p23:=fun hu=>k112 hu a0
   let p24:=nn (fun hu=>k5 hu p22 p23)
   let p25:=fun hu=>k113 p24 hu
   let p26:=fun hu=>k360 p17 hu
   let p27:=fun hu=>k358 p21 hu
   let p28:=nn (fun hu=>k82 p26 p27 hu)
   let p29:=fun hu=>k319 hu p28
   let p30:=nn (fun hu=>k47 p25 hu p29)
   let p31:=fun hu=>k148 hu p30
   let p32:=fun hu=>k173 a0 hu
   let p33:=fun hu=>k462 hu p31 p32 p25
   let p34:=fun hu=>k170 a0 hu
   let p35:=fun hu=>k140 a3 hu
   let p36:=fun hu=>k519 hu a4
   let p37:=fun hu=>k182 a0 hu
   let p38:=fun hu=>k442 hu p33 p31 p34 p35 p36 a4 p37 a2
   let p39:=nn (fun hu=>k3 p0 hu p38)
   let p40:=fun hu=>k290 hu p5
   let p41:=fun hu=>k407 hu p8 p40
   let p42:=nn (fun hu=>k416 p41 p33 p31 a4 p34 hu a3 a2)
   k94 p39 p42
  have k537:c 32 = 2 → c 3 ≠ 1 → c 48 ≠ 2 → c 55 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k115 hu a0
   let p1:=nn (fun hu=>k5 hu a1 p0)
   let p2:=fun hu=>k116 p1 hu
   let p3:=fun hu=>k319 a0 hu
   let p4:=nn (fun hu=>k82 a3 hu p3)
   let p5:=fun hu=>k358 hu p4
   k69 p2 p5 a2
  have k538:c 30 ≠ 1 → c 11 ≠ 0 → c 44 ≠ 1 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k536 hu a1 a2 a3 a4
   let p1:=fun hu=>k364 hu
   let p2:=fun hu=>k534 hu a3 a4
   let p3:=fun hu=>k131 a3 hu
   let p4:=nn (fun hu=>k49 p2 hu p3)
   let p5:=fun hu=>k199 hu p4
   let p6:=nn (fun hu=>k16 a1 p5 hu)
   let p7:=fun hu=>k203 p6 hu
   let p8:=fun hu=>k479 hu a4
   let p9:=fun hu=>k527 hu p7 a1 p8
   let p10:=nn (fun hu=>k64 p9 a2 hu)
   let p11:=fun hu=>k157 hu p10
   let p12:=nn (fun hu=>k9 p1 hu p11)
   let p13:=fun hu=>k153 p12 hu
   let p14:=fun hu=>k212 p6 hu
   let p15:=nn (fun hu=>k79 hu p8 p14)
   let p16:=fun hu=>k195 hu p15
   let p17:=nn (fun hu=>k14 p16 p13 hu)
   let p18:=fun hu=>k194 p17 hu
   let p19:=fun hu=>k401 hu p0 p13 p18
   let p20:=fun hu=>k137 a3 hu
   let p21:=fun hu=>k519 hu a4
   let p22:=fun hu=>k535 hu p19 p2 p20 p3 p21
   let p23:=nn (fun hu=>k10 p22 hu p0)
   let p24:=fun hu=>k178 p23 hu
   let p25:=fun hu=>k140 a3 hu
   let p26:=nn (fun hu=>k75 hu p24 p25)
   let p27:=fun hu=>k246 hu p26
   let p28:=fun hu=>k172 p23 hu
   let p29:=fun hu=>k290 hu p4
   let p30:=fun hu=>k407 hu p7 p29
   let p31:=fun hu=>k111 hu p23
   let p32:=fun hu=>k360 p15 hu
   let p33:=fun hu=>k537 hu p31 p18 p32
   let p34:=nn (fun hu=>k419 a4 p27 p28 hu p30 a0 a3 a2 p33)
   let p35:=fun hu=>k268 hu p34
   let p36:=fun hu=>k425 hu a4 a2
   let p37:=fun hu=>k134 a3 hu
   let p38:=nn (fun hu=>k468 hu p35 p2 p0 p36 a2 p37)
   let p39:=fun hu=>k107 hu p38
   let p40:=fun hu=>k105 hu p4
   let p41:=nn (fun hu=>k4 p39 p40 hu)
   let p42:=fun hu=>k255 hu p38
   let p43:=fun hu=>k58 hu p34
   let p44:=nn (fun hu=>k449 p23 p43 a0 hu)
   let p45:=nn (fun hu=>k402 p2 p3 hu p42 p19 p44)
   k384 p41 p45 p2 p44
  have k539:c 11 ≠ 0 → c 44 ≠ 1 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k534 hu a2 a3
   let p1:=fun hu=>k131 a2 hu
   let p2:=nn (fun hu=>k49 p0 hu p1)
   let p3:=fun hu=>k199 hu p2
   let p4:=nn (fun hu=>k16 a0 p3 hu)
   let p5:=fun hu=>k203 p4 hu
   let p6:=fun hu=>k290 hu p2
   let p7:=fun hu=>k407 hu p5 p6
   let p8:=fun hu=>k425 hu a3 a1
   let p9:=fun hu=>k448 hu p7 p8 a1
   let p10:=nn (fun hu=>k538 hu a0 a1 a2 a3)
   let p11:=fun hu=>k309 p10 hu
   let p12:=nn (fun hu=>k60 p9 p11 hu)
   let p13:=fun hu=>k271 hu p12
   let p14:=fun hu=>k536 hu a0 a1 a2 a3
   let p15:=fun hu=>k134 a2 hu
   let p16:=nn (fun hu=>k468 hu p13 p0 p14 p8 a1 p15)
   let p17:=fun hu=>k107 hu p16
   let p18:=fun hu=>k105 hu p2
   let p19:=nn (fun hu=>k4 p17 p18 hu)
   let p20:=fun hu=>k519 hu a3
   let p21:=fun hu=>k363 hu
   let p22:=fun hu=>k94 hu p10
   let p23:=nn (fun hu=>k3 p21 p22 hu)
   let p24:=fun hu=>k90 p23 hu
   let p25:=nn (fun hu=>k37 hu p20 p24)
   let p26:=fun hu=>k278 p25 hu
   let p27:=fun hu=>k312 p10 hu
   let p28:=nn (fun hu=>k78 p26 p27 hu)
   let p29:=fun hu=>k384 p19 hu p0 p28
   let p30:=fun hu=>k255 hu p16
   let p31:=fun hu=>k364 hu
   let p32:=fun hu=>k479 hu a3
   let p33:=fun hu=>k527 hu p5 a0 p32
   let p34:=nn (fun hu=>k64 p33 a1 hu)
   let p35:=fun hu=>k157 hu p34
   let p36:=nn (fun hu=>k9 p31 hu p35)
   let p37:=fun hu=>k153 p36 hu
   let p38:=fun hu=>k212 p4 hu
   let p39:=nn (fun hu=>k79 hu p32 p38)
   let p40:=fun hu=>k195 hu p39
   let p41:=nn (fun hu=>k14 p40 p37 hu)
   let p42:=fun hu=>k194 p41 hu
   let p43:=fun hu=>k401 hu p14 p37 p42
   k402 p0 p1 p29 p30 p43 p28
  have k540:c 30 = 1 → c 41 ≠ 0 → c 44 ≠ 1 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k539 hu a2 a3 a4)
   let p1:=fun hu=>k204 p0 hu
   let p2:=fun hu=>k137 a3 hu
   let p3:=nn (fun hu=>k65 p1 hu p2)
   let p4:=fun hu=>k151 hu p3
   let p5:=fun hu=>k352 p3 hu
   let p6:=fun hu=>k210 p0 hu
   let p7:=fun hu=>k479 hu a4
   let p8:=nn (fun hu=>k79 p6 p7 hu)
   let p9:=fun hu=>k362 p8 hu
   let p10:=nn (fun hu=>k82 hu p5 p9)
   let p11:=fun hu=>k317 hu p10
   let p12:=fun hu=>k207 p0 hu
   let p13:=fun hu=>k140 a3 hu
   let p14:=nn (fun hu=>k75 p12 hu p13)
   let p15:=fun hu=>k178 hu p14
   let p16:=fun hu=>k519 hu a4
   let p17:=fun hu=>k363 hu
   let p18:=fun hu=>k94 hu a0
   let p19:=nn (fun hu=>k3 p17 p18 hu)
   let p20:=fun hu=>k90 p19 hu
   let p21:=nn (fun hu=>k37 hu p16 p20)
   let p22:=fun hu=>k278 p21 hu
   let p23:=fun hu=>k312 a0 hu
   let p24:=nn (fun hu=>k78 p22 p23 hu)
   let p25:=fun hu=>k182 hu p24
   let p26:=nn (fun hu=>k10 hu p15 p25)
   let p27:=fun hu=>k110 hu p26
   let p28:=fun hu=>k357 hu p10
   let p29:=fun hu=>k309 a0 hu
   let p30:=nn (fun hu=>k60 a1 p29 hu)
   let p31:=fun hu=>k271 hu p30
   let p32:=fun hu=>k534 hu a3 a4
   let p33:=fun hu=>k131 a3 hu
   let p34:=nn (fun hu=>k49 p32 hu p33)
   let p35:=fun hu=>k105 hu p34
   let p36:=fun hu=>k128 a3 hu
   let p37:=fun hu=>k273 hu p14
   let p38:=fun hu=>k247 hu p14
   let p39:=fun hu=>k425 hu a4 a2
   let p40:=fun hu=>k134 a3 hu
   let p41:=nn (fun hu=>k471 p31 p35 p36 p37 p38 p26 p32 p16 p4 p25 p11 p39 a2 hu p40)
   let p42:=fun hu=>k193 p41 hu
   let p43:=nn (fun hu=>k69 p28 p42 hu)
   let p44:=fun hu=>k118 hu p43
   let p45:=nn (fun hu=>k5 p27 hu p44)
   let p46:=fun hu=>k114 p45 hu
   let p47:=nn (fun hu=>k47 p11 p46 hu)
   let p48:=fun hu=>k149 hu p47
   let p49:=nn (fun hu=>k8 hu p4 p48)
   let p50:=fun hu=>k144 p49 hu
   let p51:=nn (fun hu=>k39 p50 hu p36)
   let p52:=nn (fun hu=>k35 hu p37 p31)
   let p53:=fun hu=>k263 p52 hu
   let p54:=fun hu=>k316 p47 hu
   let p55:=fun hu=>k462 hu p4 p54 p11
   let p56:=nn (fun hu=>k25 p55 p38 hu)
   let p57:=fun hu=>k242 p56 hu
   let p58:=nn (fun hu=>k54 p53 hu p57)
   k285 p51 p58
  have k541:c 32 = 2 → c 50 ≠ 1 → c 44 ≠ 1 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k539 hu a2 a3 a4)
   let p1:=fun hu=>k207 p0 hu
   let p2:=fun hu=>k140 a3 hu
   let p3:=nn (fun hu=>k75 p1 hu p2)
   let p4:=fun hu=>k273 hu p3
   let p5:=fun hu=>k204 p0 hu
   let p6:=fun hu=>k137 a3 hu
   let p7:=nn (fun hu=>k65 p5 hu p6)
   let p8:=fun hu=>k151 hu p7
   let p9:=fun hu=>k316 a0 hu
   let p10:=fun hu=>k48 hu a0
   let p11:=fun hu=>k462 hu p8 p9 p10
   let p12:=fun hu=>k425 hu a4 a2
   let p13:=fun hu=>k448 hu a1 p12 a2
   let p14:=fun hu=>k540 hu p13 a2 a3 a4
   let p15:=nn (fun hu=>k416 a1 p11 p8 a4 hu p14 a3 a2)
   let p16:=fun hu=>k268 hu p15
   let p17:=nn (fun hu=>k35 hu p4 p16)
   let p18:=fun hu=>k149 hu a0
   let p19:=nn (fun hu=>k8 hu p8 p18)
   let p20:=fun hu=>k144 p19 hu
   let p21:=fun hu=>k128 a3 hu
   let p22:=nn (fun hu=>k39 p20 hu p21)
   let p23:=fun hu=>k285 p22 hu
   let p24:=fun hu=>k247 hu p3
   let p25:=nn (fun hu=>k25 p11 p24 hu)
   let p26:=fun hu=>k242 p25 hu
   let p27:=nn (fun hu=>k54 hu p23 p26)
   k263 p17 p27
  have k542:c 16 ≠ 0 → c 50 ≠ 1 → c 44 ≠ 1 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k539 hu a2 a3 a4)
   let p1:=fun hu=>k207 p0 hu
   let p2:=fun hu=>k140 a3 hu
   let p3:=nn (fun hu=>k75 p1 hu p2)
   let p4:=fun hu=>k178 hu p3
   let p5:=fun hu=>k204 p0 hu
   let p6:=fun hu=>k137 a3 hu
   let p7:=nn (fun hu=>k65 p5 hu p6)
   let p8:=fun hu=>k151 hu p7
   let p9:=fun hu=>k425 hu a4 a2
   let p10:=fun hu=>k448 hu a1 p9 a2
   let p11:=fun hu=>k540 hu p10 a2 a3 a4
   let p12:=nn (fun hu=>k416 a1 a0 p8 a4 hu p11 a3 a2)
   let p13:=fun hu=>k170 hu p12
   let p14:=nn (fun hu=>k10 hu p4 p13)
   let p15:=fun hu=>k171 p14 hu
   let p16:=fun hu=>k352 p7 hu
   let p17:=fun hu=>k210 p0 hu
   let p18:=fun hu=>k479 hu a4
   let p19:=nn (fun hu=>k79 p17 p18 hu)
   let p20:=fun hu=>k362 p19 hu
   let p21:=nn (fun hu=>k82 hu p16 p20)
   let p22:=fun hu=>k317 hu p21
   let p23:=fun hu=>k541 hu a1 a2 a3 a4
   let p24:=nn (fun hu=>k47 p22 hu p23)
   let p25:=fun hu=>k315 p24 hu
   let p26:=fun hu=>k247 hu p3
   let p27:=nn (fun hu=>k25 a0 p26 hu)
   let p28:=fun hu=>k245 p27 hu
   k59 p15 p25 p28
  have k543:c 50 ≠ 1 → c 44 ≠ 1 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k539 hu a1 a2 a3)
   let p1:=fun hu=>k207 p0 hu
   let p2:=fun hu=>k140 a2 hu
   let p3:=nn (fun hu=>k75 p1 hu p2)
   let p4:=fun hu=>k178 hu p3
   let p5:=nn (fun hu=>k542 hu a0 a1 a2 a3)
   let p6:=fun hu=>k204 p0 hu
   let p7:=fun hu=>k137 a2 hu
   let p8:=nn (fun hu=>k65 p6 hu p7)
   let p9:=fun hu=>k151 hu p8
   let p10:=fun hu=>k352 p8 hu
   let p11:=fun hu=>k210 p0 hu
   let p12:=fun hu=>k479 hu a3
   let p13:=nn (fun hu=>k79 p11 p12 hu)
   let p14:=fun hu=>k362 p13 hu
   let p15:=nn (fun hu=>k82 hu p10 p14)
   let p16:=fun hu=>k317 hu p15
   let p17:=nn (fun hu=>k462 p5 p9 hu p16)
   let p18:=fun hu=>k173 hu p17
   let p19:=nn (fun hu=>k10 hu p4 p18)
   let p20:=fun hu=>k534 hu a2 a3
   let p21:=fun hu=>k131 a2 hu
   let p22:=fun hu=>k519 hu a3
   let p23:=nn (fun hu=>k535 p19 hu p20 p7 p21 p22)
   let p24:=fun hu=>k110 hu p19
   let p25:=fun hu=>k541 hu a0 a1 a2 a3
   let p26:=nn (fun hu=>k47 p16 hu p25)
   let p27:=fun hu=>k114 hu p26
   let p28:=nn (fun hu=>k5 p24 p27 hu)
   let p29:=fun hu=>k118 p28 hu
   let p30:=nn (fun hu=>k401 p23 p18 hu p29)
   let p31:=fun hu=>k357 hu p15
   let p32:=nn (fun hu=>k69 p31 hu p29)
   k193 p30 p32
  have k544:c 40 = 2 → c 48 ≠ 0 → c 32 ≠ 0 → c 8 ≠ 1 → c 33 ≠ 0 → c 45 ≠ 2 → c 33 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k10 hu a3 p0)
   let p2:=nn (fun hu=>k535 p1 hu a4 a5 a6 a7)
   let p3:=fun hu=>k110 hu p1
   let p4:=fun hu=>k316 hu a0
   let p5:=nn (fun hu=>k47 a2 hu p4)
   let p6:=fun hu=>k114 hu p5
   let p7:=nn (fun hu=>k5 p3 p6 hu)
   let p8:=fun hu=>k118 p7 hu
   let p9:=nn (fun hu=>k401 p2 p0 hu p8)
   let p10:=nn (fun hu=>k69 a1 hu p8)
   k193 p9 p10
  have k545:c 44 ≠ 1 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k543 hu a0 a1 a2)
   let p1:=fun hu=>k340 hu p0
   let p2:=nn (fun hu=>k539 hu a0 a1 a2)
   let p3:=fun hu=>k204 p2 hu
   let p4:=fun hu=>k137 a1 hu
   let p5:=nn (fun hu=>k65 p3 hu p4)
   let p6:=fun hu=>k151 hu p5
   let p7:=fun hu=>k352 p5 hu
   let p8:=fun hu=>k210 p2 hu
   let p9:=fun hu=>k479 hu a2
   let p10:=nn (fun hu=>k79 p8 p9 hu)
   let p11:=fun hu=>k362 p10 hu
   let p12:=nn (fun hu=>k82 hu p7 p11)
   let p13:=fun hu=>k357 hu p12
   let p14:=fun hu=>k317 hu p12
   let p15:=fun hu=>k207 p2 hu
   let p16:=fun hu=>k140 a1 hu
   let p17:=nn (fun hu=>k75 p15 hu p16)
   let p18:=fun hu=>k178 hu p17
   let p19:=fun hu=>k534 hu a1 a2
   let p20:=fun hu=>k131 a1 hu
   let p21:=fun hu=>k519 hu a2
   let p22:=fun hu=>k544 hu p13 p14 p18 p19 p4 p20 p21
   let p23:=fun hu=>k462 hu p6 p22 p14
   let p24:=fun hu=>k247 hu p17
   let p25:=nn (fun hu=>k25 p23 p24 hu)
   let p26:=fun hu=>k143 hu p25
   let p27:=nn (fun hu=>k8 hu p6 p26)
   let p28:=fun hu=>k144 p27 hu
   let p29:=fun hu=>k128 a1 hu
   let p30:=nn (fun hu=>k39 p28 hu p29)
   let p31:=fun hu=>k285 p30 hu
   let p32:=fun hu=>k242 p25 hu
   let p33:=nn (fun hu=>k54 hu p31 p32)
   let p34:=fun hu=>k263 hu p33
   let p35:=fun hu=>k273 hu p17
   let p36:=nn (fun hu=>k35 p34 p35 hu)
   let p37:=fun hu=>k271 p36 hu
   let p38:=nn (fun hu=>k60 hu p1 p37)
   let p39:=fun hu=>k308 hu p38
   let p40:=nn (fun hu=>k428 p32 a2 p35 p28 p21 hu a0)
   let p41:=fun hu=>k182 hu p40
   let p42:=nn (fun hu=>k10 hu p18 p41)
   let p43:=fun hu=>k168 p42 hu
   let p44:=fun hu=>k268 p36 hu
   let p45:=nn (fun hu=>k57 p43 hu p44)
   let p46:=fun hu=>k306 hu p45
   let p47:=fun hu=>k363 hu
   let p48:=fun hu=>k96 hu p0
   let p49:=nn (fun hu=>k3 p47 p48 hu)
   let p50:=fun hu=>k95 p49 hu
   k45 p39 p46 p50
  have k546:c 8 = 0 → c 40 ≠ 2 → c 6 ≠ 1 → c 16 ≠ 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=nn (fun hu=>k59 p0 hu a1)
   let p2:=fun hu=>k244 hu p1
   let p3:=nn (fun hu=>k25 a3 p2 hu)
   let p4:=fun hu=>k242 p3 hu
   let p5:=fun hu=>k143 hu p3
   let p6:=nn (fun hu=>k8 hu a2 p5)
   let p7:=fun hu=>k144 p6 hu
   let p8:=fun hu=>k427 hu p4 a5 p7
   let p9:=fun hu=>k534 hu a4 a5
   let p10:=fun hu=>k137 a4 hu
   let p11:=fun hu=>k131 a4 hu
   let p12:=fun hu=>k519 hu a5
   let p13:=nn (fun hu=>k535 a0 hu p9 p10 p11 p12)
   let p14:=fun hu=>k256 p13 hu
   let p15:=fun hu=>k134 a4 hu
   let p16:=nn (fun hu=>k63 hu p14 p15)
   let p17:=fun hu=>k300 hu p16
   let p18:=nn (fun hu=>k44 p17 a5 hu)
   let p19:=fun hu=>k299 p18 hu
   let p20:=nn (fun hu=>k56 p8 hu p19)
   let p21:=fun hu=>k337 p20 hu
   let p22:=fun hu=>k128 a4 hu
   let p23:=nn (fun hu=>k39 p7 hu p22)
   let p24:=fun hu=>k285 p23 hu
   let p25:=nn (fun hu=>k54 hu p24 p4)
   let p26:=fun hu=>k263 hu p25
   let p27:=fun hu=>k177 a0 hu
   let p28:=fun hu=>k140 a4 hu
   let p29:=nn (fun hu=>k75 p27 hu p28)
   let p30:=fun hu=>k273 hu p29
   let p31:=nn (fun hu=>k35 p26 p30 hu)
   let p32:=fun hu=>k271 p31 hu
   let p33:=nn (fun hu=>k60 hu p21 p32)
   let p34:=fun hu=>k308 hu p33
   let p35:=fun hu=>k168 a0 hu
   let p36:=fun hu=>k268 p31 hu
   let p37:=nn (fun hu=>k57 p35 hu p36)
   let p38:=fun hu=>k306 hu p37
   let p39:=fun hu=>k147 p6 hu
   let p40:=fun hu=>k315 hu p1
   let p41:=nn (fun hu=>k47 p39 p40 hu)
   let p42:=fun hu=>k479 hu a5
   let p43:=nn (fun hu=>k525 p41 a2 hu p10 p42)
   let p44:=fun hu=>k201 p43 hu
   let p45:=nn (fun hu=>k545 hu a4 a5)
   let p46:=fun hu=>k343 hu p45
   let p47:=nn (fun hu=>k61 p44 p46 hu)
   let p48:=fun hu=>k347 p47 hu
   let p49:=nn (fun hu=>k426 p8 p48 p4 p19 a5 p30 p12 hu)
   let p50:=fun hu=>k313 hu p49
   k45 p34 p38 p50
  have k547:c 11 ≠ 0 → c 32 ≠ 0 → c 3 ≠ 2 → c 6 ≠ 1 → c 10 ≠ 2 → c 45 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k524 hu a4 a2 a0 a5 a6
   let p1:=fun hu=>k525 hu a3 a0 a5 a6
   k47 a1 p0 p1
  have k548:c 52 = 1 → c 50 ≠ 2 → c 53 ≠ 2 → c 6 ≠ 1 → c 16 ≠ 0 → c 24 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k519 hu a6
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k247 hu a0
   let p3:=nn (fun hu=>k25 a4 p2 hu)
   let p4:=fun hu=>k242 p3 hu
   let p5:=fun hu=>k143 hu p3
   let p6:=nn (fun hu=>k8 hu a3 p5)
   let p7:=fun hu=>k144 p6 hu
   let p8:=fun hu=>k427 hu p4 a6 p7
   let p9:=fun hu=>k273 hu a0
   let p10:=nn (fun hu=>k426 p8 a1 p4 hu a6 p9 p0 a2)
   let p11:=fun hu=>k338 p10 hu
   let p12:=fun hu=>k414 hu p11 p8 a6
   let p13:=nn (fun hu=>k72 p12 hu a1)
   let p14:=fun hu=>k96 hu p13
   let p15:=nn (fun hu=>k3 p1 p14 hu)
   let p16:=fun hu=>k90 p15 hu
   let p17:=nn (fun hu=>k37 hu p0 p16)
   let p18:=fun hu=>k278 p17 hu
   let p19:=fun hu=>k340 hu p13
   let p20:=nn (fun hu=>k60 hu p19 p11)
   let p21:=fun hu=>k308 hu p20
   let p22:=fun hu=>k95 p15 hu
   let p23:=nn (fun hu=>k45 p21 hu p22)
   let p24:=fun hu=>k312 p23 hu
   k78 p18 p24 a2
  have k549:c 11 = 0 → c 53 ≠ 2 → c 6 ≠ 1 → c 16 ≠ 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k201 a0 hu
   let p1:=nn (fun hu=>k545 hu a4 a5)
   let p2:=fun hu=>k343 hu p1
   let p3:=nn (fun hu=>k61 p0 p2 hu)
   let p4:=fun hu=>k207 a0 hu
   let p5:=fun hu=>k140 a4 hu
   let p6:=nn (fun hu=>k75 p4 hu p5)
   let p7:=fun hu=>k128 a4 hu
   let p8:=nn (fun hu=>k548 p6 hu a1 a2 a3 p7 a5)
   k347 p3 p8
  have k550:c 32 = 0 → c 40 ≠ 2 → c 6 ≠ 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=nn (fun hu=>k59 p0 hu a1)
   let p2:=fun hu=>k244 hu p1
   let p3:=fun hu=>k147 hu a0
   let p4:=nn (fun hu=>k8 p3 a2 hu)
   let p5:=fun hu=>k143 p4 hu
   k25 a3 p2 p5
  have k551:c 11 ≠ 0 → c 32 ≠ 0 → c 8 ≠ 0 → c 6 ≠ 1 → c 10 ≠ 2 → c 11 ≠ 1 → c 45 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k16 a0 a5 hu)
   let p1:=fun hu=>k212 p0 hu
   let p2:=nn (fun hu=>k79 hu a7 p1)
   let p3:=fun hu=>k195 hu p2
   let p4:=nn (fun hu=>k14 p3 hu a4)
   let p5:=fun hu=>k193 p4 hu
   let p6:=nn (fun hu=>k547 a0 a1 hu a3 a4 a6 a7)
   let p7:=fun hu=>k118 p6 hu
   let p8:=nn (fun hu=>k69 hu p5 p7)
   let p9:=fun hu=>k354 p8 hu
   let p10:=fun hu=>k112 p6 hu
   let p11:=nn (fun hu=>k10 a2 hu p10)
   let p12:=fun hu=>k175 p11 hu
   let p13:=fun hu=>k396 hu
   let p14:=fun hu=>k190 p4 hu
   let p15:=nn (fun hu=>k55 p13 p14 hu)
   let p16:=fun hu=>k335 p15 hu
   k70 p9 p12 p16
  have k552:c 40 ≠ 2 → c 6 ≠ 1 → c 16 ≠ 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k546 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k550 hu a0 a1 a2
   let p2:=fun hu=>k364 hu
   let p3:=nn (fun hu=>k545 hu a3 a4)
   let p4:=fun hu=>k156 hu p3
   let p5:=nn (fun hu=>k9 p2 p4 hu)
   let p6:=fun hu=>k154 p5 hu
   let p7:=fun hu=>k534 hu a3 a4
   let p8:=fun hu=>k131 a3 hu
   let p9:=nn (fun hu=>k49 p7 hu p8)
   let p10:=fun hu=>k199 hu p9
   let p11:=fun hu=>k137 a3 hu
   let p12:=fun hu=>k479 hu a4
   let p13:=nn (fun hu=>k551 hu p1 p0 a1 p6 p10 p11 p12)
   let p14:=fun hu=>k207 p13 hu
   let p15:=fun hu=>k140 a3 hu
   let p16:=nn (fun hu=>k75 p14 hu p15)
   let p17:=fun hu=>k178 hu p16
   let p18:=nn (fun hu=>k549 p13 hu a1 a2 a3 a4)
   let p19:=fun hu=>k182 hu p18
   k10 p0 p17 p19
  have k553:c 6 ≠ 1 → c 16 ≠ 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k479 hu a3
   let p1:=nn (fun hu=>k552 hu a0 a1 a2 a3)
   let p2:=fun hu=>k245 hu p1
   let p3:=nn (fun hu=>k25 a1 hu p2)
   let p4:=fun hu=>k247 p3 hu
   let p5:=fun hu=>k140 a2 hu
   let p6:=nn (fun hu=>k75 hu p4 p5)
   let p7:=fun hu=>k207 hu p6
   let p8:=fun hu=>k534 hu a2 a3
   let p9:=fun hu=>k131 a2 hu
   let p10:=nn (fun hu=>k49 p8 hu p9)
   let p11:=fun hu=>k199 hu p10
   let p12:=nn (fun hu=>k16 p7 p11 hu)
   let p13:=fun hu=>k212 p12 hu
   let p14:=nn (fun hu=>k79 hu p0 p13)
   let p15:=fun hu=>k195 hu p14
   let p16:=fun hu=>k364 hu
   let p17:=nn (fun hu=>k545 hu a2 a3)
   let p18:=fun hu=>k156 hu p17
   let p19:=nn (fun hu=>k9 p16 p18 hu)
   let p20:=fun hu=>k154 p19 hu
   let p21:=nn (fun hu=>k14 p15 hu p20)
   let p22:=fun hu=>k193 p21 hu
   let p23:=fun hu=>k177 hu p6
   let p24:=fun hu=>k137 a2 hu
   let p25:=nn (fun hu=>k551 p7 hu p23 a0 p20 p11 p24 p0)
   let p26:=fun hu=>k113 hu p25
   let p27:=fun hu=>k173 hu p1
   let p28:=nn (fun hu=>k10 p23 hu p27)
   let p29:=fun hu=>k111 hu p28
   let p30:=nn (fun hu=>k5 p26 p29 hu)
   let p31:=fun hu=>k118 p30 hu
   let p32:=nn (fun hu=>k69 hu p22 p31)
   let p33:=fun hu=>k354 p32 hu
   let p34:=fun hu=>k175 p28 hu
   let p35:=fun hu=>k396 hu
   let p36:=fun hu=>k190 p21 hu
   let p37:=nn (fun hu=>k55 p35 p36 hu)
   let p38:=fun hu=>k335 p37 hu
   k70 p33 p34 p38
  have k554:c 16 ≠ 0 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k553 hu a0 a1 a2)
   let p1:=fun hu=>k145 p0 hu
   let p2:=fun hu=>k128 a1 hu
   let p3:=nn (fun hu=>k39 hu p1 p2)
   let p4:=fun hu=>k284 p3 hu
   let p5:=fun hu=>k142 p0 hu
   let p6:=nn (fun hu=>k25 a0 p5 hu)
   let p7:=fun hu=>k242 p6 hu
   let p8:=nn (fun hu=>k54 p4 hu p7)
   let p9:=fun hu=>k332 p8 hu
   let p10:=fun hu=>k281 p3 hu
   let p11:=nn (fun hu=>k44 p10 a2 hu)
   let p12:=fun hu=>k299 p11 hu
   let p13:=nn (fun hu=>k56 hu p9 p12)
   let p14:=fun hu=>k320 hu p13
   let p15:=nn (fun hu=>k545 hu a1 a2)
   let p16:=fun hu=>k324 hu p15
   let p17:=nn (fun hu=>k53 p14 p16 hu)
   let p18:=fun hu=>k343 hu p15
   let p19:=fun hu=>k151 p0 hu
   let p20:=fun hu=>k137 a1 hu
   let p21:=nn (fun hu=>k65 hu p19 p20)
   let p22:=fun hu=>k204 hu p21
   let p23:=fun hu=>k534 hu a1 a2
   let p24:=fun hu=>k131 a1 hu
   let p25:=nn (fun hu=>k49 p23 hu p24)
   let p26:=fun hu=>k199 hu p25
   let p27:=nn (fun hu=>k16 p22 p26 hu)
   let p28:=fun hu=>k203 p27 hu
   let p29:=nn (fun hu=>k61 hu p18 p28)
   let p30:=fun hu=>k345 p29 hu
   let p31:=fun hu=>k290 hu p25
   let p32:=fun hu=>k407 hu p28 p31
   let p33:=nn (fun hu=>k72 p30 p32 hu)
   k328 p17 p33
  have k555:c 6 = 1 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k554 hu a1 a2)
   let p1:=fun hu=>k240 p0 hu
   let p2:=nn (fun hu=>k545 hu a1 a2)
   let p3:=fun hu=>k324 hu p2
   let p4:=fun hu=>k343 hu p2
   let p5:=fun hu=>k151 a0 hu
   let p6:=fun hu=>k137 a1 hu
   let p7:=nn (fun hu=>k65 hu p5 p6)
   let p8:=fun hu=>k204 hu p7
   let p9:=fun hu=>k534 hu a1 a2
   let p10:=fun hu=>k131 a1 hu
   let p11:=nn (fun hu=>k49 p9 hu p10)
   let p12:=fun hu=>k199 hu p11
   let p13:=nn (fun hu=>k16 p8 p12 hu)
   let p14:=fun hu=>k203 p13 hu
   let p15:=nn (fun hu=>k61 hu p4 p14)
   let p16:=fun hu=>k345 p15 hu
   let p17:=fun hu=>k290 hu p11
   let p18:=fun hu=>k407 hu p14 p17
   let p19:=nn (fun hu=>k72 p16 p18 hu)
   let p20:=fun hu=>k328 hu p19
   let p21:=nn (fun hu=>k53 hu p3 p20)
   let p22:=fun hu=>k320 p21 hu
   let p23:=fun hu=>k341 hu p19
   let p24:=fun hu=>k142 a0 hu
   let p25:=fun hu=>k140 a1 hu
   let p26:=fun hu=>k528 hu p1 p24 p25
   let p27:=fun hu=>k520 hu p22 p23 p26
   let p28:=nn (fun hu=>k54 p1 hu p27)
   let p29:=fun hu=>k145 a0 hu
   let p30:=fun hu=>k128 a1 hu
   let p31:=nn (fun hu=>k39 hu p29 p30)
   let p32:=fun hu=>k281 p31 hu
   let p33:=nn (fun hu=>k44 p32 a2 hu)
   let p34:=fun hu=>k299 p33 hu
   let p35:=nn (fun hu=>k56 p22 hu p34)
   k332 p28 p35
  have k556:c 50 = 2 → c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k554 hu a1 a2)
   let p1:=fun hu=>k240 p0 hu
   let p2:=nn (fun hu=>k545 hu a1 a2)
   let p3:=fun hu=>k324 hu p2
   let p4:=fun hu=>k328 hu a0
   let p5:=nn (fun hu=>k53 hu p3 p4)
   let p6:=fun hu=>k320 p5 hu
   let p7:=fun hu=>k341 hu a0
   let p8:=fun hu=>k26 p0 hu
   let p9:=fun hu=>k140 a1 hu
   let p10:=fun hu=>k528 hu p1 p8 p9
   let p11:=fun hu=>k520 hu p6 p7 p10
   let p12:=nn (fun hu=>k54 p1 hu p11)
   let p13:=fun hu=>k285 hu p12
   let p14:=fun hu=>k128 a1 hu
   let p15:=nn (fun hu=>k39 hu p13 p14)
   let p16:=fun hu=>k281 p15 hu
   let p17:=fun hu=>k332 p12 hu
   let p18:=nn (fun hu=>k56 p6 p17 hu)
   let p19:=fun hu=>k299 hu p18
   k44 p16 a2 p19
  have k557:c 55 = 0 → c 6 ≠ 1 → c 8 ≠ 1 → c 16 = 0 → c 33 ≠ 0 → c 45 ≠ 2 → c 33 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k317 hu a0
   let p1:=nn (fun hu=>k462 a3 a1 hu p0)
   let p2:=fun hu=>k357 hu a0
   k544 p1 p2 p0 a2 a4 a5 a6 a7
  have k558:c 42 ≠ 2 → c 50 ≠ 2 → c 42 ≠ 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k61 hu a2 a0)
   let p1:=fun hu=>k345 p0 hu
   let p2:=fun hu=>k407 hu a0 a3
   k72 p1 p2 a1
  have k559:c 5 = 2 → c 29 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k555 hu a0 a1
   let p1:=nn (fun hu=>k554 hu a0 a1)
   let p2:=fun hu=>k246 p1 hu
   let p3:=fun hu=>k140 a0 hu
   let p4:=nn (fun hu=>k75 p2 hu p3)
   let p5:=fun hu=>k178 hu p4
   let p6:=fun hu=>k534 hu a0 a1
   let p7:=fun hu=>k137 a0 hu
   let p8:=fun hu=>k131 a0 hu
   let p9:=fun hu=>k519 hu a1
   let p10:=fun hu=>k557 hu p0 p5 p1 p6 p7 p8 p9
   let p11:=nn (fun hu=>k49 p6 hu p8)
   let p12:=fun hu=>k199 hu p11
   let p13:=fun hu=>k556 hu a0 a1
   let p14:=nn (fun hu=>k545 hu a0 a1)
   let p15:=fun hu=>k343 hu p14
   let p16:=fun hu=>k290 hu p11
   let p17:=nn (fun hu=>k558 hu p13 p15 p16)
   let p18:=fun hu=>k203 hu p17
   let p19:=nn (fun hu=>k16 hu p12 p18)
   let p20:=fun hu=>k204 p19 hu
   let p21:=nn (fun hu=>k65 p20 hu p7)
   let p22:=fun hu=>k352 p21 hu
   let p23:=fun hu=>k210 p19 hu
   let p24:=fun hu=>k479 hu a1
   let p25:=nn (fun hu=>k79 p23 p24 hu)
   let p26:=fun hu=>k362 p25 hu
   k82 p10 p22 p26
  have k560:c 53 = 2 → c 20 ≠ 2 → c 18 ≠ 1 → c 2 ≠ 1 → c 33 ≠ 2 → c 33 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k379 hu a1 p0 a2 a0
   let p2:=nn (fun hu=>k405 hu a6 a4 a5 a2 a0)
   let p3:=fun hu=>k384 hu p2 a5 a0
   k4 p1 a3 p3
  have k561:c 8 = 1 → c 53 ≠ 2 → c 52 ≠ 0 → c 50 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k181 a0 hu
   let p2:=nn (fun hu=>k78 hu p1 a1)
   let p3:=fun hu=>k278 hu p2
   let p4:=nn (fun hu=>k37 p3 a4 hu)
   let p5:=fun hu=>k90 hu p4
   let p6:=nn (fun hu=>k3 p0 hu p5)
   let p7:=fun hu=>k94 p6 hu
   let p8:=nn (fun hu=>k449 a0 hu p7 a1)
   let p9:=fun hu=>k266 hu p8
   let p10:=fun hu=>k178 a0 hu
   let p11:=nn (fun hu=>k75 a2 p10 hu)
   let p12:=fun hu=>k274 hu p11
   let p13:=nn (fun hu=>k35 p9 hu p12)
   let p14:=fun hu=>k96 p6 hu
   let p15:=nn (fun hu=>k72 hu p14 a3)
   let p16:=fun hu=>k339 hu p15
   let p17:=fun hu=>k311 hu p2
   let p18:=nn (fun hu=>k45 p17 p7 hu)
   let p19:=fun hu=>k310 p18 hu
   let p20:=nn (fun hu=>k60 p16 hu p19)
   k270 p13 p20
  have k562:c 38 ≠ 0 → c 36 ≠ 2 → c 53 ≠ 2 → c 22 ≠ 1 → c 29 ≠ 1 → c 50 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k363 hu
   let p1:=nn (fun hu=>k426 a0 a5 a1 hu a4 a3 a6 a2)
   let p2:=fun hu=>k338 p1 hu
   let p3:=fun hu=>k414 hu p2 a0 a4
   let p4:=nn (fun hu=>k72 p3 hu a5)
   let p5:=fun hu=>k96 hu p4
   let p6:=nn (fun hu=>k3 p0 p5 hu)
   let p7:=fun hu=>k90 p6 hu
   let p8:=nn (fun hu=>k37 hu a6 p7)
   let p9:=fun hu=>k278 p8 hu
   let p10:=fun hu=>k340 hu p4
   let p11:=nn (fun hu=>k60 hu p10 p2)
   let p12:=fun hu=>k308 hu p11
   let p13:=fun hu=>k95 p6 hu
   let p14:=nn (fun hu=>k45 p12 hu p13)
   let p15:=fun hu=>k312 p14 hu
   k78 p9 p15 a2
  have k563:c 36 ≠ 2 → c 22 ≠ 1 → c 53 ≠ 2 → c 24 ≠ 0 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k427 hu a0 a5 a3
   let p1:=fun hu=>k519 hu a5
   k562 p0 a0 a2 a1 a5 a4 p1
  have k564:c 6 ≠ 1 → c 16 = 0 → c 40 ≠ 2 → c 55 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k141 hu a1
   let p1:=nn (fun hu=>k8 p0 a0 hu)
   let p2:=fun hu=>k152 p1 hu
   let p3:=nn (fun hu=>k65 a4 hu p2)
   let p4:=nn (fun hu=>k462 a1 a0 a2 hu)
   let p5:=fun hu=>k317 p4 hu
   let p6:=nn (fun hu=>k82 p5 hu a3)
   k352 p3 p6
  have k565:c 33 = 1 → c 33 ≠ 0 → c 11 ≠ 2 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k130 hu a0
   let p1:=fun hu=>k559 hu a4
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k126 p2 hu
   let p4:=fun hu=>k138 p2 hu
   let p5:=fun hu=>k132 p2 hu
   let p6:=fun hu=>k441 hu a4
   let p7:=nn (fun hu=>k63 p5 hu p6)
   let p8:=fun hu=>k276 hu a0
   let p9:=fun hu=>k256 hu p7
   let p10:=fun hu=>k456 p7 p8 hu p9
   let p11:=fun hu=>k395 hu
   let p12:=fun hu=>k186 hu p7
   let p13:=fun hu=>k385 hu p11 p12
   let p14:=fun hu=>k105 hu a0
   let p15:=fun hu=>k51 a0 hu
   let p16:=fun hu=>k560 hu p13 p9 p14 p15 a1 p6
   let p17:=fun hu=>k561 hu p16 p4 a3 p8
   let p18:=nn (fun hu=>k10 p10 p17 hu)
   let p19:=fun hu=>k179 p18 hu
   let p20:=nn (fun hu=>k75 p4 hu p19)
   let p21:=fun hu=>k273 hu p20
   let p22:=nn (fun hu=>k563 hu p21 p16 p3 a3 a4)
   let p23:=fun hu=>k286 hu p22
   let p24:=nn (fun hu=>k39 p3 hu p23)
   let p25:=fun hu=>k145 hu p24
   let p26:=fun hu=>k247 hu p20
   let p27:=fun hu=>k242 hu p22
   let p28:=nn (fun hu=>k25 hu p26 p27)
   let p29:=fun hu=>k173 p18 hu
   let p30:=fun hu=>k199 hu a0
   let p31:=nn (fun hu=>k16 hu p30 a2)
   let p32:=fun hu=>k210 p31 hu
   let p33:=fun hu=>k479 hu a4
   let p34:=nn (fun hu=>k79 p32 p33 hu)
   let p35:=fun hu=>k362 p34 hu
   let p36:=fun hu=>k135 p2 hu
   k564 p25 p28 p29 p35 p36
  have k566:c 5 = 0 → c 2 ≠ 2 → c 33 ≠ 1 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=fun hu=>k138 a0 hu
   let p2:=fun hu=>k132 a0 hu
   let p3:=fun hu=>k441 hu a4
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k519 hu a4
   let p6:=fun hu=>k256 hu p4
   let p7:=fun hu=>k456 p4 p5 hu p6
   let p8:=fun hu=>k108 hu p4
   let p9:=nn (fun hu=>k4 hu p8 a1)
   let p10:=fun hu=>k395 hu
   let p11:=fun hu=>k186 hu p4
   let p12:=fun hu=>k385 hu p10 p11
   let p13:=fun hu=>k379 p9 p12 p10 p6 hu
   let p14:=fun hu=>k561 hu p13 p1 a3 p5
   let p15:=nn (fun hu=>k10 p7 p14 hu)
   let p16:=fun hu=>k179 p15 hu
   let p17:=nn (fun hu=>k75 p1 hu p16)
   let p18:=fun hu=>k273 hu p17
   let p19:=nn (fun hu=>k563 hu p18 p13 p0 a3 a4)
   let p20:=fun hu=>k286 hu p19
   let p21:=nn (fun hu=>k39 p0 hu p20)
   let p22:=fun hu=>k145 hu p21
   let p23:=fun hu=>k247 hu p17
   let p24:=fun hu=>k242 hu p19
   let p25:=nn (fun hu=>k25 hu p23 p24)
   let p26:=fun hu=>k173 p15 hu
   let p27:=nn (fun hu=>k510 a0 hu p16 a2)
   let p28:=fun hu=>k210 p27 hu
   let p29:=fun hu=>k479 hu a4
   let p30:=nn (fun hu=>k79 p28 p29 hu)
   let p31:=fun hu=>k362 p30 hu
   let p32:=fun hu=>k135 a0 hu
   k564 p22 p25 p26 p31 p32
  have k567:c 55 ≠ 2 → c 8 ≠ 2 → c 40 ≠ 0 → c 32 ≠ 1 → c 12 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 0 → c 42 ≠ 1 → c 50 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k492 hu a2 a4 a3 a0 a5 a6 a1
   let p1:=nn (fun hu=>k79 hu a9 p0)
   let p2:=fun hu=>k360 p1 hu
   let p3:=fun hu=>k483 hu a2 a7 p2 a6 a8 a9
   let p4:=nn (fun hu=>k10 hu p3 a1)
   let p5:=nn (fun hu=>k485 p1 hu a7 a8)
   let p6:=fun hu=>k15 p5 hu
   k491 p4 p6 a4 a3 a0 a5 a6
  have k568:c 8 ≠ 2 → c 40 ≠ 0 → c 54 ≠ 1 → c 32 ≠ 1 → c 12 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 0 → c 42 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k395 hu
   let p1:=nn (fun hu=>k567 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p2:=fun hu=>k83 hu p1
   let p3:=fun hu=>k483 hu a1 a7 p2 a6 a8 a2
   let p4:=nn (fun hu=>k10 hu p3 a0)
   let p5:=fun hu=>k165 p4 hu
   let p6:=fun hu=>k484 hu a4 p5 a5
   let p7:=nn (fun hu=>k22 p0 hu p6)
   let p8:=fun hu=>k226 p7 hu
   let p9:=nn (fun hu=>k30 a6 p8 hu)
   let p10:=fun hu=>k396 hu
   let p11:=fun hu=>k362 hu p1
   let p12:=nn (fun hu=>k79 hu a2 p11)
   let p13:=nn (fun hu=>k485 p12 hu a7 a8)
   let p14:=fun hu=>k190 p13 hu
   let p15:=nn (fun hu=>k55 p10 p14 hu)
   k254 p9 p15
  have k569:c 16 = 0 → c 32 ≠ 1 → c 12 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 0 → c 52 ≠ 1 → c 42 ≠ 1 → c 50 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k568 hu p0 a8 a1 a2 a3 a4 a6 a7)
   let p2:=fun hu=>k246 a0 hu
   let p3:=nn (fun hu=>k75 p2 a5 hu)
   k179 p1 p3
  have k570:c 8 = 1 → c 16 = 2 → c 36 ≠ 0 → c 38 ≠ 2 → c 52 ≠ 1 → c 53 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=nn (fun hu=>k488 a1 p0 a2 a3 a4 hu)
   let p2:=fun hu=>k181 a0 hu
   let p3:=nn (fun hu=>k78 a5 p2 hu)
   k313 p1 p3
  have k571:c 8 = 2 → c 12 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k164 a0 hu
   let p2:=nn (fun hu=>k30 a3 hu p1)
   let p3:=fun hu=>k226 hu p2
   let p4:=nn (fun hu=>k22 p0 p3 hu)
   let p5:=fun hu=>k161 a0 hu
   let p6:=nn (fun hu=>k23 a4 hu p5)
   let p7:=fun hu=>k214 hu p6
   let p8:=nn (fun hu=>k20 hu p7 a1)
   let p9:=fun hu=>k222 p8 hu
   k484 p4 a1 p9 a2
  have k572:c 8 = 0 → c 8 ≠ 2 → c 6 ≠ 0 → c 12 ≠ 2 → c 20 ≠ 1 → c 18 ≠ 0 → c 5 ≠ 0 → c 33 = 2 → c 42 ≠ 1 → c 50 ≠ 2 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=nn (fun hu=>k568 a1 p0 a10 hu a3 a4 a5 a8 a9)
   let p2:=fun hu=>k148 hu p1
   let p3:=fun hu=>k396 hu
   let p4:=fun hu=>k395 hu
   let p5:=fun hu=>k165 a0 hu
   let p6:=fun hu=>k484 hu a3 p5 a4
   let p7:=nn (fun hu=>k22 p4 hu p6)
   let p8:=fun hu=>k226 p7 hu
   let p9:=nn (fun hu=>k30 a5 p8 hu)
   let p10:=fun hu=>k254 p9 hu
   let p11:=nn (fun hu=>k55 p3 hu p10)
   let p12:=fun hu=>k334 p11 hu
   let p13:=fun hu=>k114 hu p1
   let p14:=nn (fun hu=>k8 a2 p2 hu)
   let p15:=fun hu=>k152 p14 hu
   let p16:=nn (fun hu=>k404 a7 a6 hu p15)
   let p17:=fun hu=>k17 hu p16
   k506 p2 p12 p13 p15 a8 p17 a9 a10
  have k573:c 6 = 2 → c 54 = 2 → c 10 ≠ 1 → c 3 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=nn (fun hu=>k65 hu a4 p0)
   let p2:=fun hu=>k149 a0 hu
   let p3:=nn (fun hu=>k481 a1 a2 p2 a3 hu)
   k351 p1 p3
  have k574:c 26 = 0 → c 42 ≠ 1 → c 11 ≠ 2 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=fun hu=>k565 hu p0 a2 a3 a4
   let p2:=nn (fun hu=>k49 p0 p1 hu)
   let p3:=fun hu=>k106 hu p2
   let p4:=fun hu=>k566 hu p3 p1 a3 a4
   let p5:=fun hu=>k559 hu a4
   let p6:=nn (fun hu=>k7 p4 hu p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k133 p6 hu
   let p9:=fun hu=>k441 hu a4
   let p10:=nn (fun hu=>k63 hu p8 p9)
   let p11:=fun hu=>k300 hu p10
   let p12:=nn (fun hu=>k44 p11 a4 hu)
   let p13:=fun hu=>k283 hu p12
   let p14:=nn (fun hu=>k39 hu p7 p13)
   let p15:=fun hu=>k144 hu p14
   let p16:=fun hu=>k396 hu
   let p17:=fun hu=>k255 hu p10
   let p18:=fun hu=>k261 hu a0
   let p19:=fun hu=>k107 hu p10
   let p20:=nn (fun hu=>k4 p19 hu p3)
   let p21:=fun hu=>k99 p20 hu
   let p22:=nn (fun hu=>k32 p18 p21 hu)
   let p23:=fun hu=>k218 hu p22
   let p24:=fun hu=>k102 p20 hu
   let p25:=fun hu=>k519 hu a4
   let p26:=fun hu=>k277 hu p2
   let p27:=nn (fun hu=>k37 hu p25 p26)
   let p28:=fun hu=>k233 hu p27
   let p29:=fun hu=>k571 hu p23 p24 p17 p28
   let p30:=fun hu=>k479 hu a4
   let p31:=fun hu=>k572 hu p29 p15 p23 p24 p17 p4 p2 a1 a3 p30
   let p32:=nn (fun hu=>k10 p31 hu p29)
   let p33:=fun hu=>k163 p32 hu
   let p34:=nn (fun hu=>k30 p17 p33 hu)
   let p35:=fun hu=>k254 p34 hu
   let p36:=nn (fun hu=>k55 p16 hu p35)
   let p37:=fun hu=>k190 hu p36
   let p38:=fun hu=>k485 hu p37 a1 a3
   let p39:=nn (fun hu=>k79 p38 p30 hu)
   let p40:=fun hu=>k111 hu p32
   let p41:=fun hu=>k136 p6 hu
   let p42:=fun hu=>k573 hu p39 p37 p40 p41
   let p43:=nn (fun hu=>k8 p15 hu p42)
   let p44:=fun hu=>k148 p43 hu
   let p45:=fun hu=>k139 p6 hu
   let p46:=fun hu=>k569 hu p44 p23 p24 p17 p45 a1 a3 p30
   let p47:=fun hu=>k142 p43 hu
   let p48:=fun hu=>k284 p14 hu
   let p49:=fun hu=>k299 p12 hu
   let p50:=fun hu=>k278 p27 hu
   let p51:=fun hu=>k570 p32 hu p48 p49 p45 p50
   k25 p46 p47 p51
  have k575:c 42 = 2 → c 11 ≠ 2 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k519 hu a3
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k62 hu a0
   let p3:=fun hu=>k574 hu p2 a1 a2 a3
   let p4:=fun hu=>k294 hu a0
   let p5:=nn (fun hu=>k41 p3 hu p4)
   let p6:=fun hu=>k91 hu p5
   let p7:=nn (fun hu=>k3 p1 p6 hu)
   let p8:=fun hu=>k90 p7 hu
   let p9:=nn (fun hu=>k37 hu p0 p8)
   let p10:=fun hu=>k258 hu p9
   let p11:=fun hu=>k262 hu p5
   let p12:=nn (fun hu=>k32 p10 p11 hu)
   let p13:=fun hu=>k218 hu p12
   let p14:=fun hu=>k100 hu p12
   let p15:=fun hu=>k290 p5 hu
   let p16:=fun hu=>k566 hu p14 p15 a2 a3
   let p17:=fun hu=>k559 hu a3
   let p18:=nn (fun hu=>k7 p16 hu p17)
   let p19:=fun hu=>k133 p18 hu
   let p20:=fun hu=>k441 hu a3
   let p21:=nn (fun hu=>k63 hu p19 p20)
   let p22:=fun hu=>k107 hu p21
   let p23:=nn (fun hu=>k4 p22 hu p14)
   let p24:=fun hu=>k102 p23 hu
   let p25:=fun hu=>k255 hu p21
   let p26:=fun hu=>k233 hu p9
   let p27:=fun hu=>k571 hu p13 p24 p25 p26
   let p28:=fun hu=>k127 p18 hu
   let p29:=fun hu=>k300 hu p21
   let p30:=nn (fun hu=>k44 p29 a3 hu)
   let p31:=fun hu=>k283 hu p30
   let p32:=nn (fun hu=>k39 hu p28 p31)
   let p33:=fun hu=>k144 hu p32
   let p34:=fun hu=>k275 p9 hu
   let p35:=nn (fun hu=>k49 p34 p15 hu)
   let p36:=fun hu=>k479 hu a3
   let p37:=fun hu=>k572 hu p27 p33 p13 p24 p25 p16 p35 p2 a2 p36
   let p38:=nn (fun hu=>k10 p37 hu p27)
   let p39:=fun hu=>k396 hu
   let p40:=fun hu=>k163 p38 hu
   let p41:=nn (fun hu=>k30 p25 p40 hu)
   let p42:=fun hu=>k254 p41 hu
   let p43:=nn (fun hu=>k55 p39 hu p42)
   let p44:=fun hu=>k190 hu p43
   let p45:=fun hu=>k485 hu p44 p2 a2
   let p46:=nn (fun hu=>k79 p45 p36 hu)
   let p47:=fun hu=>k111 hu p38
   let p48:=fun hu=>k136 p18 hu
   let p49:=fun hu=>k573 hu p46 p44 p47 p48
   let p50:=nn (fun hu=>k8 p33 hu p49)
   let p51:=fun hu=>k148 p50 hu
   let p52:=fun hu=>k142 p50 hu
   let p53:=fun hu=>k284 p32 hu
   let p54:=fun hu=>k299 p30 hu
   let p55:=fun hu=>k139 p18 hu
   k489 p38 p2 p51 p52 p53 p54 p55 p25 p7 p36
  have k576:c 16 = 2 → c 36 ≠ 0 → c 38 ≠ 2 → c 8 = 1 → c 42 ≠ 2 → c 11 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k178 a3 hu
   let p1:=fun hu=>k248 a0 hu
   let p2:=nn (fun hu=>k75 hu p0 p1)
   let p3:=fun hu=>k207 hu p2
   let p4:=nn (fun hu=>k16 p3 hu a5)
   let p5:=fun hu=>k202 p4 hu
   let p6:=fun hu=>k363 hu
   let p7:=fun hu=>k169 a3 hu
   let p8:=nn (fun hu=>k488 a0 p7 a1 a2 p0 hu)
   let p9:=fun hu=>k95 hu p8
   let p10:=nn (fun hu=>k3 p6 hu p9)
   let p11:=fun hu=>k91 p10 hu
   k558 a4 a6 p5 p11
  have k577:c 43 = 0 → c 10 ≠ 1 → c 6 = 1 → c 8 = 1 → c 11 ≠ 2 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k479 hu a6
   let p1:=fun hu=>k142 a2 hu
   let p2:=fun hu=>k145 a2 hu
   let p3:=fun hu=>k300 hu a0
   let p4:=nn (fun hu=>k44 p3 a6 hu)
   let p5:=fun hu=>k283 hu p4
   let p6:=nn (fun hu=>k39 hu p2 p5)
   let p7:=fun hu=>k284 p6 hu
   let p8:=fun hu=>k299 p4 hu
   let p9:=fun hu=>k575 hu a4 a5 a6
   let p10:=fun hu=>k576 hu p7 p8 a3 p9 a4 a5
   let p11:=nn (fun hu=>k25 hu p1 p10)
   let p12:=fun hu=>k243 p11 hu
   let p13:=fun hu=>k172 a3 hu
   let p14:=nn (fun hu=>k59 p12 p13 hu)
   let p15:=fun hu=>k316 hu p14
   let p16:=fun hu=>k111 hu a3
   let p17:=fun hu=>k148 a2 hu
   let p18:=nn (fun hu=>k47 hu p17 p15)
   let p19:=fun hu=>k317 p18 hu
   let p20:=fun hu=>k481 hu a1 p15 p16 p19
   let p21:=nn (fun hu=>k79 hu p0 p20)
   let p22:=fun hu=>k210 hu p21
   let p23:=fun hu=>k255 hu a0
   let p24:=nn (fun hu=>k483 a3 p12 hu p19 p23 a5 p0)
   let p25:=fun hu=>k202 hu p24
   k16 p22 p25 a4
  have k578:c 5 = 0 → c 11 ≠ 2 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=fun hu=>k565 hu p0 a1 a2 a3
   let p2:=nn (fun hu=>k566 a0 hu p1 a2 a3)
   let p3:=nn (fun hu=>k49 p0 p1 hu)
   k106 p2 p3
  have k579:c 8 = 1 → c 11 ≠ 2 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k578 hu a1 a2 a3
   let p1:=fun hu=>k559 hu a3
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k136 p2 hu
   let p4:=fun hu=>k127 p2 hu
   let p5:=fun hu=>k133 p2 hu
   let p6:=fun hu=>k441 hu a3
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k300 hu p7
   let p9:=nn (fun hu=>k44 p8 a3 hu)
   let p10:=fun hu=>k283 hu p9
   let p11:=nn (fun hu=>k39 hu p4 p10)
   let p12:=fun hu=>k144 hu p11
   let p13:=fun hu=>k396 hu
   let p14:=fun hu=>k255 hu p7
   let p15:=fun hu=>k163 a0 hu
   let p16:=nn (fun hu=>k30 p14 p15 hu)
   let p17:=fun hu=>k254 p16 hu
   let p18:=nn (fun hu=>k55 p13 hu p17)
   let p19:=fun hu=>k190 hu p18
   let p20:=fun hu=>k577 p7 p19 hu a0 a1 a2 a3
   let p21:=nn (fun hu=>k8 p12 p20 hu)
   let p22:=fun hu=>k152 p21 hu
   let p23:=nn (fun hu=>k65 hu p3 p22)
   let p24:=fun hu=>k204 hu p23
   let p25:=nn (fun hu=>k16 p24 hu a1)
   let p26:=fun hu=>k479 hu a3
   let p27:=fun hu=>k111 hu a0
   let p28:=fun hu=>k573 p21 hu p19 p27 p3
   let p29:=nn (fun hu=>k79 hu p26 p28)
   let p30:=nn (fun hu=>k485 p29 p19 hu a2)
   k202 p25 p30
  have k580:c 42 ≠ 1 → c 11 ≠ 2 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k519 hu a3
   let p1:=fun hu=>k363 hu
   let p2:=fun hu=>k575 hu a1 a2 a3
   let p3:=nn (fun hu=>k558 p2 a2 a0 hu)
   let p4:=fun hu=>k91 hu p3
   let p5:=nn (fun hu=>k3 p1 p4 hu)
   let p6:=fun hu=>k90 p5 hu
   let p7:=nn (fun hu=>k37 hu p0 p6)
   let p8:=fun hu=>k258 hu p7
   let p9:=fun hu=>k262 hu p3
   let p10:=nn (fun hu=>k32 p8 p9 hu)
   let p11:=fun hu=>k218 hu p10
   let p12:=fun hu=>k578 hu a1 a2 a3
   let p13:=fun hu=>k559 hu a3
   let p14:=nn (fun hu=>k7 p12 hu p13)
   let p15:=fun hu=>k133 p14 hu
   let p16:=fun hu=>k441 hu a3
   let p17:=nn (fun hu=>k63 hu p15 p16)
   let p18:=fun hu=>k107 hu p17
   let p19:=fun hu=>k100 hu p10
   let p20:=nn (fun hu=>k4 p18 hu p19)
   let p21:=fun hu=>k102 p20 hu
   let p22:=fun hu=>k255 hu p17
   let p23:=fun hu=>k233 hu p7
   let p24:=fun hu=>k571 hu p11 p21 p22 p23
   let p25:=fun hu=>k127 p14 hu
   let p26:=fun hu=>k300 hu p17
   let p27:=nn (fun hu=>k44 p26 a3 hu)
   let p28:=fun hu=>k283 hu p27
   let p29:=nn (fun hu=>k39 hu p25 p28)
   let p30:=fun hu=>k144 hu p29
   let p31:=fun hu=>k275 p7 hu
   let p32:=fun hu=>k130 p14 hu
   let p33:=nn (fun hu=>k49 p31 p32 hu)
   let p34:=fun hu=>k479 hu a3
   let p35:=fun hu=>k572 hu p24 p30 p11 p21 p22 p12 p33 a0 a2 p34
   let p36:=fun hu=>k579 hu a1 a2 a3
   k10 p35 p36 p24
  have k581:c 11 ≠ 2 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k579 hu a0 a1 a2
   let p1:=nn (fun hu=>k580 hu a0 a1 a2)
   let p2:=fun hu=>k202 hu p1
   let p3:=nn (fun hu=>k16 hu p2 a0)
   let p4:=fun hu=>k207 p3 hu
   let p5:=fun hu=>k578 hu a0 a1 a2
   let p6:=fun hu=>k559 hu a2
   let p7:=nn (fun hu=>k7 p5 hu p6)
   let p8:=fun hu=>k139 p7 hu
   let p9:=nn (fun hu=>k75 p4 p8 hu)
   let p10:=fun hu=>k179 hu p9
   let p11:=nn (fun hu=>k10 hu p0 p10)
   let p12:=fun hu=>k210 p3 hu
   let p13:=fun hu=>k479 hu a2
   let p14:=nn (fun hu=>k79 p12 p13 hu)
   let p15:=fun hu=>k197 hu p14
   let p16:=fun hu=>k519 hu a2
   let p17:=fun hu=>k198 p3 hu
   let p18:=fun hu=>k130 p7 hu
   let p19:=nn (fun hu=>k49 p17 p18 hu)
   let p20:=fun hu=>k277 hu p19
   let p21:=nn (fun hu=>k37 hu p16 p20)
   let p22:=fun hu=>k258 hu p21
   let p23:=fun hu=>k133 p7 hu
   let p24:=fun hu=>k441 hu a2
   let p25:=nn (fun hu=>k63 hu p23 p24)
   let p26:=fun hu=>k107 hu p25
   let p27:=fun hu=>k106 hu p19
   let p28:=nn (fun hu=>k4 p26 hu p27)
   let p29:=fun hu=>k99 p28 hu
   let p30:=nn (fun hu=>k32 p22 p29 hu)
   let p31:=fun hu=>k218 hu p30
   let p32:=fun hu=>k127 p7 hu
   let p33:=fun hu=>k300 hu p25
   let p34:=nn (fun hu=>k44 p33 a2 hu)
   let p35:=fun hu=>k283 hu p34
   let p36:=nn (fun hu=>k39 hu p32 p35)
   let p37:=fun hu=>k144 hu p36
   let p38:=fun hu=>k204 p3 hu
   let p39:=fun hu=>k136 p7 hu
   let p40:=nn (fun hu=>k65 p38 p39 hu)
   let p41:=fun hu=>k152 hu p40
   let p42:=nn (fun hu=>k8 p37 hu p41)
   let p43:=fun hu=>k148 p42 hu
   let p44:=fun hu=>k353 p40 hu
   let p45:=fun hu=>k102 p28 hu
   let p46:=fun hu=>k255 hu p25
   k491 p11 p15 p31 p43 p44 p45 p46
  have k582:c 8 = 0 → c 18 ≠ 1 → c 11 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k206 a2 hu
   let p1:=fun hu=>k200 a2 hu
   let p2:=fun hu=>k519 hu a3
   let p3:=nn (fun hu=>k535 a0 a1 hu p0 p1 p2)
   let p4:=fun hu=>k129 hu p3
   let p5:=fun hu=>k177 a0 hu
   let p6:=fun hu=>k209 a2 hu
   let p7:=nn (fun hu=>k75 p5 hu p6)
   let p8:=fun hu=>k139 hu p7
   let p9:=fun hu=>k559 hu a3
   k7 p4 p8 p9
  have k583:c 44 ≠ 1 → c 8 ≠ 1 → c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k396 hu
   let p1:=fun hu=>k479 hu a3
   let p2:=nn (fun hu=>k581 hu a2 a3)
   let p3:=fun hu=>k212 p2 hu
   let p4:=nn (fun hu=>k79 hu p1 p3)
   let p5:=fun hu=>k195 hu p4
   let p6:=fun hu=>k364 hu
   let p7:=fun hu=>k203 p2 hu
   let p8:=fun hu=>k18 hu p2
   let p9:=fun hu=>k527 hu p7 p8 p1
   let p10:=nn (fun hu=>k64 p9 a0 hu)
   let p11:=fun hu=>k157 hu p10
   let p12:=nn (fun hu=>k9 p6 hu p11)
   let p13:=fun hu=>k153 p12 hu
   let p14:=nn (fun hu=>k14 p5 p13 hu)
   let p15:=fun hu=>k191 p14 hu
   let p16:=nn (fun hu=>k55 p0 hu p15)
   let p17:=fun hu=>k253 hu p16
   let p18:=fun hu=>k582 hu p17 p2 a3
   let p19:=nn (fun hu=>k10 p18 a1 hu)
   let p20:=fun hu=>k164 p19 hu
   let p21:=nn (fun hu=>k30 hu p17 p20)
   let p22:=fun hu=>k255 p21 hu
   let p23:=fun hu=>k441 hu a3
   let p24:=nn (fun hu=>k63 p22 hu p23)
   let p25:=fun hu=>k133 hu p24
   let p26:=fun hu=>k559 hu a3
   let p27:=nn (fun hu=>k7 hu p25 p26)
   let p28:=fun hu=>k138 p27 hu
   let p29:=fun hu=>k182 p19 hu
   let p30:=fun hu=>k176 p19 hu
   let p31:=fun hu=>k409 hu p30 p13
   let p32:=fun hu=>k194 p14 hu
   let p33:=nn (fun hu=>k69 p31 hu p32)
   let p34:=fun hu=>k117 hu p33
   let p35:=fun hu=>k112 hu p19
   let p36:=nn (fun hu=>k5 hu p34 p35)
   let p37:=fun hu=>k113 p36 hu
   let p38:=fun hu=>k360 p4 hu
   let p39:=fun hu=>k537 hu p34 p32 p38
   let p40:=nn (fun hu=>k47 p37 hu p39)
   let p41:=fun hu=>k148 hu p40
   let p42:=fun hu=>k173 p19 hu
   let p43:=fun hu=>k462 hu p41 p42 p37
   let p44:=fun hu=>k325 hu p10
   let p45:=fun hu=>k415 hu p44 a0
   let p46:=fun hu=>k375 hu
   let p47:=nn (fun hu=>k74 hu p45 p46)
   let p48:=fun hu=>k303 hu p47
   let p49:=nn (fun hu=>k44 p48 a3 hu)
   let p50:=fun hu=>k283 hu p49
   let p51:=fun hu=>k548 hu a2 p29 p41 p43 p50 a3
   let p52:=fun hu=>k209 p2 hu
   k75 p28 p51 p52
  have k584:c 26 = 1 → c 33 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=nn (fun hu=>k49 hu p0 a1)
   let p2:=fun hu=>k275 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k91 hu a0
   let p5:=nn (fun hu=>k3 p3 p4 hu)
   let p6:=fun hu=>k90 p5 hu
   k37 p2 a2 p6
  have k585:c 50 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k581 hu a0 a1)
   let p1:=fun hu=>k203 p0 hu
   let p2:=fun hu=>k200 p0 hu
   let p3:=fun hu=>k519 hu a1
   let p4:=fun hu=>k584 hu p2 p3
   let p5:=nn (fun hu=>k558 p1 a0 hu p4)
   let p6:=fun hu=>k343 p5 hu
   let p7:=nn (fun hu=>k583 p6 hu a0 a1)
   let p8:=fun hu=>k178 p7 hu
   let p9:=fun hu=>k209 p0 hu
   let p10:=nn (fun hu=>k75 hu p8 p9)
   let p11:=fun hu=>k246 hu p10
   let p12:=fun hu=>k138 hu p10
   let p13:=fun hu=>k559 hu a1
   let p14:=nn (fun hu=>k7 p12 hu p13)
   let p15:=fun hu=>k127 p14 hu
   let p16:=fun hu=>k18 hu p0
   let p17:=fun hu=>k479 hu a1
   let p18:=fun hu=>k527 hu p1 p16 p17
   let p19:=nn (fun hu=>k64 p18 p6 hu)
   let p20:=fun hu=>k325 hu p19
   let p21:=fun hu=>k415 hu p20 p6
   let p22:=fun hu=>k375 hu
   let p23:=nn (fun hu=>k74 hu p21 p22)
   let p24:=fun hu=>k303 hu p23
   let p25:=nn (fun hu=>k44 p24 a1 hu)
   let p26:=fun hu=>k283 hu p25
   let p27:=nn (fun hu=>k39 hu p15 p26)
   let p28:=fun hu=>k144 hu p27
   let p29:=fun hu=>k172 p7 hu
   let p30:=fun hu=>k111 hu p7
   let p31:=fun hu=>k212 p0 hu
   let p32:=nn (fun hu=>k79 hu p17 p31)
   let p33:=fun hu=>k195 hu p32
   let p34:=fun hu=>k364 hu
   let p35:=fun hu=>k157 hu p19
   let p36:=nn (fun hu=>k9 p34 hu p35)
   let p37:=fun hu=>k153 p36 hu
   let p38:=nn (fun hu=>k14 p33 p37 hu)
   let p39:=fun hu=>k194 p38 hu
   let p40:=fun hu=>k360 p32 hu
   let p41:=fun hu=>k537 hu p30 p39 p40
   let p42:=fun hu=>k420 hu p11 p29 p41
   let p43:=nn (fun hu=>k8 p28 p42 hu)
   let p44:=fun hu=>k143 p43 hu
   let p45:=nn (fun hu=>k25 p11 hu p44)
   let p46:=fun hu=>k130 p14 hu
   let p47:=nn (fun hu=>k49 hu p46 p2)
   let p48:=fun hu=>k275 hu p47
   let p49:=nn (fun hu=>k37 p48 p3 hu)
   let p50:=fun hu=>k280 p49 hu
   let p51:=fun hu=>k425 hu a1 p6
   let p52:=nn (fun hu=>k467 p50 p7 p3 hu p51 p6)
   let p53:=fun hu=>k36 hu p52
   let p54:=fun hu=>k407 hu p1 p4
   let p55:=nn (fun hu=>k72 hu p54 a0)
   let p56:=fun hu=>k339 hu p55
   k408 p45 p53 p56 p51 p9
  have k586:c 33 = 0 → c 44 ≠ 1 → c 11 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 hu a0
   let p1:=fun hu=>k534 a0 hu a3
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k139 p2 hu
   let p4:=fun hu=>k209 a2 hu
   let p5:=nn (fun hu=>k75 hu p3 p4)
   let p6:=fun hu=>k246 hu p5
   let p7:=nn (fun hu=>k585 hu a3)
   let p8:=fun hu=>k73 hu p7
   let p9:=fun hu=>k425 hu a3 a1
   let p10:=fun hu=>k448 hu p8 p9 a1
   let p11:=fun hu=>k341 hu p7
   let p12:=nn (fun hu=>k60 p10 hu p11)
   let p13:=fun hu=>k270 hu p12
   let p14:=fun hu=>k408 hu p13 p10 p9 p4
   let p15:=nn (fun hu=>k25 p6 p14 hu)
   let p16:=fun hu=>k519 hu a3
   let p17:=fun hu=>k275 hu a0
   let p18:=nn (fun hu=>k37 p17 p16 hu)
   let p19:=fun hu=>k280 p18 hu
   let p20:=fun hu=>k206 a2 hu
   let p21:=nn (fun hu=>k445 p15 hu p4 p1 p16 a3 p19 a1 p20)
   let p22:=fun hu=>k177 hu p5
   let p23:=fun hu=>k133 p2 hu
   let p24:=fun hu=>k441 hu a3
   let p25:=nn (fun hu=>k63 hu p23 p24)
   let p26:=fun hu=>k255 hu p25
   let p27:=fun hu=>k396 hu
   let p28:=fun hu=>k479 hu a3
   let p29:=fun hu=>k212 a2 hu
   let p30:=nn (fun hu=>k79 hu p28 p29)
   let p31:=fun hu=>k195 hu p30
   let p32:=fun hu=>k364 hu
   let p33:=fun hu=>k203 a2 hu
   let p34:=fun hu=>k18 hu a2
   let p35:=fun hu=>k527 hu p33 p34 p28
   let p36:=nn (fun hu=>k64 p35 a1 hu)
   let p37:=fun hu=>k157 hu p36
   let p38:=nn (fun hu=>k9 p32 hu p37)
   let p39:=fun hu=>k153 p38 hu
   let p40:=nn (fun hu=>k14 p31 p39 hu)
   let p41:=fun hu=>k191 p40 hu
   let p42:=nn (fun hu=>k55 p27 hu p41)
   let p43:=fun hu=>k253 hu p42
   let p44:=nn (fun hu=>k30 p26 p43 hu)
   let p45:=fun hu=>k164 hu p44
   let p46:=nn (fun hu=>k10 p22 hu p45)
   let p47:=fun hu=>k172 p46 hu
   let p48:=nn (fun hu=>k420 p21 p6 p47 hu)
   let p49:=fun hu=>k111 hu p46
   let p50:=fun hu=>k194 p40 hu
   let p51:=fun hu=>k360 p30 hu
   k537 p48 p49 p50 p51
  have k587:c 44 ≠ 1 → c 11 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k585 hu a2)
   let p1:=fun hu=>k73 hu p0
   let p2:=fun hu=>k425 hu a2 a0
   let p3:=fun hu=>k448 hu p1 p2 a0
   let p4:=fun hu=>k341 hu p0
   let p5:=nn (fun hu=>k60 p3 hu p4)
   let p6:=fun hu=>k270 hu p5
   let p7:=fun hu=>k209 a1 hu
   let p8:=fun hu=>k408 hu p6 p3 p2 p7
   let p9:=fun hu=>k586 hu a0 a1 a2
   let p10:=fun hu=>k200 a1 hu
   let p11:=nn (fun hu=>k49 p9 hu p10)
   let p12:=fun hu=>k130 hu p11
   let p13:=fun hu=>k559 hu a2
   let p14:=nn (fun hu=>k7 hu p12 p13)
   let p15:=fun hu=>k135 p14 hu
   let p16:=fun hu=>k206 a1 hu
   let p17:=nn (fun hu=>k65 p15 hu p16)
   let p18:=fun hu=>k151 hu p17
   let p19:=fun hu=>k519 hu a2
   let p20:=fun hu=>k364 hu
   let p21:=fun hu=>k203 a1 hu
   let p22:=fun hu=>k18 hu a1
   let p23:=fun hu=>k479 hu a2
   let p24:=fun hu=>k527 hu p21 p22 p23
   let p25:=nn (fun hu=>k64 p24 a0 hu)
   let p26:=fun hu=>k157 hu p25
   let p27:=nn (fun hu=>k9 p20 hu p26)
   let p28:=fun hu=>k153 p27 hu
   let p29:=fun hu=>k212 a1 hu
   let p30:=nn (fun hu=>k79 hu p23 p29)
   let p31:=fun hu=>k195 hu p30
   let p32:=nn (fun hu=>k14 p31 p28 hu)
   let p33:=fun hu=>k194 p32 hu
   let p34:=fun hu=>k400 p14 p7 hu p28 p33
   let p35:=fun hu=>k445 hu p18 p7 p13 p19 a2 p34 a0 p16
   let p36:=nn (fun hu=>k25 hu p8 p35)
   let p37:=fun hu=>k138 p14 hu
   let p38:=nn (fun hu=>k75 p37 hu p7)
   let p39:=fun hu=>k441 hu a2
   let p40:=nn (fun hu=>k465 p38 p9 p13 hu p39)
   let p41:=fun hu=>k173 p40 hu
   let p42:=nn (fun hu=>k462 p36 p18 p41 hu)
   let p43:=fun hu=>k113 hu p42
   let p44:=fun hu=>k176 p40 hu
   let p45:=fun hu=>k409 hu p44 p28
   let p46:=nn (fun hu=>k69 p45 hu p33)
   let p47:=fun hu=>k117 hu p46
   let p48:=fun hu=>k112 hu p40
   k5 p43 p47 p48
  have k588:c 33 ≠ 0 → c 11 = 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k200 a1 hu
   let p1:=nn (fun hu=>k49 a0 hu p0)
   let p2:=fun hu=>k130 hu p1
   let p3:=fun hu=>k559 hu a2
   let p4:=nn (fun hu=>k7 hu p2 p3)
   let p5:=fun hu=>k126 p4 hu
   let p6:=fun hu=>k18 hu a1
   let p7:=fun hu=>k132 p4 hu
   let p8:=fun hu=>k441 hu a2
   let p9:=nn (fun hu=>k63 p7 hu p8)
   let p10:=fun hu=>k519 hu a2
   let p11:=fun hu=>k256 hu p9
   let p12:=fun hu=>k456 p9 p10 hu p11
   let p13:=fun hu=>k135 p4 hu
   let p14:=fun hu=>k206 a1 hu
   let p15:=nn (fun hu=>k65 p13 hu p14)
   let p16:=fun hu=>k151 hu p15
   let p17:=fun hu=>k364 hu
   let p18:=nn (fun hu=>k587 hu a1 a2)
   let p19:=fun hu=>k156 hu p18
   let p20:=nn (fun hu=>k9 p17 p19 hu)
   let p21:=fun hu=>k154 p20 hu
   let p22:=fun hu=>k19 hu a1
   let p23:=fun hu=>k479 hu a2
   let p24:=nn (fun hu=>k551 p6 hu p12 p16 p21 p22 p14 p23)
   let p25:=fun hu=>k147 hu p24
   let p26:=nn (fun hu=>k8 p25 p16 hu)
   let p27:=fun hu=>k146 p26 hu
   let p28:=nn (fun hu=>k39 p5 hu p27)
   let p29:=fun hu=>k138 p4 hu
   let p30:=fun hu=>k209 a1 hu
   let p31:=nn (fun hu=>k75 p29 hu p30)
   let p32:=nn (fun hu=>k465 p31 a0 p3 hu p8)
   let p33:=fun hu=>k173 p32 hu
   let p34:=nn (fun hu=>k550 p24 p33 p16 hu)
   let p35:=fun hu=>k240 p34 hu
   let p36:=fun hu=>k324 hu p18
   let p37:=nn (fun hu=>k585 hu a2)
   let p38:=fun hu=>k328 hu p37
   let p39:=nn (fun hu=>k53 hu p36 p38)
   let p40:=fun hu=>k320 p39 hu
   let p41:=fun hu=>k341 hu p37
   let p42:=fun hu=>k273 hu p31
   let p43:=fun hu=>k520 hu p40 p41 p42
   let p44:=nn (fun hu=>k54 p35 hu p43)
   k285 p28 p44
  have k589:c 11 = 2 → c 29 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k18 hu a0
   let p1:=nn (fun hu=>k588 hu a0 a1)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k559 hu a1
   let p4:=nn (fun hu=>k7 p2 hu p3)
   let p5:=fun hu=>k139 p4 hu
   let p6:=fun hu=>k209 a0 hu
   let p7:=nn (fun hu=>k75 hu p5 p6)
   let p8:=fun hu=>k177 hu p7
   let p9:=fun hu=>k133 p4 hu
   let p10:=fun hu=>k441 hu a1
   let p11:=nn (fun hu=>k63 hu p9 p10)
   let p12:=fun hu=>k255 hu p11
   let p13:=fun hu=>k396 hu
   let p14:=fun hu=>k479 hu a1
   let p15:=fun hu=>k212 a0 hu
   let p16:=nn (fun hu=>k79 hu p14 p15)
   let p17:=fun hu=>k195 hu p16
   let p18:=fun hu=>k364 hu
   let p19:=nn (fun hu=>k587 hu a0 a1)
   let p20:=fun hu=>k156 hu p19
   let p21:=nn (fun hu=>k9 p18 p20 hu)
   let p22:=fun hu=>k154 p21 hu
   let p23:=nn (fun hu=>k14 p17 hu p22)
   let p24:=fun hu=>k190 p23 hu
   let p25:=nn (fun hu=>k55 p13 p24 hu)
   let p26:=fun hu=>k254 hu p25
   let p27:=nn (fun hu=>k30 p12 hu p26)
   let p28:=fun hu=>k163 hu p27
   let p29:=nn (fun hu=>k10 p8 p28 hu)
   let p30:=fun hu=>k112 hu p29
   let p31:=fun hu=>k127 p4 hu
   let p32:=fun hu=>k300 hu p11
   let p33:=nn (fun hu=>k44 p32 a1 hu)
   let p34:=fun hu=>k283 hu p33
   let p35:=nn (fun hu=>k39 hu p31 p34)
   let p36:=fun hu=>k284 p35 hu
   let p37:=nn (fun hu=>k521 p19 hu p36 p1 p34 a1)
   let p38:=nn (fun hu=>k528 p37 p36 hu p6)
   let p39:=fun hu=>k142 hu p38
   let p40:=fun hu=>k206 a0 hu
   let p41:=nn (fun hu=>k547 p0 hu p30 p39 p22 p40 p14)
   let p42:=fun hu=>k173 p29 hu
   let p43:=fun hu=>k246 hu p7
   k550 p41 p42 p39 p43
  have k590:c 8 = 2 → c 10 ≠ 2 → c 45 ≠ 2 → c 6 ≠ 1 → c 16 ≠ 0 → c 11 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k112 hu a0
   let p1:=nn (fun hu=>k547 a5 hu p0 a3 a1 a2 a6)
   let p2:=fun hu=>k173 a0 hu
   k550 p1 p2 a3 a4
  have k591:c 6 ≠ 1 → c 52 = 0 → c 33 = 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k479 hu a3
   let p1:=fun hu=>k177 hu a1
   let p2:=fun hu=>k364 hu
   let p3:=fun hu=>k272 hu a1
   let p4:=fun hu=>k129 hu a2
   let p5:=fun hu=>k534 a2 hu a3
   let p6:=nn (fun hu=>k7 p4 hu p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k133 p6 hu
   let p9:=fun hu=>k441 hu a3
   let p10:=nn (fun hu=>k63 hu p8 p9)
   let p11:=fun hu=>k300 hu p10
   let p12:=nn (fun hu=>k44 p11 a3 hu)
   let p13:=fun hu=>k283 hu p12
   let p14:=nn (fun hu=>k39 hu p7 p13)
   let p15:=fun hu=>k284 p14 hu
   let p16:=fun hu=>k246 hu a1
   let p17:=fun hu=>k144 hu p14
   let p18:=nn (fun hu=>k8 p17 a0 hu)
   let p19:=fun hu=>k143 p18 hu
   let p20:=nn (fun hu=>k25 p16 hu p19)
   let p21:=fun hu=>k241 p20 hu
   let p22:=nn (fun hu=>k54 p15 p21 hu)
   let p23:=fun hu=>k265 hu p22
   let p24:=nn (fun hu=>k35 p3 hu p23)
   let p25:=fun hu=>k270 p24 hu
   let p26:=nn (fun hu=>k585 hu a3)
   let p27:=fun hu=>k341 hu p26
   let p28:=nn (fun hu=>k60 hu p25 p27)
   let p29:=fun hu=>k73 hu p26
   let p30:=fun hu=>k299 p12 hu
   let p31:=nn (fun hu=>k448 p28 p29 p30 hu)
   let p32:=fun hu=>k156 hu p31
   let p33:=nn (fun hu=>k9 p2 p32 hu)
   let p34:=fun hu=>k154 p33 hu
   let p35:=fun hu=>k152 p18 hu
   let p36:=fun hu=>k198 hu a2
   let p37:=fun hu=>k590 hu p34 p35 a0 p16 p36 p0
   let p38:=nn (fun hu=>k10 p1 hu p37)
   let p39:=fun hu=>k175 p38 hu
   let p40:=fun hu=>k111 hu p38
   let p41:=fun hu=>k505 hu a0 p39 p40 p35 p36
   let p42:=nn (fun hu=>k79 hu p0 p41)
   let p43:=fun hu=>k195 hu p42
   let p44:=nn (fun hu=>k14 p43 hu p34)
   let p45:=fun hu=>k396 hu
   let p46:=fun hu=>k255 hu p10
   let p47:=fun hu=>k163 p38 hu
   let p48:=nn (fun hu=>k30 p46 p47 hu)
   let p49:=fun hu=>k254 p48 hu
   let p50:=nn (fun hu=>k55 p45 hu p49)
   k190 p44 p50
  have k592:c 52 = 0 → c 33 = 0 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k591 hu a0 a1 a2)
   let p1:=fun hu=>k246 hu a0
   let p2:=fun hu=>k177 hu a0
   let p3:=fun hu=>k129 hu a1
   let p4:=fun hu=>k534 a1 hu a2
   let p5:=nn (fun hu=>k7 p3 hu p4)
   let p6:=fun hu=>k133 p5 hu
   let p7:=fun hu=>k441 hu a2
   let p8:=nn (fun hu=>k63 hu p6 p7)
   let p9:=fun hu=>k255 hu p8
   let p10:=fun hu=>k396 hu
   let p11:=fun hu=>k479 hu a2
   let p12:=fun hu=>k289 hu a1
   let p13:=fun hu=>k50 a1 hu
   let p14:=fun hu=>k519 hu a2
   let p15:=fun hu=>k584 hu p13 p14
   let p16:=nn (fun hu=>k41 p12 p15 hu)
   let p17:=fun hu=>k294 p16 hu
   let p18:=fun hu=>k198 hu a1
   let p19:=fun hu=>k527 hu p17 p18 p11
   let p20:=fun hu=>k127 p5 hu
   let p21:=fun hu=>k300 hu p8
   let p22:=nn (fun hu=>k44 p21 a2 hu)
   let p23:=fun hu=>k283 hu p22
   let p24:=nn (fun hu=>k39 hu p20 p23)
   let p25:=fun hu=>k284 p24 hu
   let p26:=fun hu=>k142 p0 hu
   let p27:=fun hu=>k76 a0 hu
   let p28:=fun hu=>k528 hu p25 p26 p27
   let p29:=fun hu=>k521 hu p28 p25 a1 p23 a2
   let p30:=nn (fun hu=>k64 p19 p29 hu)
   let p31:=fun hu=>k350 p30 hu
   let p32:=nn (fun hu=>k79 hu p11 p31)
   let p33:=fun hu=>k195 hu p32
   let p34:=fun hu=>k364 hu
   let p35:=fun hu=>k157 hu p30
   let p36:=nn (fun hu=>k9 p34 hu p35)
   let p37:=fun hu=>k153 p36 hu
   let p38:=nn (fun hu=>k14 p33 p37 hu)
   let p39:=fun hu=>k191 p38 hu
   let p40:=nn (fun hu=>k55 p10 hu p39)
   let p41:=fun hu=>k253 hu p40
   let p42:=nn (fun hu=>k30 p9 p41 hu)
   let p43:=fun hu=>k164 hu p42
   let p44:=nn (fun hu=>k10 p2 hu p43)
   let p45:=fun hu=>k172 p44 hu
   let p46:=nn (fun hu=>k420 p0 p1 p45 hu)
   let p47:=fun hu=>k111 hu p44
   let p48:=fun hu=>k194 p38 hu
   let p49:=fun hu=>k360 p32 hu
   k537 p46 p47 p48 p49
  have k593:c 10 = 2 → c 22 ≠ 2 → c 8 ≠ 2 → c 38 ≠ 2 → c 53 ≠ 2 → c 19 ≠ 2 → c 14 ≠ 2 → c 43 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k154 hu a0
   let p2:=nn (fun hu=>k9 p0 hu p1)
   let p3:=fun hu=>k156 p2 hu
   let p4:=fun hu=>k467 a4 hu a8 a1 a3 p3
   let p5:=nn (fun hu=>k10 hu p4 a2)
   let p6:=fun hu=>k159 p5 hu
   let p7:=nn (fun hu=>k23 p6 hu a6)
   let p8:=fun hu=>k214 hu p7
   let p9:=fun hu=>k165 p5 hu
   let p10:=fun hu=>k396 hu
   let p11:=fun hu=>k191 a0 hu
   let p12:=nn (fun hu=>k55 p10 hu p11)
   let p13:=fun hu=>k381 hu p12 a2
   let p14:=nn (fun hu=>k34 p9 p13 hu)
   let p15:=fun hu=>k224 hu p14
   let p16:=nn (fun hu=>k20 hu p8 p15)
   let p17:=fun hu=>k15 hu a0
   let p18:=fun hu=>k194 a0 hu
   let p19:=fun hu=>k401 hu a2 p17 p18
   let p20:=nn (fun hu=>k438 p5 hu a6 a7 p9 p19)
   let p21:=fun hu=>k99 p20 hu
   let p22:=nn (fun hu=>k32 hu p21 a5)
   k216 p16 p22
  have k594:c 7 = 1 → c 10 ≠ 2 → c 44 ≠ 0 → c 54 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k14 hu p0 a1)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k156 a0 hu
   let p4:=nn (fun hu=>k64 a2 p3 hu)
   let p5:=fun hu=>k350 p4 hu
   k79 p2 a3 p5
  have k595:c 33 = 0 → c 29 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k129 hu a0
   let p1:=fun hu=>k534 a0 hu a1
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=fun hu=>k133 p2 hu
   let p5:=fun hu=>k441 hu a1
   let p6:=nn (fun hu=>k63 hu p4 p5)
   let p7:=fun hu=>k300 hu p6
   let p8:=nn (fun hu=>k44 p7 a1 hu)
   let p9:=fun hu=>k283 hu p8
   let p10:=nn (fun hu=>k39 hu p3 p9)
   let p11:=fun hu=>k144 hu p10
   let p12:=fun hu=>k396 hu
   let p13:=fun hu=>k255 hu p6
   let p14:=fun hu=>k289 hu a0
   let p15:=fun hu=>k50 a0 hu
   let p16:=fun hu=>k519 hu a1
   let p17:=fun hu=>k584 hu p15 p16
   let p18:=nn (fun hu=>k41 p14 p17 hu)
   let p19:=fun hu=>k294 p18 hu
   let p20:=fun hu=>k198 hu a0
   let p21:=fun hu=>k479 hu a1
   let p22:=fun hu=>k527 hu p19 p20 p21
   let p23:=fun hu=>k364 hu
   let p24:=fun hu=>k592 hu a0 a1
   let p25:=fun hu=>k139 p2 hu
   let p26:=nn (fun hu=>k75 p24 p25 hu)
   let p27:=fun hu=>k274 hu p26
   let p28:=fun hu=>k179 hu p26
   let p29:=fun hu=>k299 p8 hu
   let p30:=fun hu=>k275 hu a0
   let p31:=nn (fun hu=>k37 p30 p16 hu)
   let p32:=fun hu=>k280 p31 hu
   let p33:=fun hu=>k260 hu p31
   let p34:=fun hu=>k235 hu p31
   let p35:=fun hu=>k593 hu p27 p28 p29 p32 p33 p34 p4 p16
   let p36:=fun hu=>k594 hu p35 p22 p21
   let p37:=nn (fun hu=>k9 p23 p36 hu)
   let p38:=fun hu=>k157 p37 hu
   let p39:=nn (fun hu=>k64 p22 hu p38)
   let p40:=fun hu=>k284 p10 hu
   let p41:=nn (fun hu=>k521 p39 hu p40 a0 p9 a1)
   let p42:=fun hu=>k267 p41 hu
   let p43:=fun hu=>k270 p41 hu
   let p44:=nn (fun hu=>k585 hu a1)
   let p45:=fun hu=>k341 hu p44
   let p46:=nn (fun hu=>k60 hu p43 p45)
   let p47:=fun hu=>k308 hu p46
   let p48:=fun hu=>k363 hu
   let p49:=fun hu=>k90 hu p31
   let p50:=nn (fun hu=>k3 p48 hu p49)
   let p51:=fun hu=>k94 p50 hu
   let p52:=nn (fun hu=>k45 p47 p51 hu)
   let p53:=fun hu=>k307 p52 hu
   let p54:=nn (fun hu=>k57 hu p42 p53)
   let p55:=fun hu=>k168 hu p54
   let p56:=nn (fun hu=>k10 p55 hu p28)
   let p57:=fun hu=>k163 p56 hu
   let p58:=nn (fun hu=>k30 p13 p57 hu)
   let p59:=fun hu=>k254 p58 hu
   let p60:=nn (fun hu=>k55 p12 hu p59)
   let p61:=fun hu=>k190 hu p60
   let p62:=nn (fun hu=>k14 hu p61 p35)
   let p63:=fun hu=>k195 p62 hu
   let p64:=nn (fun hu=>k79 p63 p21 hu)
   let p65:=fun hu=>k111 hu p56
   let p66:=fun hu=>k136 p2 hu
   let p67:=fun hu=>k573 hu p64 p61 p65 p66
   let p68:=nn (fun hu=>k8 p11 hu p67)
   let p69:=fun hu=>k148 p68 hu
   let p70:=fun hu=>k142 p68 hu
   let p71:=fun hu=>k248 hu p26
   let p72:=nn (fun hu=>k25 hu p70 p71)
   let p73:=fun hu=>k243 p72 hu
   let p74:=fun hu=>k172 p56 hu
   let p75:=nn (fun hu=>k59 p73 p74 hu)
   let p76:=fun hu=>k316 hu p75
   let p77:=nn (fun hu=>k47 hu p69 p76)
   let p78:=nn (fun hu=>k481 p64 p61 p76 p65 hu)
   k317 p77 p78
  have k596:c 42 = 0 → c 29 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k292 hu a0
   let p1:=fun hu=>k363 hu
   let p2:=nn (fun hu=>k585 hu a1)
   let p3:=fun hu=>k97 hu p2
   let p4:=nn (fun hu=>k3 p1 hu p3)
   let p5:=fun hu=>k91 p4 hu
   let p6:=fun hu=>k595 hu a1
   let p7:=fun hu=>k201 hu a0
   let p8:=fun hu=>k589 hu a1
   let p9:=nn (fun hu=>k16 p7 hu p8)
   let p10:=fun hu=>k199 p9 hu
   let p11:=nn (fun hu=>k49 p6 p10 hu)
   let p12:=fun hu=>k291 hu p11
   k41 p0 p5 p12
  have k597:c 8 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k596 hu a1
   let p1:=nn (fun hu=>k585 hu a1)
   let p2:=fun hu=>k347 hu p1
   let p3:=nn (fun hu=>k61 p0 hu p2)
   let p4:=fun hu=>k202 hu p3
   let p5:=fun hu=>k589 hu a1
   let p6:=nn (fun hu=>k16 hu p4 p5)
   let p7:=fun hu=>k210 p6 hu
   let p8:=fun hu=>k479 hu a1
   let p9:=nn (fun hu=>k79 p7 p8 hu)
   let p10:=fun hu=>k207 p6 hu
   let p11:=fun hu=>k595 hu a1
   let p12:=fun hu=>k559 hu a1
   let p13:=fun hu=>k441 hu a1
   let p14:=fun hu=>k465 hu p11 p12 a0 p13
   let p15:=nn (fun hu=>k75 p10 p14 hu)
   let p16:=fun hu=>k343 p3 hu
   let p17:=fun hu=>k425 hu a1 p16
   let p18:=nn (fun hu=>k470 p15 p11 hu a0 p17 p16 p13)
   let p19:=fun hu=>k127 p18 hu
   let p20:=fun hu=>k328 hu p1
   let p21:=fun hu=>k415 hu p20 p16
   let p22:=fun hu=>k375 hu
   let p23:=nn (fun hu=>k74 hu p21 p22)
   let p24:=fun hu=>k303 hu p23
   let p25:=nn (fun hu=>k44 p24 a1 hu)
   let p26:=fun hu=>k283 hu p25
   let p27:=nn (fun hu=>k39 hu p19 p26)
   let p28:=fun hu=>k144 hu p27
   let p29:=fun hu=>k204 p6 hu
   let p30:=fun hu=>k136 p18 hu
   let p31:=nn (fun hu=>k65 p29 p30 hu)
   let p32:=fun hu=>k152 hu p31
   let p33:=nn (fun hu=>k8 p28 hu p32)
   let p34:=fun hu=>k142 p33 hu
   let p35:=fun hu=>k248 hu p15
   let p36:=nn (fun hu=>k25 hu p34 p35)
   let p37:=fun hu=>k243 p36 hu
   let p38:=fun hu=>k519 hu a1
   let p39:=fun hu=>k130 p18 hu
   let p40:=nn (fun hu=>k49 p11 p39 hu)
   let p41:=fun hu=>k277 hu p40
   let p42:=nn (fun hu=>k37 hu p38 p41)
   let p43:=fun hu=>k258 hu p42
   let p44:=fun hu=>k274 hu p15
   let p45:=nn (fun hu=>k468 hu p44 p11 a0 p17 p16 p13)
   let p46:=fun hu=>k107 hu p45
   let p47:=fun hu=>k106 hu p40
   let p48:=nn (fun hu=>k4 p46 hu p47)
   let p49:=fun hu=>k99 p48 hu
   let p50:=nn (fun hu=>k32 p43 p49 hu)
   let p51:=fun hu=>k218 hu p50
   let p52:=fun hu=>k148 p33 hu
   let p53:=fun hu=>k362 p9 hu
   let p54:=fun hu=>k102 p48 hu
   let p55:=fun hu=>k255 hu p45
   k492 p9 p37 p51 p52 p53 p54 p55 a0
  have k598:c 29 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k596 hu a0
   let p1:=nn (fun hu=>k585 hu a0)
   let p2:=fun hu=>k347 hu p1
   let p3:=nn (fun hu=>k61 p0 hu p2)
   let p4:=fun hu=>k202 hu p3
   let p5:=fun hu=>k589 hu a0
   let p6:=nn (fun hu=>k16 hu p4 p5)
   let p7:=fun hu=>k207 p6 hu
   let p8:=nn (fun hu=>k597 hu a0)
   let p9:=fun hu=>k179 p8 hu
   let p10:=nn (fun hu=>k75 p7 hu p9)
   let p11:=fun hu=>k139 hu p10
   let p12:=fun hu=>k559 hu a0
   let p13:=nn (fun hu=>k7 hu p11 p12)
   let p14:=fun hu=>k126 p13 hu
   let p15:=fun hu=>k328 hu p1
   let p16:=fun hu=>k343 p3 hu
   let p17:=fun hu=>k415 hu p15 p16
   let p18:=fun hu=>k375 hu
   let p19:=nn (fun hu=>k74 hu p17 p18)
   let p20:=fun hu=>k303 hu p19
   let p21:=nn (fun hu=>k44 p20 a0 hu)
   let p22:=fun hu=>k283 hu p21
   let p23:=nn (fun hu=>k39 p14 hu p22)
   let p24:=fun hu=>k145 hu p23
   let p25:=fun hu=>k173 p8 hu
   let p26:=fun hu=>k210 p6 hu
   let p27:=fun hu=>k479 hu a0
   let p28:=nn (fun hu=>k79 p26 p27 hu)
   let p29:=fun hu=>k362 p28 hu
   let p30:=fun hu=>k204 p6 hu
   let p31:=fun hu=>k564 p24 hu p25 p29 p30
   let p32:=fun hu=>k73 hu p1
   let p33:=fun hu=>k170 p8 hu
   let p34:=fun hu=>k363 hu
   let p35:=fun hu=>k97 hu p1
   let p36:=nn (fun hu=>k3 p34 hu p35)
   let p37:=fun hu=>k94 p36 hu
   let p38:=fun hu=>k412 hu p32 a0 p33 p37 p9 p16
   let p39:=fun hu=>k425 hu a0 p16
   let p40:=fun hu=>k448 hu p32 p39 p16
   let p41:=fun hu=>k341 hu p1
   let p42:=nn (fun hu=>k60 p40 hu p41)
   let p43:=fun hu=>k337 hu p42
   let p44:=nn (fun hu=>k56 hu p43 p39)
   let p45:=nn (fun hu=>k427 p44 hu a0 p14)
   let p46:=fun hu=>k242 hu p45
   k25 p31 p38 p46
  have k599:c 24 = 1 → False :=fun a0=>
   let p0:=fun hu=>k282 a0 hu
   k598 p0
  have k600:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k298 hu a0
   k598 p0
  have k601:c 43 = 1 → False :=fun a0=>
   let p0:=fun hu=>k301 hu a0
   k598 p0
  have k602:c 51 = 1 → False :=fun a0=>
   let p0:=fun hu=>k304 hu a0
   k598 p0
  have k603:c 51 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k602 hu
   let p1:=fun hu=>k375 hu
   k74 a0 p0 p1
  have k604:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k329 a0 hu
   k603 p0
  have k605:c 23 ≠ 1 → c 22 ≠ 2 → c 38 ≠ 2 → c 8 = 2 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k600 hu
   let p1:=nn (fun hu=>k56 hu p0 a2)
   let p2:=fun hu=>k331 hu p1
   let p3:=fun hu=>k336 p1 hu
   let p4:=fun hu=>k170 a3 hu
   let p5:=fun hu=>k277 hu a4
   let p6:=nn (fun hu=>k37 hu a0 p5)
   let p7:=fun hu=>k278 p6 hu
   let p8:=fun hu=>k182 a3 hu
   let p9:=nn (fun hu=>k78 p7 hu p8)
   let p10:=fun hu=>k312 hu p9
   let p11:=fun hu=>k179 a3 hu
   let p12:=fun hu=>k410 p3 a2 hu p4 p10 p11
   let p13:=fun hu=>k528 hu p2 p12 p11
   let p14:=nn (fun hu=>k35 hu p13 a1)
   let p15:=fun hu=>k272 p14 hu
   let p16:=nn (fun hu=>k75 p15 hu p11)
   let p17:=fun hu=>k139 hu p16
   let p18:=fun hu=>k131 hu a4
   let p19:=nn (fun hu=>k7 hu p17 p18)
   let p20:=fun hu=>k132 p19 hu
   let p21:=fun hu=>k601 hu
   let p22:=nn (fun hu=>k63 p20 p21 hu)
   let p23:=fun hu=>k11 hu a3
   let p24:=nn (fun hu=>k431 a0 p22 p5 hu p23 p8)
   let p25:=fun hu=>k21 p24 hu
   let p26:=fun hu=>k398 hu
   let p27:=fun hu=>k187 hu p22
   let p28:=nn (fun hu=>k13 p26 hu p27)
   let p29:=fun hu=>k184 p28 hu
   let p30:=fun hu=>k233 hu p6
   let p31:=nn (fun hu=>k571 a3 p25 p29 hu p30)
   let p32:=fun hu=>k222 p24 hu
   let p33:=nn (fun hu=>k435 a3 a0 p5 p21 p32 hu p8)
   k31 p31 p33
  have k606:c 22 ≠ 2 → c 38 ≠ 2 → c 44 ≠ 1 → c 8 = 2 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k605 hu a0 a1 a3 a4)
   let p1:=fun hu=>k279 p0 hu
   let p2:=fun hu=>k182 a3 hu
   let p3:=nn (fun hu=>k78 hu p1 p2)
   let p4:=fun hu=>k311 hu p3
   let p5:=fun hu=>k363 hu
   let p6:=fun hu=>k89 hu p0
   let p7:=nn (fun hu=>k3 p5 p6 hu)
   let p8:=fun hu=>k95 p7 hu
   let p9:=nn (fun hu=>k45 p4 hu p8)
   let p10:=fun hu=>k306 p9 hu
   let p11:=fun hu=>k170 a3 hu
   let p12:=nn (fun hu=>k57 hu p10 p11)
   let p13:=fun hu=>k266 hu p12
   let p14:=nn (fun hu=>k35 p13 hu a0)
   let p15:=fun hu=>k273 p14 hu
   let p16:=fun hu=>k179 a3 hu
   let p17:=nn (fun hu=>k75 hu p15 p16)
   let p18:=fun hu=>k207 hu p17
   let p19:=fun hu=>k173 a3 hu
   let p20:=fun hu=>k600 hu
   let p21:=nn (fun hu=>k56 hu p20 a1)
   let p22:=fun hu=>k331 hu p21
   let p23:=nn (fun hu=>k528 p14 p22 hu p16)
   let p24:=fun hu=>k142 hu p23
   let p25:=fun hu=>k26 hu p23
   let p26:=fun hu=>k550 hu p19 p24 p25
   let p27:=fun hu=>k112 hu a3
   let p28:=nn (fun hu=>k598 hu)
   let p29:=fun hu=>k604 hu
   let p30:=fun hu=>k309 p9 hu
   let p31:=fun hu=>k508 hu a1 p22 p13 p30 p10 p8
   let p32:=nn (fun hu=>k387 p28 p29 hu p24 a0 p31 p8)
   let p33:=fun hu=>k144 hu p32
   let p34:=nn (fun hu=>k8 p33 p24 hu)
   let p35:=fun hu=>k152 p34 hu
   let p36:=fun hu=>k200 hu a4
   let p37:=nn (fun hu=>k16 p18 hu p36)
   let p38:=fun hu=>k211 p37 hu
   let p39:=nn (fun hu=>k547 p18 p26 p27 p24 hu p35 p38)
   let p40:=fun hu=>k202 p37 hu
   let p41:=fun hu=>k97 p7 hu
   let p42:=nn (fun hu=>k482 a2 hu p40 p41)
   let p43:=fun hu=>k348 p42 hu
   let p44:=nn (fun hu=>k79 p43 p38 hu)
   k197 p39 p44
  have k607:c 23 = 1 → c 30 ≠ 1 → c 53 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k279 a0 hu
   let p1:=nn (fun hu=>k78 hu p0 a2)
   let p2:=fun hu=>k311 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k89 hu a0
   let p5:=nn (fun hu=>k3 p3 p4 hu)
   let p6:=fun hu=>k95 p5 hu
   k45 p2 a1 p6
  have k608:c 18 = 0 → c 23 ≠ 1 → c 8 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 a0 hu
   let p1:=fun hu=>k601 hu
   let p2:=nn (fun hu=>k63 p0 p1 hu)
   let p3:=fun hu=>k11 hu a2
   let p4:=fun hu=>k182 a2 hu
   let p5:=nn (fun hu=>k431 a1 p2 a3 hu p3 p4)
   let p6:=fun hu=>k31 a0 hu
   let p7:=nn (fun hu=>k435 a2 a1 a3 p1 hu p6 p4)
   k222 p5 p7
  have k609:c 43 = 2 → c 23 ≠ 1 → c 8 = 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k11 hu a2
   let p1:=fun hu=>k182 a2 hu
   let p2:=nn (fun hu=>k431 a1 a0 a3 hu p0 p1)
   let p3:=fun hu=>k21 p2 hu
   let p4:=fun hu=>k398 hu
   let p5:=fun hu=>k187 hu a0
   let p6:=nn (fun hu=>k13 p4 hu p5)
   let p7:=fun hu=>k184 p6 hu
   let p8:=fun hu=>k608 hu a1 a2 a3
   let p9:=nn (fun hu=>k37 hu a1 a3)
   let p10:=fun hu=>k233 hu p9
   k571 a2 p3 p7 p8 p10
  have k610:c 23 ≠ 1 → c 8 = 2 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k601 hu
   let p1:=fun hu=>k277 hu a2
   let p2:=fun hu=>k609 hu a0 a1 p1
   let p3:=nn (fun hu=>k63 hu p0 p2)
   let p4:=fun hu=>k107 hu p3
   let p5:=fun hu=>k106 hu a2
   let p6:=nn (fun hu=>k4 p4 hu p5)
   let p7:=fun hu=>k102 p6 hu
   let p8:=fun hu=>k608 hu a0 a1 p1
   let p9:=nn (fun hu=>k37 hu a0 p1)
   let p10:=fun hu=>k233 hu p9
   let p11:=nn (fun hu=>k571 a1 hu p7 p8 p10)
   let p12:=fun hu=>k258 hu p9
   let p13:=fun hu=>k99 p6 hu
   let p14:=nn (fun hu=>k32 p12 p13 hu)
   k218 p11 p14
  have k611:c 8 = 2 → c 33 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k598 hu)
   let p1:=fun hu=>k604 hu
   let p2:=nn (fun hu=>k610 hu a0 a1)
   let p3:=fun hu=>k182 a0 hu
   let p4:=nn (fun hu=>k607 p2 hu p3)
   let p5:=fun hu=>k306 p4 hu
   let p6:=fun hu=>k170 a0 hu
   let p7:=nn (fun hu=>k57 hu p5 p6)
   let p8:=fun hu=>k266 hu p7
   let p9:=fun hu=>k363 hu
   let p10:=fun hu=>k89 hu p2
   let p11:=nn (fun hu=>k3 p9 p10 hu)
   let p12:=fun hu=>k97 p11 hu
   let p13:=fun hu=>k600 hu
   let p14:=fun hu=>k432 hu p12 p13 p1
   let p15:=fun hu=>k309 p4 hu
   let p16:=nn (fun hu=>k60 p14 p15 hu)
   let p17:=fun hu=>k271 hu p16
   let p18:=nn (fun hu=>k35 p8 hu p17)
   let p19:=fun hu=>k338 hu p16
   let p20:=nn (fun hu=>k56 hu p13 p19)
   let p21:=fun hu=>k331 hu p20
   let p22:=fun hu=>k179 a0 hu
   let p23:=nn (fun hu=>k528 p18 p21 hu p22)
   let p24:=fun hu=>k142 hu p23
   let p25:=fun hu=>k273 p18 hu
   let p26:=fun hu=>k46 p4 hu
   let p27:=fun hu=>k488 hu p5 p21 p19 p25 p26
   let p28:=nn (fun hu=>k387 p0 p1 hu p24 p17 p27 p26)
   let p29:=fun hu=>k144 hu p28
   let p30:=fun hu=>k364 hu
   let p31:=nn (fun hu=>k606 p17 p19 hu a0 a1)
   let p32:=fun hu=>k156 hu p31
   let p33:=nn (fun hu=>k9 p30 p32 hu)
   let p34:=fun hu=>k154 p33 hu
   let p35:=fun hu=>k26 hu p23
   let p36:=nn (fun hu=>k75 hu p25 p22)
   let p37:=fun hu=>k207 hu p36
   let p38:=fun hu=>k349 p31 hu
   let p39:=nn (fun hu=>k590 a0 p34 hu p24 p35 p37 p38)
   let p40:=fun hu=>k152 hu p39
   k8 p29 p24 p40
  have k612:c 52 = 0 → c 16 ≠ 2 → c 49 ≠ 1 → c 3 ≠ 1 → c 22 ≠ 2 → c 1 = 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k97 a5 hu
   let p1:=nn (fun hu=>k585 p0 hu)
   let p2:=fun hu=>k604 hu
   let p3:=fun hu=>k246 hu a0
   let p4:=nn (fun hu=>k25 p3 hu a1)
   let p5:=fun hu=>k142 hu p4
   let p6:=fun hu=>k95 a5 hu
   let p7:=nn (fun hu=>k387 p1 p2 hu p5 a4 a1 p6)
   let p8:=fun hu=>k144 hu p7
   let p9:=fun hu=>k207 hu a0
   let p10:=nn (fun hu=>k16 p9 hu a6)
   let p11:=fun hu=>k202 p10 hu
   let p12:=fun hu=>k211 p10 hu
   let p13:=nn (fun hu=>k506 p5 a2 a3 hu p11 p9 p0 p12)
   let p14:=fun hu=>k152 hu p13
   k8 p8 p5 p14
  have k613:c 6 ≠ 1 → c 16 ≠ 2 → c 49 ≠ 1 → c 3 ≠ 1 → c 22 ≠ 2 → c 1 = 2 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k97 a5 hu
   let p1:=nn (fun hu=>k585 p0 hu)
   let p2:=fun hu=>k604 hu
   let p3:=fun hu=>k95 a5 hu
   let p4:=nn (fun hu=>k387 p1 p2 hu a0 a4 a1 p3)
   let p5:=fun hu=>k144 hu p4
   let p6:=nn (fun hu=>k8 p5 a0 hu)
   let p7:=fun hu=>k152 p6 hu
   let p8:=fun hu=>k126 hu p4
   let p9:=nn (fun hu=>k404 a6 p8 hu p7)
   let p10:=fun hu=>k202 p9 hu
   let p11:=fun hu=>k17 hu p9
   let p12:=fun hu=>k211 p9 hu
   k506 a0 a2 a3 p7 p10 p11 p0 p12
  have k614:c 10 = 1 → c 48 ≠ 2 → c 49 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k69 hu p0 a1)
   let p2:=fun hu=>k354 p1 hu
   let p3:=fun hu=>k396 hu
   let p4:=fun hu=>k190 a0 hu
   let p5:=nn (fun hu=>k55 p3 p4 hu)
   let p6:=fun hu=>k335 p5 hu
   k70 p2 a2 p6
  have k615:c 11 = 1 → c 54 ≠ 2 → c 10 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 a0 hu
   let p1:=fun hu=>k485 hu a2 p0 a3
   let p2:=fun hu=>k211 a0 hu
   k79 p1 p2 a1
  have k616:c 53 ≠ 2 → c 23 = 1 → c 33 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k607 a1 hu a0)
   let p1:=fun hu=>k306 p0 hu
   let p2:=fun hu=>k600 hu
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k89 hu a1
   let p5:=nn (fun hu=>k3 p3 p4 hu)
   let p6:=fun hu=>k97 p5 hu
   let p7:=fun hu=>k604 hu
   let p8:=fun hu=>k432 hu p6 p2 p7
   let p9:=fun hu=>k309 p0 hu
   let p10:=nn (fun hu=>k60 p8 p9 hu)
   let p11:=fun hu=>k338 hu p10
   let p12:=nn (fun hu=>k56 hu p2 p11)
   let p13:=fun hu=>k331 hu p12
   let p14:=fun hu=>k279 a1 hu
   let p15:=nn (fun hu=>k78 hu p14 a0)
   let p16:=fun hu=>k180 hu p15
   let p17:=fun hu=>k611 hu a2
   let p18:=nn (fun hu=>k10 p16 hu p17)
   let p19:=fun hu=>k178 p18 hu
   let p20:=fun hu=>k46 p0 hu
   let p21:=fun hu=>k488 hu p1 p13 p11 p19 p20
   let p22:=fun hu=>k175 p18 hu
   let p23:=fun hu=>k111 hu p18
   let p24:=fun hu=>k271 hu p10
   let p25:=nn (fun hu=>k613 hu p21 p22 p23 p24 p5 a2)
   let p26:=fun hu=>k148 p25 hu
   let p27:=fun hu=>k142 p25 hu
   let p28:=nn (fun hu=>k25 hu p27 p21)
   let p29:=fun hu=>k243 p28 hu
   let p30:=fun hu=>k172 p18 hu
   let p31:=nn (fun hu=>k59 p29 p30 hu)
   let p32:=fun hu=>k316 hu p31
   let p33:=nn (fun hu=>k47 hu p26 p32)
   let p34:=fun hu=>k317 p33 hu
   let p35:=fun hu=>k113 hu p33
   let p36:=nn (fun hu=>k5 p35 p23 hu)
   let p37:=fun hu=>k118 p36 hu
   let p38:=fun hu=>k614 hu p37 p22
   let p39:=fun hu=>k481 hu p38 p32 p23 p34
   let p40:=fun hu=>k615 hu p39 p38 p6
   let p41:=fun hu=>k200 hu a2
   let p42:=nn (fun hu=>k16 hu p40 p41)
   let p43:=fun hu=>k210 p42 hu
   let p44:=nn (fun hu=>k79 p43 hu p39)
   let p45:=fun hu=>k361 p44 hu
   let p46:=nn (fun hu=>k519 a1 hu)
   let p47:=nn (fun hu=>k434 a1 p10 p20 p46 a3 a0 p40 hu)
   let p48:=fun hu=>k353 p47 hu
   k82 p34 p45 p48
  have k617:c 52 = 2 → c 6 ≠ 1 → c 3 ≠ 1 → c 49 ≠ 1 → c 1 = 2 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k248 hu a0
   let p1:=fun hu=>k274 hu a0
   k613 a1 p0 a3 a2 p1 a4 a5
  have k618:c 52 ≠ 2 → c 52 ≠ 0 → c 48 ≠ 2 → c 10 ≠ 1 → c 53 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k400 hu a0 a4 a3 a2
   let p1:=nn (fun hu=>k75 a1 hu a0)
   let p2:=fun hu=>k139 hu p1
   k7 p0 p2 a5
  have k619:c 54 = 1 → c 48 ≠ 2 → c 10 ≠ 1 → c 49 ≠ 1 → c 23 = 1 → c 33 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k361 a0 hu
   let p1:=nn (fun hu=>k616 hu a4 a5 a6)
   let p2:=fun hu=>k406 p1 a0 hu
   let p3:=nn (fun hu=>k82 hu p0 p2)
   let p4:=fun hu=>k357 hu p3
   let p5:=nn (fun hu=>k69 p4 hu a1)
   let p6:=fun hu=>k117 hu p5
   let p7:=fun hu=>k317 hu p3
   let p8:=fun hu=>k211 hu a0
   let p9:=fun hu=>k200 hu a5
   let p10:=nn (fun hu=>k16 hu p8 p9)
   let p11:=fun hu=>k207 p10 hu
   let p12:=fun hu=>k131 hu a5
   let p13:=nn (fun hu=>k618 hu p11 a1 a2 p1 p12)
   let p14:=fun hu=>k248 hu p13
   let p15:=fun hu=>k274 hu p13
   let p16:=fun hu=>k363 hu
   let p17:=fun hu=>k89 hu a4
   let p18:=nn (fun hu=>k3 p16 p17 hu)
   let p19:=nn (fun hu=>k613 hu p14 a3 p6 p15 p18 a5)
   let p20:=fun hu=>k148 p19 hu
   let p21:=nn (fun hu=>k47 p7 p20 hu)
   let p22:=fun hu=>k115 hu p21
   let p23:=nn (fun hu=>k5 hu p6 p22)
   let p24:=fun hu=>k110 p23 hu
   let p25:=fun hu=>k142 p19 hu
   let p26:=nn (fun hu=>k25 hu p25 p14)
   let p27:=fun hu=>k243 p26 hu
   let p28:=fun hu=>k316 p21 hu
   let p29:=nn (fun hu=>k59 p27 hu p28)
   let p30:=fun hu=>k172 hu p29
   let p31:=fun hu=>k611 hu a5
   k10 p24 p30 p31
  have k620:c 22 = 1 → c 52 ≠ 2 → c 16 ≠ 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k528 a0 hu a2 a1)
   let p1:=fun hu=>k331 p0 hu
   let p2:=fun hu=>k600 hu
   let p3:=fun hu=>k270 a0 hu
   let p4:=nn (fun hu=>k60 a3 p3 hu)
   let p5:=fun hu=>k338 hu p4
   k56 p1 p2 p5
  have k621:c 6 = 1 → c 32 ≠ 0 → c 3 ≠ 1 → c 1 = 2 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k47 a1 p0 hu)
   let p2:=fun hu=>k115 hu p1
   let p3:=nn (fun hu=>k5 hu a2 p2)
   let p4:=fun hu=>k110 p3 hu
   let p5:=nn (fun hu=>k10 p4 hu a4)
   let p6:=fun hu=>k169 p5 hu
   let p7:=fun hu=>k178 p5 hu
   let p8:=fun hu=>k172 p5 hu
   let p9:=fun hu=>k316 p1 hu
   let p10:=nn (fun hu=>k59 hu p8 p9)
   let p11:=fun hu=>k243 hu p10
   let p12:=fun hu=>k142 a0 hu
   let p13:=nn (fun hu=>k25 p11 p12 hu)
   let p14:=fun hu=>k248 p13 hu
   let p15:=nn (fun hu=>k75 hu p7 p14)
   let p16:=fun hu=>k272 hu p15
   let p17:=fun hu=>k97 a3 hu
   let p18:=fun hu=>k600 hu
   let p19:=fun hu=>k604 hu
   let p20:=fun hu=>k432 hu p17 p18 p19
   let p21:=fun hu=>k620 hu p14 p12 p20
   let p22:=nn (fun hu=>k35 p16 p21 hu)
   let p23:=fun hu=>k268 p22 hu
   let p24:=nn (fun hu=>k57 hu p6 p23)
   let p25:=fun hu=>k305 hu p24
   let p26:=fun hu=>k271 p22 hu
   let p27:=nn (fun hu=>k60 p20 hu p26)
   let p28:=fun hu=>k309 hu p27
   let p29:=fun hu=>k95 a3 hu
   k45 p25 p28 p29
  have k622:c 22 = 2 → c 39 ≠ 1 → c 1 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k57 hu a1 p0)
   let p2:=fun hu=>k305 hu p1
   let p3:=fun hu=>k95 a2 hu
   let p4:=nn (fun hu=>k45 p2 hu p3)
   let p5:=fun hu=>k97 a2 hu
   let p6:=fun hu=>k600 hu
   let p7:=fun hu=>k604 hu
   let p8:=fun hu=>k432 hu p5 p6 p7
   let p9:=fun hu=>k271 a0 hu
   let p10:=nn (fun hu=>k60 p8 hu p9)
   k309 p4 p10
  have k623:c 48 ≠ 2 → c 10 ≠ 1 → c 54 ≠ 0 → c 49 ≠ 1 → c 23 = 1 → c 33 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k619 hu a0 a1 a3 a4 a5 a6
   let p1:=nn (fun hu=>k79 a2 p0 hu)
   let p2:=fun hu=>k197 hu p1
   let p3:=nn (fun hu=>k14 hu a1 p2)
   let p4:=fun hu=>k192 p3 hu
   let p5:=nn (fun hu=>k69 p4 hu a0)
   let p6:=fun hu=>k358 p5 hu
   let p7:=fun hu=>k362 p1 hu
   let p8:=nn (fun hu=>k82 hu p6 p7)
   let p9:=fun hu=>k317 hu p8
   let p10:=fun hu=>k117 hu p5
   let p11:=fun hu=>k363 hu
   let p12:=fun hu=>k89 hu a4
   let p13:=nn (fun hu=>k3 p11 p12 hu)
   let p14:=fun hu=>k611 hu a5
   let p15:=fun hu=>k621 hu p9 p10 p13 p14
   let p16:=fun hu=>k617 hu p15 p10 a3 p13 a5
   let p17:=nn (fun hu=>k616 hu a4 a5 a6)
   let p18:=fun hu=>k131 hu a5
   let p19:=nn (fun hu=>k618 p16 hu a0 a1 p17 p18)
   let p20:=fun hu=>k272 hu p19
   let p21:=fun hu=>k177 hu p19
   let p22:=nn (fun hu=>k10 p21 hu p14)
   let p23:=fun hu=>k169 p22 hu
   let p24:=fun hu=>k622 hu p23 p13
   let p25:=nn (fun hu=>k35 p20 hu p24)
   let p26:=fun hu=>k97 p13 hu
   let p27:=fun hu=>k600 hu
   let p28:=fun hu=>k604 hu
   let p29:=fun hu=>k432 hu p26 p27 p28
   let p30:=nn (fun hu=>k620 p25 p16 hu p29)
   let p31:=nn (fun hu=>k519 a4 hu)
   let p32:=fun hu=>k207 hu p19
   let p33:=nn (fun hu=>k505 p1 p15 a3 p10 hu p32)
   let p34:=fun hu=>k152 hu p33
   let p35:=nn (fun hu=>k8 hu p15 p34)
   let p36:=fun hu=>k144 p35 hu
   let p37:=fun hu=>k95 p13 hu
   let p38:=nn (fun hu=>k387 p31 p28 p36 p15 p24 hu p37)
   k28 p30 p38
  have k624:c 48 = 2 → c 49 ≠ 1 → c 1 = 2 → c 33 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k356 a0 hu
   let p1:=nn (fun hu=>k70 hu a1 p0)
   let p2:=fun hu=>k174 hu p1
   let p3:=fun hu=>k611 hu a3
   let p4:=nn (fun hu=>k10 p2 hu p3)
   let p5:=fun hu=>k178 p4 hu
   let p6:=fun hu=>k111 hu p4
   let p7:=fun hu=>k118 hu a0
   let p8:=nn (fun hu=>k5 hu p6 p7)
   let p9:=fun hu=>k113 p8 hu
   let p10:=fun hu=>k621 hu p9 p6 a2 p3
   let p11:=fun hu=>k617 hu p10 p6 a1 a2 a3
   let p12:=nn (fun hu=>k75 hu p5 p11)
   let p13:=fun hu=>k272 hu p12
   let p14:=fun hu=>k169 p4 hu
   let p15:=fun hu=>k622 hu p14 a2
   let p16:=nn (fun hu=>k613 p10 hu a1 p6 p15 a2 a3)
   let p17:=fun hu=>k28 hu p16
   let p18:=fun hu=>k97 a2 hu
   let p19:=fun hu=>k600 hu
   let p20:=fun hu=>k604 hu
   let p21:=fun hu=>k432 hu p18 p19 p20
   let p22:=fun hu=>k620 hu p11 p17 p21
   k35 p13 p22 p15
  have k625:c 49 ≠ 1 → c 23 = 1 → c 33 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k89 hu a1
   let p2:=nn (fun hu=>k3 p0 p1 hu)
   let p3:=fun hu=>k624 hu a0 p2 a2
   let p4:=fun hu=>k614 hu p3 a0
   let p5:=nn (fun hu=>k623 p3 p4 hu a0 a1 a2 a3)
   let p6:=fun hu=>k210 hu p5
   let p7:=fun hu=>k81 p5 hu
   let p8:=fun hu=>k97 p2 hu
   let p9:=fun hu=>k615 hu p7 p4 p8
   let p10:=fun hu=>k200 hu a2
   k16 p6 p9 p10
  have k626:c 23 = 1 → c 33 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k395 hu
   let p2:=nn (fun hu=>k625 hu a0 a1 a2)
   let p3:=fun hu=>k175 hu p2
   let p4:=fun hu=>k611 hu a1
   let p5:=nn (fun hu=>k10 hu p3 p4)
   let p6:=fun hu=>k162 p5 hu
   let p7:=fun hu=>k396 hu
   let p8:=fun hu=>k334 hu p2
   let p9:=nn (fun hu=>k55 p7 p8 hu)
   let p10:=fun hu=>k254 hu p9
   let p11:=nn (fun hu=>k30 p6 hu p10)
   let p12:=fun hu=>k226 hu p11
   let p13:=nn (fun hu=>k22 p1 p12 hu)
   let p14:=fun hu=>k159 p5 hu
   let p15:=fun hu=>k234 hu a0
   let p16:=nn (fun hu=>k23 p14 p15 hu)
   let p17:=fun hu=>k215 hu p16
   let p18:=fun hu=>k165 p5 hu
   let p19:=nn (fun hu=>k484 p13 p17 p18 hu)
   let p20:=fun hu=>k184 hu p19
   let p21:=nn (fun hu=>k13 p0 p20 hu)
   let p22:=nn (fun hu=>k495 p19 p6 hu p4 a0)
   let p23:=fun hu=>k107 p22 hu
   let p24:=fun hu=>k601 hu
   let p25:=nn (fun hu=>k63 p23 p24 hu)
   k187 p21 p25
  have k627:c 2 = 1 → c 13 = 2 → c 21 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=nn (fun hu=>k484 a1 hu a2 p0)
   let p2:=fun hu=>k99 a0 hu
   let p3:=nn (fun hu=>k32 a3 p2 hu)
   k218 p1 p3
  have k628:c 49 = 1 → c 19 ≠ 0 → c 8 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k398 hu
   let p1:=fun hu=>k395 hu
   let p2:=fun hu=>k175 hu a0
   let p3:=nn (fun hu=>k10 hu p2 a2)
   let p4:=fun hu=>k162 p3 hu
   let p5:=fun hu=>k396 hu
   let p6:=fun hu=>k334 hu a0
   let p7:=nn (fun hu=>k55 p5 p6 hu)
   let p8:=fun hu=>k254 hu p7
   let p9:=nn (fun hu=>k30 p4 hu p8)
   let p10:=fun hu=>k226 hu p9
   let p11:=nn (fun hu=>k22 p1 p10 hu)
   let p12:=fun hu=>k165 p3 hu
   let p13:=fun hu=>k627 hu p11 p12 a1
   let p14:=nn (fun hu=>k4 hu p13 a3)
   let p15:=fun hu=>k101 p14 hu
   let p16:=fun hu=>k229 p11 hu
   let p17:=nn (fun hu=>k33 p15 hu p16)
   let p18:=fun hu=>k184 hu p17
   let p19:=fun hu=>k107 p14 hu
   let p20:=fun hu=>k601 hu
   let p21:=nn (fun hu=>k63 p19 p20 hu)
   let p22:=fun hu=>k187 hu p21
   k13 p0 p18 p22
  have k629:c 54 = 0 → c 50 ≠ 2 → c 10 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 hu a0
   let p1:=fun hu=>k81 a0 hu
   let p2:=fun hu=>k615 hu p1 a2 a1
   k16 p0 p2 a3
  have k630:c 55 = 0 → c 1 = 2 → c 52 = 2 → c 48 ≠ 2 → c 49 ≠ 1 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k248 hu a2
   let p1:=fun hu=>k357 hu a0
   let p2:=nn (fun hu=>k69 p1 hu a3)
   let p3:=fun hu=>k117 hu p2
   let p4:=fun hu=>k274 hu a2
   let p5:=nn (fun hu=>k613 hu p0 a4 p3 p4 a1 a5)
   let p6:=fun hu=>k317 hu a0
   let p7:=fun hu=>k179 hu a2
   k621 p5 p6 p3 a1 p7
  have k631:c 54 = 1 → c 55 ≠ 0 → c 18 ≠ 1 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k479 a0 hu)
   let p1:=fun hu=>k361 a0 hu
   let p2:=nn (fun hu=>k82 a1 p1 hu)
   k440 p0 a3 a2 a0 p2
  have k632:c 1 = 2 → c 8 = 0 → c 33 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k97 a0 hu
   let p1:=fun hu=>k174 a1 hu
   let p2:=fun hu=>k626 hu a2 a3
   let p3:=fun hu=>k90 a0 hu
   let p4:=nn (fun hu=>k37 hu p2 p3)
   let p5:=fun hu=>k258 hu p4
   let p6:=fun hu=>k11 a1 hu
   let p7:=fun hu=>k106 hu a2
   let p8:=fun hu=>k628 hu p5 p6 p7
   let p9:=nn (fun hu=>k70 p1 p8 hu)
   let p10:=fun hu=>k356 hu p9
   let p11:=fun hu=>k614 hu p10 p8
   let p12:=fun hu=>k200 hu a2
   let p13:=fun hu=>k629 hu p0 p11 p12
   let p14:=fun hu=>k177 a1 hu
   let p15:=fun hu=>k131 hu a2
   let p16:=fun hu=>k162 a1 hu
   let p17:=fun hu=>k396 hu
   let p18:=fun hu=>k335 hu p9
   let p19:=nn (fun hu=>k55 p17 hu p18)
   let p20:=fun hu=>k253 hu p19
   let p21:=nn (fun hu=>k30 p16 p20 hu)
   let p22:=fun hu=>k257 p21 hu
   let p23:=fun hu=>k465 hu a3 p15 p6 p22
   let p24:=nn (fun hu=>k75 p14 p23 hu)
   let p25:=fun hu=>k630 hu a0 p24 p10 p8 a2
   let p26:=fun hu=>k631 hu p25 p20 a3
   let p27:=nn (fun hu=>k79 p13 p26 hu)
   let p28:=fun hu=>k197 hu p27
   let p29:=fun hu=>k165 a1 hu
   let p30:=fun hu=>k381 hu p19 p6
   let p31:=nn (fun hu=>k34 p29 p30 hu)
   let p32:=fun hu=>k224 hu p31
   let p33:=fun hu=>k362 p27 hu
   let p34:=fun hu=>k395 hu
   let p35:=fun hu=>k227 hu p21
   let p36:=nn (fun hu=>k22 p34 hu p35)
   let p37:=fun hu=>k228 p36 hu
   let p38:=nn (fun hu=>k491 a1 p28 p32 hu p33 p37 p16)
   let p39:=nn (fun hu=>k82 p25 hu p33)
   k318 p38 p39
  have k633:c 54 = 0 → c 42 ≠ 0 → c 10 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 hu a0
   let p1:=nn (fun hu=>k16 p0 hu a3)
   let p2:=fun hu=>k202 p1 hu
   let p3:=nn (fun hu=>k629 a0 hu a2 a3)
   let p4:=fun hu=>k347 hu p3
   k61 a1 p2 p4
  have k634:c 55 ≠ 0 → c 54 ≠ 0 → c 12 ≠ 2 → c 18 ≠ 1 → c 40 ≠ 0 → c 18 ≠ 0 → c 8 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k631 hu a0 a3 a7
   let p1:=nn (fun hu=>k79 a1 p0 hu)
   let p2:=fun hu=>k362 p1 hu
   let p3:=fun hu=>k395 hu
   let p4:=nn (fun hu=>k30 a5 a3 hu)
   let p5:=fun hu=>k227 hu p4
   let p6:=nn (fun hu=>k22 p3 hu p5)
   let p7:=fun hu=>k228 p6 hu
   let p8:=nn (fun hu=>k492 p1 a4 a2 hu p2 p7 a5 a6)
   let p9:=nn (fun hu=>k82 a0 hu p2)
   k318 p8 p9
  have k635:c 8 = 0 → c 33 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k632 hu a0 a1 a2
   let p2:=nn (fun hu=>k3 p0 hu p1)
   let p3:=fun hu=>k91 p2 hu
   let p4:=fun hu=>k291 hu a1
   let p5:=nn (fun hu=>k41 hu p3 p4)
   let p6:=fun hu=>k292 p5 hu
   let p7:=fun hu=>k174 a0 hu
   let p8:=fun hu=>k626 hu a1 a2
   let p9:=fun hu=>k277 hu a1
   let p10:=nn (fun hu=>k37 hu p8 p9)
   let p11:=fun hu=>k258 hu p10
   let p12:=fun hu=>k11 a0 hu
   let p13:=fun hu=>k106 hu a1
   let p14:=fun hu=>k628 hu p11 p12 p13
   let p15:=nn (fun hu=>k70 p7 p14 hu)
   let p16:=fun hu=>k356 hu p15
   let p17:=fun hu=>k614 hu p16 p14
   let p18:=fun hu=>k200 hu a1
   let p19:=fun hu=>k633 hu p6 p17 p18
   let p20:=fun hu=>k165 a0 hu
   let p21:=fun hu=>k396 hu
   let p22:=fun hu=>k335 hu p15
   let p23:=nn (fun hu=>k55 p21 hu p22)
   let p24:=fun hu=>k381 hu p23 p12
   let p25:=nn (fun hu=>k34 p20 p24 hu)
   let p26:=fun hu=>k224 hu p25
   let p27:=fun hu=>k253 hu p23
   let p28:=fun hu=>k171 a0 hu
   let p29:=fun hu=>k162 a0 hu
   let p30:=nn (fun hu=>k634 hu p19 p26 p27 p28 p29 p12 a2)
   let p31:=fun hu=>k317 hu p30
   let p32:=fun hu=>k110 hu a0
   let p33:=fun hu=>k357 hu p30
   let p34:=nn (fun hu=>k69 p33 hu p16)
   let p35:=fun hu=>k117 hu p34
   let p36:=nn (fun hu=>k5 p32 p35 hu)
   let p37:=fun hu=>k115 p36 hu
   let p38:=nn (fun hu=>k47 p31 hu p37)
   let p39:=fun hu=>k148 hu p38
   let p40:=fun hu=>k351 hu p30
   let p41:=fun hu=>k601 hu
   let p42:=nn (fun hu=>k30 p29 p27 hu)
   let p43:=fun hu=>k257 p42 hu
   let p44:=nn (fun hu=>k63 hu p41 p43)
   let p45:=fun hu=>k132 hu p44
   let p46:=fun hu=>k131 hu a1
   let p47:=nn (fun hu=>k7 p45 hu p46)
   let p48:=fun hu=>k136 p47 hu
   let p49:=nn (fun hu=>k65 p40 p48 hu)
   let p50:=fun hu=>k152 hu p49
   let p51:=nn (fun hu=>k8 hu p39 p50)
   let p52:=fun hu=>k141 p51 hu
   let p53:=fun hu=>k177 a0 hu
   let p54:=fun hu=>k465 hu a2 p46 p12 p43
   let p55:=nn (fun hu=>k75 p53 p54 hu)
   let p56:=fun hu=>k248 hu p55
   let p57:=nn (fun hu=>k25 p52 hu p56)
   let p58:=fun hu=>k241 p57 hu
   let p59:=fun hu=>k144 p51 hu
   let p60:=fun hu=>k599 hu
   let p61:=nn (fun hu=>k39 p59 p60 hu)
   let p62:=fun hu=>k286 p61 hu
   let p63:=nn (fun hu=>k54 hu p58 p62)
   let p64:=fun hu=>k263 hu p63
   let p65:=fun hu=>k168 a0 hu
   let p66:=nn (fun hu=>k597 p12 hu)
   let p67:=fun hu=>k604 hu
   let p68:=fun hu=>k274 hu p55
   let p69:=nn (fun hu=>k387 p66 p67 p59 p39 p68 p56 hu)
   let p70:=fun hu=>k307 p69 hu
   let p71:=nn (fun hu=>k57 p65 hu p70)
   let p72:=fun hu=>k267 hu p71
   k35 p64 p72 p68
  have k636:c 22 = 2 → c 30 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k305 hu p1
   let p3:=fun hu=>k363 hu
   let p4:=fun hu=>k622 a0 a2 hu
   let p5:=nn (fun hu=>k3 p3 hu p4)
   let p6:=fun hu=>k94 p5 hu
   k45 p2 p6 a1
  have k637:c 16 = 2 → c 42 ≠ 0 → c 22 ≠ 2 → c 52 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k75 hu a3 p0)
   let p2:=fun hu=>k272 hu p1
   let p3:=nn (fun hu=>k35 p2 hu a2)
   let p4:=fun hu=>k28 hu a0
   let p5:=nn (fun hu=>k620 p3 p0 p4 hu)
   let p6:=fun hu=>k207 hu p1
   let p7:=nn (fun hu=>k16 p6 hu a4)
   let p8:=fun hu=>k202 p7 hu
   let p9:=nn (fun hu=>k61 a1 p8 hu)
   let p10:=fun hu=>k347 p9 hu
   let p11:=fun hu=>k600 hu
   let p12:=fun hu=>k604 hu
   k432 p5 p10 p11 p12
  have k638:c 6 ≠ 1 → c 6 ≠ 2 → c 16 ≠ 2 → c 22 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k598 hu)
   let p1:=fun hu=>k604 hu
   let p2:=nn (fun hu=>k8 hu a0 a1)
   let p3:=fun hu=>k144 p2 hu
   k387 p0 p1 p3 a0 a3 a2 a4
  have k639:c 6 = 1 → c 32 ≠ 0 → c 16 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=nn (fun hu=>k25 hu p0 a2)
   let p2:=fun hu=>k243 p1 hu
   let p3:=fun hu=>k148 a0 hu
   let p4:=nn (fun hu=>k47 a1 p3 hu)
   let p5:=fun hu=>k316 p4 hu
   k59 p2 a3 p5
  have k640:c 55 = 0 → c 16 ≠ 2 → c 22 ≠ 2 → c 30 ≠ 2 → c 40 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k598 hu)
   let p1:=fun hu=>k604 hu
   let p2:=fun hu=>k317 hu a0
   let p3:=fun hu=>k639 hu p2 a1 a4
   let p4:=nn (fun hu=>k387 p0 p1 hu p3 a2 a1 a3)
   let p5:=fun hu=>k126 hu p4
   let p6:=nn (fun hu=>k7 p5 hu a5)
   let p7:=fun hu=>k351 hu a0
   let p8:=nn (fun hu=>k638 p3 hu a1 a2 a3)
   let p9:=fun hu=>k152 p8 hu
   let p10:=nn (fun hu=>k65 p7 hu p9)
   k136 p6 p10
  have k641:c 16 ≠ 2 → c 10 ≠ 1 → c 54 ≠ 0 → c 33 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k626 hu a3 a4
   let p1:=fun hu=>k277 hu a3
   let p2:=nn (fun hu=>k37 hu p0 p1)
   let p3:=fun hu=>k278 p2 hu
   let p4:=fun hu=>k635 hu a3 a4
   let p5:=fun hu=>k611 hu a3
   let p6:=nn (fun hu=>k10 p4 hu p5)
   let p7:=fun hu=>k181 p6 hu
   let p8:=nn (fun hu=>k78 p3 p7 hu)
   let p9:=fun hu=>k313 hu p8
   let p10:=fun hu=>k169 p6 hu
   let p11:=fun hu=>k636 hu p9 p10
   let p12:=fun hu=>k172 p6 hu
   let p13:=fun hu=>k131 hu a3
   let p14:=fun hu=>k640 hu a0 p11 p9 p12 p13
   let p15:=fun hu=>k163 p6 hu
   let p16:=fun hu=>k631 hu p14 p15 a4
   let p17:=nn (fun hu=>k79 a2 p16 hu)
   let p18:=fun hu=>k111 hu p6
   let p19:=nn (fun hu=>k481 p17 a1 hu p18 p14)
   let p20:=fun hu=>k149 hu p19
   let p21:=nn (fun hu=>k638 hu p20 a0 p11 p9)
   let p22:=fun hu=>k48 hu p19
   k639 p21 p22 a0 p12
  have k642:c 16 = 2 → c 22 ≠ 2 → c 52 ≠ 1 → c 26 ≠ 2 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k248 a0 hu
   let p1:=nn (fun hu=>k75 hu a2 p0)
   let p2:=fun hu=>k272 hu p1
   let p3:=nn (fun hu=>k35 p2 hu a1)
   let p4:=fun hu=>k28 hu a0
   let p5:=nn (fun hu=>k620 p3 p0 p4 hu)
   let p6:=fun hu=>k363 hu
   let p7:=nn (fun hu=>k637 a0 hu a1 a2 a4)
   let p8:=fun hu=>k292 hu p7
   let p9:=nn (fun hu=>k41 p8 hu a3)
   let p10:=fun hu=>k91 hu p9
   let p11:=nn (fun hu=>k3 p6 p10 hu)
   let p12:=fun hu=>k97 p11 hu
   let p13:=fun hu=>k600 hu
   let p14:=fun hu=>k604 hu
   k432 p5 p12 p13 p14
  have k643:c 10 = 1 → c 55 ≠ 0 → c 16 ≠ 2 → c 22 ≠ 2 → c 30 ≠ 2 → c 40 ≠ 1 → c 3 ≠ 1 → c 49 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k614 a0 hu a7)
   let p1:=fun hu=>k118 hu p0
   let p2:=nn (fun hu=>k5 hu a6 p1)
   let p3:=fun hu=>k113 p2 hu
   let p4:=fun hu=>k639 hu p3 a2 a5
   let p5:=fun hu=>k193 a0 hu
   let p6:=fun hu=>k513 hu p5 a1 p1
   let p7:=nn (fun hu=>k47 p3 p6 hu)
   let p8:=fun hu=>k149 hu p7
   k638 p4 p8 a2 a3 a4
  have k644:c 33 = 2 → c 33 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k363 hu
   let p1:=fun hu=>k626 hu a0 a1
   let p2:=fun hu=>k277 hu a0
   let p3:=nn (fun hu=>k37 hu p1 p2)
   let p4:=fun hu=>k278 p3 hu
   let p5:=fun hu=>k635 hu a0 a1
   let p6:=fun hu=>k611 hu a0
   let p7:=nn (fun hu=>k10 p5 hu p6)
   let p8:=fun hu=>k181 p7 hu
   let p9:=nn (fun hu=>k78 p4 p8 hu)
   let p10:=fun hu=>k313 hu p9
   let p11:=fun hu=>k169 p7 hu
   let p12:=fun hu=>k636 hu p10 p11
   let p13:=fun hu=>k178 p7 hu
   let p14:=fun hu=>k291 hu a0
   let p15:=fun hu=>k200 hu a0
   let p16:=fun hu=>k642 hu p12 p13 p14 p15
   let p17:=fun hu=>k172 p7 hu
   let p18:=fun hu=>k131 hu a0
   let p19:=fun hu=>k640 hu p16 p12 p10 p17 p18
   let p20:=fun hu=>k111 hu p7
   let p21:=fun hu=>k175 p7 hu
   let p22:=fun hu=>k643 hu p19 p16 p12 p10 p17 p20 p21
   let p23:=nn (fun hu=>k641 p16 p22 hu a0 a1)
   let p24:=nn (fun hu=>k629 p23 hu p22 p15)
   let p25:=fun hu=>k97 hu p24
   let p26:=nn (fun hu=>k3 p0 hu p25)
   let p27:=nn (fun hu=>k633 p23 hu p22 p15)
   let p28:=fun hu=>k292 hu p27
   let p29:=nn (fun hu=>k41 p28 hu p14)
   k91 p26 p29
  have k645:c 52 = 2 → c 54 ≠ 0 → c 30 ≠ 2 → c 16 ≠ 2 → c 22 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k644 hu a5
   let p2:=nn (fun hu=>k49 a5 hu p1)
   let p3:=fun hu=>k105 hu p2
   let p4:=fun hu=>k130 hu p2
   let p5:=fun hu=>k140 hu a0
   let p6:=nn (fun hu=>k7 hu p4 p5)
   let p7:=fun hu=>k132 p6 hu
   let p8:=fun hu=>k601 hu
   let p9:=nn (fun hu=>k63 p7 p8 hu)
   let p10:=fun hu=>k109 hu p9
   let p11:=nn (fun hu=>k4 hu p3 p10)
   let p12:=fun hu=>k101 p11 hu
   let p13:=fun hu=>k398 hu
   let p14:=fun hu=>k187 hu p9
   let p15:=nn (fun hu=>k13 p13 hu p14)
   let p16:=fun hu=>k184 p15 hu
   let p17:=nn (fun hu=>k33 p12 p16 hu)
   let p18:=fun hu=>k229 hu p17
   let p19:=nn (fun hu=>k22 p0 hu p18)
   let p20:=fun hu=>k226 p19 hu
   let p21:=fun hu=>k257 hu p9
   let p22:=nn (fun hu=>k30 hu p20 p21)
   let p23:=fun hu=>k162 hu p22
   let p24:=fun hu=>k179 hu a0
   let p25:=nn (fun hu=>k10 p23 hu p24)
   let p26:=fun hu=>k172 p25 hu
   let p27:=fun hu=>k640 hu a3 a4 a2 p26 p5
   let p28:=fun hu=>k135 p6 hu
   let p29:=nn (fun hu=>k597 p24 hu)
   let p30:=fun hu=>k604 hu
   let p31:=fun hu=>k126 p6 hu
   let p32:=nn (fun hu=>k387 p29 p30 p31 hu a4 a3 a2)
   let p33:=fun hu=>k151 p32 hu
   let p34:=nn (fun hu=>k65 p28 p33 hu)
   let p35:=fun hu=>k353 p34 hu
   let p36:=nn (fun hu=>k82 p27 hu p35)
   let p37:=fun hu=>k361 hu p36
   let p38:=fun hu=>k111 hu p25
   let p39:=fun hu=>k98 p11 hu
   let p40:=fun hu=>k628 hu p39 p24 p10
   let p41:=fun hu=>k643 hu p27 a3 a4 a2 p26 p38 p40
   let p42:=nn (fun hu=>k639 p32 hu a3 p26)
   let p43:=fun hu=>k48 p42 hu
   let p44:=fun hu=>k481 hu p41 p43 p38 p27
   k79 a1 p37 p44
  have k646:c 43 = 2 → c 49 ≠ 0 → c 18 ≠ 0 → c 8 ≠ 2 → c 10 ≠ 1 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k257 hu a0
   let p2:=nn (fun hu=>k30 a2 hu p1)
   let p3:=fun hu=>k226 hu p2
   let p4:=nn (fun hu=>k22 p0 p3 hu)
   let p5:=fun hu=>k109 hu a0
   let p6:=nn (fun hu=>k4 hu a5 p5)
   let p7:=fun hu=>k101 p6 hu
   let p8:=fun hu=>k398 hu
   let p9:=fun hu=>k187 hu a0
   let p10:=nn (fun hu=>k13 p8 hu p9)
   let p11:=fun hu=>k184 p10 hu
   let p12:=nn (fun hu=>k33 p7 p11 hu)
   k229 p4 p12
  have k647:c 8 ≠ 2 → c 55 ≠ 0 → c 10 ≠ 1 → c 52 = 1 → c 45 ≠ 0 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k178 hu a3
   let p1:=nn (fun hu=>k10 hu p0 a0)
   let p2:=fun hu=>k601 hu
   let p3:=fun hu=>k174 p1 hu
   let p4:=fun hu=>k162 p1 hu
   let p5:=fun hu=>k644 hu a5
   let p6:=nn (fun hu=>k49 a5 hu p5)
   let p7:=fun hu=>k105 hu p6
   let p8:=fun hu=>k646 hu p3 p4 a0 a2 p7
   let p9:=nn (fun hu=>k63 hu p2 p8)
   let p10:=fun hu=>k107 hu p9
   let p11:=nn (fun hu=>k4 p10 p7 hu)
   let p12:=fun hu=>k103 p11 hu
   let p13:=fun hu=>k165 p1 hu
   let p14:=fun hu=>k276 hu p6
   let p15:=nn (fun hu=>k450 p1 p12 p7 p13 hu p14)
   let p16:=nn (fun hu=>k401 p15 a0 a2 hu)
   let p17:=nn (fun hu=>k465 a3 a5 hu a0 p8)
   let p18:=fun hu=>k137 p17 hu
   let p19:=nn (fun hu=>k65 a4 hu p18)
   let p20:=fun hu=>k352 p19 hu
   let p21:=nn (fun hu=>k82 a1 p20 hu)
   k359 p16 p21
  have k648:c 6 ≠ 1 → c 48 ≠ 0 → c 40 ≠ 2 → c 3 ≠ 2 → c 16 = 0 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k462 a4 a0 a2 hu)
   let p1:=fun hu=>k113 hu p0
   let p2:=nn (fun hu=>k5 p1 hu a3)
   let p3:=nn (fun hu=>k564 a0 a4 a2 hu a5)
   let p4:=fun hu=>k359 hu p3
   let p5:=nn (fun hu=>k69 a1 hu p4)
   k117 p2 p5
  have k649:c 8 = 2 → c 10 ≠ 1 → c 16 = 0 → c 45 ≠ 0 → c 33 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k130 hu a4
   let p2:=fun hu=>k176 a0 hu
   let p3:=fun hu=>k409 hu p2 a1
   let p4:=fun hu=>k173 a0 hu
   let p5:=fun hu=>k112 hu a0
   let p6:=nn (fun hu=>k648 hu p3 p4 p5 a2 a3)
   let p7:=fun hu=>k151 p6 hu
   let p8:=nn (fun hu=>k65 a3 p7 hu)
   let p9:=fun hu=>k137 hu p8
   let p10:=nn (fun hu=>k7 hu p1 p9)
   let p11:=fun hu=>k132 p10 hu
   let p12:=fun hu=>k601 hu
   let p13:=nn (fun hu=>k63 p11 p12 hu)
   let p14:=fun hu=>k161 a0 hu
   let p15:=fun hu=>k276 hu a4
   let p16:=fun hu=>k105 hu a4
   let p17:=nn (fun hu=>k424 p13 p14 p15 p16 hu)
   let p18:=fun hu=>k21 p17 hu
   let p19:=fun hu=>k222 p17 hu
   let p20:=fun hu=>k398 hu
   let p21:=fun hu=>k187 hu p13
   let p22:=nn (fun hu=>k13 p20 hu p21)
   let p23:=fun hu=>k184 p22 hu
   let p24:=fun hu=>k484 hu p18 p19 p23
   let p25:=nn (fun hu=>k22 p0 hu p24)
   let p26:=fun hu=>k167 a0 hu
   let p27:=nn (fun hu=>k34 p19 hu p26)
   k231 p25 p27
  have k650:c 10 ≠ 1 → c 16 = 0 → c 52 = 1 → c 45 ≠ 0 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k644 hu a4
   let p1:=nn (fun hu=>k49 a4 hu p0)
   let p2:=fun hu=>k649 hu a0 a1 a3 p1
   let p3:=nn (fun hu=>k647 p2 hu a0 a2 a3 a4)
   let p4:=fun hu=>k178 hu a2
   let p5:=nn (fun hu=>k10 hu p4 p2)
   let p6:=fun hu=>k174 p5 hu
   let p7:=fun hu=>k162 p5 hu
   let p8:=fun hu=>k105 hu p1
   let p9:=fun hu=>k646 hu p6 p7 p2 a0 p8
   let p10:=nn (fun hu=>k465 a2 a4 hu p2 p9)
   let p11:=fun hu=>k137 p10 hu
   let p12:=fun hu=>k276 hu p1
   let p13:=nn (fun hu=>k557 p3 hu p4 a1 a4 p11 p0 p12)
   let p14:=nn (fun hu=>k65 a3 hu p11)
   k151 p13 p14
  have k651:c 45 = 1 → c 55 ≠ 2 → c 16 = 0 → c 8 ≠ 1 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k151 hu a0
   let p1:=fun hu=>k66 hu a0
   let p2:=nn (fun hu=>k564 p0 a2 hu a1 p1)
   let p3:=fun hu=>k352 a0 hu
   let p4:=nn (fun hu=>k82 hu p3 a1)
   let p5:=fun hu=>k357 hu p4
   let p6:=fun hu=>k317 hu p4
   let p7:=fun hu=>k67 a0 hu
   let p8:=fun hu=>k644 hu a4
   let p9:=nn (fun hu=>k49 a4 hu p8)
   let p10:=fun hu=>k276 hu p9
   k544 p2 p5 p6 a3 a4 p7 p8 p10
  have k652:c 8 ≠ 2 → c 5 ≠ 2 → c 49 ≠ 2 → c 52 = 1 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k178 hu a3
   let p1:=nn (fun hu=>k10 hu p0 a0)
   let p2:=fun hu=>k174 p1 hu
   let p3:=nn (fun hu=>k70 p2 hu a2)
   let p4:=fun hu=>k644 hu a4
   let p5:=nn (fun hu=>k49 a4 hu p4)
   let p6:=fun hu=>k105 hu p5
   let p7:=nn (fun hu=>k465 a3 a4 a1 a0 hu)
   let p8:=fun hu=>k109 hu p7
   let p9:=nn (fun hu=>k4 hu p6 p8)
   let p10:=fun hu=>k98 p9 hu
   k628 p3 p10 a0 p8
  have k653:c 11 = 0 → c 30 ≠ 2 → c 16 ≠ 2 → c 22 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k644 hu a4
   let p2:=nn (fun hu=>k49 a4 hu p1)
   let p3:=fun hu=>k130 hu p2
   let p4:=fun hu=>k204 a0 hu
   let p5:=fun hu=>k210 a0 hu
   let p6:=fun hu=>k207 a0 hu
   let p7:=fun hu=>k645 hu p5 a1 a2 a3 a4
   let p8:=nn (fun hu=>k75 p6 hu p7)
   let p9:=fun hu=>k247 hu p8
   let p10:=nn (fun hu=>k25 hu p9 a2)
   let p11:=nn (fun hu=>k650 hu p10 p8 p4 a4)
   let p12:=fun hu=>k196 p11 hu
   let p13:=nn (fun hu=>k79 p5 p12 hu)
   let p14:=fun hu=>k362 p13 hu
   let p15:=fun hu=>k178 hu p8
   let p16:=fun hu=>k651 hu p14 p10 p15 a4
   let p17:=nn (fun hu=>k65 p4 p16 hu)
   let p18:=fun hu=>k137 hu p17
   let p19:=nn (fun hu=>k7 hu p3 p18)
   let p20:=fun hu=>k132 p19 hu
   let p21:=fun hu=>k601 hu
   let p22:=nn (fun hu=>k63 p20 p21 hu)
   let p23:=fun hu=>k396 hu
   let p24:=fun hu=>k190 p11 hu
   let p25:=nn (fun hu=>k55 p23 p24 hu)
   let p26:=fun hu=>k335 p25 hu
   let p27:=nn (fun hu=>k652 hu p18 p26 p8 a4)
   let p28:=fun hu=>k161 p27 hu
   let p29:=fun hu=>k276 hu p2
   let p30:=fun hu=>k105 hu p2
   let p31:=nn (fun hu=>k424 p22 p28 p29 p30 hu)
   let p32:=fun hu=>k21 p31 hu
   let p33:=fun hu=>k222 p31 hu
   let p34:=fun hu=>k398 hu
   let p35:=fun hu=>k187 hu p22
   let p36:=nn (fun hu=>k13 p34 hu p35)
   let p37:=fun hu=>k184 p36 hu
   let p38:=fun hu=>k484 hu p32 p33 p37
   let p39:=nn (fun hu=>k22 p0 hu p38)
   let p40:=fun hu=>k167 p27 hu
   let p41:=nn (fun hu=>k34 p33 hu p40)
   k231 p39 p41
  have k654:c 5 = 0 → c 45 ≠ 2 → c 30 ≠ 2 → c 16 ≠ 2 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k598 hu)
   let p1:=fun hu=>k604 hu
   let p2:=fun hu=>k126 a0 hu
   let p3:=fun hu=>k135 a0 hu
   let p4:=nn (fun hu=>k65 p3 hu a1)
   let p5:=fun hu=>k151 hu p4
   k387 p0 p1 p2 p5 a4 a3 a2
  have k655:c 44 = 1 → c 42 ≠ 2 → c 26 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k604 hu
   let p1:=fun hu=>k324 hu a0
   let p2:=nn (fun hu=>k53 p0 p1 hu)
   let p3:=fun hu=>k343 hu a0
   let p4:=nn (fun hu=>k558 a1 hu p3 a2)
   k328 p2 p4
  have k656:c 44 ≠ 0 → c 10 ≠ 2 → c 8 = 2 → c 16 = 0 → c 44 ≠ 1 → c 33 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k243 a3 hu
   let p1:=fun hu=>k173 a2 hu
   let p2:=nn (fun hu=>k59 p0 hu p1)
   let p3:=fun hu=>k315 hu p2
   let p4:=fun hu=>k364 hu
   let p5:=nn (fun hu=>k64 a0 a4 hu)
   let p6:=fun hu=>k157 hu p5
   let p7:=nn (fun hu=>k9 p4 hu p6)
   let p8:=fun hu=>k153 p7 hu
   let p9:=nn (fun hu=>k649 a2 p8 a3 hu a5)
   let p10:=fun hu=>k351 p9 hu
   let p11:=nn (fun hu=>k594 p7 a1 a0 hu)
   let p12:=fun hu=>k361 p11 hu
   let p13:=nn (fun hu=>k82 p10 p12 hu)
   let p14:=fun hu=>k319 hu p13
   let p15:=nn (fun hu=>k47 hu p3 p14)
   let p16:=fun hu=>k113 hu p15
   let p17:=fun hu=>k176 a2 hu
   let p18:=fun hu=>k409 hu p17 p8
   let p19:=fun hu=>k359 hu p13
   let p20:=nn (fun hu=>k69 p18 hu p19)
   let p21:=fun hu=>k117 hu p20
   let p22:=fun hu=>k112 hu a2
   k5 p16 p21 p22
  have k657:c 8 = 2 → c 16 = 0 → c 18 ≠ 0 → c 11 ≠ 0 → c 33 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k243 a1 hu
   let p1:=fun hu=>k173 a0 hu
   let p2:=nn (fun hu=>k59 p0 hu p1)
   let p3:=fun hu=>k315 hu p2
   let p4:=fun hu=>k396 hu
   let p5:=fun hu=>k164 a0 hu
   let p6:=nn (fun hu=>k30 a2 hu p5)
   let p7:=fun hu=>k253 p6 hu
   let p8:=nn (fun hu=>k55 p4 p7 hu)
   let p9:=fun hu=>k191 hu p8
   let p10:=fun hu=>k199 hu a4
   let p11:=nn (fun hu=>k16 a3 p10 hu)
   let p12:=fun hu=>k203 p11 hu
   let p13:=fun hu=>k290 hu a4
   let p14:=fun hu=>k655 hu p12 p13
   let p15:=nn (fun hu=>k656 hu p9 a0 a1 p14 a4)
   let p16:=nn (fun hu=>k527 p15 p12 a3 hu)
   let p17:=fun hu=>k196 hu p16
   let p18:=nn (fun hu=>k649 a0 p17 a1 hu a4)
   let p19:=fun hu=>k351 p18 hu
   let p20:=fun hu=>k361 p16 hu
   let p21:=nn (fun hu=>k82 p19 p20 hu)
   let p22:=fun hu=>k319 hu p21
   let p23:=nn (fun hu=>k47 hu p3 p22)
   let p24:=fun hu=>k113 hu p23
   let p25:=fun hu=>k176 a0 hu
   let p26:=fun hu=>k409 hu p25 p17
   let p27:=fun hu=>k359 hu p21
   let p28:=nn (fun hu=>k69 p26 hu p27)
   let p29:=fun hu=>k117 hu p28
   let p30:=fun hu=>k112 hu a0
   k5 p24 p29 p30
  have k658:c 54 = 1 → c 18 = 1 → c 8 ≠ 2 → c 16 = 0 → c 52 = 1 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k650 p0 a3 a4 hu a5)
   let p2:=fun hu=>k351 p1 hu
   let p3:=fun hu=>k361 a0 hu
   let p4:=nn (fun hu=>k401 a1 a2 p0 hu)
   let p5:=fun hu=>k359 p4 hu
   k82 p2 p3 p5
  have k659:c 52 = 1 → c 18 ≠ 0 → c 11 ≠ 0 → c 16 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k396 hu
   let p2:=fun hu=>k178 hu a0
   let p3:=fun hu=>k247 hu a0
   let p4:=nn (fun hu=>k25 hu p3 a3)
   let p5:=fun hu=>k644 hu a4
   let p6:=nn (fun hu=>k49 a4 hu p5)
   let p7:=fun hu=>k657 hu p4 a1 a2 p6
   let p8:=nn (fun hu=>k10 hu p2 p7)
   let p9:=fun hu=>k208 hu a0
   let p10:=nn (fun hu=>k16 a2 p9 hu)
   let p11:=fun hu=>k206 p10 hu
   let p12:=fun hu=>k276 hu p6
   let p13:=nn (fun hu=>k535 p8 hu a4 p11 p5 p12)
   let p14:=fun hu=>k253 p13 hu
   let p15:=nn (fun hu=>k55 p1 p14 hu)
   let p16:=fun hu=>k191 hu p15
   let p17:=fun hu=>k658 hu p13 p7 p4 a0 a4
   let p18:=fun hu=>k212 p10 hu
   let p19:=nn (fun hu=>k79 hu p17 p18)
   let p20:=fun hu=>k348 hu p19
   let p21:=fun hu=>k594 hu p16 p20 p17
   let p22:=fun hu=>k203 p10 hu
   let p23:=fun hu=>k290 hu p6
   let p24:=fun hu=>k655 hu p22 p23
   let p25:=nn (fun hu=>k64 p20 p24 hu)
   let p26:=fun hu=>k157 hu p25
   k9 p0 p21 p26
  have k660:c 8 = 1 → c 38 ≠ 2 → c 44 ≠ 1 → c 43 ≠ 2 → c 22 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k12 a0 hu
   let p1:=nn (fun hu=>k468 hu a4 a5 p0 a1 a2 a3)
   let p2:=fun hu=>k107 hu p1
   let p3:=fun hu=>k644 hu a5
   let p4:=nn (fun hu=>k49 a5 hu p3)
   let p5:=fun hu=>k105 hu p4
   let p6:=nn (fun hu=>k4 p2 p5 hu)
   let p7:=fun hu=>k276 hu p4
   let p8:=nn (fun hu=>k467 hu a0 p7 a4 a1 a2)
   let p9:=fun hu=>k163 a0 hu
   let p10:=nn (fun hu=>k560 p8 hu p9 p5 p3 a5 a3)
   k103 p6 p10
  have k661:c 30 ≠ 2 → c 16 ≠ 2 → c 22 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k653 hu a0 a1 a2 a3
   let p1:=fun hu=>k644 hu a3
   let p2:=nn (fun hu=>k49 a3 hu p1)
   let p3:=fun hu=>k199 hu p2
   let p4:=nn (fun hu=>k16 p0 p3 hu)
   let p5:=fun hu=>k203 p4 hu
   let p6:=fun hu=>k290 hu p2
   let p7:=fun hu=>k407 hu p5 p6
   let p8:=fun hu=>k599 hu
   let p9:=fun hu=>k206 p4 hu
   let p10:=fun hu=>k654 hu p9 a0 a1 a2
   let p11:=fun hu=>k130 hu p2
   let p12:=nn (fun hu=>k7 p10 p11 hu)
   let p13:=fun hu=>k128 p12 hu
   let p14:=nn (fun hu=>k39 hu p8 p13)
   let p15:=fun hu=>k284 p14 hu
   let p16:=fun hu=>k601 hu
   let p17:=fun hu=>k134 p12 hu
   let p18:=nn (fun hu=>k63 hu p16 p17)
   let p19:=fun hu=>k255 hu p18
   let p20:=fun hu=>k659 hu p19 p0 a1 a3
   let p21:=fun hu=>k209 p4 hu
   let p22:=nn (fun hu=>k75 hu p20 p21)
   let p23:=fun hu=>k246 hu p22
   let p24:=nn (fun hu=>k25 p23 hu a1)
   let p25:=fun hu=>k241 p24 hu
   let p26:=nn (fun hu=>k54 p15 p25 hu)
   let p27:=fun hu=>k333 p26 hu
   let p28:=fun hu=>k655 hu p5 p6
   let p29:=fun hu=>k448 hu p7 p27 p28
   let p30:=fun hu=>k177 hu p22
   let p31:=fun hu=>k660 hu p27 p28 p17 a2 a3
   let p32:=nn (fun hu=>k10 p30 p31 hu)
   let p33:=fun hu=>k170 p32 hu
   let p34:=nn (fun hu=>k410 p29 p27 p24 p33 hu p21)
   let p35:=fun hu=>k312 p34 hu
   let p36:=fun hu=>k182 p32 hu
   let p37:=nn (fun hu=>k78 hu p35 p36)
   let p38:=fun hu=>k278 hu p37
   let p39:=fun hu=>k276 hu p2
   let p40:=fun hu=>k363 hu
   let p41:=fun hu=>k94 hu p34
   let p42:=nn (fun hu=>k3 p40 p41 hu)
   let p43:=fun hu=>k90 p42 hu
   k37 p38 p39 p43
  have k662:c 16 = 0 → c 5 = 2 → c 8 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k601 hu
   let p1:=fun hu=>k134 a1 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k255 hu p2
   let p4:=fun hu=>k131 a1 hu
   let p5:=nn (fun hu=>k49 a3 hu p4)
   let p6:=nn (fun hu=>k657 a2 a0 p3 hu p5)
   let p7:=fun hu=>k210 p6 hu
   let p8:=fun hu=>k204 p6 hu
   let p9:=nn (fun hu=>k649 a2 hu a0 p8 p5)
   let p10:=fun hu=>k196 p9 hu
   let p11:=nn (fun hu=>k79 p7 p10 hu)
   let p12:=fun hu=>k137 a1 hu
   let p13:=nn (fun hu=>k65 p8 hu p12)
   let p14:=fun hu=>k151 hu p13
   let p15:=fun hu=>k173 a2 hu
   let p16:=nn (fun hu=>k564 p14 a0 p15 hu p8)
   k362 p11 p16
  have k663:c 5 = 2 → c 8 = 2 → c 39 ≠ 2 → c 30 ≠ 1 → c 16 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k599 hu
   let p1:=fun hu=>k128 a0 hu
   let p2:=nn (fun hu=>k39 hu p0 p1)
   let p3:=fun hu=>k662 hu a0 a1 a5
   let p4:=nn (fun hu=>k25 p3 hu a4)
   let p5:=fun hu=>k142 hu p4
   let p6:=fun hu=>k140 a0 hu
   let p7:=fun hu=>k600 hu
   k453 p2 p5 p3 p6 p7 a2 a3
  have k664:c 8 = 2 → c 39 ≠ 2 → c 30 ≠ 1 → c 16 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k611 a0 hu
   let p2:=nn (fun hu=>k49 a4 hu p1)
   let p3:=fun hu=>k130 hu p2
   let p4:=fun hu=>k663 hu a0 a1 a2 a3 a4
   let p5:=nn (fun hu=>k7 hu p3 p4)
   let p6:=fun hu=>k132 p5 hu
   let p7:=fun hu=>k601 hu
   let p8:=nn (fun hu=>k63 p6 p7 hu)
   let p9:=fun hu=>k161 a0 hu
   let p10:=fun hu=>k182 a0 hu
   let p11:=fun hu=>k607 hu a2 p10
   let p12:=fun hu=>k105 hu p2
   let p13:=nn (fun hu=>k424 p8 p9 p11 p12 hu)
   let p14:=fun hu=>k21 p13 hu
   let p15:=fun hu=>k222 p13 hu
   let p16:=fun hu=>k398 hu
   let p17:=fun hu=>k187 hu p8
   let p18:=nn (fun hu=>k13 p16 hu p17)
   let p19:=fun hu=>k184 p18 hu
   let p20:=fun hu=>k484 hu p14 p15 p19
   let p21:=nn (fun hu=>k22 p0 hu p20)
   let p22:=fun hu=>k167 a0 hu
   let p23:=nn (fun hu=>k34 p15 hu p22)
   k231 p21 p23
  have k665:c 43 = 2 → c 8 ≠ 2 → c 53 ≠ 2 → c 33 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k105 hu a3
   let p2:=fun hu=>k109 hu a0
   let p3:=nn (fun hu=>k4 hu p1 p2)
   let p4:=fun hu=>k101 p3 hu
   let p5:=fun hu=>k398 hu
   let p6:=fun hu=>k187 hu a0
   let p7:=nn (fun hu=>k13 p5 hu p6)
   let p8:=fun hu=>k184 p7 hu
   let p9:=nn (fun hu=>k33 p4 p8 hu)
   let p10:=fun hu=>k229 hu p9
   let p11:=nn (fun hu=>k22 p0 hu p10)
   let p12:=fun hu=>k226 p11 hu
   let p13:=fun hu=>k257 hu a0
   let p14:=nn (fun hu=>k30 hu p12 p13)
   let p15:=fun hu=>k162 hu p14
   let p16:=nn (fun hu=>k10 p15 hu a1)
   let p17:=fun hu=>k181 p16 hu
   let p18:=nn (fun hu=>k78 hu p17 a2)
   let p19:=fun hu=>k278 hu p18
   let p20:=fun hu=>k276 hu a3
   let p21:=nn (fun hu=>k37 p19 p20 hu)
   let p22:=fun hu=>k235 hu p21
   let p23:=nn (fun hu=>k424 a0 p22 p20 p1 hu)
   let p24:=fun hu=>k160 p16 hu
   let p25:=nn (fun hu=>k23 hu p24 p22)
   k213 p23 p25
  have k666:c 8 = 1 → c 44 ≠ 1 → c 36 ≠ 0 → c 53 ≠ 2 → c 30 ≠ 1 → c 22 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k449 a0 hu a4 a3)
   let p1:=fun hu=>k266 hu p0
   let p2:=nn (fun hu=>k35 p1 hu a5)
   let p3:=nn (fun hu=>k467 a3 a0 a6 a5 hu a1)
   let p4:=fun hu=>k333 hu p3
   let p5:=nn (fun hu=>k54 a2 hu p4)
   k264 p2 p5
  have k667:c 8 ≠ 1 → c 52 ≠ 2 → c 45 ≠ 2 → c 18 ≠ 0 → c 8 ≠ 2 → c 16 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k10 hu a0 a4)
   let p1:=fun hu=>k177 p0 hu
   let p2:=nn (fun hu=>k75 p1 hu a1)
   let p3:=nn (fun hu=>k659 p2 a3 hu a5 a6)
   let p4:=fun hu=>k204 p3 hu
   let p5:=nn (fun hu=>k65 p4 hu a2)
   let p6:=fun hu=>k210 p3 hu
   let p7:=fun hu=>k644 hu a6
   let p8:=nn (fun hu=>k49 a6 hu p7)
   let p9:=fun hu=>k276 hu p8
   let p10:=nn (fun hu=>k535 p0 hu a6 a2 p7 p9)
   let p11:=fun hu=>k247 hu p2
   let p12:=nn (fun hu=>k25 hu p11 a5)
   let p13:=fun hu=>k658 hu p10 a4 p12 p2 a6
   let p14:=nn (fun hu=>k79 p6 p13 hu)
   let p15:=fun hu=>k362 p14 hu
   k651 p5 p15 p12 a0 a6
  have k668:c 16 ≠ 2 → c 22 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k599 hu
   let p1:=fun hu=>k601 hu
   let p2:=nn (fun hu=>k661 hu a0 a1 a2)
   let p3:=fun hu=>k307 p2 hu
   let p4:=fun hu=>k46 hu p2
   let p5:=fun hu=>k664 hu p3 p4 a0 a2
   let p6:=fun hu=>k313 p2 hu
   let p7:=fun hu=>k644 hu a2
   let p8:=nn (fun hu=>k49 a2 hu p7)
   let p9:=fun hu=>k665 hu p5 p6 p8
   let p10:=nn (fun hu=>k63 hu p1 p9)
   let p11:=fun hu=>k132 hu p10
   let p12:=fun hu=>k130 hu p8
   let p13:=nn (fun hu=>k7 p11 p12 hu)
   let p14:=fun hu=>k128 p13 hu
   let p15:=nn (fun hu=>k39 hu p0 p14)
   let p16:=fun hu=>k140 p13 hu
   let p17:=fun hu=>k137 p13 hu
   let p18:=fun hu=>k255 hu p10
   let p19:=nn (fun hu=>k667 hu p16 p17 p18 p5 a0 a2)
   let p20:=fun hu=>k178 p19 hu
   let p21:=nn (fun hu=>k75 hu p20 p16)
   let p22:=fun hu=>k246 hu p21
   let p23:=fun hu=>k600 hu
   let p24:=nn (fun hu=>k453 p15 hu p22 p16 p23 p3 p4)
   let p25:=nn (fun hu=>k25 p22 hu a0)
   k142 p24 p25
  have k669:c 52 = 0 → c 52 ≠ 2 → c 16 ≠ 1 → c 22 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k599 hu
   let p1:=fun hu=>k138 hu a0
   let p2:=nn (fun hu=>k7 p1 a4 hu)
   let p3:=fun hu=>k128 p2 hu
   let p4:=nn (fun hu=>k39 hu p0 p3)
   let p5:=fun hu=>k272 hu a0
   let p6:=nn (fun hu=>k35 p5 hu a3)
   let p7:=nn (fun hu=>k528 p6 hu a2 a1)
   k284 p4 p7
  have k670:c 54 ≠ 1 → c 44 ≠ 1 → c 42 ≠ 2 → c 11 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k527 hu a2 a3 a0
   let p2:=fun hu=>k594 hu a4 p1 a0
   let p3:=nn (fun hu=>k9 p0 p2 hu)
   let p4:=nn (fun hu=>k64 p1 a1 hu)
   k157 p3 p4
  have k671:c 5 = 2 → c 8 = 0 → c 8 ≠ 2 → c 6 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=fun hu=>k131 a0 hu
   let p2:=nn (fun hu=>k49 a4 hu p1)
   let p3:=fun hu=>k276 hu p2
   let p4:=nn (fun hu=>k535 a1 hu a4 p0 p1 p3)
   let p5:=fun hu=>k599 hu
   let p6:=fun hu=>k128 a0 hu
   let p7:=nn (fun hu=>k39 hu p5 p6)
   let p8:=fun hu=>k144 hu p7
   let p9:=nn (fun hu=>k8 p8 hu a3)
   let p10:=fun hu=>k151 p9 hu
   let p11:=nn (fun hu=>k65 hu p10 p0)
   let p12:=fun hu=>k204 hu p11
   let p13:=fun hu=>k199 hu p2
   let p14:=nn (fun hu=>k16 p12 p13 hu)
   let p15:=fun hu=>k203 p14 hu
   let p16:=fun hu=>k290 hu p2
   let p17:=fun hu=>k655 hu p15 p16
   let p18:=fun hu=>k396 hu
   let p19:=fun hu=>k253 p4 hu
   let p20:=nn (fun hu=>k55 p18 p19 hu)
   let p21:=fun hu=>k191 hu p20
   let p22:=nn (fun hu=>k670 hu p17 p15 p12 p21)
   let p23:=fun hu=>k196 hu p22
   let p24:=nn (fun hu=>k401 p4 a2 p23 hu)
   let p25:=fun hu=>k351 p11 hu
   let p26:=fun hu=>k361 p22 hu
   let p27:=nn (fun hu=>k82 p25 p26 hu)
   k359 p24 p27
  have k672:c 8 ≠ 2 → c 22 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k668 hu a1 a2)
   let p1:=fun hu=>k248 p0 hu
   let p2:=fun hu=>k28 hu p0
   let p3:=fun hu=>k644 hu a2
   let p4:=nn (fun hu=>k49 a2 hu p3)
   let p5:=fun hu=>k130 hu p4
   let p6:=fun hu=>k669 hu p1 p2 a1 p5
   let p7:=nn (fun hu=>k75 p6 hu p1)
   let p8:=fun hu=>k178 hu p7
   let p9:=nn (fun hu=>k10 hu p8 a0)
   let p10:=fun hu=>k143 hu p0
   let p11:=fun hu=>k671 hu p9 a0 p10 a2
   let p12:=nn (fun hu=>k465 p7 a2 p11 a0 hu)
   let p13:=fun hu=>k174 p9 hu
   let p14:=fun hu=>k162 p9 hu
   let p15:=fun hu=>k105 hu p4
   let p16:=nn (fun hu=>k646 p12 p13 p14 a0 hu p15)
   let p17:=nn (fun hu=>k652 a0 p11 hu p7 a2)
   let p18:=fun hu=>k356 hu p17
   let p19:=fun hu=>k71 hu p17
   k614 p16 p18 p19
  have k673:c 43 = 2 → c 8 = 2 → c 33 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k395 hu
   let p1:=fun hu=>k161 a1 hu
   let p2:=fun hu=>k276 hu a2
   let p3:=fun hu=>k105 hu a2
   let p4:=nn (fun hu=>k424 a0 p1 p2 p3 hu)
   let p5:=fun hu=>k21 p4 hu
   let p6:=fun hu=>k222 p4 hu
   let p7:=fun hu=>k398 hu
   let p8:=fun hu=>k187 hu a0
   let p9:=nn (fun hu=>k13 p7 hu p8)
   let p10:=fun hu=>k184 p9 hu
   let p11:=fun hu=>k484 hu p5 p6 p10
   let p12:=nn (fun hu=>k22 p0 hu p11)
   let p13:=fun hu=>k167 a1 hu
   let p14:=nn (fun hu=>k34 p6 hu p13)
   k231 p12 p14
  have k674:c 22 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k599 hu
   let p1:=fun hu=>k601 hu
   let p2:=nn (fun hu=>k672 hu a0 a1)
   let p3:=fun hu=>k644 hu a1
   let p4:=nn (fun hu=>k49 a1 hu p3)
   let p5:=fun hu=>k673 hu p2 p4
   let p6:=nn (fun hu=>k63 hu p1 p5)
   let p7:=fun hu=>k132 hu p6
   let p8:=fun hu=>k130 hu p4
   let p9:=nn (fun hu=>k7 p7 p8 hu)
   let p10:=fun hu=>k128 p9 hu
   let p11:=nn (fun hu=>k39 hu p0 p10)
   let p12:=nn (fun hu=>k668 hu a0 a1)
   let p13:=fun hu=>k27 hu p12
   let p14:=fun hu=>k179 p2 hu
   let p15:=fun hu=>k600 hu
   let p16:=fun hu=>k170 p2 hu
   let p17:=fun hu=>k28 hu p12
   let p18:=fun hu=>k669 hu p14 p17 a0 p8
   let p19:=nn (fun hu=>k75 p18 hu p14)
   let p20:=fun hu=>k273 hu p19
   let p21:=nn (fun hu=>k35 hu p20 a0)
   let p22:=fun hu=>k266 p21 hu
   let p23:=nn (fun hu=>k57 p22 hu p16)
   let p24:=fun hu=>k306 hu p23
   let p25:=nn (fun hu=>k453 p11 hu p13 p14 p15 p16 p24)
   let p26:=fun hu=>k148 p25 hu
   let p27:=fun hu=>k151 p25 hu
   let p28:=fun hu=>k137 p9 hu
   let p29:=nn (fun hu=>k65 hu p27 p28)
   let p30:=fun hu=>k351 p29 hu
   let p31:=fun hu=>k204 hu p29
   let p32:=fun hu=>k199 hu p4
   let p33:=nn (fun hu=>k16 p31 p32 hu)
   let p34:=fun hu=>k203 p33 hu
   let p35:=fun hu=>k290 hu p4
   let p36:=fun hu=>k655 hu p34 p35
   let p37:=fun hu=>k396 hu
   let p38:=fun hu=>k255 hu p6
   let p39:=fun hu=>k164 p2 hu
   let p40:=nn (fun hu=>k30 p38 hu p39)
   let p41:=fun hu=>k253 p40 hu
   let p42:=nn (fun hu=>k55 p37 p41 hu)
   let p43:=fun hu=>k191 hu p42
   let p44:=nn (fun hu=>k670 hu p36 p34 p31 p43)
   let p45:=fun hu=>k361 p44 hu
   let p46:=nn (fun hu=>k82 p30 p45 hu)
   let p47:=fun hu=>k319 hu p46
   let p48:=nn (fun hu=>k47 hu p26 p47)
   let p49:=fun hu=>k113 hu p48
   let p50:=fun hu=>k176 p2 hu
   let p51:=fun hu=>k196 hu p44
   let p52:=fun hu=>k409 hu p50 p51
   let p53:=fun hu=>k359 hu p46
   let p54:=nn (fun hu=>k69 p52 hu p53)
   let p55:=fun hu=>k117 hu p54
   let p56:=fun hu=>k112 hu p2
   k5 p49 p55 p56
  have k675:c 1 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k3 hu a0 a1)
   k363 p0
  have k676:c 9 ≠ 2 → c 9 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k13 hu a1 a0)
   let p1:=fun hu=>k119 hu p0
   k394 p1
  have k677:c 13 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k22 hu a0 a1)
   let p1:=fun hu=>k120 hu p0
   k394 p1
  have k678:c 24 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k39 a0 hu a1)
   let p1:=fun hu=>k282 p0 hu
   k598 p1
  have k679:c 35 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k53 hu a0 a1)
   let p1:=fun hu=>k329 p0 hu
   k603 p1
  have k680:c 37 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k55 hu a0 a1)
   let p1:=fun hu=>k124 hu p0
   k394 p1
  have k681:c 38 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k56 a0 hu a1)
   let p1:=fun hu=>k298 hu p0
   k598 p1
  have k682:c 43 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k63 a0 hu a1)
   let p1:=fun hu=>k301 hu p0
   k598 p1
  have k683:c 41 = 0 → c 50 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k600 hu
   let p1:=fun hu=>k604 hu
   k432 a0 a1 p0 p1
  have k684:c 14 ≠ 2 → c 18 ≠ 1 → c 8 = 0 → c 21 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k438 a2 a4 a0 hu a3 a1)
   k601 p0
  have k685:c 6 ≠ 1 → c 24 = 0 → c 52 ≠ 2 → c 30 ≠ 1 → c 16 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k453 a1 a0 a4 a2 hu a5 a3)
   k600 p0
  have k686:c 8 = 2 → c 33 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k611 a0 hu
   let p1:=nn (fun hu=>k49 a1 hu p0)
   let p2:=fun hu=>k673 hu a0 p1
   let p3:=nn (fun hu=>k682 hu p2)
   let p4:=fun hu=>k132 hu p3
   let p5:=fun hu=>k130 hu p1
   let p6:=nn (fun hu=>k7 p4 p5 hu)
   let p7:=fun hu=>k128 p6 hu
   let p8:=nn (fun hu=>k678 hu p7)
   let p9:=fun hu=>k144 hu p8
   let p10:=fun hu=>k662 hu p6 a0 a1
   let p11:=fun hu=>k284 p8 hu
   let p12:=nn (fun hu=>k674 hu a1)
   let p13:=fun hu=>k265 p12 hu
   let p14:=nn (fun hu=>k54 p11 hu p13)
   let p15:=fun hu=>k241 hu p14
   let p16:=nn (fun hu=>k25 p10 p15 hu)
   let p17:=fun hu=>k143 hu p16
   let p18:=nn (fun hu=>k8 p9 hu p17)
   let p19:=fun hu=>k148 p18 hu
   let p20:=fun hu=>k151 p18 hu
   let p21:=fun hu=>k137 p6 hu
   let p22:=nn (fun hu=>k65 hu p20 p21)
   let p23:=fun hu=>k351 p22 hu
   let p24:=fun hu=>k204 hu p22
   let p25:=fun hu=>k199 hu p1
   let p26:=nn (fun hu=>k16 p24 p25 hu)
   let p27:=fun hu=>k203 p26 hu
   let p28:=fun hu=>k290 hu p1
   let p29:=fun hu=>k655 hu p27 p28
   let p30:=fun hu=>k255 hu p3
   let p31:=fun hu=>k164 a0 hu
   let p32:=nn (fun hu=>k30 p30 hu p31)
   let p33:=fun hu=>k253 p32 hu
   let p34:=nn (fun hu=>k680 p33 hu)
   let p35:=fun hu=>k191 hu p34
   let p36:=nn (fun hu=>k670 hu p29 p27 p24 p35)
   let p37:=fun hu=>k361 p36 hu
   let p38:=nn (fun hu=>k82 p23 p37 hu)
   let p39:=fun hu=>k319 hu p38
   let p40:=nn (fun hu=>k47 hu p19 p39)
   let p41:=fun hu=>k113 hu p40
   let p42:=fun hu=>k176 a0 hu
   let p43:=fun hu=>k196 hu p36
   let p44:=fun hu=>k409 hu p42 p43
   let p45:=fun hu=>k359 hu p38
   let p46:=nn (fun hu=>k69 p44 hu p45)
   let p47:=fun hu=>k117 hu p46
   let p48:=fun hu=>k112 hu a0
   k5 p41 p47 p48
  have k687:c 45 = 0 → c 54 ≠ 0 → c 55 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k351 a0 hu
   let p1:=nn (fun hu=>k82 p0 hu a2)
   let p2:=fun hu=>k361 hu p1
   let p3:=fun hu=>k204 hu a0
   let p4:=nn (fun hu=>k16 p3 a3 hu)
   let p5:=fun hu=>k212 p4 hu
   k79 a1 p2 p5
  have k688:c 16 ≠ 2 → c 43 = 0 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k674 hu a2)
   let p1:=fun hu=>k274 p0 hu
   let p2:=fun hu=>k132 hu a1
   let p3:=fun hu=>k644 hu a2
   let p4:=nn (fun hu=>k49 a2 hu p3)
   let p5:=fun hu=>k130 hu p4
   let p6:=nn (fun hu=>k7 p2 p5 hu)
   let p7:=fun hu=>k137 p6 hu
   let p8:=fun hu=>k255 hu a1
   let p9:=fun hu=>k686 hu a2
   let p10:=nn (fun hu=>k667 hu p1 p7 p8 p9 a0 a2)
   let p11:=fun hu=>k178 p10 hu
   let p12:=nn (fun hu=>k75 hu p11 p1)
   let p13:=fun hu=>k246 hu p12
   let p14:=fun hu=>k128 p6 hu
   let p15:=nn (fun hu=>k678 hu p14)
   let p16:=fun hu=>k284 p15 hu
   let p17:=fun hu=>k265 p0 hu
   let p18:=nn (fun hu=>k54 p16 hu p17)
   let p19:=fun hu=>k241 hu p18
   k25 p13 p19 a0
  have k689:c 43 = 0 → c 33 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k132 hu a0
   let p1:=fun hu=>k644 hu a1
   let p2:=nn (fun hu=>k49 a1 hu p1)
   let p3:=fun hu=>k130 hu p2
   let p4:=nn (fun hu=>k7 p0 p3 hu)
   let p5:=fun hu=>k128 p4 hu
   let p6:=nn (fun hu=>k678 hu p5)
   let p7:=fun hu=>k144 hu p6
   let p8:=nn (fun hu=>k688 hu a0 a1)
   let p9:=fun hu=>k143 hu p8
   let p10:=nn (fun hu=>k8 p7 hu p9)
   let p11:=fun hu=>k151 p10 hu
   let p12:=fun hu=>k137 p4 hu
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=fun hu=>k351 p13 hu
   let p15:=fun hu=>k686 hu a1
   let p16:=fun hu=>k671 p4 hu p15 p9 a1
   let p17:=nn (fun hu=>k10 p16 hu p15)
   let p18:=fun hu=>k163 p17 hu
   let p19:=fun hu=>k631 hu p14 p18 a1
   let p20:=fun hu=>k178 p17 hu
   let p21:=fun hu=>k248 p8 hu
   let p22:=nn (fun hu=>k75 hu p20 p21)
   let p23:=fun hu=>k207 hu p22
   let p24:=fun hu=>k199 hu p2
   let p25:=nn (fun hu=>k16 p23 p24 hu)
   let p26:=fun hu=>k203 p25 hu
   let p27:=fun hu=>k290 hu p2
   let p28:=fun hu=>k655 hu p26 p27
   let p29:=nn (fun hu=>k670 p19 p28 p26 p23 hu)
   let p30:=fun hu=>k27 hu p8
   let p31:=fun hu=>k172 p17 hu
   let p32:=nn (fun hu=>k420 p10 p30 p31 hu)
   let p33:=fun hu=>k111 hu p17
   let p34:=nn (fun hu=>k537 p32 p33 hu p14)
   k194 p29 p34
  have k690:c 33 ≠ 2 → c 33 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k49 a1 hu a0)
   let p1:=fun hu=>k105 hu p0
   let p2:=fun hu=>k689 hu a1
   let p3:=nn (fun hu=>k682 p2 hu)
   let p4:=fun hu=>k109 hu p3
   let p5:=nn (fun hu=>k4 hu p1 p4)
   let p6:=fun hu=>k101 p5 hu
   let p7:=fun hu=>k187 hu p3
   let p8:=nn (fun hu=>k676 p7 hu)
   let p9:=fun hu=>k184 p8 hu
   let p10:=nn (fun hu=>k33 p6 p9 hu)
   let p11:=fun hu=>k229 hu p10
   let p12:=nn (fun hu=>k677 hu p11)
   let p13:=fun hu=>k226 p12 hu
   let p14:=nn (fun hu=>k674 hu a1)
   let p15:=fun hu=>k686 hu a1
   let p16:=nn (fun hu=>k665 p3 p15 hu p0)
   let p17:=fun hu=>k313 hu p16
   let p18:=nn (fun hu=>k636 p14 p17 hu)
   let p19:=fun hu=>k169 hu p18
   let p20:=nn (fun hu=>k10 hu p19 p15)
   let p21:=fun hu=>k165 p20 hu
   let p22:=fun hu=>k162 p20 hu
   k399 p13 p21 p22 p2 a1 p16
  have k691:c 33 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k644 hu a0
   k690 p0 a0
  have k692:c 33 = 2 → False :=fun a0=>
   let p0:=fun hu=>k50 hu a0
   k644 a0 p0
  have k693:c 2 = 0 → False :=fun a0=>
   let p0:=fun hu=>k104 a0 hu
   let p1:=fun hu=>k644 hu p0
   k690 p1 p0
  have k694:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=fun hu=>k644 hu p0
   k690 p1 p0
  have k695:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=fun hu=>k644 hu p0
   k690 p1 p0
  have k696:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=fun hu=>k644 hu p0
   k690 p1 p0
  have k697:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=fun hu=>k644 hu p0
   k690 p1 p0
  have k698:c 18 = 1 → c 20 ≠ 1 → c 54 ≠ 1 → c 8 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k697 hu
   let p1:=fun hu=>k692 hu
   let p2:=fun hu=>k159 a3 hu
   let p3:=fun hu=>k226 hu a0
   let p4:=nn (fun hu=>k677 p3 hu)
   let p5:=fun hu=>k165 a3 hu
   let p6:=nn (fun hu=>k484 p4 hu p5 a1)
   let p7:=fun hu=>k215 p6 hu
   let p8:=nn (fun hu=>k23 p2 hu p7)
   let p9:=fun hu=>k234 p8 hu
   let p10:=fun hu=>k584 hu p1 p9
   let p11:=nn (fun hu=>k41 p0 p10 hu)
   let p12:=fun hu=>k294 p11 hu
   let p13:=fun hu=>k655 hu p12 p10
   let p14:=fun hu=>k695 hu
   let p15:=fun hu=>k253 a0 hu
   let p16:=nn (fun hu=>k680 p15 hu)
   let p17:=fun hu=>k191 hu p16
   k670 a2 p13 p12 p14 p17
  have k699:c 23 = 2 → c 12 ≠ 2 → c 19 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k260 hu a0
   let p1:=nn (fun hu=>k32 hu a2 p0)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k235 hu a0
   let p4:=nn (fun hu=>k23 a3 hu p3)
   let p5:=fun hu=>k214 hu p4
   k20 p2 p5 a1
  have k700:c 2 = 1 → c 5 ≠ 2 → c 8 = 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k171 a2 hu
   let p1:=fun hu=>k695 hu
   let p2:=fun hu=>k177 a2 hu
   let p3:=fun hu=>k694 hu
   let p4:=nn (fun hu=>k7 p3 hu a1)
   let p5:=fun hu=>k139 p4 hu
   let p6:=nn (fun hu=>k75 p2 p5 hu)
   let p7:=fun hu=>k209 hu p6
   let p8:=nn (fun hu=>k16 p1 hu p7)
   let p9:=fun hu=>k211 p8 hu
   let p10:=fun hu=>k165 a2 hu
   let p11:=fun hu=>k162 a2 hu
   let p12:=fun hu=>k102 a0 hu
   let p13:=fun hu=>k698 hu p12 p9 a2
   let p14:=nn (fun hu=>k30 p11 p13 hu)
   let p15:=fun hu=>k227 hu p14
   let p16:=nn (fun hu=>k677 hu p15)
   let p17:=fun hu=>k231 p16 hu
   let p18:=nn (fun hu=>k34 p10 p17 hu)
   let p19:=fun hu=>k224 hu p18
   let p20:=fun hu=>k202 p8 hu
   let p21:=fun hu=>k696 hu
   let p22:=fun hu=>k99 a0 hu
   let p23:=fun hu=>k159 a2 hu
   let p24:=fun hu=>k699 hu p19 p22 p23
   let p25:=nn (fun hu=>k37 p21 hu p24)
   let p26:=fun hu=>k89 hu p25
   let p27:=nn (fun hu=>k675 p26 hu)
   let p28:=fun hu=>k97 p27 hu
   let p29:=nn (fun hu=>k568 a3 p0 p9 hu p19 p12 p11 p20 p28)
   let p30:=nn (fun hu=>k486 a2 p20 hu p12 p11 p25 p9)
   let p31:=fun hu=>k248 hu p6
   let p32:=fun hu=>k274 hu p6
   let p33:=fun hu=>k95 p27 hu
   let p34:=nn (fun hu=>k640 p30 p31 p32 p33 hu a1)
   k315 p29 p34
  have k701:c 23 = 1 → c 5 ≠ 2 → c 8 = 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k171 a2 hu
   let p1:=nn (fun hu=>k691 hu)
   let p2:=fun hu=>k38 a0 hu
   let p3:=fun hu=>k403 p1 p2 hu
   let p4:=fun hu=>k159 a2 hu
   let p5:=fun hu=>k234 hu a0
   let p6:=nn (fun hu=>k23 p4 p5 hu)
   let p7:=fun hu=>k215 hu p6
   let p8:=fun hu=>k162 a2 hu
   let p9:=fun hu=>k693 hu
   let p10:=fun hu=>k495 hu p8 p9 a3 a0
   let p11:=fun hu=>k697 hu
   let p12:=fun hu=>k89 hu a0
   let p13:=nn (fun hu=>k675 p12 hu)
   let p14:=fun hu=>k92 p13 hu
   let p15:=nn (fun hu=>k41 p11 hu p14)
   let p16:=fun hu=>k293 p15 hu
   let p17:=fun hu=>k97 p13 hu
   let p18:=nn (fun hu=>k568 a3 p0 p3 hu p7 p10 p8 p16 p17)
   let p19:=nn (fun hu=>k486 a2 p16 hu p10 p8 a0 p3)
   let p20:=fun hu=>k177 a2 hu
   let p21:=fun hu=>k694 hu
   let p22:=nn (fun hu=>k7 p21 hu a1)
   let p23:=fun hu=>k139 p22 hu
   let p24:=nn (fun hu=>k75 p20 p23 hu)
   let p25:=fun hu=>k248 hu p24
   let p26:=fun hu=>k274 hu p24
   let p27:=fun hu=>k95 p13 hu
   let p28:=nn (fun hu=>k640 p19 p25 p26 p27 hu a1)
   k315 p18 p28
  have k702:c 5 ≠ 2 → c 8 = 0 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k695 hu
   let p1:=fun hu=>k177 a1 hu
   let p2:=fun hu=>k694 hu
   let p3:=nn (fun hu=>k7 p2 hu a0)
   let p4:=fun hu=>k139 p3 hu
   let p5:=nn (fun hu=>k75 p1 p4 hu)
   let p6:=fun hu=>k209 hu p5
   let p7:=nn (fun hu=>k16 p0 hu p6)
   let p8:=fun hu=>k211 p7 hu
   let p9:=fun hu=>k697 hu
   let p10:=fun hu=>k692 hu
   let p11:=fun hu=>k701 hu a0 a1 a2
   let p12:=fun hu=>k584 hu p10 p11
   let p13:=nn (fun hu=>k41 p9 p12 hu)
   let p14:=fun hu=>k294 p13 hu
   let p15:=fun hu=>k655 hu p14 p12
   let p16:=fun hu=>k693 hu
   let p17:=fun hu=>k700 hu a0 a1 a2
   let p18:=nn (fun hu=>k4 p16 p17 hu)
   let p19:=fun hu=>k103 p18 hu
   let p20:=fun hu=>k165 a1 hu
   let p21:=nn (fun hu=>k450 a1 p19 p17 p20 hu p11)
   let p22:=fun hu=>k253 p21 hu
   let p23:=nn (fun hu=>k680 p22 hu)
   let p24:=fun hu=>k191 hu p23
   k670 p8 p15 p14 p0 p24
  have k703:c 10 = 2 → c 23 = 2 → c 8 = 0 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k235 hu a1
   let p1:=fun hu=>k15 hu a0
   let p2:=fun hu=>k194 a0 hu
   let p3:=fun hu=>k401 hu a3 p1 p2
   let p4:=fun hu=>k165 a2 hu
   let p5:=nn (fun hu=>k684 p0 p3 a2 p4 hu)
   let p6:=fun hu=>k99 p5 hu
   let p7:=fun hu=>k159 a2 hu
   let p8:=nn (fun hu=>k699 a1 hu p6 p7)
   let p9:=fun hu=>k191 a0 hu
   let p10:=nn (fun hu=>k680 hu p9)
   let p11:=fun hu=>k381 hu p10 a3
   let p12:=nn (fun hu=>k34 p4 p11 hu)
   k224 p8 p12
  have k704:c 48 = 2 → c 54 = 1 → c 11 ≠ 1 → c 6 ≠ 0 → c 45 ≠ 2 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k80 hu a1
   let p1:=fun hu=>k359 a0 hu
   let p2:=fun hu=>k687 hu p0 p1 a2
   let p3:=nn (fun hu=>k65 p2 hu a4)
   let p4:=fun hu=>k151 hu p3
   let p5:=nn (fun hu=>k8 a3 p4 hu)
   let p6:=fun hu=>k361 a1 hu
   let p7:=nn (fun hu=>k82 hu p6 p1)
   let p8:=fun hu=>k317 hu p7
   let p9:=fun hu=>k118 hu a0
   let p10:=nn (fun hu=>k5 a5 hu p9)
   let p11:=fun hu=>k114 p10 hu
   let p12:=nn (fun hu=>k47 p8 p11 hu)
   k149 p5 p12
  have k705:c 23 ≠ 1 → c 8 = 0 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 a1 hu
   let p1:=fun hu=>k162 a1 hu
   let p2:=fun hu=>k697 hu
   let p3:=fun hu=>k692 hu
   let p4:=fun hu=>k584 hu p3 a0
   let p5:=nn (fun hu=>k41 p2 p4 hu)
   let p6:=fun hu=>k294 p5 hu
   let p7:=fun hu=>k655 hu p6 p4
   let p8:=fun hu=>k695 hu
   let p9:=fun hu=>k696 hu
   let p10:=nn (fun hu=>k37 p9 a0 hu)
   let p11:=fun hu=>k703 hu p10 a1 a2
   let p12:=nn (fun hu=>k670 hu p7 p6 p8 p11)
   let p13:=fun hu=>k196 hu p12
   let p14:=fun hu=>k177 a1 hu
   let p15:=nn (fun hu=>k702 hu a1 a2)
   let p16:=fun hu=>k140 p15 hu
   let p17:=nn (fun hu=>k75 p14 hu p16)
   let p18:=fun hu=>k208 hu p17
   let p19:=fun hu=>k128 p15 hu
   let p20:=nn (fun hu=>k678 hu p19)
   let p21:=fun hu=>k144 hu p20
   let p22:=fun hu=>k137 p15 hu
   let p23:=fun hu=>k110 hu a1
   let p24:=fun hu=>k704 hu p12 p18 p21 p22 p23
   let p25:=fun hu=>k401 hu a2 p13 p24
   let p26:=nn (fun hu=>k30 p1 p25 hu)
   let p27:=fun hu=>k227 hu p26
   let p28:=nn (fun hu=>k677 hu p27)
   let p29:=fun hu=>k231 p28 hu
   let p30:=fun hu=>k235 hu p10
   let p31:=nn (fun hu=>k684 p30 p25 a1 p0 hu)
   let p32:=fun hu=>k99 p31 hu
   let p33:=fun hu=>k159 a1 hu
   let p34:=nn (fun hu=>k699 p10 hu p32 p33)
   let p35:=fun hu=>k224 p34 hu
   k34 p0 p29 p35
  have k706:c 8 = 0 → c 8 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=fun hu=>k693 hu
   let p2:=nn (fun hu=>k705 hu a0 a1)
   let p3:=fun hu=>k495 hu p0 p1 a1 p2
   let p4:=nn (fun hu=>k691 hu)
   let p5:=fun hu=>k38 p2 hu
   let p6:=fun hu=>k403 p4 p5 hu
   let p7:=fun hu=>k698 hu p3 p6 a0
   let p8:=nn (fun hu=>k30 p0 p7 hu)
   let p9:=fun hu=>k254 p8 hu
   let p10:=nn (fun hu=>k680 hu p9)
   let p11:=fun hu=>k190 hu p10
   let p12:=fun hu=>k697 hu
   let p13:=fun hu=>k89 hu p2
   let p14:=nn (fun hu=>k675 p13 hu)
   let p15:=fun hu=>k92 p14 hu
   let p16:=nn (fun hu=>k41 p12 hu p15)
   let p17:=fun hu=>k293 p16 hu
   let p18:=fun hu=>k97 p14 hu
   let p19:=fun hu=>k485 hu p11 p17 p18
   let p20:=fun hu=>k695 hu
   let p21:=fun hu=>k177 a0 hu
   let p22:=nn (fun hu=>k702 hu a0 a1)
   let p23:=fun hu=>k140 p22 hu
   let p24:=nn (fun hu=>k75 p21 hu p23)
   let p25:=fun hu=>k208 hu p24
   let p26:=nn (fun hu=>k16 p20 p25 hu)
   let p27:=fun hu=>k212 p26 hu
   k79 p19 p6 p27
  have k707:c 1 = 2 → c 11 = 2 → c 54 ≠ 1 → c 8 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k175 a3 hu
   let p1:=fun hu=>k111 hu a3
   let p2:=fun hu=>k206 a1 hu
   let p3:=fun hu=>k697 hu
   let p4:=fun hu=>k92 a0 hu
   let p5:=nn (fun hu=>k41 p3 hu p4)
   let p6:=fun hu=>k293 p5 hu
   let p7:=fun hu=>k18 hu a1
   let p8:=fun hu=>k97 a0 hu
   let p9:=nn (fun hu=>k506 hu p0 p1 p2 p6 p7 p8 a2)
   let p10:=fun hu=>k178 a3 hu
   let p11:=fun hu=>k209 a1 hu
   let p12:=nn (fun hu=>k75 hu p10 p11)
   let p13:=fun hu=>k246 hu p12
   let p14:=fun hu=>k172 a3 hu
   let p15:=fun hu=>k12 a3 hu
   let p16:=nn (fun hu=>k621 p9 hu p1 a0 p15)
   let p17:=fun hu=>k48 p16 hu
   k420 p9 p13 p14 p17
  have k708:c 11 = 2 → c 54 ≠ 1 → c 8 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k178 a2 hu
   let p1:=fun hu=>k209 a0 hu
   let p2:=nn (fun hu=>k75 hu p0 p1)
   let p3:=fun hu=>k246 hu p2
   let p4:=fun hu=>k172 a2 hu
   let p5:=fun hu=>k111 hu a2
   let p6:=fun hu=>k203 a0 hu
   let p7:=fun hu=>k707 hu a0 a1 a2
   let p8:=nn (fun hu=>k675 hu p7)
   let p9:=fun hu=>k91 p8 hu
   let p10:=fun hu=>k655 hu p6 p9
   let p11:=fun hu=>k18 hu a0
   let p12:=nn (fun hu=>k670 a1 p10 p6 p11 hu)
   let p13:=fun hu=>k194 p12 hu
   let p14:=fun hu=>k212 a0 hu
   let p15:=nn (fun hu=>k79 hu a1 p14)
   let p16:=fun hu=>k360 p15 hu
   let p17:=fun hu=>k537 hu p5 p13 p16
   let p18:=fun hu=>k420 hu p3 p4 p17
   let p19:=fun hu=>k94 p8 hu
   let p20:=fun hu=>k696 hu
   let p21:=fun hu=>k89 p8 hu
   let p22:=nn (fun hu=>k37 p20 p21 hu)
   let p23:=fun hu=>k280 p22 hu
   let p24:=nn (fun hu=>k449 a2 hu p19 p23)
   let p25:=fun hu=>k58 p24 hu
   let p26:=fun hu=>k685 p18 hu p1 p19 p3 p25
   let p27:=nn (fun hu=>k678 p26 hu)
   let p28:=fun hu=>k146 hu p27
   let p29:=nn (fun hu=>k8 hu p18 p28)
   let p30:=fun hu=>k150 p29 hu
   let p31:=fun hu=>k694 hu
   let p32:=fun hu=>k128 hu p27
   let p33:=nn (fun hu=>k7 p31 hu p32)
   let p34:=fun hu=>k136 p33 hu
   let p35:=fun hu=>k206 a0 hu
   k65 p30 p34 p35
  have k709:c 6 = 0 → c 32 ≠ 2 → c 55 ≠ 0 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k47 p0 hu a1)
   let p2:=fun hu=>k318 p1 hu
   let p3:=fun hu=>k150 a0 hu
   let p4:=nn (fun hu=>k65 p3 a3 hu)
   let p5:=fun hu=>k353 p4 hu
   k82 a2 p2 p5
  have k710:c 16 = 0 → c 26 ≠ 1 → c 8 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k696 hu
   let p1:=fun hu=>k697 hu
   let p2:=nn (fun hu=>k41 p1 a1 hu)
   let p3:=fun hu=>k92 hu p2
   let p4:=nn (fun hu=>k675 hu p3)
   let p5:=fun hu=>k89 p4 hu
   let p6:=nn (fun hu=>k37 p0 p5 hu)
   let p7:=fun hu=>k294 p2 hu
   let p8:=fun hu=>k655 hu p7 a1
   let p9:=fun hu=>k240 a0 hu
   let p10:=fun hu=>k94 p4 hu
   let p11:=fun hu=>k246 a0 hu
   let p12:=fun hu=>k178 a2 hu
   let p13:=nn (fun hu=>k75 p11 p12 hu)
   let p14:=fun hu=>k274 hu p13
   let p15:=nn (fun hu=>k666 a2 p8 p9 hu p10 p14 p5)
   k280 p6 p15
  have k711:c 26 ≠ 1 → c 54 ≠ 1 → c 8 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k697 hu
   let p1:=nn (fun hu=>k41 p0 a0 hu)
   let p2:=fun hu=>k294 p1 hu
   let p3:=fun hu=>k655 hu p2 a0
   let p4:=fun hu=>k111 hu a2
   let p5:=fun hu=>k695 hu
   let p6:=nn (fun hu=>k670 a1 p3 p2 p5 hu)
   let p7:=fun hu=>k194 p6 hu
   let p8:=fun hu=>k197 p6 hu
   let p9:=nn (fun hu=>k79 hu a1 p8)
   let p10:=fun hu=>k360 p9 hu
   let p11:=fun hu=>k537 hu p4 p7 p10
   let p12:=fun hu=>k708 hu a1 a2
   let p13:=nn (fun hu=>k16 p5 hu p12)
   let p14:=fun hu=>k205 p13 hu
   let p15:=fun hu=>k709 hu p11 p10 p14
   let p16:=fun hu=>k710 hu a0 a2
   let p17:=fun hu=>k172 a2 hu
   let p18:=fun hu=>k420 hu p16 p17 p11
   let p19:=nn (fun hu=>k8 p15 p18 hu)
   let p20:=fun hu=>k146 p19 hu
   let p21:=nn (fun hu=>k678 hu p20)
   let p22:=fun hu=>k284 p21 hu
   let p23:=fun hu=>k696 hu
   let p24:=fun hu=>k92 hu p1
   let p25:=nn (fun hu=>k675 hu p24)
   let p26:=fun hu=>k89 p25 hu
   let p27:=nn (fun hu=>k37 p23 p26 hu)
   let p28:=fun hu=>k280 p27 hu
   let p29:=fun hu=>k94 p25 hu
   let p30:=nn (fun hu=>k449 a2 hu p29 p28)
   let p31:=fun hu=>k58 p30 hu
   let p32:=nn (fun hu=>k685 p18 p21 hu p29 p16 p31)
   let p33:=fun hu=>k274 hu p32
   k666 a2 p3 p22 p28 p29 p33 p26
  have k712:c 54 ≠ 1 → c 8 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k695 hu
   let p1:=fun hu=>k708 hu a0 a1
   let p2:=nn (fun hu=>k16 p0 hu p1)
   let p3:=fun hu=>k169 a1 hu
   let p4:=nn (fun hu=>k711 hu a0 a1)
   let p5:=fun hu=>k91 hu p4
   let p6:=nn (fun hu=>k675 p5 hu)
   let p7:=fun hu=>k622 hu p3 p6
   let p8:=fun hu=>k178 a1 hu
   let p9:=fun hu=>k42 p4 hu
   let p10:=fun hu=>k642 hu p7 p8 p9 p1
   let p11:=fun hu=>k95 p6 hu
   let p12:=fun hu=>k172 a1 hu
   let p13:=fun hu=>k175 a1 hu
   let p14:=fun hu=>k111 hu a1
   let p15:=fun hu=>k612 hu p10 p13 p14 p7 p6 p1
   let p16:=nn (fun hu=>k75 p15 p8 hu)
   let p17:=fun hu=>k140 hu p16
   let p18:=fun hu=>k640 hu p10 p7 p11 p12 p17
   let p19:=fun hu=>k643 hu p18 p10 p7 p11 p12 p14 p13
   let p20:=fun hu=>k97 p6 hu
   let p21:=nn (fun hu=>k615 p2 hu p19 p20)
   let p22:=fun hu=>k205 p2 hu
   let p23:=fun hu=>k573 hu p21 p19 p14 p22
   let p24:=nn (fun hu=>k638 hu p23 p10 p7 p11)
   let p25:=nn (fun hu=>k639 p24 hu p10 p12)
   let p26:=nn (fun hu=>k481 p21 p19 hu p14 p18)
   k48 p25 p26
  have k713:c 8 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k712 hu a0)
   let p1:=fun hu=>k80 hu p0
   let p2:=fun hu=>k163 a0 hu
   let p3:=fun hu=>k455 a0 p2 p0 hu
   let p4:=fun hu=>k211 hu p0
   let p5:=fun hu=>k687 hu p1 p3 p4
   let p6:=fun hu=>k695 hu
   let p7:=nn (fun hu=>k16 p6 p4 hu)
   let p8:=fun hu=>k206 p7 hu
   let p9:=nn (fun hu=>k65 p5 hu p8)
   let p10:=fun hu=>k151 hu p9
   let p11:=fun hu=>k694 hu
   let p12:=fun hu=>k136 hu p9
   let p13:=nn (fun hu=>k7 p11 p12 hu)
   let p14:=fun hu=>k128 p13 hu
   let p15:=nn (fun hu=>k678 hu p14)
   let p16:=fun hu=>k209 p7 hu
   let p17:=nn (fun hu=>k691 hu)
   let p18:=nn (fun hu=>k403 p17 hu p0)
   let p19:=fun hu=>k90 hu p18
   let p20:=nn (fun hu=>k675 hu p19)
   let p21:=fun hu=>k94 p20 hu
   let p22:=fun hu=>k692 hu
   let p23:=fun hu=>k38 hu p18
   let p24:=fun hu=>k584 hu p22 p23
   let p25:=fun hu=>k710 hu p24 a0
   let p26:=fun hu=>k280 p18 hu
   let p27:=nn (fun hu=>k449 a0 hu p21 p26)
   let p28:=fun hu=>k58 p27 hu
   k685 p10 p15 p16 p21 p25 p28
  have k714:c 26 ≠ 1 → c 49 ≠ 2 → c 54 ≠ 1 → c 55 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k697 hu
   let p1:=nn (fun hu=>k41 p0 a0 hu)
   let p2:=fun hu=>k294 p1 hu
   let p3:=fun hu=>k655 hu p2 a0
   let p4:=fun hu=>k695 hu
   let p5:=nn (fun hu=>k670 a2 p3 p2 p4 hu)
   let p6:=fun hu=>k197 p5 hu
   let p7:=nn (fun hu=>k79 hu a2 p6)
   let p8:=fun hu=>k360 p7 hu
   let p9:=fun hu=>k15 hu p5
   let p10:=fun hu=>k409 hu a1 p9
   let p11:=fun hu=>k194 p5 hu
   let p12:=nn (fun hu=>k69 p10 hu p11)
   let p13:=fun hu=>k358 p12 hu
   k82 p8 p13 a3
  have k715:c 8 = 2 → c 32 = 2 → c 6 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k149 hu a1
   let p1:=fun hu=>k176 a0 hu
   let p2:=fun hu=>k695 hu
   let p3:=nn (fun hu=>k8 hu a2 p0)
   let p4:=fun hu=>k150 p3 hu
   let p5:=fun hu=>k694 hu
   let p6:=fun hu=>k144 p3 hu
   let p7:=nn (fun hu=>k678 p6 hu)
   let p8:=fun hu=>k128 hu p7
   let p9:=nn (fun hu=>k7 p5 hu p8)
   let p10:=fun hu=>k136 p9 hu
   let p11:=nn (fun hu=>k65 p4 p10 hu)
   let p12:=fun hu=>k206 hu p11
   let p13:=nn (fun hu=>k16 p2 hu p12)
   let p14:=fun hu=>k211 p13 hu
   let p15:=fun hu=>k319 a1 hu
   let p16:=nn (fun hu=>k714 hu p1 p14 p15)
   let p17:=fun hu=>k611 a0 hu
   let p18:=nn (fun hu=>k584 p16 p17 hu)
   let p19:=fun hu=>k182 a0 hu
   let p20:=nn (fun hu=>k607 p18 hu p19)
   let p21:=fun hu=>k306 p20 hu
   let p22:=fun hu=>k91 hu p16
   let p23:=nn (fun hu=>k675 p22 hu)
   let p24:=fun hu=>k622 hu p21 p23
   let p25:=fun hu=>k46 p20 hu
   let p26:=nn (fun hu=>k638 a2 p0 hu p24 p25)
   let p27:=fun hu=>k139 p9 hu
   let p28:=fun hu=>k42 p16 hu
   k642 p26 p24 p27 p28 p12
  have k716:c 8 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k706 hu a0
   let p1:=fun hu=>k713 hu
   k10 p0 p1 a0
  have k717:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k112 a0 hu
   k716 p0
  have k718:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k164 hu a0
   k716 p0
  have k719:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k170 hu a0
   k716 p0
  have k720:c 40 = 2 → False :=fun a0=>
   let p0:=fun hu=>k173 hu a0
   k716 p0
  have k721:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k176 hu a0
   k716 p0
  have k722:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k179 hu a0
   k716 p0
  have k723:c 53 = 2 → False :=fun a0=>
   let p0:=fun hu=>k182 hu a0
   k716 p0
  have k724:c 26 = 1 → c 6 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k716 hu)
   let p1:=fun hu=>k692 hu
   let p2:=nn (fun hu=>k584 a0 p1 hu)
   let p3:=fun hu=>k723 hu
   let p4:=nn (fun hu=>k607 p2 hu p3)
   let p5:=fun hu=>k306 p4 hu
   let p6:=fun hu=>k91 hu a0
   let p7:=nn (fun hu=>k675 p6 hu)
   let p8:=fun hu=>k97 p7 hu
   let p9:=fun hu=>k683 hu p8
   let p10:=fun hu=>k309 p4 hu
   let p11:=nn (fun hu=>k60 p9 p10 hu)
   let p12:=fun hu=>k338 hu p11
   let p13:=nn (fun hu=>k681 hu p12)
   let p14:=fun hu=>k331 hu p13
   let p15:=fun hu=>k719 hu
   let p16:=nn (fun hu=>k57 hu p5 p15)
   let p17:=fun hu=>k266 hu p16
   let p18:=fun hu=>k622 hu p5 p7
   let p19:=nn (fun hu=>k35 p17 hu p18)
   let p20:=fun hu=>k273 p19 hu
   let p21:=fun hu=>k95 p7 hu
   let p22:=fun hu=>k488 hu p5 p14 p12 p20 p21
   let p23:=nn (fun hu=>k638 a1 hu p22 p18 p21)
   let p24:=fun hu=>k152 p23 hu
   let p25:=fun hu=>k722 hu
   let p26:=nn (fun hu=>k528 p19 p14 hu p25)
   let p27:=fun hu=>k26 hu p26
   let p28:=fun hu=>k695 hu
   let p29:=nn (fun hu=>k691 hu)
   let p30:=fun hu=>k90 p7 hu
   let p31:=fun hu=>k403 p29 p30 hu
   let p32:=nn (fun hu=>k590 p0 hu p24 a1 p27 p28 p31)
   let p33:=fun hu=>k293 a0 hu
   let p34:=fun hu=>k720 hu
   let p35:=fun hu=>k717 hu
   let p36:=fun hu=>k515 hu a1 p33 p24 p27 p34 p35 p8
   let p37:=nn (fun hu=>k79 p36 p31 hu)
   k197 p32 p37
  have k725:c 54 ≠ 1 → c 6 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k716 hu)
   let p1:=fun hu=>k715 p0 hu a1
   let p2:=fun hu=>k724 hu a1
   let p3:=fun hu=>k721 hu
   let p4:=nn (fun hu=>k714 p2 p3 a0 hu)
   let p5:=fun hu=>k83 hu p4
   let p6:=fun hu=>k694 hu
   let p7:=fun hu=>k697 hu
   let p8:=nn (fun hu=>k41 p7 p2 hu)
   let p9:=fun hu=>k294 p8 hu
   let p10:=fun hu=>k655 hu p9 p2
   let p11:=fun hu=>k695 hu
   let p12:=nn (fun hu=>k670 a0 p10 p9 p11 hu)
   let p13:=fun hu=>k191 p12 hu
   let p14:=nn (fun hu=>k680 hu p13)
   let p15:=fun hu=>k253 hu p14
   let p16:=fun hu=>k718 hu
   let p17:=nn (fun hu=>k30 hu p15 p16)
   let p18:=fun hu=>k255 p17 hu
   let p19:=nn (fun hu=>k682 p18 hu)
   let p20:=fun hu=>k134 hu p19
   let p21:=nn (fun hu=>k7 p6 hu p20)
   let p22:=fun hu=>k136 p21 hu
   let p23:=fun hu=>k709 hu p1 p5 p22
   let p24:=fun hu=>k722 hu
   let p25:=fun hu=>k92 hu p8
   let p26:=nn (fun hu=>k675 hu p25)
   let p27:=fun hu=>k94 p26 hu
   let p28:=fun hu=>k720 hu
   let p29:=fun hu=>k15 hu p12
   let p30:=fun hu=>k409 hu p3 p29
   let p31:=fun hu=>k194 p12 hu
   let p32:=nn (fun hu=>k69 p30 hu p31)
   let p33:=fun hu=>k117 hu p32
   let p34:=fun hu=>k717 hu
   let p35:=nn (fun hu=>k5 hu p33 p34)
   let p36:=fun hu=>k113 p35 hu
   let p37:=fun hu=>k462 hu a1 p28 p36
   let p38:=fun hu=>k719 hu
   let p39:=fun hu=>k685 a1 hu p24 p27 p37 p38
   let p40:=nn (fun hu=>k678 p39 hu)
   let p41:=fun hu=>k146 hu p40
   k8 p23 a1 p41
  have k726:c 6 = 0 → c 45 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k694 hu
   let p1:=fun hu=>k150 a0 hu
   let p2:=nn (fun hu=>k65 p1 hu a1)
   let p3:=fun hu=>k136 hu p2
   let p4:=fun hu=>k144 a0 hu
   let p5:=nn (fun hu=>k678 p4 hu)
   let p6:=fun hu=>k128 hu p5
   k7 p0 p3 p6
  have k727:c 6 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k695 hu
   let p1:=nn (fun hu=>k725 hu a0)
   let p2:=fun hu=>k211 hu p1
   let p3:=nn (fun hu=>k16 p0 p2 hu)
   let p4:=fun hu=>k206 p3 hu
   let p5:=fun hu=>k726 hu p4
   let p6:=nn (fun hu=>k8 p5 a0 hu)
   let p7:=fun hu=>k146 p6 hu
   let p8:=nn (fun hu=>k678 hu p7)
   let p9:=fun hu=>k722 hu
   let p10:=fun hu=>k697 hu
   let p11:=fun hu=>k724 hu a0
   let p12:=nn (fun hu=>k41 p10 p11 hu)
   let p13:=fun hu=>k92 hu p12
   let p14:=nn (fun hu=>k675 hu p13)
   let p15:=fun hu=>k94 p14 hu
   let p16:=fun hu=>k719 hu
   let p17:=nn (fun hu=>k685 a0 p8 p9 p15 hu p16)
   let p18:=fun hu=>k720 hu
   let p19:=nn (fun hu=>k462 p17 a0 p18 hu)
   let p20:=fun hu=>k113 hu p19
   let p21:=fun hu=>k717 hu
   let p22:=nn (fun hu=>k5 p20 hu p21)
   let p23:=fun hu=>k721 hu
   let p24:=fun hu=>k196 hu p1
   let p25:=fun hu=>k409 hu p23 p24
   let p26:=nn (fun hu=>k648 a0 p25 p18 p21 p17 hu)
   let p27:=fun hu=>k80 hu p1
   let p28:=nn (fun hu=>k687 p26 p27 hu p2)
   let p29:=fun hu=>k359 hu p28
   let p30:=nn (fun hu=>k69 p25 hu p29)
   k117 p22 p30
  have k728:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k142 hu a0
   k727 p0
  have k729:c 32 = 1 → False :=fun a0=>
   let p0:=fun hu=>k148 hu a0
   k727 p0
  have k730:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k151 hu a0
   k727 p0
  have k731:c 54 = 1 → c 3 ≠ 0 → c 11 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k721 hu
   let p1:=fun hu=>k196 hu a0
   let p2:=fun hu=>k409 hu p0 p1
   let p3:=fun hu=>k717 hu
   let p4:=nn (fun hu=>k5 a1 hu p3)
   let p5:=fun hu=>k117 p4 hu
   let p6:=fun hu=>k726 hu a3
   let p7:=fun hu=>k704 hu a0 a2 p6 a3 a1
   k69 p2 p5 p7
  have k732:c 26 = 1 → c 22 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k692 hu
   let p1:=nn (fun hu=>k584 a0 p0 hu)
   let p2:=fun hu=>k723 hu
   let p3:=nn (fun hu=>k607 p1 hu p2)
   let p4:=fun hu=>k306 p3 hu
   let p5:=fun hu=>k91 hu a0
   let p6:=nn (fun hu=>k675 p5 hu)
   let p7:=fun hu=>k622 hu p4 p6
   let p8:=nn (fun hu=>k35 hu a1 p7)
   let p9:=fun hu=>k719 hu
   let p10:=nn (fun hu=>k57 hu p4 p9)
   k266 p8 p10
  have k733:c 11 = 2 → c 5 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=fun hu=>k128 a1 hu
   let p2:=nn (fun hu=>k678 hu p1)
   let p3:=fun hu=>k284 p2 hu
   let p4:=fun hu=>k728 hu
   let p5:=fun hu=>k140 a1 hu
   let p6:=fun hu=>k528 hu p3 p4 p5
   let p7:=fun hu=>k732 hu p6
   let p8:=fun hu=>k655 hu p0 p7
   let p9:=fun hu=>k18 hu a0
   let p10:=fun hu=>k134 a1 hu
   let p11:=nn (fun hu=>k682 hu p10)
   let p12:=fun hu=>k255 hu p11
   let p13:=fun hu=>k718 hu
   let p14:=nn (fun hu=>k30 p12 hu p13)
   let p15:=fun hu=>k253 p14 hu
   let p16:=nn (fun hu=>k680 p15 hu)
   let p17:=fun hu=>k191 hu p16
   let p18:=nn (fun hu=>k670 hu p8 p0 p9 p17)
   let p19:=fun hu=>k19 hu a0
   let p20:=fun hu=>k137 a1 hu
   let p21:=nn (fun hu=>k731 p18 hu p19 p20)
   let p22:=fun hu=>k113 p21 hu
   let p23:=fun hu=>k729 hu
   let p24:=nn (fun hu=>k47 p22 p23 hu)
   let p25:=fun hu=>k730 hu
   let p26:=nn (fun hu=>k65 hu p25 p20)
   let p27:=fun hu=>k80 hu p18
   let p28:=nn (fun hu=>k687 p26 p27 hu p19)
   k319 p24 p28
  have k734:c 5 = 2 → False :=fun a0=>
   let p0:=fun hu=>k695 hu
   let p1:=fun hu=>k733 hu a0
   let p2:=nn (fun hu=>k16 p0 hu p1)
   let p3:=fun hu=>k211 p2 hu
   let p4:=fun hu=>k697 hu
   let p5:=fun hu=>k128 a0 hu
   let p6:=nn (fun hu=>k678 hu p5)
   let p7:=fun hu=>k284 p6 hu
   let p8:=fun hu=>k728 hu
   let p9:=fun hu=>k140 a0 hu
   let p10:=fun hu=>k528 hu p7 p8 p9
   let p11:=fun hu=>k732 hu p10
   let p12:=nn (fun hu=>k41 p4 p11 hu)
   let p13:=fun hu=>k294 p12 hu
   let p14:=fun hu=>k655 hu p13 p11
   let p15:=nn (fun hu=>k670 p3 p14 p13 p0 hu)
   let p16:=fun hu=>k134 a0 hu
   let p17:=nn (fun hu=>k682 hu p16)
   let p18:=fun hu=>k255 hu p17
   let p19:=fun hu=>k718 hu
   let p20:=nn (fun hu=>k30 p18 hu p19)
   let p21:=fun hu=>k253 p20 hu
   let p22:=nn (fun hu=>k680 p21 hu)
   k191 p15 p22
  have k735:c 5 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k694 hu
   let p1:=fun hu=>k734 hu
   k7 p0 a0 p1
  have k736:c 52 = 1 → False :=fun a0=>
   let p0:=fun hu=>k139 hu a0
   k735 p0
  have k737:c 52 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k736 hu
   let p1:=fun hu=>k722 hu
   k75 a0 p0 p1
  have k738:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k246 a0 hu
   k737 p0
  have k739:c 16 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k738 hu
   let p1:=fun hu=>k728 hu
   k25 p0 p1 a0
  have k740:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k242 hu a0
   k739 p0
  have k741:c 54 ≠ 1 → c 26 ≠ 1 → c 42 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k729 hu
   let p1:=fun hu=>k721 hu
   let p2:=nn (fun hu=>k714 a1 p1 a0 hu)
   let p3:=fun hu=>k319 hu p2
   let p4:=nn (fun hu=>k47 hu p0 p3)
   let p5:=fun hu=>k113 hu p4
   let p6:=fun hu=>k695 hu
   let p7:=nn (fun hu=>k670 a0 a3 a2 p6 hu)
   let p8:=fun hu=>k15 hu p7
   let p9:=fun hu=>k409 hu p1 p8
   let p10:=fun hu=>k194 p7 hu
   let p11:=nn (fun hu=>k69 p9 hu p10)
   let p12:=fun hu=>k117 hu p11
   let p13:=fun hu=>k717 hu
   k5 p5 p12 p13
  have k742:c 45 ≠ 2 → c 54 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k211 hu a1
   let p1:=nn (fun hu=>k731 a1 hu p0 a0)
   let p2:=fun hu=>k113 p1 hu
   let p3:=fun hu=>k729 hu
   let p4:=nn (fun hu=>k47 p2 p3 hu)
   let p5:=fun hu=>k730 hu
   let p6:=nn (fun hu=>k65 hu p5 a0)
   let p7:=fun hu=>k80 hu a1
   let p8:=nn (fun hu=>k687 p6 p7 hu p0)
   k319 p4 p8
  have k743:c 54 = 1 → False :=fun a0=>
   let p0:=fun hu=>k695 hu
   let p1:=fun hu=>k211 hu a0
   let p2:=nn (fun hu=>k16 p0 p1 hu)
   let p3:=nn (fun hu=>k742 hu a0)
   k206 p2 p3
  have k744:c 42 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k743 hu
   let p1:=nn (fun hu=>k741 p0 hu a0 a1)
   let p2:=fun hu=>k91 hu p1
   let p3:=nn (fun hu=>k675 p2 hu)
   let p4:=fun hu=>k695 hu
   let p5:=fun hu=>k527 hu a0 p4 p0
   let p6:=fun hu=>k293 p1 hu
   let p7:=nn (fun hu=>k482 a1 p5 p6 hu)
   k97 p3 p7
  have k745:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k697 hu
   let p1:=fun hu=>k294 hu a0
   let p2:=nn (fun hu=>k41 p0 hu p1)
   let p3:=fun hu=>k722 hu
   let p4:=fun hu=>k728 hu
   let p5:=fun hu=>k347 a0 hu
   let p6:=fun hu=>k683 hu p5
   let p7:=fun hu=>k620 hu p3 p4 p6
   k732 p2 p7
  have k746:c 44 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k744 hu a0)
   k745 p0
  have k747:c 35 = 1 → False :=fun a0=>
   let p0:=fun hu=>k324 a0 hu
   let p1:=nn (fun hu=>k744 hu p0)
   k745 p1
  have k748:c 26 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k746 hu)
   let p1:=fun hu=>k745 hu
   k655 p0 p1 a0
  have k749:c 38 = 2 → False :=fun a0=>
   let p0:=fun hu=>k322 hu a0
   let p1:=nn (fun hu=>k679 hu p0)
   k747 p1
  have k750:c 36 = 1 → False :=fun a0=>
   let p0:=fun hu=>k264 hu a0
   let p1:=fun hu=>k732 hu p0
   k748 p1
  have k751:c 36 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k750 hu
   let p1:=fun hu=>k740 hu
   k54 a0 p0 p1
  have k752:c 38 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k681 a0 hu)
   k749 p0
  have k753:False :=
   let p0:=nn (fun hu=>k751 hu)
   let p1:=nn (fun hu=>k752 hu)
   k331 p0 p1
  exact k753
