import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27809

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

end PEqualNP.Outside.L_lib_27809

open PEqualNP.Outside.L_lib_27809 in
theorem PEqualNP.Outside.L_lib_27809 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 11), (0, 38), (0, 49), (0, 53), (1, 5), (1, 26), (1, 31), (1, 34), (2, 8), (2, 11), (2, 40), (2, 53), (3, 18), (3, 33), (3, 52), (4, 12), (4, 36), (4, 48), (4, 52), (5, 29), (5, 35), (5, 39), (6, 17), (6, 40), (6, 53), (7, 30), (7, 37), (7, 42), (7, 50), (8, 21), (8, 29), (8, 45), (9, 25), (9, 37), (9, 41), (9, 54), (10, 33), (10, 48), (10, 50), (10, 52), (11, 29), (11, 39), (12, 16), (12, 20), (12, 41), (13, 21), (13, 26), (13, 27), (13, 34), (14, 18), (14, 19), (14, 24), (15, 17), (15, 28), (15, 35), (16, 18), (16, 52), (17, 22), (17, 26), (17, 27), (17, 31), (17, 47), (18, 20), (18, 30), (18, 39), (18, 42), (18, 44), (18, 55), (19, 36), (19, 44), (19, 48), (20, 43), (21, 32), (21, 40), (22, 38), (22, 53), (23, 25), (23, 33), (23, 37), (23, 50), (24, 42), (24, 48), (24, 50), (25, 49), (25, 55), (27, 40), (28, 46), (28, 47), (28, 51), (29, 46), (30, 43), (31, 35), (32, 34), (32, 45), (32, 49), (33, 55), (34, 39), (35, 46), (36, 41), (36, 54), (37, 43), (38, 47), (38, 51), (41, 43), (44, 54), (45, 46), (45, 51), (49, 51), (49, 54)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 18) (col0 39) (col0 n)
  have h : ∀ e ∈ [(0, 11), (0, 38), (0, 49), (0, 53), (1, 5), (1, 26), (1, 31), (1, 34), (2, 8), (2, 11), (2, 40), (2, 53), (3, 18), (3, 33), (3, 52), (4, 12), (4, 36), (4, 48), (4, 52), (5, 29), (5, 35), (5, 39), (6, 17), (6, 40), (6, 53), (7, 30), (7, 37), (7, 42), (7, 50), (8, 21), (8, 29), (8, 45), (9, 25), (9, 37), (9, 41), (9, 54), (10, 33), (10, 48), (10, 50), (10, 52), (11, 29), (11, 39), (12, 16), (12, 20), (12, 41), (13, 21), (13, 26), (13, 27), (13, 34), (14, 18), (14, 19), (14, 24), (15, 17), (15, 28), (15, 35), (16, 18), (16, 52), (17, 22), (17, 26), (17, 27), (17, 31), (17, 47), (18, 20), (18, 30), (18, 39), (18, 42), (18, 44), (18, 55), (19, 36), (19, 44), (19, 48), (20, 43), (21, 32), (21, 40), (22, 38), (22, 53), (23, 25), (23, 33), (23, 37), (23, 50), (24, 42), (24, 48), (24, 50), (25, 49), (25, 55), (27, 40), (28, 46), (28, 47), (28, 51), (29, 46), (30, 43), (31, 35), (32, 34), (32, 45), (32, 49), (33, 55), (34, 39), (35, 46), (36, 41), (36, 54), (37, 43), (38, 47), (38, 51), (41, 43), (44, 54), (45, 46), (45, 51), (49, 51), (49, 54)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 18) (col0 39) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 18 = 0 := perm_left (col0 18) (col0 39)
  have cv0 : c 39 = 1 := perm_right (col0 18) (col0 39) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e108 := (peel h).1
  have k0 : c 18 ≠ 0 → False := fun h => h cu0
  have k1 : c 39 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k8 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k14 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k15 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k16 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k17 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k18 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k19 : c 13 = 0 → c 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k22 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k26 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k27 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k28 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k29 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k30 : c 23 = 0 → c 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k31 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k33 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k34 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k35 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k36 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k37 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k38 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k39 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k40 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k41 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k42 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k43 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k44 : c 35 = 1 → c 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k45 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k46 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k47 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k48 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k49 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k50 : c 41 = 1 → c 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k51 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k52 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k53 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k54 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k55 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k56 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k58 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k59 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k60 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k61 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k62 : c 50 = 0 → c 50 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k63 : c 50 = 1 → c 50 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k64 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k65 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k66 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k67 : c 54 ≠ 0 → c 54 ≠ 1 → c 54 ≠ 2 → False := fun h0 h1 h2 => fc (c 54) h0 h1 h2
  have k68 : c 55 ≠ 0 → c 55 ≠ 1 → c 55 ≠ 2 → False := fun h0 h1 h2 => fc (c 55) h0 h1 h2
  have k69 : c 0 = 2 → c 11 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k70 : c 0 = 1 → c 38 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k71 : c 0 = 2 → c 38 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k72 : c 0 = 0 → c 49 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k73 : c 0 = 1 → c 53 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k74 : c 0 = 2 → c 53 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k75 : c 1 = 0 → c 5 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k76 : c 1 = 2 → c 5 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k77 : c 1 = 0 → c 26 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k78 : c 1 = 1 → c 26 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k79 : c 1 = 2 → c 26 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k80 : c 1 = 0 → c 31 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k81 : c 1 = 1 → c 31 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k82 : c 1 = 2 → c 31 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k83 : c 1 = 0 → c 34 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k84 : c 1 = 2 → c 34 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k85 : c 2 = 0 → c 8 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k86 : c 2 = 1 → c 8 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k87 : c 2 = 2 → c 8 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k88 : c 2 = 0 → c 11 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k89 : c 2 = 2 → c 11 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k90 : c 2 = 0 → c 40 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k91 : c 2 = 1 → c 40 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k92 : c 2 = 2 → c 40 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k93 : c 2 = 0 → c 53 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k94 : c 2 = 1 → c 53 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k95 : c 2 = 2 → c 53 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k96 : c 3 = 0 → c 18 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k97 : c 3 = 1 → c 33 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k98 : c 3 = 2 → c 33 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k99 : c 3 = 1 → c 52 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k100 : c 3 = 2 → c 52 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k101 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k102 : c 4 = 1 → c 12 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k103 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k104 : c 4 = 0 → c 36 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k105 : c 4 = 1 → c 36 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k106 : c 4 = 2 → c 36 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k107 : c 4 = 0 → c 48 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k108 : c 4 = 1 → c 48 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k109 : c 4 = 2 → c 48 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k110 : c 4 = 0 → c 52 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k111 : c 4 = 1 → c 52 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k112 : c 4 = 2 → c 52 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k113 : c 5 = 0 → c 29 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k114 : c 5 = 2 → c 29 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k115 : c 5 = 0 → c 35 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k116 : c 5 = 2 → c 35 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k117 : c 5 = 1 → c 39 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k118 : c 6 = 0 → c 17 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k119 : c 6 = 1 → c 17 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k120 : c 6 = 2 → c 17 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k121 : c 6 = 0 → c 40 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k122 : c 6 = 1 → c 40 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k123 : c 6 = 2 → c 40 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k124 : c 6 = 0 → c 53 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k125 : c 6 = 1 → c 53 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k126 : c 6 = 2 → c 53 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k127 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k128 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k129 : c 7 = 0 → c 37 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k130 : c 7 = 1 → c 37 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k131 : c 7 = 2 → c 37 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k132 : c 7 = 1 → c 42 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k133 : c 7 = 2 → c 42 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k134 : c 7 = 0 → c 50 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k135 : c 7 = 1 → c 50 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k136 : c 7 = 2 → c 50 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k137 : c 8 = 0 → c 21 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k138 : c 8 = 1 → c 21 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k139 : c 8 = 2 → c 21 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k140 : c 8 = 0 → c 29 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k141 : c 8 = 1 → c 29 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k142 : c 8 = 2 → c 29 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k143 : c 8 = 0 → c 45 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k144 : c 8 = 1 → c 45 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k145 : c 8 = 2 → c 45 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k146 : c 9 = 0 → c 25 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k147 : c 9 = 1 → c 25 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k148 : c 9 = 2 → c 25 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k149 : c 9 = 0 → c 37 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k150 : c 9 = 1 → c 37 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k151 : c 9 = 2 → c 37 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k152 : c 9 = 0 → c 41 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k153 : c 9 = 1 → c 41 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k154 : c 9 = 2 → c 41 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k155 : c 9 = 0 → c 54 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k156 : c 9 = 1 → c 54 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k157 : c 9 = 2 → c 54 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k158 : c 10 = 0 → c 33 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k159 : c 10 = 1 → c 33 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k160 : c 10 = 2 → c 33 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k161 : c 10 = 0 → c 48 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k162 : c 10 = 1 → c 48 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k163 : c 10 = 2 → c 48 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k164 : c 10 = 0 → c 50 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k165 : c 10 = 1 → c 50 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k166 : c 10 = 2 → c 50 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k167 : c 10 = 0 → c 52 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k168 : c 10 = 1 → c 52 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k169 : c 10 = 2 → c 52 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k170 : c 11 = 0 → c 29 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k171 : c 11 = 2 → c 29 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k172 : c 11 = 1 → c 39 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k173 : c 12 = 1 → c 16 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k174 : c 12 = 2 → c 16 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k175 : c 12 = 1 → c 20 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k176 : c 12 = 2 → c 20 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k177 : c 12 = 0 → c 41 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k178 : c 12 = 1 → c 41 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k179 : c 12 = 2 → c 41 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k180 : c 13 = 0 → c 21 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k181 : c 13 = 1 → c 21 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k182 : c 13 = 2 → c 21 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k183 : c 13 = 0 → c 26 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k184 : c 13 = 1 → c 26 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k185 : c 13 = 2 → c 26 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k186 : c 13 = 0 → c 27 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k187 : c 13 = 1 → c 27 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k188 : c 13 = 2 → c 27 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k189 : c 13 = 0 → c 34 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k190 : c 13 = 2 → c 34 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k191 : c 14 = 0 → c 18 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k192 : c 14 = 1 → c 19 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k193 : c 14 = 2 → c 19 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k194 : c 14 = 1 → c 24 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k195 : c 14 = 2 → c 24 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k196 : c 15 = 0 → c 17 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k197 : c 15 = 1 → c 17 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k198 : c 15 = 2 → c 17 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k199 : c 15 = 0 → c 28 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k200 : c 15 = 1 → c 28 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k201 : c 15 = 2 → c 28 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k202 : c 15 = 0 → c 35 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k203 : c 15 = 1 → c 35 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k204 : c 15 = 2 → c 35 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k205 : c 16 = 0 → c 18 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k206 : c 16 = 1 → c 52 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k207 : c 16 = 2 → c 52 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k208 : c 17 = 1 → c 22 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k209 : c 17 = 2 → c 22 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k210 : c 17 = 0 → c 26 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k211 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k212 : c 17 = 0 → c 27 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k213 : c 17 = 1 → c 27 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k214 : c 17 = 2 → c 27 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k215 : c 17 = 0 → c 31 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k216 : c 17 = 2 → c 31 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k217 : c 17 = 1 → c 47 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k218 : c 17 = 2 → c 47 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k219 : c 18 = 0 → c 20 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k220 : c 18 = 0 → c 30 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k221 : c 18 = 0 → c 42 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k222 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k223 : c 18 = 0 → c 55 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k224 : c 19 = 0 → c 36 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k225 : c 19 = 1 → c 36 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k226 : c 19 = 2 → c 36 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k227 : c 19 = 1 → c 44 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k228 : c 19 = 2 → c 44 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k229 : c 19 = 0 → c 48 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k230 : c 19 = 1 → c 48 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k231 : c 19 = 2 → c 48 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k232 : c 20 = 1 → c 43 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k233 : c 20 = 2 → c 43 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k234 : c 21 = 1 → c 32 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k235 : c 21 = 2 → c 32 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k236 : c 21 = 0 → c 40 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k237 : c 21 = 1 → c 40 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k238 : c 21 = 2 → c 40 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k239 : c 22 = 0 → c 38 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k240 : c 22 = 1 → c 38 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k241 : c 22 = 2 → c 38 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k242 : c 22 = 0 → c 53 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k243 : c 22 = 1 → c 53 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k244 : c 22 = 2 → c 53 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k245 : c 23 = 0 → c 25 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k246 : c 23 = 1 → c 25 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k247 : c 23 = 2 → c 25 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k248 : c 23 = 0 → c 33 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k249 : c 23 = 1 → c 33 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k250 : c 23 = 2 → c 33 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k251 : c 23 = 0 → c 37 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k252 : c 23 = 1 → c 37 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k253 : c 23 = 2 → c 37 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k254 : c 23 = 0 → c 50 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k255 : c 23 = 1 → c 50 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k256 : c 23 = 2 → c 50 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k257 : c 24 = 1 → c 42 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k258 : c 24 = 2 → c 42 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k259 : c 24 = 0 → c 48 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k260 : c 24 = 1 → c 48 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k261 : c 24 = 2 → c 48 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k262 : c 24 = 0 → c 50 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k263 : c 24 = 1 → c 50 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k264 : c 24 = 2 → c 50 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k265 : c 25 = 1 → c 49 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k266 : c 25 = 2 → c 49 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k267 : c 25 = 1 → c 55 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k268 : c 25 = 2 → c 55 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k269 : c 27 = 0 → c 40 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k270 : c 27 = 1 → c 40 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k271 : c 27 = 2 → c 40 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k272 : c 28 = 0 → c 46 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k273 : c 28 = 1 → c 46 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k274 : c 28 = 2 → c 46 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k275 : c 28 = 0 → c 47 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k276 : c 28 = 1 → c 47 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k277 : c 28 = 2 → c 47 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k278 : c 28 = 1 → c 51 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k279 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k280 : c 29 = 0 → c 46 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k281 : c 29 = 1 → c 46 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k282 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k283 : c 30 = 1 → c 43 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k284 : c 30 = 2 → c 43 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k285 : c 31 = 0 → c 35 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k286 : c 31 = 1 → c 35 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k287 : c 31 = 2 → c 35 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k288 : c 32 = 2 → c 34 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k289 : c 32 = 1 → c 45 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k290 : c 32 = 2 → c 45 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k291 : c 32 = 0 → c 49 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k292 : c 33 = 1 → c 55 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k293 : c 33 = 2 → c 55 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k294 : c 34 = 1 → c 39 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k295 : c 35 = 0 → c 46 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k296 : c 35 = 1 → c 46 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k297 : c 35 = 2 → c 46 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k298 : c 36 = 0 → c 41 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k299 : c 36 = 1 → c 41 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k300 : c 36 = 2 → c 41 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k301 : c 36 = 0 → c 54 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k302 : c 36 = 1 → c 54 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k303 : c 36 = 2 → c 54 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k304 : c 37 = 0 → c 43 = 0 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k305 : c 37 = 1 → c 43 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k306 : c 37 = 2 → c 43 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k307 : c 38 = 0 → c 47 = 0 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k308 : c 38 = 1 → c 47 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k309 : c 38 = 2 → c 47 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k310 : c 38 = 1 → c 51 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k311 : c 38 = 2 → c 51 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k312 : c 41 = 0 → c 43 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k313 : c 41 = 1 → c 43 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k314 : c 41 = 2 → c 43 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k315 : c 44 = 1 → c 54 = 1 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k316 : c 44 = 2 → c 54 = 2 → False := fun hu hv => e104 (hu.trans hv.symm)
  have k317 : c 45 = 0 → c 46 = 0 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k318 : c 45 = 1 → c 46 = 1 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k319 : c 45 = 2 → c 46 = 2 → False := fun hu hv => e105 (hu.trans hv.symm)
  have k320 : c 45 = 1 → c 51 = 1 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k321 : c 45 = 2 → c 51 = 2 → False := fun hu hv => e106 (hu.trans hv.symm)
  have k322 : c 49 = 0 → c 51 = 0 → False := fun hu hv => e107 (hu.trans hv.symm)
  have k323 : c 49 = 1 → c 54 = 1 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k324 : c 49 = 2 → c 54 = 2 → False := fun hu hv => e108 (hu.trans hv.symm)
  have k325:c 3 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k96 a0 p0
  have k326:c 5 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k117 a0 p0
  have k327:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k172 a0 p0
  have k328:c 14 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k191 a0 p0
  have k329:c 16 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k205 a0 p0
  have k330:c 20 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k219 p0 a0
  have k331:c 30 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k220 p0 a0
  have k332:c 42 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k221 p0 a0
  have k333:c 44 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k222 p0 a0
  have k334:c 55 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k223 p0 a0
  have k335:c 34 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k294 a0 p0
  have k336:c 43 = 2 → c 37 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 hu a0
   let p1:=nn (fun hu=>k46 hu a1 p0)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k331 hu
   let p4:=fun hu=>k284 hu a0
   let p5:=nn (fun hu=>k38 p3 hu p4)
   let p6:=fun hu=>k127 hu p5
   k9 p2 p6 a2
  have k337:c 19 = 2 → c 24 ≠ 2 → c 48 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k59 hu a2 p0)
   let p2:=fun hu=>k259 hu p1
   let p3:=fun hu=>k328 hu
   let p4:=fun hu=>k193 hu a0
   let p5:=nn (fun hu=>k20 p3 hu p4)
   let p6:=fun hu=>k194 p5 hu
   k32 p2 p6 a1
  have k338:c 50 = 2 → c 48 ≠ 1 → c 23 ≠ 0 → c 12 ≠ 1 → c 4 ≠ 2 → c 54 = 2 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k29 a2 hu p0)
   let p2:=fun hu=>k246 p1 hu
   let p3:=nn (fun hu=>k33 hu p2 a6)
   let p4:=fun hu=>k146 hu p3
   let p5:=fun hu=>k157 hu a5
   let p6:=nn (fun hu=>k12 p4 hu p5)
   let p7:=fun hu=>k153 p6 hu
   let p8:=fun hu=>k333 hu
   let p9:=fun hu=>k316 hu a5
   let p10:=nn (fun hu=>k54 p8 hu p9)
   let p11:=fun hu=>k227 hu p10
   let p12:=fun hu=>k264 hu a0
   let p13:=fun hu=>k337 hu p12 a1
   let p14:=nn (fun hu=>k25 hu p11 p13)
   let p15:=fun hu=>k224 p14 hu
   let p16:=fun hu=>k303 hu a5
   let p17:=nn (fun hu=>k45 p15 hu p16)
   let p18:=fun hu=>k105 hu p17
   let p19:=nn (fun hu=>k6 hu p18 a4)
   let p20:=fun hu=>k101 p19 hu
   let p21:=nn (fun hu=>k17 p20 a3 hu)
   let p22:=fun hu=>k179 p21 hu
   let p23:=nn (fun hu=>k49 hu p7 p22)
   let p24:=fun hu=>k312 p23 hu
   let p25:=fun hu=>k330 hu
   let p26:=fun hu=>k176 p21 hu
   let p27:=nn (fun hu=>k26 p25 hu p26)
   let p28:=fun hu=>k232 p27 hu
   let p29:=fun hu=>k252 p1 hu
   let p30:=fun hu=>k136 hu a0
   let p31:=fun hu=>k336 hu p29 p30
   k52 p24 p28 p31
  have k339:c 24 ≠ 2 → c 24 ≠ 0 → c 7 ≠ 0 → c 48 ≠ 1 → c 12 ≠ 1 → c 4 ≠ 2 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k316 hu a6
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k227 hu p2
   let p4:=fun hu=>k337 hu a0 a3
   let p5:=nn (fun hu=>k25 hu p3 p4)
   let p6:=fun hu=>k224 p5 hu
   let p7:=fun hu=>k303 hu a6
   let p8:=nn (fun hu=>k45 p6 hu p7)
   let p9:=fun hu=>k299 p8 hu
   let p10:=fun hu=>k105 hu p8
   let p11:=nn (fun hu=>k6 hu p10 a5)
   let p12:=fun hu=>k101 p11 hu
   let p13:=nn (fun hu=>k17 p12 a4 hu)
   let p14:=fun hu=>k179 p13 hu
   let p15:=nn (fun hu=>k49 hu p9 p14)
   let p16:=fun hu=>k312 p15 hu
   let p17:=fun hu=>k330 hu
   let p18:=fun hu=>k176 p13 hu
   let p19:=nn (fun hu=>k26 p17 hu p18)
   let p20:=fun hu=>k232 p19 hu
   let p21:=fun hu=>k332 hu
   let p22:=nn (fun hu=>k32 a1 hu a0)
   let p23:=fun hu=>k257 p22 hu
   let p24:=nn (fun hu=>k51 p21 p23 hu)
   let p25:=fun hu=>k133 hu p24
   let p26:=nn (fun hu=>k9 a2 hu p25)
   let p27:=fun hu=>k130 p26 hu
   let p28:=fun hu=>k336 hu p27 p25
   k52 p16 p20 p28
  have k340:c 1 = 2 → c 35 ≠ 2 → c 31 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k76 a0 hu
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=fun hu=>k82 a0 hu
   let p5:=nn (fun hu=>k39 a2 hu p4)
   let p6:=fun hu=>k286 p5 hu
   k43 p3 p6 a1
  have k341:c 32 = 2 → c 1 ≠ 2 → c 40 ≠ 1 → c 27 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k288 a0 hu
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k189 hu p2
   let p4:=fun hu=>k83 hu p2
   let p5:=nn (fun hu=>k3 p4 hu a1)
   let p6:=fun hu=>k78 p5 hu
   let p7:=nn (fun hu=>k34 a4 p6 hu)
   let p8:=fun hu=>k185 hu p7
   let p9:=nn (fun hu=>k18 p3 hu p8)
   let p10:=fun hu=>k181 p9 hu
   let p11:=fun hu=>k235 hu a0
   let p12:=nn (fun hu=>k27 hu p10 p11)
   let p13:=fun hu=>k236 p12 hu
   let p14:=fun hu=>k187 p9 hu
   let p15:=nn (fun hu=>k35 a3 p14 hu)
   let p16:=fun hu=>k271 p15 hu
   k48 p13 a2 p16
  have k342:c 40 = 0 → c 8 ≠ 0 → c 21 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k90 hu a0
   let p1:=nn (fun hu=>k4 p0 hu a3)
   let p2:=fun hu=>k86 p1 hu
   let p3:=fun hu=>k236 hu a0
   let p4:=nn (fun hu=>k27 p3 a2 hu)
   let p5:=fun hu=>k139 hu p4
   k11 a1 p2 p5
  have k343:c 1 ≠ 2 → c 40 ≠ 1 → c 27 ≠ 0 → c 26 ≠ 0 → c 32 ≠ 0 → c 45 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k341 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k40 a4 hu p1)
   let p3:=fun hu=>k234 hu p2
   let p4:=fun hu=>k289 p2 hu
   let p5:=nn (fun hu=>k55 hu p4 a5)
   let p6:=fun hu=>k143 hu p5
   let p7:=fun hu=>k342 hu p6 p3 a6
   let p8:=nn (fun hu=>k48 p7 a1 hu)
   let p9:=fun hu=>k238 hu p8
   let p10:=nn (fun hu=>k27 hu p3 p9)
   let p11:=fun hu=>k180 hu p10
   let p12:=fun hu=>k271 hu p8
   let p13:=nn (fun hu=>k35 a2 hu p12)
   let p14:=fun hu=>k187 hu p13
   let p15:=nn (fun hu=>k18 p11 p14 hu)
   let p16:=fun hu=>k190 p15 hu
   let p17:=nn (fun hu=>k42 hu p0 p16)
   let p18:=fun hu=>k83 hu p17
   let p19:=fun hu=>k185 p15 hu
   let p20:=nn (fun hu=>k34 a3 hu p19)
   let p21:=fun hu=>k78 hu p20
   k3 p18 p21 a0
  have k344:c 17 = 0 → c 32 ≠ 0 → c 51 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k326 hu
   let p2:=fun hu=>k118 hu a0
   let p3:=fun hu=>k126 hu a3
   let p4:=nn (fun hu=>k8 p2 hu p3)
   let p5:=fun hu=>k122 p4 hu
   let p6:=fun hu=>k212 a0 hu
   let p7:=fun hu=>k210 a0 hu
   let p8:=fun hu=>k321 hu a2
   let p9:=fun hu=>k95 hu a3
   let p10:=nn (fun hu=>k343 hu p5 p6 p7 a1 p8 p9)
   let p11:=fun hu=>k76 p10 hu
   let p12:=nn (fun hu=>k7 hu p1 p11)
   let p13:=fun hu=>k113 p12 hu
   let p14:=fun hu=>k196 hu a0
   let p15:=fun hu=>k215 a0 hu
   let p16:=nn (fun hu=>k340 p10 hu p15)
   let p17:=fun hu=>k204 hu p16
   let p18:=nn (fun hu=>k21 p14 hu p17)
   let p19:=fun hu=>k200 p18 hu
   let p20:=fun hu=>k279 hu a2
   let p21:=nn (fun hu=>k36 hu p19 p20)
   let p22:=fun hu=>k272 p21 hu
   let p23:=fun hu=>k297 p16 hu
   let p24:=nn (fun hu=>k57 p22 hu p23)
   let p25:=fun hu=>k281 hu p24
   let p26:=nn (fun hu=>k37 p13 p25 hu)
   let p27:=fun hu=>k171 hu p26
   let p28:=nn (fun hu=>k16 hu p0 p27)
   let p29:=fun hu=>k88 hu p28
   let p30:=fun hu=>k318 hu p24
   let p31:=nn (fun hu=>k55 hu p30 p8)
   let p32:=fun hu=>k143 hu p31
   let p33:=fun hu=>k142 hu p26
   let p34:=nn (fun hu=>k11 p32 hu p33)
   let p35:=fun hu=>k86 hu p34
   k4 p29 p35 p9
  have k345:c 29 = 2 → c 8 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k171 hu a0
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k88 hu p2
   let p4:=fun hu=>k142 hu a0
   let p5:=nn (fun hu=>k11 a1 hu p4)
   let p6:=fun hu=>k86 hu p5
   k4 p3 p6 a2
  have k346:c 8 = 1 → c 8 ≠ 0 → c 40 ≠ 1 → c 35 ≠ 1 → c 31 ≠ 2 → c 26 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=fun hu=>k342 hu a1 p0 a6
   let p2:=nn (fun hu=>k48 p1 a2 hu)
   let p3:=fun hu=>k238 hu p2
   let p4:=nn (fun hu=>k27 hu p0 p3)
   let p5:=fun hu=>k180 hu p4
   let p6:=fun hu=>k141 a0 hu
   let p7:=fun hu=>k345 hu a1 a6
   let p8:=nn (fun hu=>k37 hu p6 p7)
   let p9:=fun hu=>k113 hu p8
   let p10:=fun hu=>k326 hu
   let p11:=nn (fun hu=>k7 p9 p10 hu)
   let p12:=fun hu=>k116 p11 hu
   let p13:=nn (fun hu=>k43 hu a3 p12)
   let p14:=fun hu=>k285 hu p13
   let p15:=nn (fun hu=>k39 p14 hu a4)
   let p16:=fun hu=>k81 hu p15
   let p17:=fun hu=>k76 hu p11
   let p18:=nn (fun hu=>k3 hu p16 p17)
   let p19:=fun hu=>k77 p18 hu
   let p20:=nn (fun hu=>k34 p19 hu a5)
   let p21:=fun hu=>k184 hu p20
   let p22:=fun hu=>k83 p18 hu
   let p23:=fun hu=>k335 hu
   let p24:=nn (fun hu=>k42 p22 p23 hu)
   let p25:=fun hu=>k190 hu p24
   k18 p5 p21 p25
  have k347:c 5 = 2 → c 40 ≠ 1 → c 35 ≠ 1 → c 31 ≠ 2 → c 26 ≠ 2 → c 32 ≠ 0 → c 45 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k76 hu a0
   let p1:=fun hu=>k116 a0 hu
   let p2:=nn (fun hu=>k43 hu a2 p1)
   let p3:=fun hu=>k285 hu p2
   let p4:=nn (fun hu=>k39 p3 hu a3)
   let p5:=fun hu=>k81 hu p4
   let p6:=nn (fun hu=>k3 hu p5 p0)
   let p7:=fun hu=>k77 p6 hu
   let p8:=nn (fun hu=>k343 p0 a1 hu p7 a5 a6 a7)
   let p9:=fun hu=>k186 hu p8
   let p10:=nn (fun hu=>k34 p7 hu a4)
   let p11:=fun hu=>k184 hu p10
   let p12:=fun hu=>k83 p6 hu
   let p13:=fun hu=>k335 hu
   let p14:=nn (fun hu=>k42 p12 p13 hu)
   let p15:=fun hu=>k190 hu p14
   k18 p9 p11 p15
  have k348:c 5 = 0 → c 35 ≠ 1 → c 46 ≠ 0 → c 45 ≠ 2 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k115 a0 hu
   let p2:=nn (fun hu=>k43 p1 a1 hu)
   let p3:=fun hu=>k297 p2 hu
   let p4:=nn (fun hu=>k57 a2 hu p3)
   let p5:=fun hu=>k281 hu p4
   let p6:=nn (fun hu=>k37 p0 p5 hu)
   let p7:=fun hu=>k318 hu p4
   let p8:=nn (fun hu=>k55 hu p7 a3)
   let p9:=fun hu=>k143 hu p8
   k345 p6 p9 a4
  have k349:c 49 = 0 → c 51 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k72 hu a0
   let p1:=fun hu=>k74 hu a2
   let p2:=nn (fun hu=>k2 p0 hu p1)
   let p3:=fun hu=>k70 p2 hu
   let p4:=fun hu=>k311 hu a1
   let p5:=nn (fun hu=>k47 hu p3 p4)
   let p6:=fun hu=>k307 p5 hu
   let p7:=fun hu=>k291 hu a0
   let p8:=fun hu=>k344 hu p7 a1 a2
   let p9:=fun hu=>k239 hu p5
   let p10:=fun hu=>k244 hu a2
   let p11:=nn (fun hu=>k28 p9 hu p10)
   let p12:=fun hu=>k208 hu p11
   let p13:=nn (fun hu=>k23 p8 p12 hu)
   let p14:=fun hu=>k218 p13 hu
   let p15:=nn (fun hu=>k58 p6 hu p14)
   let p16:=fun hu=>k276 hu p15
   let p17:=fun hu=>k279 hu a1
   let p18:=nn (fun hu=>k36 hu p16 p17)
   let p19:=fun hu=>k199 hu p18
   let p20:=fun hu=>k198 hu p13
   let p21:=nn (fun hu=>k21 p19 hu p20)
   let p22:=fun hu=>k203 p21 hu
   let p23:=fun hu=>k272 p18 hu
   let p24:=fun hu=>k321 hu a1
   let p25:=fun hu=>k95 hu a2
   let p26:=fun hu=>k348 hu p22 p23 p24 p25
   let p27:=fun hu=>k326 hu
   let p28:=nn (fun hu=>k7 p26 p27 hu)
   let p29:=fun hu=>k216 p13 hu
   let p30:=fun hu=>k211 p13 hu
   let p31:=nn (fun hu=>k347 p28 hu p22 p29 p30 p7 p24 p25)
   let p32:=fun hu=>k270 hu p31
   let p33:=fun hu=>k214 p13 hu
   let p34:=nn (fun hu=>k35 hu p32 p33)
   let p35:=fun hu=>k186 hu p34
   let p36:=fun hu=>k116 p28 hu
   let p37:=nn (fun hu=>k43 hu p22 p36)
   let p38:=fun hu=>k285 hu p37
   let p39:=nn (fun hu=>k39 p38 hu p29)
   let p40:=fun hu=>k81 hu p39
   let p41:=fun hu=>k76 hu p28
   let p42:=nn (fun hu=>k3 hu p40 p41)
   let p43:=fun hu=>k77 p42 hu
   let p44:=nn (fun hu=>k34 p43 hu p30)
   let p45:=fun hu=>k184 hu p44
   let p46:=fun hu=>k83 p42 hu
   let p47:=fun hu=>k335 hu
   let p48:=nn (fun hu=>k42 p46 p47 hu)
   let p49:=fun hu=>k190 hu p48
   k18 p35 p45 p49
  have k350:c 9 = 1 → c 41 ≠ 0 → c 43 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k150 a0 hu
   let p1:=nn (fun hu=>k46 hu p0 a3)
   let p2:=fun hu=>k304 p1 hu
   let p3:=fun hu=>k153 a0 hu
   let p4:=nn (fun hu=>k49 a1 p3 hu)
   let p5:=fun hu=>k314 p4 hu
   k52 p2 a2 p5
  have k351:c 40 = 1 → c 31 ≠ 0 → c 17 ≠ 1 → c 1 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k122 hu a0
   let p2:=nn (fun hu=>k8 hu p1 a4)
   let p3:=fun hu=>k118 p2 hu
   let p4:=nn (fun hu=>k23 p3 a2 hu)
   let p5:=fun hu=>k214 p4 hu
   let p6:=nn (fun hu=>k35 hu p0 p5)
   let p7:=fun hu=>k186 hu p6
   let p8:=fun hu=>k216 p4 hu
   let p9:=nn (fun hu=>k39 a1 hu p8)
   let p10:=fun hu=>k81 hu p9
   let p11:=nn (fun hu=>k3 hu p10 a3)
   let p12:=fun hu=>k77 p11 hu
   let p13:=fun hu=>k211 p4 hu
   let p14:=nn (fun hu=>k34 p12 hu p13)
   let p15:=fun hu=>k184 hu p14
   let p16:=fun hu=>k83 p11 hu
   let p17:=fun hu=>k335 hu
   let p18:=nn (fun hu=>k42 p16 p17 hu)
   let p19:=fun hu=>k190 hu p18
   k18 p7 p15 p19
  have k352:c 17 = 2 → c 45 ≠ 2 → c 40 ≠ 1 → c 35 ≠ 1 → c 5 = 2 → c 32 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k216 a0 hu
   let p1:=fun hu=>k211 a0 hu
   k347 a4 a2 a3 p0 p1 a5 a1 a6
  have k353:c 45 ≠ 2 → c 40 ≠ 1 → c 35 ≠ 1 → c 17 ≠ 1 → c 5 = 2 → c 32 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k76 hu a4
   let p1:=fun hu=>k352 hu a0 a1 a2 a4 a5 a6
   let p2:=nn (fun hu=>k23 hu a3 p1)
   let p3:=fun hu=>k212 p2 hu
   let p4:=fun hu=>k210 p2 hu
   k343 p0 a1 p3 p4 a5 a0 a6
  have k354:c 17 = 0 → c 13 ≠ 0 → c 27 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k212 a0 hu
   let p2:=nn (fun hu=>k35 p1 hu a2)
   let p3:=fun hu=>k187 hu p2
   let p4:=nn (fun hu=>k18 a1 p3 hu)
   let p5:=fun hu=>k190 p4 hu
   let p6:=nn (fun hu=>k42 hu p0 p5)
   let p7:=fun hu=>k83 hu p6
   let p8:=fun hu=>k210 a0 hu
   let p9:=fun hu=>k185 p4 hu
   let p10:=nn (fun hu=>k34 p8 hu p9)
   let p11:=fun hu=>k78 hu p10
   k3 p7 p11 a3
  have k355:c 15 = 1 → c 5 = 2 → c 35 ≠ 2 → c 32 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k43 hu p0 a2)
   let p2:=fun hu=>k295 p1 hu
   let p3:=fun hu=>k285 hu p1
   let p4:=fun hu=>k197 a0 hu
   let p5:=fun hu=>k76 hu a1
   let p6:=fun hu=>k126 hu a4
   let p7:=fun hu=>k351 hu p3 p4 p5 p6
   let p8:=fun hu=>k95 hu a4
   let p9:=nn (fun hu=>k353 hu p7 p0 p4 a1 a3 p8)
   let p10:=fun hu=>k319 p9 hu
   let p11:=nn (fun hu=>k57 p2 hu p10)
   let p12:=fun hu=>k281 hu p11
   let p13:=fun hu=>k114 a1 hu
   let p14:=nn (fun hu=>k37 hu p12 p13)
   let p15:=fun hu=>k140 hu p14
   let p16:=fun hu=>k145 hu p9
   let p17:=nn (fun hu=>k11 p15 hu p16)
   let p18:=fun hu=>k290 hu p9
   let p19:=nn (fun hu=>k40 a3 hu p18)
   let p20:=fun hu=>k234 hu p19
   let p21:=fun hu=>k342 hu p15 p20 p8
   let p22:=nn (fun hu=>k48 p21 p7 hu)
   let p23:=fun hu=>k238 hu p22
   let p24:=nn (fun hu=>k27 hu p20 p23)
   let p25:=fun hu=>k180 hu p24
   let p26:=fun hu=>k271 hu p22
   let p27:=fun hu=>k354 hu p25 p26 p5
   let p28:=nn (fun hu=>k23 p27 p4 hu)
   let p29:=fun hu=>k216 p28 hu
   let p30:=fun hu=>k211 p28 hu
   k346 p17 p15 p7 p0 p29 p30 p8
  have k356:c 17 = 2 → c 15 ≠ 1 → c 29 ≠ 2 → c 1 ≠ 2 → c 35 ≠ 2 → c 45 ≠ 1 → c 28 ≠ 1 → c 32 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k198 hu a0
   let p1:=nn (fun hu=>k21 hu a1 p0)
   let p2:=fun hu=>k202 p1 hu
   let p3:=nn (fun hu=>k43 p2 hu a4)
   let p4:=fun hu=>k296 p3 hu
   let p5:=fun hu=>k199 p1 hu
   let p6:=nn (fun hu=>k36 p5 a6 hu)
   let p7:=fun hu=>k274 p6 hu
   let p8:=nn (fun hu=>k57 hu p4 p7)
   let p9:=fun hu=>k280 hu p8
   let p10:=nn (fun hu=>k37 p9 hu a2)
   let p11:=fun hu=>k141 hu p10
   let p12:=fun hu=>k317 hu p8
   let p13:=nn (fun hu=>k55 p12 a5 hu)
   let p14:=fun hu=>k145 hu p13
   let p15:=nn (fun hu=>k11 hu p11 p14)
   let p16:=fun hu=>k85 hu p15
   let p17:=nn (fun hu=>k4 p16 hu a8)
   let p18:=fun hu=>k91 p17 hu
   let p19:=fun hu=>k137 p15 hu
   let p20:=fun hu=>k290 hu p13
   let p21:=nn (fun hu=>k40 a7 hu p20)
   let p22:=fun hu=>k234 hu p21
   let p23:=nn (fun hu=>k27 p19 p22 hu)
   let p24:=fun hu=>k238 p23 hu
   let p25:=nn (fun hu=>k48 hu p18 p24)
   let p26:=fun hu=>k269 hu p25
   let p27:=fun hu=>k286 hu p3
   let p28:=fun hu=>k216 a0 hu
   let p29:=nn (fun hu=>k39 hu p27 p28)
   let p30:=fun hu=>k80 hu p29
   let p31:=nn (fun hu=>k3 p30 hu a3)
   let p32:=fun hu=>k78 p31 hu
   let p33:=fun hu=>k211 a0 hu
   let p34:=nn (fun hu=>k34 hu p32 p33)
   let p35:=fun hu=>k183 hu p34
   let p36:=fun hu=>k182 hu p23
   let p37:=nn (fun hu=>k18 p35 hu p36)
   let p38:=fun hu=>k187 p37 hu
   let p39:=fun hu=>k214 a0 hu
   k35 p26 p38 p39
  have k357:c 17 = 1 → c 5 = 2 → c 35 ≠ 2 → c 49 = 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k119 hu a0
   let p1:=fun hu=>k126 hu a4
   let p2:=nn (fun hu=>k8 hu p0 p1)
   let p3:=fun hu=>k121 p2 hu
   let p4:=fun hu=>k197 hu a0
   let p5:=fun hu=>k217 a0 hu
   let p6:=fun hu=>k208 a0 hu
   let p7:=fun hu=>k244 hu a4
   let p8:=nn (fun hu=>k28 hu p6 p7)
   let p9:=fun hu=>k239 p8 hu
   let p10:=fun hu=>k72 hu a3
   let p11:=fun hu=>k74 hu a4
   let p12:=nn (fun hu=>k2 p10 hu p11)
   let p13:=fun hu=>k70 p12 hu
   let p14:=nn (fun hu=>k47 p9 p13 hu)
   let p15:=fun hu=>k309 p14 hu
   let p16:=nn (fun hu=>k58 hu p5 p15)
   let p17:=fun hu=>k275 hu p16
   let p18:=fun hu=>k322 a3 hu
   let p19:=fun hu=>k349 a3 hu a4
   let p20:=nn (fun hu=>k64 p18 hu p19)
   let p21:=fun hu=>k278 hu p20
   let p22:=nn (fun hu=>k36 p17 p21 hu)
   let p23:=fun hu=>k201 hu p22
   let p24:=nn (fun hu=>k21 hu p4 p23)
   let p25:=fun hu=>k202 p24 hu
   let p26:=nn (fun hu=>k43 p25 hu a2)
   let p27:=fun hu=>k296 p26 hu
   let p28:=fun hu=>k274 p22 hu
   let p29:=nn (fun hu=>k57 hu p27 p28)
   let p30:=fun hu=>k280 hu p29
   let p31:=fun hu=>k114 a1 hu
   let p32:=nn (fun hu=>k37 p30 hu p31)
   let p33:=fun hu=>k141 hu p32
   let p34:=fun hu=>k317 hu p29
   let p35:=fun hu=>k320 hu p20
   let p36:=nn (fun hu=>k55 p34 p35 hu)
   let p37:=fun hu=>k145 hu p36
   let p38:=nn (fun hu=>k11 hu p33 p37)
   let p39:=fun hu=>k85 hu p38
   let p40:=fun hu=>k95 hu a4
   let p41:=nn (fun hu=>k4 p39 hu p40)
   let p42:=fun hu=>k91 p41 hu
   let p43:=fun hu=>k137 p38 hu
   let p44:=fun hu=>k291 hu a3
   let p45:=fun hu=>k290 hu p36
   let p46:=nn (fun hu=>k40 p44 hu p45)
   let p47:=fun hu=>k234 hu p46
   let p48:=nn (fun hu=>k27 p43 p47 hu)
   let p49:=fun hu=>k238 p48 hu
   k48 p3 p42 p49
  have k358:c 5 = 2 → c 35 ≠ 2 → c 49 = 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k357 hu a0 a1 a2 a3
   let p1:=fun hu=>k291 hu a2
   let p2:=fun hu=>k355 hu a0 a1 p1 a3
   let p3:=fun hu=>k114 a0 hu
   let p4:=fun hu=>k76 hu a0
   let p5:=fun hu=>k322 a2 hu
   let p6:=fun hu=>k349 a2 hu a3
   let p7:=nn (fun hu=>k64 p5 hu p6)
   let p8:=fun hu=>k320 hu p7
   let p9:=fun hu=>k278 hu p7
   let p10:=fun hu=>k95 hu a3
   let p11:=fun hu=>k356 hu p2 p3 p4 a1 p8 p9 p1 p10
   let p12:=nn (fun hu=>k23 hu p0 p11)
   let p13:=fun hu=>k196 hu p12
   let p14:=nn (fun hu=>k21 p13 p2 hu)
   let p15:=fun hu=>k201 p14 hu
   let p16:=nn (fun hu=>k36 hu p9 p15)
   let p17:=fun hu=>k272 p16 hu
   let p18:=fun hu=>k215 p12 hu
   let p19:=fun hu=>k126 hu a3
   let p20:=fun hu=>k351 hu p18 p0 p4 p19
   let p21:=fun hu=>k212 p12 hu
   let p22:=fun hu=>k210 p12 hu
   let p23:=nn (fun hu=>k343 p4 p20 p21 p22 p1 hu p10)
   let p24:=fun hu=>k319 p23 hu
   let p25:=nn (fun hu=>k57 p17 hu p24)
   let p26:=fun hu=>k281 hu p25
   let p27:=nn (fun hu=>k37 hu p26 p3)
   let p28:=fun hu=>k140 hu p27
   let p29:=fun hu=>k341 hu p4 p20 p21 p22
   let p30:=nn (fun hu=>k40 p1 hu p29)
   let p31:=fun hu=>k234 hu p30
   let p32:=fun hu=>k342 hu p28 p31 p10
   let p33:=nn (fun hu=>k48 p32 p20 hu)
   let p34:=fun hu=>k271 hu p33
   let p35:=nn (fun hu=>k354 p12 hu p34 p4)
   let p36:=fun hu=>k238 hu p33
   let p37:=nn (fun hu=>k27 hu p31 p36)
   k180 p35 p37
  have k359:c 17 = 0 → c 35 ≠ 2 → c 49 = 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k358 hu a1 a2 a3
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=nn (fun hu=>k43 p3 hu a1)
   let p5:=fun hu=>k296 p4 hu
   let p6:=fun hu=>k215 a0 hu
   let p7:=fun hu=>k340 hu a1 p6
   let p8:=fun hu=>k24 a0 hu
   let p9:=fun hu=>k126 hu a3
   let p10:=fun hu=>k351 hu p6 p8 p7 p9
   let p11:=fun hu=>k212 a0 hu
   let p12:=fun hu=>k210 a0 hu
   let p13:=fun hu=>k291 hu a2
   let p14:=fun hu=>k95 hu a3
   let p15:=nn (fun hu=>k343 p7 p10 p11 p12 p13 hu p14)
   let p16:=fun hu=>k319 p15 hu
   let p17:=nn (fun hu=>k57 hu p5 p16)
   let p18:=fun hu=>k272 hu p17
   let p19:=fun hu=>k322 a2 hu
   let p20:=fun hu=>k344 a0 p13 hu a3
   let p21:=nn (fun hu=>k64 p19 hu p20)
   let p22:=fun hu=>k278 hu p21
   let p23:=fun hu=>k196 hu a0
   let p24:=fun hu=>k203 hu p4
   let p25:=nn (fun hu=>k21 p23 p24 hu)
   let p26:=fun hu=>k201 p25 hu
   k36 p18 p22 p26
  have k360:c 8 ≠ 0 → c 8 ≠ 2 → c 29 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k11 a0 hu a1)
   let p1:=fun hu=>k141 p0 hu
   let p2:=fun hu=>k345 hu a0 a3
   k37 a2 p1 p2
  have k361:c 17 = 1 → c 35 ≠ 2 → c 49 = 0 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k119 hu a0
   let p1:=fun hu=>k126 hu a3
   let p2:=nn (fun hu=>k8 hu p0 p1)
   let p3:=fun hu=>k121 p2 hu
   let p4:=fun hu=>k326 hu
   let p5:=fun hu=>k358 hu a1 a2 a3
   let p6:=nn (fun hu=>k7 hu p4 p5)
   let p7:=fun hu=>k115 p6 hu
   let p8:=nn (fun hu=>k43 p7 hu a1)
   let p9:=fun hu=>k296 p8 hu
   let p10:=fun hu=>k217 a0 hu
   let p11:=fun hu=>k208 a0 hu
   let p12:=fun hu=>k244 hu a3
   let p13:=nn (fun hu=>k28 hu p11 p12)
   let p14:=fun hu=>k239 p13 hu
   let p15:=fun hu=>k72 hu a2
   let p16:=fun hu=>k74 hu a3
   let p17:=nn (fun hu=>k2 p15 hu p16)
   let p18:=fun hu=>k70 p17 hu
   let p19:=nn (fun hu=>k47 p14 p18 hu)
   let p20:=fun hu=>k309 p19 hu
   let p21:=nn (fun hu=>k58 hu p10 p20)
   let p22:=fun hu=>k275 hu p21
   let p23:=fun hu=>k322 a2 hu
   let p24:=fun hu=>k349 a2 hu a3
   let p25:=nn (fun hu=>k64 p23 hu p24)
   let p26:=fun hu=>k278 hu p25
   let p27:=nn (fun hu=>k36 p22 p26 hu)
   let p28:=fun hu=>k274 p27 hu
   let p29:=nn (fun hu=>k57 hu p9 p28)
   let p30:=fun hu=>k317 hu p29
   let p31:=fun hu=>k320 hu p25
   let p32:=nn (fun hu=>k55 p30 p31 hu)
   let p33:=fun hu=>k145 hu p32
   let p34:=fun hu=>k113 p6 hu
   let p35:=fun hu=>k95 hu a3
   let p36:=nn (fun hu=>k360 hu p33 p34 p35)
   let p37:=fun hu=>k85 hu p36
   let p38:=nn (fun hu=>k4 p37 hu p35)
   let p39:=fun hu=>k91 p38 hu
   let p40:=fun hu=>k137 p36 hu
   let p41:=fun hu=>k291 hu a2
   let p42:=fun hu=>k290 hu p32
   let p43:=nn (fun hu=>k40 p41 hu p42)
   let p44:=fun hu=>k234 hu p43
   let p45:=nn (fun hu=>k27 p40 p44 hu)
   let p46:=fun hu=>k238 p45 hu
   k48 p3 p39 p46
  have k362:c 35 ≠ 2 → c 49 = 0 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k358 hu a0 a1 a2
   let p2:=nn (fun hu=>k7 hu p0 p1)
   let p3:=fun hu=>k75 hu p2
   let p4:=fun hu=>k115 p2 hu
   let p5:=nn (fun hu=>k43 p4 hu a0)
   let p6:=fun hu=>k296 p5 hu
   let p7:=fun hu=>k203 hu p5
   let p8:=fun hu=>k359 hu a0 a1 a2
   let p9:=fun hu=>k361 hu a0 a1 a2
   let p10:=nn (fun hu=>k23 p8 p9 hu)
   let p11:=fun hu=>k198 hu p10
   let p12:=nn (fun hu=>k21 hu p7 p11)
   let p13:=fun hu=>k199 p12 hu
   let p14:=fun hu=>k322 a1 hu
   let p15:=fun hu=>k349 a1 hu a2
   let p16:=nn (fun hu=>k64 p14 hu p15)
   let p17:=fun hu=>k278 hu p16
   let p18:=nn (fun hu=>k36 p13 p17 hu)
   let p19:=fun hu=>k274 p18 hu
   let p20:=nn (fun hu=>k57 hu p6 p19)
   let p21:=fun hu=>k317 hu p20
   let p22:=fun hu=>k320 hu p16
   let p23:=nn (fun hu=>k55 p21 p22 hu)
   let p24:=fun hu=>k145 hu p23
   let p25:=fun hu=>k113 p2 hu
   let p26:=fun hu=>k95 hu a2
   let p27:=nn (fun hu=>k360 hu p24 p25 p26)
   let p28:=fun hu=>k85 hu p27
   let p29:=nn (fun hu=>k4 p28 hu p26)
   let p30:=fun hu=>k91 p29 hu
   let p31:=fun hu=>k137 p27 hu
   let p32:=fun hu=>k291 hu a1
   let p33:=fun hu=>k290 hu p23
   let p34:=nn (fun hu=>k40 p32 hu p33)
   let p35:=fun hu=>k234 hu p34
   let p36:=nn (fun hu=>k27 p31 p35 hu)
   let p37:=fun hu=>k238 p36 hu
   let p38:=nn (fun hu=>k48 hu p30 p37)
   let p39:=fun hu=>k269 hu p38
   let p40:=fun hu=>k214 p10 hu
   let p41:=nn (fun hu=>k35 p39 hu p40)
   let p42:=fun hu=>k187 hu p41
   let p43:=fun hu=>k182 hu p36
   let p44:=nn (fun hu=>k18 hu p42 p43)
   let p45:=fun hu=>k183 p44 hu
   let p46:=fun hu=>k211 p10 hu
   let p47:=nn (fun hu=>k34 p45 hu p46)
   let p48:=fun hu=>k78 hu p47
   let p49:=fun hu=>k189 p44 hu
   let p50:=fun hu=>k335 hu
   let p51:=nn (fun hu=>k42 p49 p50 hu)
   let p52:=fun hu=>k84 hu p51
   k3 p3 p48 p52
  have k363:c 17 = 2 → c 27 ≠ 0 → c 13 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 a0 hu
   let p1:=nn (fun hu=>k35 a1 hu p0)
   let p2:=fun hu=>k187 hu p1
   let p3:=nn (fun hu=>k18 hu p2 a2)
   let p4:=fun hu=>k183 p3 hu
   let p5:=fun hu=>k211 a0 hu
   let p6:=nn (fun hu=>k34 p4 hu p5)
   let p7:=fun hu=>k78 hu p6
   let p8:=fun hu=>k189 p3 hu
   let p9:=fun hu=>k335 hu
   let p10:=nn (fun hu=>k42 p8 p9 hu)
   let p11:=fun hu=>k84 hu p10
   k3 a3 p7 p11
  have k364:c 45 = 2 → c 49 = 0 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k326 hu
   let p2:=nn (fun hu=>k362 hu a1 a2)
   let p3:=fun hu=>k116 hu p2
   let p4:=nn (fun hu=>k7 hu p1 p3)
   let p5:=fun hu=>k75 hu p4
   let p6:=fun hu=>k145 hu a0
   let p7:=fun hu=>k113 p4 hu
   let p8:=fun hu=>k95 hu a2
   let p9:=nn (fun hu=>k360 hu p6 p7 p8)
   let p10:=fun hu=>k85 hu p9
   let p11:=nn (fun hu=>k4 p10 hu p8)
   let p12:=fun hu=>k91 p11 hu
   let p13:=fun hu=>k137 p9 hu
   let p14:=fun hu=>k291 hu a1
   let p15:=fun hu=>k290 hu a0
   let p16:=nn (fun hu=>k40 p14 hu p15)
   let p17:=fun hu=>k234 hu p16
   let p18:=nn (fun hu=>k27 p13 p17 hu)
   let p19:=fun hu=>k238 p18 hu
   let p20:=nn (fun hu=>k48 hu p12 p19)
   let p21:=fun hu=>k121 hu p20
   let p22:=fun hu=>k126 hu a2
   let p23:=nn (fun hu=>k8 p21 hu p22)
   let p24:=fun hu=>k119 p23 hu
   let p25:=fun hu=>k269 hu p20
   let p26:=fun hu=>k182 hu p18
   let p27:=fun hu=>k363 hu p25 p26 p5
   let p28:=nn (fun hu=>k23 hu p24 p27)
   let p29:=fun hu=>k215 p28 hu
   let p30:=fun hu=>k287 hu p2
   let p31:=nn (fun hu=>k39 p29 hu p30)
   let p32:=fun hu=>k81 hu p31
   let p33:=nn (fun hu=>k3 p5 p32 hu)
   let p34:=fun hu=>k84 p33 hu
   let p35:=nn (fun hu=>k42 hu p0 p34)
   let p36:=fun hu=>k189 hu p35
   let p37:=fun hu=>k210 p28 hu
   let p38:=fun hu=>k79 p33 hu
   let p39:=nn (fun hu=>k34 p37 hu p38)
   let p40:=fun hu=>k184 hu p39
   k18 p36 p40 p26
  have k365:c 49 = 0 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k326 hu
   let p1:=nn (fun hu=>k362 hu a0 a1)
   let p2:=fun hu=>k116 hu p1
   let p3:=nn (fun hu=>k7 hu p0 p2)
   let p4:=fun hu=>k44 hu p1
   let p5:=fun hu=>k322 a0 hu
   let p6:=fun hu=>k349 a0 hu a1
   let p7:=nn (fun hu=>k64 p5 hu p6)
   let p8:=fun hu=>k320 hu p7
   let p9:=fun hu=>k364 hu a0 a1
   let p10:=nn (fun hu=>k55 hu p8 p9)
   let p11:=fun hu=>k317 p10 hu
   let p12:=fun hu=>k95 hu a1
   k348 p3 p4 p11 p9 p12
  have k366:c 50 = 2 → c 19 = 2 → c 10 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k14 a2 hu p0)
   let p2:=fun hu=>k264 hu a0
   let p3:=nn (fun hu=>k337 a1 p2 hu)
   k162 p1 p3
  have k367:c 19 = 2 → c 10 ≠ 0 → c 50 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k366 hu a0 a1
   let p2:=nn (fun hu=>k61 hu a2 p1)
   let p3:=fun hu=>k134 hu p2
   let p4:=nn (fun hu=>k9 p3 hu a3)
   let p5:=fun hu=>k132 p4 hu
   let p6:=fun hu=>k262 hu p2
   let p7:=fun hu=>k328 hu
   let p8:=fun hu=>k193 hu a0
   let p9:=nn (fun hu=>k20 p7 hu p8)
   let p10:=fun hu=>k194 p9 hu
   let p11:=nn (fun hu=>k32 p6 p10 hu)
   let p12:=fun hu=>k258 p11 hu
   k51 p0 p5 p12
  have k368:c 24 = 2 → c 50 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k264 a0 hu
   let p1:=nn (fun hu=>k61 hu a1 p0)
   let p2:=fun hu=>k134 hu p1
   let p3:=fun hu=>k332 hu
   let p4:=fun hu=>k258 a0 hu
   let p5:=nn (fun hu=>k51 p3 hu p4)
   let p6:=fun hu=>k132 hu p5
   k9 p2 p6 a2
  have k369:c 50 = 0 → c 24 ≠ 2 → c 4 ≠ 1 → c 48 ≠ 0 → c 10 ≠ 0 → c 54 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k262 hu a0
   let p2:=fun hu=>k134 hu a0
   let p3:=nn (fun hu=>k32 p1 hu a1)
   let p4:=fun hu=>k260 p3 hu
   let p5:=nn (fun hu=>k59 a3 p4 hu)
   let p6:=fun hu=>k109 hu p5
   let p7:=nn (fun hu=>k339 a1 p1 p2 p4 hu p6 a5)
   let p8:=fun hu=>k173 p7 hu
   let p9:=nn (fun hu=>k22 p0 p8 hu)
   let p10:=nn (fun hu=>k6 hu a2 p6)
   let p11:=fun hu=>k110 p10 hu
   let p12:=fun hu=>k163 hu p5
   let p13:=nn (fun hu=>k14 a4 hu p12)
   let p14:=fun hu=>k168 p13 hu
   let p15:=nn (fun hu=>k65 p11 p14 hu)
   k207 p9 p15
  have k370:c 37 = 2 → c 23 ≠ 0 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k253 hu a0
   let p2:=nn (fun hu=>k29 a1 hu p1)
   let p3:=fun hu=>k255 p2 hu
   let p4:=fun hu=>k131 hu a0
   let p5:=fun hu=>k368 hu p3 p4
   let p6:=fun hu=>k333 hu
   let p7:=fun hu=>k316 hu a2
   let p8:=nn (fun hu=>k54 p6 hu p7)
   let p9:=fun hu=>k227 hu p8
   let p10:=fun hu=>k249 p2 hu
   let p11:=fun hu=>k293 hu a3
   let p12:=nn (fun hu=>k41 hu p10 p11)
   let p13:=fun hu=>k158 hu p12
   let p14:=fun hu=>k367 hu p13 p3 p4
   let p15:=nn (fun hu=>k25 hu p9 p14)
   let p16:=fun hu=>k224 p15 hu
   let p17:=fun hu=>k303 hu a2
   let p18:=nn (fun hu=>k45 p16 hu p17)
   let p19:=fun hu=>k105 hu p18
   let p20:=fun hu=>k229 p15 hu
   let p21:=fun hu=>k369 hu p5 p19 p20 p13 a2
   let p22:=nn (fun hu=>k61 p21 p3 hu)
   let p23:=fun hu=>k166 hu p22
   let p24:=nn (fun hu=>k14 p13 hu p23)
   let p25:=fun hu=>k162 p24 hu
   let p26:=nn (fun hu=>k59 p20 p25 hu)
   let p27:=fun hu=>k109 hu p26
   let p28:=fun hu=>k268 hu a3
   let p29:=nn (fun hu=>k338 p22 p25 a1 hu p27 a2 p28)
   let p30:=fun hu=>k173 p29 hu
   let p31:=nn (fun hu=>k22 p0 p30 hu)
   let p32:=nn (fun hu=>k6 hu p19 p27)
   let p33:=fun hu=>k110 p32 hu
   let p34:=fun hu=>k168 p24 hu
   let p35:=nn (fun hu=>k65 p33 p34 hu)
   k207 p31 p35
  have k371:c 50 = 2 → c 50 ≠ 1 → c 7 ≠ 2 → c 23 ≠ 0 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k256 hu a0
   let p2:=nn (fun hu=>k29 a3 hu p1)
   let p3:=fun hu=>k249 p2 hu
   let p4:=fun hu=>k293 hu a5
   let p5:=nn (fun hu=>k41 hu p3 p4)
   let p6:=fun hu=>k158 hu p5
   let p7:=fun hu=>k166 hu a0
   let p8:=nn (fun hu=>k14 p6 hu p7)
   let p9:=fun hu=>k162 p8 hu
   let p10:=fun hu=>k333 hu
   let p11:=fun hu=>k316 hu a4
   let p12:=nn (fun hu=>k54 p10 hu p11)
   let p13:=fun hu=>k227 hu p12
   let p14:=fun hu=>k366 a0 hu p6
   let p15:=nn (fun hu=>k25 hu p13 p14)
   let p16:=fun hu=>k229 p15 hu
   let p17:=nn (fun hu=>k59 p16 p9 hu)
   let p18:=fun hu=>k109 hu p17
   let p19:=fun hu=>k268 hu a5
   let p20:=nn (fun hu=>k338 a0 p9 a3 hu p18 a4 p19)
   let p21:=fun hu=>k173 p20 hu
   let p22:=nn (fun hu=>k22 p0 p21 hu)
   let p23:=fun hu=>k224 p15 hu
   let p24:=fun hu=>k303 hu a4
   let p25:=nn (fun hu=>k45 p23 hu p24)
   let p26:=fun hu=>k105 hu p25
   let p27:=nn (fun hu=>k6 hu p26 p18)
   let p28:=fun hu=>k110 p27 hu
   let p29:=fun hu=>k168 p8 hu
   let p30:=nn (fun hu=>k65 p28 p29 hu)
   k207 p22 p30
  have k372:c 7 ≠ 2 → c 25 = 0 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k146 hu a1
   let p1:=fun hu=>k157 hu a2
   let p2:=nn (fun hu=>k12 p0 hu p1)
   let p3:=fun hu=>k150 p2 hu
   let p4:=fun hu=>k245 hu a1
   let p5:=fun hu=>k370 hu p4 a2 a3
   let p6:=nn (fun hu=>k46 hu p3 p5)
   let p7:=fun hu=>k129 hu p6
   let p8:=nn (fun hu=>k9 p7 hu a0)
   let p9:=fun hu=>k135 p8 hu
   let p10:=fun hu=>k371 hu p9 a0 p4 a2 a3
   let p11:=nn (fun hu=>k61 hu p9 p10)
   let p12:=fun hu=>k368 hu p9 a0
   let p13:=fun hu=>k333 hu
   let p14:=fun hu=>k316 hu a2
   let p15:=nn (fun hu=>k54 p13 hu p14)
   let p16:=fun hu=>k227 hu p15
   let p17:=fun hu=>k164 hu p11
   let p18:=fun hu=>k367 hu p17 p9 a0
   let p19:=nn (fun hu=>k25 hu p16 p18)
   let p20:=fun hu=>k229 p19 hu
   let p21:=nn (fun hu=>k369 p11 p12 hu p20 p17 a2)
   let p22:=fun hu=>k224 p19 hu
   let p23:=fun hu=>k303 hu a2
   let p24:=nn (fun hu=>k45 p22 hu p23)
   k105 p21 p24
  have k373:c 25 = 0 → c 54 = 2 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k157 hu a1
   let p2:=nn (fun hu=>k12 p0 hu p1)
   let p3:=fun hu=>k331 hu
   let p4:=nn (fun hu=>k372 hu a0 a1 a2)
   let p5:=fun hu=>k128 p4 hu
   let p6:=nn (fun hu=>k38 p3 hu p5)
   let p7:=fun hu=>k283 p6 hu
   let p8:=fun hu=>k245 hu a0
   let p9:=fun hu=>k370 hu p8 a1 a2
   let p10:=nn (fun hu=>k350 p2 hu p7 p9)
   let p11:=fun hu=>k298 hu p10
   let p12:=fun hu=>k303 hu a1
   let p13:=nn (fun hu=>k45 p11 hu p12)
   let p14:=fun hu=>k105 hu p13
   let p15:=fun hu=>k177 hu p10
   let p16:=fun hu=>k330 hu
   let p17:=fun hu=>k150 p2 hu
   let p18:=nn (fun hu=>k46 hu p17 p9)
   let p19:=fun hu=>k304 p18 hu
   let p20:=nn (fun hu=>k52 p19 p7 hu)
   let p21:=fun hu=>k233 hu p20
   let p22:=nn (fun hu=>k26 p16 hu p21)
   let p23:=fun hu=>k175 hu p22
   let p24:=nn (fun hu=>k17 p15 p23 hu)
   let p25:=fun hu=>k103 hu p24
   let p26:=nn (fun hu=>k6 hu p14 p25)
   let p27:=fun hu=>k107 p26 hu
   let p28:=fun hu=>k325 hu
   let p29:=fun hu=>k110 p26 hu
   let p30:=fun hu=>k329 hu
   let p31:=fun hu=>k174 p24 hu
   let p32:=nn (fun hu=>k22 p30 hu p31)
   let p33:=fun hu=>k206 p32 hu
   let p34:=nn (fun hu=>k65 p29 p33 hu)
   let p35:=fun hu=>k100 hu p34
   let p36:=nn (fun hu=>k5 p28 hu p35)
   let p37:=fun hu=>k97 p36 hu
   let p38:=fun hu=>k293 hu a2
   let p39:=nn (fun hu=>k41 hu p37 p38)
   let p40:=fun hu=>k158 hu p39
   let p41:=fun hu=>k169 hu p34
   let p42:=nn (fun hu=>k14 p40 hu p41)
   let p43:=fun hu=>k162 p42 hu
   let p44:=nn (fun hu=>k59 p27 p43 hu)
   let p45:=fun hu=>k261 hu p44
   let p46:=fun hu=>k165 p42 hu
   let p47:=fun hu=>k136 p4 hu
   let p48:=nn (fun hu=>k61 hu p46 p47)
   let p49:=fun hu=>k262 hu p48
   let p50:=fun hu=>k10 hu p4
   k339 p45 p49 p50 p43 p23 p25 a1
  have k374:c 17 = 2 → c 47 ≠ 1 → c 38 ≠ 2 → c 2 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k72 hu a4
   let p2:=fun hu=>k218 a0 hu
   let p3:=nn (fun hu=>k58 hu a1 p2)
   let p4:=fun hu=>k307 hu p3
   let p5:=nn (fun hu=>k47 p4 hu a2)
   let p6:=fun hu=>k70 hu p5
   let p7:=nn (fun hu=>k2 p1 p6 hu)
   let p8:=fun hu=>k69 p7 hu
   let p9:=nn (fun hu=>k16 hu p0 p8)
   let p10:=fun hu=>k88 hu p9
   let p11:=fun hu=>k240 hu p5
   let p12:=fun hu=>k209 a0 hu
   let p13:=nn (fun hu=>k28 hu p11 p12)
   let p14:=fun hu=>k242 p13 hu
   let p15:=fun hu=>k365 a4 hu
   let p16:=nn (fun hu=>k66 p14 hu p15)
   let p17:=fun hu=>k94 hu p16
   k4 p10 p17 a3
  have k375:c 2 = 0 → c 49 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k72 hu a1
   let p1:=fun hu=>k93 a0 hu
   let p2:=fun hu=>k365 a1 hu
   let p3:=nn (fun hu=>k66 p1 hu p2)
   let p4:=fun hu=>k73 hu p3
   let p5:=fun hu=>k88 a0 hu
   let p6:=fun hu=>k327 hu
   let p7:=nn (fun hu=>k16 p5 p6 hu)
   let p8:=fun hu=>k69 hu p7
   k2 p0 p4 p8
  have k376:c 32 = 2 → c 13 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k288 a0 hu
   let p2:=nn (fun hu=>k42 hu p0 p1)
   let p3:=fun hu=>k189 hu p2
   let p4:=fun hu=>k235 hu a0
   let p5:=nn (fun hu=>k27 a2 hu p4)
   let p6:=fun hu=>k181 hu p5
   k18 p3 p6 a1
  have k377:c 17 = 1 → c 45 ≠ 2 → c 6 ≠ 0 → c 40 ≠ 1 → c 2 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k119 hu a0
   let p1:=nn (fun hu=>k8 a2 p0 hu)
   let p2:=fun hu=>k123 p1 hu
   let p3:=nn (fun hu=>k48 hu a3 p2)
   let p4:=fun hu=>k269 hu p3
   let p5:=fun hu=>k213 a0 hu
   let p6:=nn (fun hu=>k35 p4 p5 hu)
   let p7:=fun hu=>k188 hu p6
   let p8:=fun hu=>k236 hu p3
   let p9:=fun hu=>k376 hu p7 p8
   let p10:=nn (fun hu=>k40 a5 hu p9)
   let p11:=fun hu=>k234 hu p10
   let p12:=nn (fun hu=>k342 p3 hu p11 a4)
   let p13:=fun hu=>k289 p10 hu
   let p14:=nn (fun hu=>k55 hu p13 a1)
   k143 p12 p14
  have k378:c 17 = 2 → c 51 = 2 → c 2 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu a1
   let p1:=nn (fun hu=>k374 a0 hu p0 a2 a3)
   let p2:=fun hu=>k276 hu p1
   let p3:=fun hu=>k279 hu a1
   let p4:=nn (fun hu=>k36 hu p2 p3)
   let p5:=fun hu=>k199 hu p4
   let p6:=fun hu=>k198 hu a0
   let p7:=nn (fun hu=>k21 p5 hu p6)
   let p8:=fun hu=>k203 p7 hu
   let p9:=fun hu=>k272 p4 hu
   let p10:=fun hu=>k321 hu a1
   let p11:=fun hu=>k348 hu p8 p9 p10 a2
   let p12:=fun hu=>k326 hu
   let p13:=fun hu=>k375 hu a3
   let p14:=nn (fun hu=>k4 p13 hu a2)
   let p15:=fun hu=>k91 p14 hu
   let p16:=fun hu=>k216 a0 hu
   let p17:=fun hu=>k211 a0 hu
   let p18:=fun hu=>k291 hu a3
   let p19:=fun hu=>k347 hu p15 p8 p16 p17 p18 p10 a2
   k7 p11 p12 p19
  have k379:c 51 = 2 → c 2 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k375 hu a2
   let p2:=nn (fun hu=>k4 p1 hu a1)
   let p3:=fun hu=>k91 p2 hu
   let p4:=fun hu=>k321 hu a0
   let p5:=fun hu=>k94 p2 hu
   let p6:=fun hu=>k365 a2 hu
   let p7:=nn (fun hu=>k66 hu p5 p6)
   let p8:=fun hu=>k124 hu p7
   let p9:=fun hu=>k291 hu a2
   let p10:=fun hu=>k377 hu p4 p8 p3 a1 p9
   let p11:=fun hu=>k378 hu a0 a1 a2
   let p12:=nn (fun hu=>k23 hu p10 p11)
   let p13:=fun hu=>k212 p12 hu
   let p14:=fun hu=>k210 p12 hu
   let p15:=nn (fun hu=>k343 hu p3 p13 p14 p9 p4 a1)
   let p16:=fun hu=>k76 p15 hu
   let p17:=nn (fun hu=>k7 hu p0 p16)
   let p18:=fun hu=>k215 p12 hu
   let p19:=nn (fun hu=>k340 p15 hu p18)
   let p20:=fun hu=>k44 hu p19
   let p21:=nn (fun hu=>k348 p17 p20 hu p4 a1)
   let p22:=fun hu=>k272 hu p21
   let p23:=fun hu=>k196 hu p12
   let p24:=fun hu=>k204 hu p19
   let p25:=nn (fun hu=>k21 p23 hu p24)
   let p26:=fun hu=>k200 p25 hu
   let p27:=fun hu=>k279 hu a0
   k36 p22 p26 p27
  have k380:c 17 = 0 → c 46 ≠ 0 → c 45 ≠ 2 → c 40 ≠ 1 → c 2 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k212 a0 hu
   let p2:=fun hu=>k210 a0 hu
   let p3:=nn (fun hu=>k343 hu a3 p1 p2 a5 a2 a4)
   let p4:=fun hu=>k76 p3 hu
   let p5:=nn (fun hu=>k7 hu p0 p4)
   let p6:=fun hu=>k215 a0 hu
   let p7:=nn (fun hu=>k340 p3 hu p6)
   let p8:=fun hu=>k44 hu p7
   k348 p5 p8 a1 a2 a4
  have k381:c 35 = 1 → c 15 ≠ 2 → c 46 ≠ 0 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 hu a0
   let p1:=nn (fun hu=>k21 hu p0 a1)
   let p2:=fun hu=>k199 p1 hu
   let p3:=fun hu=>k296 a0 hu
   let p4:=nn (fun hu=>k57 a2 p3 hu)
   let p5:=fun hu=>k274 hu p4
   k36 p2 a3 p5
  have k382:c 45 ≠ 2 → c 17 ≠ 1 → c 45 ≠ 1 → c 28 ≠ 1 → c 40 ≠ 1 → c 2 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k55 hu a2 a0)
   let p1:=fun hu=>k317 p0 hu
   let p2:=fun hu=>k380 hu p1 a0 a4 a5 a6
   let p3:=nn (fun hu=>k23 p2 a1 hu)
   let p4:=fun hu=>k198 hu p3
   let p5:=fun hu=>k381 hu p4 p1 a3
   let p6:=fun hu=>k348 hu p5 p1 a0 a5
   let p7:=fun hu=>k326 hu
   let p8:=fun hu=>k216 p3 hu
   let p9:=fun hu=>k211 p3 hu
   let p10:=fun hu=>k347 hu a4 p5 p8 p9 a6 a0 a5
   k7 p6 p7 p10
  have k383:c 5 = 2 → c 15 ≠ 2 → c 35 ≠ 0 → c 17 ≠ 1 → c 29 ≠ 2 → c 45 ≠ 1 → c 28 ≠ 1 → c 2 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=nn (fun hu=>k43 a2 hu p0)
   let p2:=fun hu=>k203 hu p1
   let p3:=nn (fun hu=>k21 hu p2 a1)
   let p4:=fun hu=>k76 hu a0
   let p5:=fun hu=>k356 hu p2 a4 p4 p0 a5 a6 a8 a7
   let p6:=nn (fun hu=>k23 hu a3 p5)
   k196 p3 p6
  have k384:c 17 ≠ 1 → c 29 ≠ 2 → c 45 ≠ 1 → c 28 ≠ 1 → c 40 ≠ 1 → c 8 ≠ 1 → c 2 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k326 hu
   let p2:=nn (fun hu=>k382 hu a0 a2 a3 a4 a6 a7)
   let p3:=fun hu=>k145 hu p2
   let p4:=nn (fun hu=>k11 hu a5 p3)
   let p5:=fun hu=>k140 p4 hu
   let p6:=nn (fun hu=>k37 p5 hu a1)
   let p7:=fun hu=>k281 p6 hu
   let p8:=fun hu=>k319 p2 hu
   let p9:=nn (fun hu=>k57 hu p7 p8)
   let p10:=fun hu=>k272 hu p9
   let p11:=nn (fun hu=>k36 p10 a3 hu)
   let p12:=fun hu=>k201 hu p11
   let p13:=fun hu=>k295 hu p9
   let p14:=fun hu=>k383 hu p12 p13 a0 a1 a2 a3 a6 a7
   let p15:=nn (fun hu=>k7 hu p1 p14)
   let p16:=fun hu=>k75 hu p15
   let p17:=fun hu=>k137 p4 hu
   let p18:=fun hu=>k290 hu p2
   let p19:=nn (fun hu=>k40 a7 hu p18)
   let p20:=fun hu=>k234 hu p19
   let p21:=nn (fun hu=>k27 p17 p20 hu)
   let p22:=fun hu=>k238 p21 hu
   let p23:=nn (fun hu=>k48 hu a4 p22)
   let p24:=fun hu=>k269 hu p23
   let p25:=fun hu=>k182 hu p21
   let p26:=fun hu=>k363 hu p24 p25 p16
   let p27:=nn (fun hu=>k23 hu a0 p26)
   let p28:=fun hu=>k215 p27 hu
   let p29:=fun hu=>k196 hu p27
   let p30:=nn (fun hu=>k21 p29 hu p12)
   let p31:=fun hu=>k203 p30 hu
   let p32:=nn (fun hu=>k43 p13 p31 hu)
   let p33:=fun hu=>k287 hu p32
   let p34:=nn (fun hu=>k39 p28 hu p33)
   let p35:=fun hu=>k81 hu p34
   let p36:=nn (fun hu=>k3 p16 p35 hu)
   let p37:=fun hu=>k84 p36 hu
   let p38:=nn (fun hu=>k42 hu p0 p37)
   let p39:=fun hu=>k189 hu p38
   let p40:=fun hu=>k210 p27 hu
   let p41:=fun hu=>k79 p36 hu
   let p42:=nn (fun hu=>k34 p40 hu p41)
   let p43:=fun hu=>k184 hu p42
   k18 p39 p43 p25
  have k385:c 29 ≠ 2 → c 38 ≠ 1 → c 45 ≠ 1 → c 28 ≠ 1 → c 22 ≠ 0 → c 6 ≠ 0 → c 40 ≠ 1 → c 8 ≠ 1 → c 2 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k384 hu a0 a2 a3 a6 a7 a8 a9)
   let p1:=fun hu=>k208 p0 hu
   let p2:=nn (fun hu=>k28 a4 p1 hu)
   let p3:=fun hu=>k241 p2 hu
   let p4:=nn (fun hu=>k47 hu a1 p3)
   let p5:=fun hu=>k307 p4 hu
   let p6:=fun hu=>k217 p0 hu
   let p7:=nn (fun hu=>k58 p5 p6 hu)
   let p8:=fun hu=>k277 hu p7
   let p9:=nn (fun hu=>k36 hu a3 p8)
   let p10:=nn (fun hu=>k377 p0 hu a5 a6 a8 a9)
   let p11:=fun hu=>k145 hu p10
   let p12:=nn (fun hu=>k11 hu a7 p11)
   let p13:=fun hu=>k140 p12 hu
   let p14:=nn (fun hu=>k37 p13 hu a0)
   let p15:=fun hu=>k281 p14 hu
   let p16:=fun hu=>k319 p10 hu
   let p17:=nn (fun hu=>k57 hu p15 p16)
   k272 p9 p17
  have k386:c 17 = 1 → c 47 ≠ 2 → c 38 ≠ 1 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k217 a0 hu
   let p1:=nn (fun hu=>k58 hu p0 a1)
   let p2:=fun hu=>k307 hu p1
   let p3:=fun hu=>k208 a0 hu
   let p4:=nn (fun hu=>k28 a3 p3 hu)
   let p5:=fun hu=>k241 p4 hu
   k47 p2 a2 p5
  have k387:c 28 = 2 → c 17 ≠ 2 → c 13 ≠ 2 → c 35 ≠ 0 → c 1 ≠ 0 → c 38 ≠ 1 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k277 a0 hu
   let p2:=fun hu=>k386 hu p1 a5 a6
   let p3:=nn (fun hu=>k23 hu p2 a1)
   let p4:=fun hu=>k215 p3 hu
   let p5:=fun hu=>k196 hu p3
   let p6:=fun hu=>k201 hu a0
   let p7:=nn (fun hu=>k21 p5 hu p6)
   let p8:=fun hu=>k203 p7 hu
   let p9:=nn (fun hu=>k43 a3 p8 hu)
   let p10:=fun hu=>k287 hu p9
   let p11:=nn (fun hu=>k39 p4 hu p10)
   let p12:=fun hu=>k81 hu p11
   let p13:=nn (fun hu=>k3 a4 p12 hu)
   let p14:=fun hu=>k84 p13 hu
   let p15:=nn (fun hu=>k42 hu p0 p14)
   let p16:=fun hu=>k189 hu p15
   let p17:=fun hu=>k210 p3 hu
   let p18:=fun hu=>k79 p13 hu
   let p19:=nn (fun hu=>k34 p17 hu p18)
   let p20:=fun hu=>k184 hu p19
   k18 p16 p20 a2
  have k388:c 38 ≠ 1 → c 45 ≠ 1 → c 32 ≠ 0 → c 28 ≠ 1 → c 22 ≠ 0 → c 6 ≠ 0 → c 40 ≠ 1 → c 8 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k326 hu
   let p2:=nn (fun hu=>k385 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p3:=fun hu=>k114 hu p2
   let p4:=nn (fun hu=>k7 hu p1 p3)
   let p5:=fun hu=>k75 hu p4
   let p6:=nn (fun hu=>k345 p2 hu a8)
   let p7:=fun hu=>k137 p6 hu
   let p8:=fun hu=>k143 p6 hu
   let p9:=nn (fun hu=>k55 p8 a1 hu)
   let p10:=fun hu=>k290 hu p9
   let p11:=nn (fun hu=>k40 a2 hu p10)
   let p12:=fun hu=>k234 hu p11
   let p13:=nn (fun hu=>k27 p7 p12 hu)
   let p14:=fun hu=>k238 p13 hu
   let p15:=nn (fun hu=>k48 hu a6 p14)
   let p16:=fun hu=>k269 hu p15
   let p17:=fun hu=>k182 hu p13
   let p18:=fun hu=>k363 hu p16 p17 p5
   let p19:=fun hu=>k115 p4 hu
   let p20:=fun hu=>k387 hu p18 p17 p19 p5 a0 a4
   let p21:=nn (fun hu=>k36 hu a3 p20)
   let p22:=fun hu=>k199 hu p21
   let p23:=fun hu=>k272 p21 hu
   let p24:=fun hu=>k282 p2 hu
   let p25:=nn (fun hu=>k57 p23 hu p24)
   let p26:=fun hu=>k296 hu p25
   let p27:=nn (fun hu=>k43 p19 p26 hu)
   let p28:=fun hu=>k204 hu p27
   let p29:=nn (fun hu=>k21 p22 hu p28)
   let p30:=fun hu=>k197 p29 hu
   let p31:=nn (fun hu=>k23 hu p30 p18)
   let p32:=fun hu=>k215 p31 hu
   let p33:=fun hu=>k287 hu p27
   let p34:=nn (fun hu=>k39 p32 hu p33)
   let p35:=fun hu=>k81 hu p34
   let p36:=nn (fun hu=>k3 p5 p35 hu)
   let p37:=fun hu=>k84 p36 hu
   let p38:=nn (fun hu=>k42 hu p0 p37)
   let p39:=fun hu=>k189 hu p38
   let p40:=fun hu=>k210 p31 hu
   let p41:=fun hu=>k79 p36 hu
   let p42:=nn (fun hu=>k34 p40 hu p41)
   let p43:=fun hu=>k184 hu p42
   k18 p39 p43 p17
  have k389:c 2 ≠ 2 → c 49 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k322 a1 hu
   let p1:=fun hu=>k379 hu a0 a1
   let p2:=nn (fun hu=>k64 p0 hu p1)
   let p3:=fun hu=>k310 hu p2
   let p4:=fun hu=>k320 hu p2
   let p5:=fun hu=>k291 hu a1
   let p6:=fun hu=>k278 hu p2
   let p7:=fun hu=>k375 hu a1
   let p8:=nn (fun hu=>k4 p7 hu a0)
   let p9:=fun hu=>k94 p8 hu
   let p10:=fun hu=>k365 a1 hu
   let p11:=nn (fun hu=>k66 hu p9 p10)
   let p12:=fun hu=>k242 hu p11
   let p13:=fun hu=>k124 hu p11
   let p14:=fun hu=>k91 p8 hu
   let p15:=fun hu=>k86 p8 hu
   k388 p3 p4 p5 p6 p12 p13 p14 p15 a0
  have k390:c 8 = 1 → c 28 = 0 → c 17 ≠ 2 → c 2 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=fun hu=>k335 hu
   let p2:=fun hu=>k326 hu
   let p3:=fun hu=>k327 hu
   let p4:=fun hu=>k89 a3 hu
   let p5:=nn (fun hu=>k16 hu p3 p4)
   let p6:=fun hu=>k170 p5 hu
   let p7:=fun hu=>k141 a0 hu
   let p8:=nn (fun hu=>k37 p6 p7 hu)
   let p9:=fun hu=>k114 hu p8
   let p10:=nn (fun hu=>k7 hu p2 p9)
   let p11:=fun hu=>k75 hu p10
   let p12:=fun hu=>k199 hu a1
   let p13:=fun hu=>k115 p10 hu
   let p14:=fun hu=>k272 a1 hu
   let p15:=fun hu=>k282 p8 hu
   let p16:=nn (fun hu=>k57 p14 hu p15)
   let p17:=fun hu=>k296 hu p16
   let p18:=nn (fun hu=>k43 p13 p17 hu)
   let p19:=fun hu=>k204 hu p18
   let p20:=nn (fun hu=>k21 p12 hu p19)
   let p21:=fun hu=>k197 p20 hu
   let p22:=nn (fun hu=>k23 hu p21 a2)
   let p23:=fun hu=>k215 p22 hu
   let p24:=fun hu=>k287 hu p18
   let p25:=nn (fun hu=>k39 p23 hu p24)
   let p26:=fun hu=>k81 hu p25
   let p27:=nn (fun hu=>k3 p11 p26 hu)
   let p28:=fun hu=>k84 p27 hu
   let p29:=nn (fun hu=>k42 hu p1 p28)
   let p30:=fun hu=>k189 hu p29
   let p31:=fun hu=>k210 p22 hu
   let p32:=fun hu=>k79 p27 hu
   let p33:=nn (fun hu=>k34 p31 hu p32)
   let p34:=fun hu=>k184 hu p33
   let p35:=nn (fun hu=>k18 p30 p34 hu)
   let p36:=fun hu=>k182 p35 hu
   let p37:=nn (fun hu=>k27 hu p0 p36)
   let p38:=fun hu=>k236 p37 hu
   let p39:=fun hu=>k212 p22 hu
   let p40:=fun hu=>k188 p35 hu
   let p41:=nn (fun hu=>k35 p39 hu p40)
   let p42:=fun hu=>k270 p41 hu
   let p43:=fun hu=>k92 a3 hu
   k48 p38 p42 p43
  have k391:c 28 = 0 → c 45 ≠ 2 → c 17 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu a3
   let p1:=nn (fun hu=>k389 hu a3)
   let p2:=fun hu=>k390 hu a0 a2 p1
   let p3:=fun hu=>k87 p1 hu
   let p4:=nn (fun hu=>k11 hu p2 p3)
   let p5:=fun hu=>k143 p4 hu
   let p6:=nn (fun hu=>k55 p5 hu a1)
   let p7:=fun hu=>k289 hu p6
   let p8:=nn (fun hu=>k40 p0 p7 hu)
   let p9:=fun hu=>k272 a0 hu
   let p10:=fun hu=>k318 p6 hu
   let p11:=nn (fun hu=>k57 p9 p10 hu)
   let p12:=fun hu=>k297 hu p11
   let p13:=fun hu=>k137 p4 hu
   let p14:=fun hu=>k235 hu p8
   let p15:=nn (fun hu=>k27 p13 hu p14)
   let p16:=fun hu=>k237 p15 hu
   let p17:=fun hu=>k92 p1 hu
   let p18:=nn (fun hu=>k48 hu p16 p17)
   let p19:=fun hu=>k269 hu p18
   let p20:=nn (fun hu=>k376 p8 hu p13)
   let p21:=fun hu=>k188 p20 hu
   let p22:=nn (fun hu=>k35 p19 hu p21)
   let p23:=fun hu=>k213 hu p22
   let p24:=nn (fun hu=>k23 hu p23 a2)
   let p25:=fun hu=>k215 p24 hu
   let p26:=fun hu=>k340 hu p12 p25
   let p27:=fun hu=>k210 p24 hu
   k341 p8 p26 p16 p19 p27
  have k392:c 13 = 2 → c 27 ≠ 0 → c 15 ≠ 1 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k188 a0 hu
   let p1:=nn (fun hu=>k35 a1 hu p0)
   let p2:=fun hu=>k213 hu p1
   let p3:=nn (fun hu=>k23 hu p2 a3)
   let p4:=fun hu=>k19 hu a0
   let p5:=nn (fun hu=>k354 p3 p4 p0 hu)
   let p6:=fun hu=>k196 hu p3
   let p7:=nn (fun hu=>k21 p6 a2 hu)
   let p8:=fun hu=>k204 p7 hu
   let p9:=fun hu=>k215 p3 hu
   k340 p5 p8 p9
  have k393:c 45 = 0 → c 46 ≠ 1 → c 2 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k89 a2 hu
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k170 p2 hu
   let p4:=fun hu=>k143 hu a0
   let p5:=fun hu=>k87 a2 hu
   let p6:=nn (fun hu=>k11 p4 hu p5)
   let p7:=fun hu=>k141 p6 hu
   let p8:=fun hu=>k317 a0 hu
   let p9:=nn (fun hu=>k57 p8 a1 hu)
   let p10:=fun hu=>k282 hu p9
   k37 p3 p7 p10
  have k394:c 38 = 1 → c 22 ≠ 0 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k291 hu a2
   let p1:=fun hu=>k322 a2 hu
   let p2:=fun hu=>k310 a0 hu
   let p3:=nn (fun hu=>k64 p1 p2 hu)
   let p4:=fun hu=>k321 hu p3
   let p5:=fun hu=>k240 hu a0
   let p6:=nn (fun hu=>k28 a1 p5 hu)
   let p7:=fun hu=>k209 hu p6
   let p8:=fun hu=>k391 hu p4 p7 a2
   let p9:=fun hu=>k279 hu p3
   let p10:=nn (fun hu=>k36 p8 hu p9)
   let p11:=fun hu=>k273 p10 hu
   let p12:=nn (fun hu=>k389 hu a2)
   let p13:=fun hu=>k393 hu p11 p12
   let p14:=nn (fun hu=>k55 p13 hu p4)
   let p15:=fun hu=>k289 hu p14
   let p16:=nn (fun hu=>k40 p0 p15 hu)
   let p17:=fun hu=>k144 hu p14
   let p18:=fun hu=>k87 p12 hu
   let p19:=nn (fun hu=>k11 hu p17 p18)
   let p20:=fun hu=>k137 p19 hu
   let p21:=nn (fun hu=>k376 p16 hu p20)
   let p22:=fun hu=>k200 hu p10
   let p23:=nn (fun hu=>k392 p21 hu p22 p7)
   let p24:=fun hu=>k269 p23 hu
   let p25:=fun hu=>k235 hu p16
   let p26:=nn (fun hu=>k27 p20 hu p25)
   let p27:=fun hu=>k237 p26 hu
   let p28:=fun hu=>k92 p12 hu
   k48 p24 p27 p28
  have k395:c 28 = 1 → c 38 ≠ 1 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k291 hu a2
   let p1:=fun hu=>k273 a0 hu
   let p2:=nn (fun hu=>k389 hu a2)
   let p3:=fun hu=>k393 hu p1 p2
   let p4:=fun hu=>k322 a2 hu
   let p5:=fun hu=>k278 a0 hu
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   let p7:=fun hu=>k321 hu p6
   let p8:=nn (fun hu=>k55 p3 hu p7)
   let p9:=fun hu=>k289 hu p8
   let p10:=nn (fun hu=>k40 p0 p9 hu)
   let p11:=fun hu=>k144 hu p8
   let p12:=fun hu=>k87 p2 hu
   let p13:=nn (fun hu=>k11 hu p11 p12)
   let p14:=fun hu=>k137 p13 hu
   let p15:=nn (fun hu=>k376 p10 hu p14)
   let p16:=fun hu=>k200 hu a0
   let p17:=fun hu=>k311 hu p6
   let p18:=nn (fun hu=>k47 hu a1 p17)
   let p19:=fun hu=>k307 p18 hu
   let p20:=fun hu=>k276 a0 hu
   let p21:=nn (fun hu=>k58 p19 p20 hu)
   let p22:=fun hu=>k218 hu p21
   let p23:=nn (fun hu=>k392 p15 hu p16 p22)
   let p24:=fun hu=>k269 p23 hu
   let p25:=fun hu=>k235 hu p10
   let p26:=nn (fun hu=>k27 p14 hu p25)
   let p27:=fun hu=>k237 p26 hu
   let p28:=fun hu=>k92 p2 hu
   k48 p24 p27 p28
  have k396:c 45 = 1 → c 46 ≠ 1 → c 28 ≠ 1 → c 49 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k291 hu a3
   let p2:=fun hu=>k289 hu a0
   let p3:=nn (fun hu=>k40 p1 p2 hu)
   let p4:=fun hu=>k288 p3 hu
   let p5:=nn (fun hu=>k42 hu p0 p4)
   let p6:=fun hu=>k83 hu p5
   let p7:=fun hu=>k322 a3 hu
   let p8:=fun hu=>k320 a0 hu
   let p9:=nn (fun hu=>k64 p7 p8 hu)
   let p10:=fun hu=>k279 hu p9
   let p11:=nn (fun hu=>k36 hu a2 p10)
   let p12:=fun hu=>k272 p11 hu
   let p13:=nn (fun hu=>k57 p12 a1 hu)
   let p14:=fun hu=>k297 hu p13
   let p15:=fun hu=>k56 a0 hu
   let p16:=nn (fun hu=>k391 p11 p15 hu a3)
   let p17:=fun hu=>k198 hu p16
   let p18:=fun hu=>k381 hu p17 p12 a2
   let p19:=nn (fun hu=>k43 hu p18 p14)
   let p20:=fun hu=>k285 hu p19
   let p21:=fun hu=>k340 hu p14 p20
   let p22:=nn (fun hu=>k3 p6 hu p21)
   let p23:=fun hu=>k216 p16 hu
   let p24:=nn (fun hu=>k39 p20 hu p23)
   k81 p22 p24
  have k397:c 17 = 2 → c 13 ≠ 2 → c 35 ≠ 0 → c 6 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k120 hu a0
   let p1:=nn (fun hu=>k8 a3 hu p0)
   let p2:=fun hu=>k122 p1 hu
   let p3:=nn (fun hu=>k48 hu p2 a4)
   let p4:=fun hu=>k269 hu p3
   let p5:=nn (fun hu=>k363 a0 p4 a1 hu)
   let p6:=fun hu=>k80 p5 hu
   let p7:=fun hu=>k216 a0 hu
   let p8:=nn (fun hu=>k39 p6 hu p7)
   let p9:=fun hu=>k286 p8 hu
   let p10:=fun hu=>k75 p5 hu
   let p11:=fun hu=>k326 hu
   let p12:=nn (fun hu=>k7 p10 p11 hu)
   let p13:=fun hu=>k116 p12 hu
   k43 a2 p9 p13
  have k398:c 46 ≠ 1 → c 8 = 0 → c 53 = 0 → c 49 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 a1 hu
   let p1:=fun hu=>k242 hu a2
   let p2:=fun hu=>k394 hu p1 a3
   let p3:=fun hu=>k395 hu p2 a3
   let p4:=fun hu=>k396 hu a0 p3 a3
   let p5:=nn (fun hu=>k55 p0 p4 hu)
   let p6:=fun hu=>k319 p5 hu
   let p7:=nn (fun hu=>k57 hu a0 p6)
   let p8:=fun hu=>k272 hu p7
   let p9:=nn (fun hu=>k36 p8 p3 hu)
   let p10:=fun hu=>k137 a1 hu
   let p11:=fun hu=>k291 hu a3
   let p12:=fun hu=>k290 hu p5
   let p13:=nn (fun hu=>k40 p11 hu p12)
   let p14:=fun hu=>k234 hu p13
   let p15:=nn (fun hu=>k27 p10 p14 hu)
   let p16:=fun hu=>k182 hu p15
   let p17:=fun hu=>k295 hu p7
   let p18:=fun hu=>k124 hu a2
   let p19:=nn (fun hu=>k389 hu a3)
   let p20:=fun hu=>k92 p19 hu
   let p21:=fun hu=>k397 hu p16 p17 p18 p20
   let p22:=nn (fun hu=>k387 p9 p21 p16 p17 hu p2 p1)
   let p23:=fun hu=>k75 p22 hu
   let p24:=fun hu=>k326 hu
   let p25:=nn (fun hu=>k7 p23 p24 hu)
   let p26:=fun hu=>k277 p9 hu
   let p27:=fun hu=>k386 hu p26 p2 p1
   let p28:=nn (fun hu=>k23 hu p27 p21)
   let p29:=fun hu=>k196 hu p28
   let p30:=fun hu=>k201 hu p9
   let p31:=nn (fun hu=>k21 p29 hu p30)
   let p32:=fun hu=>k203 p31 hu
   let p33:=nn (fun hu=>k43 p17 p32 hu)
   k116 p25 p33
  have k399:c 8 = 0 → c 53 = 0 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k326 hu
   let p2:=fun hu=>k140 a0 hu
   let p3:=nn (fun hu=>k398 hu a0 a1 a2)
   let p4:=fun hu=>k281 hu p3
   let p5:=nn (fun hu=>k37 p2 p4 hu)
   let p6:=fun hu=>k114 hu p5
   let p7:=nn (fun hu=>k7 hu p1 p6)
   let p8:=fun hu=>k75 hu p7
   let p9:=fun hu=>k242 hu a1
   let p10:=fun hu=>k394 hu p9 a2
   let p11:=fun hu=>k395 hu p10 a2
   let p12:=fun hu=>k137 a0 hu
   let p13:=fun hu=>k291 hu a2
   let p14:=fun hu=>k143 a0 hu
   let p15:=fun hu=>k318 hu p3
   let p16:=nn (fun hu=>k55 p14 p15 hu)
   let p17:=fun hu=>k290 hu p16
   let p18:=nn (fun hu=>k40 p13 hu p17)
   let p19:=fun hu=>k234 hu p18
   let p20:=nn (fun hu=>k27 p12 p19 hu)
   let p21:=fun hu=>k182 hu p20
   let p22:=fun hu=>k115 p7 hu
   let p23:=fun hu=>k124 hu a1
   let p24:=nn (fun hu=>k389 hu a2)
   let p25:=fun hu=>k92 p24 hu
   let p26:=fun hu=>k397 hu p21 p22 p23 p25
   let p27:=fun hu=>k387 hu p26 p21 p22 p8 p10 p9
   let p28:=nn (fun hu=>k36 hu p11 p27)
   let p29:=fun hu=>k199 hu p28
   let p30:=fun hu=>k296 hu p3
   let p31:=nn (fun hu=>k43 p22 p30 hu)
   let p32:=fun hu=>k204 hu p31
   let p33:=nn (fun hu=>k21 p29 hu p32)
   let p34:=fun hu=>k197 p33 hu
   let p35:=nn (fun hu=>k23 hu p34 p26)
   let p36:=fun hu=>k215 p35 hu
   let p37:=fun hu=>k287 hu p31
   let p38:=nn (fun hu=>k39 p36 hu p37)
   let p39:=fun hu=>k81 hu p38
   let p40:=nn (fun hu=>k3 p8 p39 hu)
   let p41:=fun hu=>k84 p40 hu
   let p42:=nn (fun hu=>k42 hu p0 p41)
   let p43:=fun hu=>k189 hu p42
   let p44:=fun hu=>k210 p35 hu
   let p45:=fun hu=>k79 p40 hu
   let p46:=nn (fun hu=>k34 p44 hu p45)
   let p47:=fun hu=>k184 hu p46
   k18 p43 p47 p21
  have k400:c 17 ≠ 2 → c 8 = 1 → c 28 ≠ 1 → c 38 ≠ 1 → c 22 ≠ 0 → c 2 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k138 a1 hu
   let p1:=fun hu=>k390 a1 hu a0 a5
   let p2:=nn (fun hu=>k36 p1 a2 hu)
   let p3:=fun hu=>k326 hu
   let p4:=fun hu=>k327 hu
   let p5:=fun hu=>k89 a5 hu
   let p6:=nn (fun hu=>k16 hu p4 p5)
   let p7:=fun hu=>k170 p6 hu
   let p8:=fun hu=>k141 a1 hu
   let p9:=nn (fun hu=>k37 p7 p8 hu)
   let p10:=fun hu=>k114 hu p9
   let p11:=nn (fun hu=>k7 hu p3 p10)
   let p12:=fun hu=>k115 p11 hu
   let p13:=fun hu=>k75 hu p11
   let p14:=nn (fun hu=>k387 p2 a0 hu p12 p13 a3 a4)
   let p15:=fun hu=>k182 p14 hu
   let p16:=nn (fun hu=>k27 hu p0 p15)
   let p17:=fun hu=>k236 p16 hu
   let p18:=fun hu=>k277 p2 hu
   let p19:=fun hu=>k386 hu p18 a3 a4
   let p20:=nn (fun hu=>k23 hu p19 a0)
   let p21:=fun hu=>k212 p20 hu
   let p22:=fun hu=>k188 p14 hu
   let p23:=nn (fun hu=>k35 p21 hu p22)
   let p24:=fun hu=>k270 p23 hu
   let p25:=fun hu=>k92 a5 hu
   k48 p17 p24 p25
  have k401:c 53 = 0 → c 49 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k124 hu a0
   let p1:=fun hu=>k399 hu a0 a1
   let p2:=nn (fun hu=>k389 hu a1)
   let p3:=fun hu=>k87 p2 hu
   let p4:=nn (fun hu=>k11 p1 hu p3)
   let p5:=fun hu=>k242 hu a0
   let p6:=fun hu=>k394 hu p5 a1
   let p7:=fun hu=>k395 hu p6 a1
   let p8:=nn (fun hu=>k400 hu p4 p7 p6 p5 p2)
   let p9:=fun hu=>k120 hu p8
   let p10:=nn (fun hu=>k8 p0 hu p9)
   let p11:=fun hu=>k122 p10 hu
   let p12:=fun hu=>k92 p2 hu
   let p13:=nn (fun hu=>k48 hu p11 p12)
   let p14:=fun hu=>k236 hu p13
   let p15:=fun hu=>k138 p4 hu
   let p16:=fun hu=>k326 hu
   let p17:=fun hu=>k327 hu
   let p18:=fun hu=>k89 p2 hu
   let p19:=nn (fun hu=>k16 hu p17 p18)
   let p20:=fun hu=>k170 p19 hu
   let p21:=fun hu=>k141 p4 hu
   let p22:=nn (fun hu=>k37 p20 p21 hu)
   let p23:=fun hu=>k114 hu p22
   let p24:=nn (fun hu=>k7 hu p16 p23)
   let p25:=fun hu=>k115 p24 hu
   let p26:=nn (fun hu=>k397 p8 hu p25 p0 p12)
   let p27:=fun hu=>k182 p26 hu
   k27 p14 p15 p27
  have k402:c 17 = 2 → c 49 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k401 hu a1
   let p1:=fun hu=>k365 a1 hu
   let p2:=nn (fun hu=>k66 p0 hu p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k209 a0 hu
   let p5:=nn (fun hu=>k28 hu p3 p4)
   let p6:=fun hu=>k239 p5 hu
   let p7:=fun hu=>k72 hu a1
   let p8:=fun hu=>k73 hu p2
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k71 p9 hu
   let p11:=nn (fun hu=>k47 p6 hu p10)
   let p12:=fun hu=>k308 p11 hu
   let p13:=fun hu=>k218 a0 hu
   let p14:=nn (fun hu=>k58 hu p12 p13)
   let p15:=fun hu=>k275 hu p14
   let p16:=fun hu=>k322 a1 hu
   let p17:=fun hu=>k310 p11 hu
   let p18:=nn (fun hu=>k64 p16 p17 hu)
   let p19:=fun hu=>k279 hu p18
   let p20:=nn (fun hu=>k36 p15 hu p19)
   let p21:=fun hu=>k273 p20 hu
   let p22:=nn (fun hu=>k389 hu a1)
   let p23:=fun hu=>k393 hu p21 p22
   let p24:=fun hu=>k321 hu p18
   let p25:=nn (fun hu=>k55 p23 hu p24)
   let p26:=fun hu=>k144 hu p25
   let p27:=fun hu=>k87 p22 hu
   let p28:=nn (fun hu=>k11 hu p26 p27)
   let p29:=fun hu=>k137 p28 hu
   let p30:=fun hu=>k125 hu p2
   let p31:=fun hu=>k120 hu a0
   let p32:=nn (fun hu=>k8 hu p30 p31)
   let p33:=fun hu=>k121 p32 hu
   let p34:=fun hu=>k92 p22 hu
   let p35:=nn (fun hu=>k48 p33 hu p34)
   let p36:=fun hu=>k237 hu p35
   let p37:=fun hu=>k291 hu a1
   let p38:=fun hu=>k289 hu p25
   let p39:=nn (fun hu=>k40 p37 p38 hu)
   let p40:=fun hu=>k235 hu p39
   k27 p29 p36 p40
  have k403:c 28 = 1 → c 21 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k291 hu a2
   let p1:=fun hu=>k273 a0 hu
   let p2:=nn (fun hu=>k389 hu a2)
   let p3:=fun hu=>k393 hu p1 p2
   let p4:=fun hu=>k322 a2 hu
   let p5:=fun hu=>k278 a0 hu
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   let p7:=fun hu=>k321 hu p6
   let p8:=nn (fun hu=>k55 p3 hu p7)
   let p9:=fun hu=>k289 hu p8
   let p10:=nn (fun hu=>k40 p0 p9 hu)
   let p11:=fun hu=>k144 hu p8
   let p12:=fun hu=>k87 p2 hu
   let p13:=nn (fun hu=>k11 hu p11 p12)
   let p14:=fun hu=>k137 p13 hu
   let p15:=nn (fun hu=>k376 p10 hu p14)
   let p16:=fun hu=>k200 hu a0
   let p17:=fun hu=>k402 hu a2
   let p18:=nn (fun hu=>k392 p15 hu p16 p17)
   let p19:=fun hu=>k269 p18 hu
   let p20:=nn (fun hu=>k27 p14 hu a1)
   let p21:=fun hu=>k237 p20 hu
   let p22:=fun hu=>k92 p2 hu
   k48 p19 p21 p22
  have k404:c 45 = 1 → c 28 ≠ 1 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k318 a0 hu
   k396 a0 p0 a1 a2
  have k405:c 45 = 2 → c 21 ≠ 2 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k402 hu a2
   let p1:=fun hu=>k291 hu a2
   let p2:=fun hu=>k290 hu a0
   let p3:=nn (fun hu=>k40 p1 hu p2)
   let p4:=fun hu=>k234 hu p3
   let p5:=nn (fun hu=>k27 hu p4 a1)
   let p6:=fun hu=>k137 hu p5
   let p7:=fun hu=>k145 hu a0
   let p8:=nn (fun hu=>k11 p6 hu p7)
   let p9:=fun hu=>k403 hu a1 a2
   let p10:=fun hu=>k322 a2 hu
   let p11:=fun hu=>k321 a0 hu
   let p12:=nn (fun hu=>k64 p10 hu p11)
   let p13:=fun hu=>k310 hu p12
   let p14:=fun hu=>k72 hu a2
   let p15:=fun hu=>k401 hu a2
   let p16:=fun hu=>k365 a2 hu
   let p17:=nn (fun hu=>k66 p15 hu p16)
   let p18:=fun hu=>k73 hu p17
   let p19:=nn (fun hu=>k2 p14 p18 hu)
   let p20:=fun hu=>k71 p19 hu
   let p21:=nn (fun hu=>k47 hu p13 p20)
   let p22:=fun hu=>k239 hu p21
   let p23:=nn (fun hu=>k389 hu a2)
   k400 p0 p8 p9 p13 p22 p23
  have k406:c 21 ≠ 2 → c 49 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k402 hu a1
   let p1:=fun hu=>k403 hu a0 a1
   let p2:=fun hu=>k404 hu p1 a1
   let p3:=fun hu=>k405 hu a0 a1
   let p4:=nn (fun hu=>k55 hu p2 p3)
   let p5:=fun hu=>k143 hu p4
   let p6:=nn (fun hu=>k389 hu a1)
   let p7:=fun hu=>k87 p6 hu
   let p8:=nn (fun hu=>k11 p5 hu p7)
   let p9:=fun hu=>k322 a1 hu
   let p10:=fun hu=>k391 hu p3 p0 a1
   let p11:=nn (fun hu=>k36 p10 p1 hu)
   let p12:=fun hu=>k279 p11 hu
   let p13:=nn (fun hu=>k64 p9 hu p12)
   let p14:=fun hu=>k310 hu p13
   let p15:=nn (fun hu=>k400 p0 p8 p1 p14 hu p6)
   let p16:=fun hu=>k72 hu a1
   let p17:=fun hu=>k401 hu a1
   let p18:=fun hu=>k365 a1 hu
   let p19:=nn (fun hu=>k66 p17 hu p18)
   let p20:=fun hu=>k73 hu p19
   let p21:=nn (fun hu=>k2 p16 p20 hu)
   let p22:=fun hu=>k71 p21 hu
   let p23:=nn (fun hu=>k47 hu p14 p22)
   k239 p15 p23
  have k407:c 45 ≠ 2 → c 28 ≠ 1 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k402 hu a2
   let p1:=fun hu=>k404 hu a1 a2
   let p2:=nn (fun hu=>k55 hu p1 a0)
   let p3:=fun hu=>k143 hu p2
   let p4:=nn (fun hu=>k389 hu a2)
   let p5:=fun hu=>k87 p4 hu
   let p6:=nn (fun hu=>k11 p3 hu p5)
   let p7:=fun hu=>k322 a2 hu
   let p8:=fun hu=>k391 hu a0 p0 a2
   let p9:=nn (fun hu=>k36 p8 a1 hu)
   let p10:=fun hu=>k279 p9 hu
   let p11:=nn (fun hu=>k64 p7 hu p10)
   let p12:=fun hu=>k310 hu p11
   let p13:=nn (fun hu=>k400 p0 p6 a1 p12 hu p4)
   let p14:=fun hu=>k72 hu a2
   let p15:=fun hu=>k401 hu a2
   let p16:=fun hu=>k365 a2 hu
   let p17:=nn (fun hu=>k66 p15 hu p16)
   let p18:=fun hu=>k73 hu p17
   let p19:=nn (fun hu=>k2 p14 p18 hu)
   let p20:=fun hu=>k71 p19 hu
   let p21:=nn (fun hu=>k47 hu p12 p20)
   k239 p13 p21
  have k408:c 5 = 0 → c 28 = 2 → c 38 ≠ 1 → c 49 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k402 hu a3
   let p1:=nn (fun hu=>k406 hu a3)
   let p2:=fun hu=>k182 hu p1
   let p3:=fun hu=>k115 a0 hu
   let p4:=fun hu=>k75 hu a0
   let p5:=nn (fun hu=>k387 a1 p0 p2 p3 p4 a2 hu)
   let p6:=fun hu=>k239 p5 hu
   let p7:=fun hu=>k72 hu a3
   let p8:=fun hu=>k401 hu a3
   let p9:=fun hu=>k365 a3 hu
   let p10:=nn (fun hu=>k66 p8 hu p9)
   let p11:=fun hu=>k73 hu p10
   let p12:=nn (fun hu=>k2 p7 p11 hu)
   let p13:=fun hu=>k71 p12 hu
   k47 p6 a2 p13
  have k409:c 28 = 2 → c 45 = 2 → c 49 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k277 a0 hu
   let p1:=fun hu=>k322 a2 hu
   let p2:=fun hu=>k279 a0 hu
   let p3:=nn (fun hu=>k64 p1 hu p2)
   let p4:=fun hu=>k310 hu p3
   let p5:=fun hu=>k72 hu a2
   let p6:=fun hu=>k401 hu a2
   let p7:=fun hu=>k365 a2 hu
   let p8:=nn (fun hu=>k66 p6 hu p7)
   let p9:=fun hu=>k73 hu p8
   let p10:=nn (fun hu=>k2 p5 p9 hu)
   let p11:=fun hu=>k71 p10 hu
   let p12:=nn (fun hu=>k47 hu p4 p11)
   let p13:=fun hu=>k239 hu p12
   let p14:=fun hu=>k386 hu p0 p4 p13
   let p15:=fun hu=>k402 hu a2
   let p16:=nn (fun hu=>k23 hu p14 p15)
   let p17:=fun hu=>k196 hu p16
   let p18:=fun hu=>k201 hu a0
   let p19:=nn (fun hu=>k21 p17 hu p18)
   let p20:=fun hu=>k327 hu
   let p21:=nn (fun hu=>k389 hu a2)
   let p22:=fun hu=>k89 p21 hu
   let p23:=nn (fun hu=>k16 hu p20 p22)
   let p24:=fun hu=>k170 p23 hu
   let p25:=fun hu=>k408 hu a0 p4 a2
   let p26:=fun hu=>k326 hu
   let p27:=nn (fun hu=>k7 p25 p26 hu)
   let p28:=fun hu=>k114 p27 hu
   let p29:=nn (fun hu=>k37 p24 hu p28)
   let p30:=fun hu=>k281 p29 hu
   let p31:=fun hu=>k274 a0 hu
   let p32:=nn (fun hu=>k57 hu p30 p31)
   let p33:=fun hu=>k295 hu p32
   let p34:=fun hu=>k116 p27 hu
   let p35:=nn (fun hu=>k43 p33 hu p34)
   k203 p19 p35
  have k410:c 28 ≠ 1 → c 49 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k335 hu
   let p1:=fun hu=>k326 hu
   let p2:=nn (fun hu=>k407 hu a0 a1)
   let p3:=fun hu=>k409 hu p2 a1
   let p4:=nn (fun hu=>k36 hu a0 p3)
   let p5:=fun hu=>k402 hu a1
   let p6:=nn (fun hu=>k389 hu a1)
   let p7:=fun hu=>k390 hu p4 p5 p6
   let p8:=fun hu=>k87 p6 hu
   let p9:=nn (fun hu=>k11 hu p7 p8)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k272 p4 hu
   let p12:=fun hu=>k319 p2 hu
   let p13:=nn (fun hu=>k57 p11 hu p12)
   let p14:=fun hu=>k281 hu p13
   let p15:=nn (fun hu=>k37 p10 p14 hu)
   let p16:=fun hu=>k114 hu p15
   let p17:=nn (fun hu=>k7 hu p1 p16)
   let p18:=fun hu=>k75 hu p17
   let p19:=fun hu=>k199 hu p4
   let p20:=fun hu=>k115 p17 hu
   let p21:=fun hu=>k296 hu p13
   let p22:=nn (fun hu=>k43 p20 p21 hu)
   let p23:=fun hu=>k204 hu p22
   let p24:=nn (fun hu=>k21 p19 hu p23)
   let p25:=fun hu=>k197 p24 hu
   let p26:=nn (fun hu=>k23 hu p25 p5)
   let p27:=fun hu=>k215 p26 hu
   let p28:=fun hu=>k287 hu p22
   let p29:=nn (fun hu=>k39 p27 hu p28)
   let p30:=fun hu=>k81 hu p29
   let p31:=nn (fun hu=>k3 p18 p30 hu)
   let p32:=fun hu=>k84 p31 hu
   let p33:=nn (fun hu=>k42 hu p0 p32)
   let p34:=fun hu=>k189 hu p33
   let p35:=fun hu=>k210 p26 hu
   let p36:=fun hu=>k79 p31 hu
   let p37:=nn (fun hu=>k34 p35 hu p36)
   let p38:=fun hu=>k184 hu p37
   let p39:=nn (fun hu=>k406 hu a1)
   let p40:=fun hu=>k182 hu p39
   k18 p34 p38 p40
  have k411:c 49 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k410 hu a0)
   let p1:=fun hu=>k273 p0 hu
   let p2:=nn (fun hu=>k389 hu a0)
   let p3:=fun hu=>k393 hu p1 p2
   let p4:=fun hu=>k291 hu a0
   let p5:=nn (fun hu=>k406 hu a0)
   let p6:=fun hu=>k235 p5 hu
   let p7:=nn (fun hu=>k40 p4 hu p6)
   let p8:=fun hu=>k289 p7 hu
   let p9:=fun hu=>k322 a0 hu
   let p10:=fun hu=>k278 p0 hu
   let p11:=nn (fun hu=>k64 p9 p10 hu)
   let p12:=fun hu=>k321 hu p11
   k55 p3 p8 p12
  have k412:c 41 ≠ 0 → c 41 ≠ 1 → c 7 = 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k49 a0 a1 hu)
   let p1:=fun hu=>k154 hu p0
   let p2:=nn (fun hu=>k12 a3 hu p1)
   let p3:=fun hu=>k331 hu
   let p4:=fun hu=>k128 a2 hu
   let p5:=nn (fun hu=>k38 p3 hu p4)
   let p6:=fun hu=>k283 p5 hu
   let p7:=fun hu=>k131 a2 hu
   k350 p2 a0 p6 p7
  have k413:c 36 = 1 → c 48 ≠ 2 → c 7 = 2 → c 10 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k105 hu a0
   let p1:=fun hu=>k299 a0 hu
   let p2:=nn (fun hu=>k412 hu p1 a2 a4)
   let p3:=fun hu=>k177 hu p2
   let p4:=fun hu=>k330 hu
   let p5:=fun hu=>k312 p2 hu
   let p6:=fun hu=>k331 hu
   let p7:=fun hu=>k128 a2 hu
   let p8:=nn (fun hu=>k38 p6 hu p7)
   let p9:=fun hu=>k283 p8 hu
   let p10:=nn (fun hu=>k52 p5 p9 hu)
   let p11:=fun hu=>k233 hu p10
   let p12:=nn (fun hu=>k26 p4 hu p11)
   let p13:=fun hu=>k175 hu p12
   let p14:=nn (fun hu=>k17 p3 p13 hu)
   let p15:=fun hu=>k103 hu p14
   let p16:=nn (fun hu=>k6 hu p0 p15)
   let p17:=fun hu=>k107 p16 hu
   let p18:=nn (fun hu=>k59 p17 hu a1)
   let p19:=fun hu=>k162 hu p18
   let p20:=fun hu=>k110 p16 hu
   let p21:=fun hu=>k329 hu
   let p22:=fun hu=>k174 p14 hu
   let p23:=nn (fun hu=>k22 p21 hu p22)
   let p24:=fun hu=>k206 p23 hu
   let p25:=nn (fun hu=>k65 p20 p24 hu)
   let p26:=fun hu=>k169 hu p25
   k14 a3 p19 p26
  have k414:c 7 = 2 → c 50 = 0 → c 36 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k262 hu a1
   let p2:=fun hu=>k332 hu
   let p3:=fun hu=>k133 a0 hu
   let p4:=nn (fun hu=>k51 p2 hu p3)
   let p5:=fun hu=>k257 hu p4
   let p6:=nn (fun hu=>k32 p1 p5 hu)
   let p7:=fun hu=>k195 hu p6
   let p8:=nn (fun hu=>k20 p0 hu p7)
   let p9:=fun hu=>k192 p8 hu
   let p10:=fun hu=>k261 p6 hu
   let p11:=fun hu=>k164 hu a1
   let p12:=fun hu=>k413 hu p10 a0 p11 a3
   let p13:=nn (fun hu=>k45 a2 p12 hu)
   let p14:=fun hu=>k226 hu p13
   let p15:=nn (fun hu=>k25 hu p9 p14)
   let p16:=fun hu=>k229 p15 hu
   let p17:=nn (fun hu=>k59 p16 hu p10)
   let p18:=fun hu=>k108 hu p17
   let p19:=fun hu=>k106 hu p13
   let p20:=nn (fun hu=>k6 hu p18 p19)
   let p21:=fun hu=>k101 p20 hu
   let p22:=fun hu=>k329 hu
   let p23:=fun hu=>k110 p20 hu
   let p24:=fun hu=>k162 hu p17
   let p25:=nn (fun hu=>k14 p11 p24 hu)
   let p26:=fun hu=>k169 p25 hu
   let p27:=nn (fun hu=>k65 p23 hu p26)
   let p28:=fun hu=>k206 hu p27
   let p29:=nn (fun hu=>k22 p22 p28 hu)
   let p30:=fun hu=>k174 hu p29
   let p31:=nn (fun hu=>k17 p21 hu p30)
   let p32:=fun hu=>k178 p31 hu
   let p33:=nn (fun hu=>k412 hu p32 a0 a3)
   let p34:=fun hu=>k312 p33 hu
   let p35:=fun hu=>k331 hu
   let p36:=fun hu=>k128 a0 hu
   let p37:=nn (fun hu=>k38 p35 hu p36)
   let p38:=fun hu=>k283 p37 hu
   let p39:=fun hu=>k330 hu
   let p40:=fun hu=>k175 p31 hu
   let p41:=nn (fun hu=>k26 p39 p40 hu)
   let p42:=fun hu=>k233 p41 hu
   k52 p34 p38 p42
  have k415:c 43 = 0 → c 41 ≠ 2 → c 37 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k312 hu a0
   let p1:=nn (fun hu=>k49 p0 hu a1)
   let p2:=fun hu=>k153 hu p1
   let p3:=fun hu=>k304 hu a0
   let p4:=nn (fun hu=>k46 p3 a2 hu)
   let p5:=fun hu=>k151 hu p4
   k12 a3 p2 p5
  have k416:c 36 = 2 → c 48 ≠ 1 → c 43 ≠ 2 → c 37 ≠ 1 → c 10 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=fun hu=>k415 hu p0 a3 a5
   let p2:=nn (fun hu=>k52 p1 hu a2)
   let p3:=fun hu=>k313 hu p2
   let p4:=nn (fun hu=>k49 hu p3 p0)
   let p5:=fun hu=>k177 hu p4
   let p6:=fun hu=>k330 hu
   let p7:=fun hu=>k232 hu p2
   let p8:=nn (fun hu=>k26 p6 p7 hu)
   let p9:=fun hu=>k176 hu p8
   let p10:=nn (fun hu=>k17 p5 hu p9)
   let p11:=fun hu=>k102 hu p10
   let p12:=fun hu=>k106 hu a0
   let p13:=nn (fun hu=>k6 hu p11 p12)
   let p14:=fun hu=>k110 p13 hu
   let p15:=fun hu=>k329 hu
   let p16:=fun hu=>k173 p10 hu
   let p17:=nn (fun hu=>k22 p15 p16 hu)
   let p18:=fun hu=>k207 p17 hu
   let p19:=nn (fun hu=>k65 p14 hu p18)
   let p20:=fun hu=>k168 hu p19
   let p21:=fun hu=>k107 p13 hu
   let p22:=nn (fun hu=>k59 p21 a1 hu)
   let p23:=fun hu=>k163 hu p22
   k14 a4 p20 p23
  have k417:c 50 = 0 → c 36 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k330 hu
   let p1:=fun hu=>k262 hu a0
   let p2:=fun hu=>k62 a0 hu
   let p3:=fun hu=>k414 hu a0 a1 a2
   let p4:=fun hu=>k368 hu p2 p3
   let p5:=nn (fun hu=>k32 p1 hu p4)
   let p6:=fun hu=>k260 p5 hu
   let p7:=fun hu=>k134 hu a0
   let p8:=nn (fun hu=>k9 p7 hu p3)
   let p9:=fun hu=>k130 p8 hu
   let p10:=fun hu=>k336 hu p9 p3
   let p11:=fun hu=>k164 hu a0
   let p12:=fun hu=>k416 hu p6 p10 p9 p11 a2
   let p13:=nn (fun hu=>k45 a1 hu p12)
   let p14:=fun hu=>k105 hu p13
   let p15:=fun hu=>k225 hu p13
   let p16:=fun hu=>k367 hu p11 p2 p3
   let p17:=nn (fun hu=>k25 hu p15 p16)
   let p18:=fun hu=>k229 p17 hu
   let p19:=nn (fun hu=>k59 p18 p6 hu)
   let p20:=fun hu=>k109 hu p19
   let p21:=nn (fun hu=>k6 hu p14 p20)
   let p22:=fun hu=>k101 p21 hu
   let p23:=fun hu=>k329 hu
   let p24:=fun hu=>k110 p21 hu
   let p25:=fun hu=>k163 hu p19
   let p26:=nn (fun hu=>k14 p11 hu p25)
   let p27:=fun hu=>k168 p26 hu
   let p28:=nn (fun hu=>k65 p24 p27 hu)
   let p29:=fun hu=>k207 hu p28
   let p30:=nn (fun hu=>k22 p23 hu p29)
   let p31:=fun hu=>k173 hu p30
   let p32:=nn (fun hu=>k17 p22 p31 hu)
   let p33:=fun hu=>k176 p32 hu
   let p34:=nn (fun hu=>k26 p0 hu p33)
   let p35:=fun hu=>k179 p32 hu
   let p36:=fun hu=>k415 hu p35 p9 a2
   let p37:=nn (fun hu=>k52 p36 hu p10)
   k232 p34 p37
  have k418:c 36 = 1 → c 41 ≠ 0 → c 43 ≠ 1 → c 50 ≠ 0 → c 23 ≠ 0 → c 9 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k105 hu a0
   let p2:=fun hu=>k225 hu a0
   let p3:=fun hu=>k299 a0 hu
   let p4:=nn (fun hu=>k49 a1 p3 hu)
   let p5:=fun hu=>k154 hu p4
   let p6:=nn (fun hu=>k12 a5 hu p5)
   let p7:=nn (fun hu=>k350 p6 a1 a2 hu)
   let p8:=fun hu=>k253 hu p7
   let p9:=nn (fun hu=>k29 a4 hu p8)
   let p10:=fun hu=>k255 p9 hu
   let p11:=nn (fun hu=>k61 a3 p10 hu)
   let p12:=fun hu=>k249 p9 hu
   let p13:=nn (fun hu=>k41 hu p12 a6)
   let p14:=fun hu=>k158 hu p13
   let p15:=fun hu=>k366 p11 hu p14
   let p16:=nn (fun hu=>k25 hu p2 p15)
   let p17:=fun hu=>k229 p16 hu
   let p18:=fun hu=>k166 hu p11
   let p19:=nn (fun hu=>k14 p14 hu p18)
   let p20:=fun hu=>k162 p19 hu
   let p21:=nn (fun hu=>k59 p17 p20 hu)
   let p22:=fun hu=>k109 hu p21
   let p23:=nn (fun hu=>k6 hu p1 p22)
   let p24:=fun hu=>k101 p23 hu
   let p25:=fun hu=>k179 hu p4
   let p26:=nn (fun hu=>k17 p24 hu p25)
   let p27:=fun hu=>k173 p26 hu
   let p28:=fun hu=>k110 p23 hu
   let p29:=fun hu=>k168 p19 hu
   let p30:=nn (fun hu=>k65 p28 p29 hu)
   let p31:=fun hu=>k207 hu p30
   k22 p0 p27 p31
  have k419:c 48 = 0 → c 24 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k229 hu a0
   let p2:=nn (fun hu=>k25 p1 hu a2)
   let p3:=fun hu=>k192 hu p2
   let p4:=fun hu=>k259 hu a0
   let p5:=nn (fun hu=>k32 p4 a1 hu)
   let p6:=fun hu=>k195 hu p5
   k20 p0 p3 p6
  have k420:c 10 = 0 → c 52 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k158 a0 hu
   let p2:=nn (fun hu=>k41 p1 hu a2)
   let p3:=fun hu=>k97 hu p2
   let p4:=fun hu=>k167 a0 hu
   let p5:=nn (fun hu=>k65 p4 a1 hu)
   let p6:=fun hu=>k100 hu p5
   k5 p0 p3 p6
  have k421:c 52 ≠ 1 → c 48 ≠ 0 → c 10 ≠ 1 → c 4 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k420 hu a0 a4
   let p1:=nn (fun hu=>k14 p0 a2 hu)
   let p2:=fun hu=>k169 p1 hu
   let p3:=nn (fun hu=>k65 hu a0 p2)
   let p4:=fun hu=>k110 hu p3
   let p5:=fun hu=>k163 p1 hu
   let p6:=nn (fun hu=>k59 a1 hu p5)
   let p7:=fun hu=>k108 hu p6
   k6 p4 p7 a3
  have k422:c 43 = 0 → c 43 ≠ 1 → c 36 ≠ 0 → c 23 ≠ 0 → c 9 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k417 hu a2 a4
   let p1:=fun hu=>k312 hu a0
   let p2:=fun hu=>k418 hu p1 a1 p0 a3 a4 a5
   let p3:=nn (fun hu=>k45 a2 p2 hu)
   let p4:=fun hu=>k300 p3 hu
   let p5:=nn (fun hu=>k415 a0 p4 hu a4)
   let p6:=fun hu=>k252 hu p5
   let p7:=nn (fun hu=>k29 a3 p6 hu)
   let p8:=fun hu=>k256 p7 hu
   let p9:=nn (fun hu=>k61 p0 hu p8)
   let p10:=fun hu=>k263 hu p9
   let p11:=fun hu=>k226 hu p3
   let p12:=fun hu=>k419 hu p10 p11
   let p13:=fun hu=>k165 hu p9
   let p14:=fun hu=>k106 hu p3
   let p15:=nn (fun hu=>k421 hu p12 p13 p14 a5)
   let p16:=fun hu=>k111 hu p15
   let p17:=nn (fun hu=>k6 hu p16 p14)
   let p18:=fun hu=>k101 p17 hu
   let p19:=nn (fun hu=>k49 p1 hu p4)
   let p20:=fun hu=>k178 hu p19
   let p21:=fun hu=>k329 hu
   let p22:=fun hu=>k206 hu p15
   let p23:=nn (fun hu=>k22 p21 p22 hu)
   let p24:=fun hu=>k174 hu p23
   k17 p18 p20 p24
  have k423:c 12 = 0 → c 10 ≠ 1 → c 43 ≠ 1 → c 36 ≠ 0 → c 23 ≠ 0 → c 9 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k101 hu a0
   let p1:=fun hu=>k177 a0 hu
   let p2:=fun hu=>k417 hu a3 a5
   let p3:=fun hu=>k418 hu p1 a2 p2 a4 a5 a6
   let p4:=nn (fun hu=>k45 a3 p3 hu)
   let p5:=fun hu=>k106 hu p4
   let p6:=nn (fun hu=>k6 p0 hu p5)
   let p7:=fun hu=>k111 p6 hu
   let p8:=nn (fun hu=>k421 p7 hu a1 p5 a6)
   let p9:=fun hu=>k226 hu p4
   let p10:=nn (fun hu=>k419 p8 hu p9)
   let p11:=fun hu=>k420 hu p7 a6
   let p12:=nn (fun hu=>k14 p11 a1 hu)
   let p13:=fun hu=>k166 p12 hu
   let p14:=nn (fun hu=>k61 p2 hu p13)
   k263 p10 p14
  have k424:c 10 ≠ 1 → c 43 ≠ 1 → c 36 ≠ 0 → c 23 ≠ 0 → c 9 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k423 hu a0 a1 a2 a3 a4 a5
   let p2:=fun hu=>k330 hu
   let p3:=fun hu=>k422 hu a1 a2 a3 a4 a5
   let p4:=nn (fun hu=>k52 p3 a1 hu)
   let p5:=fun hu=>k233 hu p4
   let p6:=nn (fun hu=>k26 p2 hu p5)
   let p7:=fun hu=>k175 hu p6
   let p8:=nn (fun hu=>k17 p1 p7 hu)
   let p9:=fun hu=>k174 p8 hu
   let p10:=nn (fun hu=>k22 p0 hu p9)
   let p11:=fun hu=>k206 p10 hu
   let p12:=fun hu=>k103 hu p8
   let p13:=nn (fun hu=>k421 p11 hu a0 p12 a5)
   let p14:=fun hu=>k417 hu a2 a4
   let p15:=fun hu=>k420 hu p11 a5
   let p16:=nn (fun hu=>k14 p15 a0 hu)
   let p17:=fun hu=>k166 p16 hu
   let p18:=nn (fun hu=>k61 p14 hu p17)
   let p19:=fun hu=>k263 hu p18
   let p20:=nn (fun hu=>k419 p13 p19 hu)
   let p21:=fun hu=>k107 hu p13
   let p22:=nn (fun hu=>k6 p21 hu p12)
   let p23:=fun hu=>k105 p22 hu
   let p24:=nn (fun hu=>k45 a2 p23 hu)
   k226 p20 p24
  have k425:c 43 ≠ 1 → c 36 ≠ 0 → c 23 ≠ 0 → c 9 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k417 hu a1 a3
   let p1:=nn (fun hu=>k424 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k165 p1 hu
   let p3:=nn (fun hu=>k61 p0 p2 hu)
   let p4:=fun hu=>k256 hu p3
   let p5:=nn (fun hu=>k29 a2 hu p4)
   let p6:=fun hu=>k422 hu a0 a1 a2 a3 a4
   let p7:=nn (fun hu=>k52 p6 a0 hu)
   let p8:=fun hu=>k136 hu p3
   let p9:=nn (fun hu=>k336 p7 hu p8)
   k252 p5 p9
  have k426:c 10 = 1 → c 7 ≠ 2 → c 12 ≠ 2 → c 37 ≠ 1 → c 43 ≠ 2 → c 36 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k162 a0 hu
   let p2:=fun hu=>k15 hu a0
   let p3:=fun hu=>k416 hu p1 a4 a3 p2 a6
   let p4:=nn (fun hu=>k45 a5 hu p3)
   let p5:=fun hu=>k105 hu p4
   let p6:=fun hu=>k225 hu p4
   let p7:=fun hu=>k165 a0 hu
   let p8:=fun hu=>k367 hu p2 p7 a1
   let p9:=nn (fun hu=>k25 hu p6 p8)
   let p10:=fun hu=>k229 p9 hu
   let p11:=nn (fun hu=>k59 p10 p1 hu)
   let p12:=fun hu=>k109 hu p11
   let p13:=nn (fun hu=>k6 hu p5 p12)
   let p14:=fun hu=>k101 p13 hu
   let p15:=nn (fun hu=>k17 p14 hu a2)
   let p16:=fun hu=>k173 p15 hu
   let p17:=fun hu=>k110 p13 hu
   let p18:=fun hu=>k168 a0 hu
   let p19:=nn (fun hu=>k65 p17 p18 hu)
   let p20:=fun hu=>k207 hu p19
   k22 p0 p16 p20
  have k427:c 50 = 2 → c 10 ≠ 1 → c 23 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k166 hu a0
   let p1:=nn (fun hu=>k14 hu a1 p0)
   let p2:=fun hu=>k158 p1 hu
   let p3:=fun hu=>k256 hu a0
   let p4:=nn (fun hu=>k29 a2 hu p3)
   let p5:=fun hu=>k249 p4 hu
   k41 p2 p5 a3
  have k428:c 49 = 1 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k323 a0 hu
   let p1:=fun hu=>k265 hu a0
   let p2:=fun hu=>k268 hu a1
   let p3:=nn (fun hu=>k33 hu p1 p2)
   let p4:=fun hu=>k373 p3 hu a1
   let p5:=nn (fun hu=>k67 hu p0 p4)
   let p6:=fun hu=>k301 hu p5
   let p7:=fun hu=>k146 hu p3
   let p8:=fun hu=>k417 hu p6 p7
   let p9:=fun hu=>k331 hu
   let p10:=fun hu=>k245 hu p3
   let p11:=fun hu=>k293 hu a1
   let p12:=nn (fun hu=>k425 hu p6 p10 p7 p11)
   let p13:=fun hu=>k283 hu p12
   let p14:=nn (fun hu=>k38 p9 p13 hu)
   let p15:=fun hu=>k128 hu p14
   let p16:=fun hu=>k330 hu
   let p17:=fun hu=>k232 hu p12
   let p18:=nn (fun hu=>k26 p16 p17 hu)
   let p19:=fun hu=>k176 hu p18
   let p20:=fun hu=>k305 hu p12
   let p21:=fun hu=>k53 p12 hu
   let p22:=fun hu=>k426 hu p15 p19 p20 p21 p6 p7
   let p23:=fun hu=>k427 hu p22 p10 p11
   let p24:=nn (fun hu=>k61 p8 hu p23)
   let p25:=fun hu=>k135 hu p24
   let p26:=nn (fun hu=>k9 hu p25 p15)
   let p27:=fun hu=>k129 p26 hu
   let p28:=fun hu=>k255 hu p24
   let p29:=nn (fun hu=>k29 p10 p28 hu)
   let p30:=fun hu=>k253 p29 hu
   k46 p27 p20 p30
  have k429:c 43 = 1 → c 37 ≠ 2 → c 7 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k305 hu a0
   let p1:=nn (fun hu=>k46 hu p0 a1)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k331 hu
   let p4:=fun hu=>k283 hu a0
   let p5:=nn (fun hu=>k38 p3 p4 hu)
   let p6:=fun hu=>k128 hu p5
   k9 p2 a2 p6
  have k430:c 36 = 0 → c 24 ≠ 1 → c 10 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k104 hu a0
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k301 a0 hu
   let p3:=fun hu=>k411 hu
   let p4:=fun hu=>k428 hu a3
   let p5:=nn (fun hu=>k60 p3 p4 hu)
   let p6:=fun hu=>k324 p5 hu
   let p7:=nn (fun hu=>k67 p2 hu p6)
   let p8:=fun hu=>k315 hu p7
   let p9:=nn (fun hu=>k54 p1 p8 hu)
   let p10:=fun hu=>k228 hu p9
   let p11:=fun hu=>k419 hu a1 p10
   let p12:=fun hu=>k224 hu a0
   let p13:=nn (fun hu=>k25 p12 hu p10)
   let p14:=fun hu=>k230 p13 hu
   let p15:=nn (fun hu=>k59 p11 p14 hu)
   let p16:=fun hu=>k109 hu p15
   let p17:=nn (fun hu=>k6 p0 hu p16)
   let p18:=fun hu=>k293 hu a3
   let p19:=nn (fun hu=>k421 hu p11 a2 p16 p18)
   k111 p17 p19
  have k431:c 23 ≠ 0 → c 9 ≠ 0 → c 36 ≠ 0 → c 23 ≠ 1 → c 7 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k425 hu a2 a0 a1 a5)
   let p1:=nn (fun hu=>k29 a0 a3 hu)
   let p2:=fun hu=>k253 p1 hu
   k429 p0 p2 a4
  have k432:c 12 = 1 → c 43 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k178 a0 hu
   let p1:=nn (fun hu=>k49 hu p0 a2)
   let p2:=fun hu=>k312 p1 hu
   let p3:=fun hu=>k330 hu
   let p4:=fun hu=>k175 a0 hu
   let p5:=nn (fun hu=>k26 p3 p4 hu)
   let p6:=fun hu=>k233 p5 hu
   k52 p2 a1 p6
  have k433:c 36 = 2 → c 12 ≠ 1 → c 24 ≠ 1 → c 10 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k226 hu a0
   let p1:=fun hu=>k419 hu a2 p0
   let p2:=fun hu=>k106 hu a0
   let p3:=nn (fun hu=>k421 hu p1 a3 p2 a4)
   let p4:=fun hu=>k111 hu p3
   let p5:=nn (fun hu=>k6 hu p4 p2)
   let p6:=fun hu=>k101 p5 hu
   let p7:=fun hu=>k329 hu
   let p8:=fun hu=>k206 hu p3
   let p9:=nn (fun hu=>k22 p7 p8 hu)
   let p10:=fun hu=>k174 hu p9
   k17 p6 a1 p10
  have k434:c 9 = 2 → c 36 ≠ 0 → c 24 ≠ 1 → c 7 ≠ 1 → c 10 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k151 a0 hu
   let p2:=fun hu=>k429 hu p1 a3
   let p3:=fun hu=>k154 a0 hu
   let p4:=fun hu=>k432 hu p2 p3
   let p5:=fun hu=>k433 hu p4 a2 a4 a5
   let p6:=nn (fun hu=>k45 a1 hu p5)
   let p7:=fun hu=>k299 p6 hu
   let p8:=nn (fun hu=>k49 hu p7 p3)
   let p9:=fun hu=>k177 hu p8
   let p10:=nn (fun hu=>k17 p9 p4 hu)
   let p11:=fun hu=>k174 p10 hu
   let p12:=nn (fun hu=>k22 p0 hu p11)
   let p13:=fun hu=>k206 p12 hu
   let p14:=fun hu=>k105 hu p6
   let p15:=fun hu=>k103 hu p10
   let p16:=nn (fun hu=>k6 hu p14 p15)
   let p17:=fun hu=>k107 p16 hu
   k421 p13 p17 a4 p15 a5
  have k435:c 9 ≠ 0 → c 9 ≠ 2 → c 36 ≠ 0 → c 23 ≠ 1 → c 7 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k293 hu a5
   let p1:=nn (fun hu=>k431 hu a0 a2 a3 a4 p0)
   let p2:=nn (fun hu=>k12 a0 hu a1)
   let p3:=fun hu=>k147 p2 hu
   let p4:=fun hu=>k268 hu a5
   let p5:=nn (fun hu=>k33 hu p3 p4)
   k245 p1 p5
  have k436:c 50 = 1 → c 10 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k263 hu a0
   let p1:=fun hu=>k430 hu p0 a1 a2
   let p2:=fun hu=>k135 hu a0
   let p3:=fun hu=>k293 hu a2
   let p4:=fun hu=>k434 hu p1 p0 p2 a1 p3
   let p5:=fun hu=>k255 hu a0
   let p6:=nn (fun hu=>k435 hu p4 p1 p5 p2 a2)
   let p7:=fun hu=>k155 p6 hu
   let p8:=fun hu=>k411 hu
   let p9:=fun hu=>k428 hu a2
   let p10:=nn (fun hu=>k60 p8 p9 hu)
   let p11:=fun hu=>k324 p10 hu
   let p12:=nn (fun hu=>k67 p7 hu p11)
   let p13:=fun hu=>k302 hu p12
   let p14:=nn (fun hu=>k45 p1 p13 hu)
   let p15:=nn (fun hu=>k433 p14 hu p0 a1 p3)
   let p16:=fun hu=>k152 p6 hu
   let p17:=fun hu=>k300 p14 hu
   let p18:=nn (fun hu=>k49 p16 hu p17)
   k178 p15 p18
  have k437:c 9 = 0 → c 24 ≠ 1 → c 36 ≠ 0 → c 10 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=fun hu=>k411 hu
   let p2:=fun hu=>k428 hu a4
   let p3:=nn (fun hu=>k60 p1 p2 hu)
   let p4:=fun hu=>k324 p3 hu
   let p5:=nn (fun hu=>k67 p0 hu p4)
   let p6:=fun hu=>k302 hu p5
   let p7:=nn (fun hu=>k45 a2 p6 hu)
   let p8:=fun hu=>k293 hu a4
   let p9:=nn (fun hu=>k433 p7 hu a1 a3 p8)
   let p10:=fun hu=>k152 a0 hu
   let p11:=fun hu=>k300 p7 hu
   let p12:=nn (fun hu=>k49 p10 hu p11)
   k178 p9 p12
  have k438:c 24 ≠ 1 → c 36 ≠ 0 → c 10 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k437 hu a0 a1 a2 a3
   let p1:=fun hu=>k417 hu a1 p0
   let p2:=fun hu=>k436 hu a2 a3
   let p3:=nn (fun hu=>k61 p1 p2 hu)
   let p4:=fun hu=>k293 hu a3
   let p5:=nn (fun hu=>k427 p3 a2 hu p4)
   let p6:=fun hu=>k245 p5 hu
   let p7:=fun hu=>k268 hu a3
   let p8:=nn (fun hu=>k33 p6 hu p7)
   let p9:=fun hu=>k147 hu p8
   let p10:=nn (fun hu=>k12 p0 p9 hu)
   let p11:=nn (fun hu=>k434 p10 a1 a0 hu a2 p4)
   let p12:=fun hu=>k251 p5 hu
   let p13:=fun hu=>k151 p10 hu
   let p14:=nn (fun hu=>k46 p12 hu p13)
   k130 p11 p14
  have k439:c 9 ≠ 0 → c 36 ≠ 0 → c 10 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k417 hu a1 a0
   let p1:=fun hu=>k436 hu a2 a3
   let p2:=nn (fun hu=>k61 p0 p1 hu)
   let p3:=fun hu=>k166 hu p2
   let p4:=nn (fun hu=>k14 hu a2 p3)
   let p5:=fun hu=>k293 hu a3
   let p6:=nn (fun hu=>k420 p4 hu p5)
   let p7:=fun hu=>k111 hu p6
   let p8:=fun hu=>k161 p4 hu
   let p9:=nn (fun hu=>k438 hu a1 a2 a3)
   let p10:=fun hu=>k260 p9 hu
   let p11:=nn (fun hu=>k59 p8 p10 hu)
   let p12:=fun hu=>k109 hu p11
   let p13:=nn (fun hu=>k6 hu p7 p12)
   let p14:=fun hu=>k101 p13 hu
   let p15:=fun hu=>k329 hu
   let p16:=fun hu=>k206 hu p6
   let p17:=nn (fun hu=>k22 p15 p16 hu)
   let p18:=fun hu=>k174 hu p17
   let p19:=nn (fun hu=>k17 p14 hu p18)
   let p20:=nn (fun hu=>k427 p2 a2 hu p5)
   let p21:=fun hu=>k251 p20 hu
   let p22:=fun hu=>k245 p20 hu
   let p23:=fun hu=>k268 hu a3
   let p24:=nn (fun hu=>k33 p22 hu p23)
   let p25:=fun hu=>k147 hu p24
   let p26:=nn (fun hu=>k12 a0 p25 hu)
   let p27:=fun hu=>k151 p26 hu
   let p28:=nn (fun hu=>k46 p21 hu p27)
   let p29:=fun hu=>k305 p28 hu
   let p30:=fun hu=>k154 p26 hu
   k432 p19 p29 p30
  have k440:c 52 = 1 → c 12 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k111 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a2)
   let p2:=fun hu=>k101 p1 hu
   let p3:=fun hu=>k329 hu
   let p4:=fun hu=>k206 hu a0
   let p5:=nn (fun hu=>k22 p3 p4 hu)
   let p6:=fun hu=>k174 hu p5
   k17 p2 a1 p6
  have k441:c 36 ≠ 0 → c 10 ≠ 1 → c 55 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k439 hu a0 a1 a2)
   let p1:=fun hu=>k149 p0 hu
   let p2:=fun hu=>k436 hu a1 a2
   let p3:=fun hu=>k152 p0 hu
   let p4:=fun hu=>k155 p0 hu
   let p5:=fun hu=>k411 hu
   let p6:=fun hu=>k428 hu a2
   let p7:=nn (fun hu=>k60 p5 p6 hu)
   let p8:=fun hu=>k324 p7 hu
   let p9:=nn (fun hu=>k67 p4 hu p8)
   let p10:=fun hu=>k302 hu p9
   let p11:=nn (fun hu=>k45 a0 p10 hu)
   let p12:=fun hu=>k300 p11 hu
   let p13:=nn (fun hu=>k49 p3 hu p12)
   let p14:=fun hu=>k178 hu p13
   let p15:=fun hu=>k106 hu p11
   let p16:=fun hu=>k440 hu p14 p15
   let p17:=fun hu=>k293 hu a2
   let p18:=fun hu=>k420 hu p16 p17
   let p19:=nn (fun hu=>k14 p18 a1 hu)
   let p20:=fun hu=>k166 p19 hu
   let p21:=nn (fun hu=>k61 hu p2 p20)
   let p22:=fun hu=>k134 hu p21
   let p23:=fun hu=>k332 hu
   let p24:=nn (fun hu=>k438 hu a0 a1 a2)
   let p25:=fun hu=>k257 p24 hu
   let p26:=nn (fun hu=>k51 p23 p25 hu)
   let p27:=fun hu=>k133 hu p26
   let p28:=nn (fun hu=>k9 p22 hu p27)
   let p29:=fun hu=>k130 p28 hu
   let p30:=fun hu=>k254 hu p21
   let p31:=fun hu=>k146 p0 hu
   let p32:=fun hu=>k268 hu a2
   let p33:=nn (fun hu=>k33 p31 hu p32)
   let p34:=fun hu=>k246 hu p33
   let p35:=nn (fun hu=>k29 p30 p34 hu)
   let p36:=fun hu=>k253 p35 hu
   k46 p1 p29 p36
  have k442:c 41 = 1 → c 43 ≠ 2 → c 37 ≠ 1 → c 23 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k313 a0 hu
   let p1:=nn (fun hu=>k52 hu p0 a1)
   let p2:=fun hu=>k304 hu p1
   let p3:=nn (fun hu=>k46 p2 a2 hu)
   let p4:=fun hu=>k253 hu p3
   let p5:=nn (fun hu=>k29 a3 hu p4)
   let p6:=fun hu=>k50 a0 hu
   let p7:=nn (fun hu=>k415 p1 p6 a2 hu)
   let p8:=fun hu=>k146 p7 hu
   let p9:=nn (fun hu=>k33 p8 hu a4)
   k246 p5 p9
  have k443:c 50 = 0 → c 7 ≠ 2 → c 9 ≠ 1 → c 41 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k254 hu a0
   let p1:=fun hu=>k134 hu a0
   let p2:=nn (fun hu=>k9 p1 hu a1)
   let p3:=fun hu=>k130 p2 hu
   let p4:=fun hu=>k336 hu p3 a1
   let p5:=fun hu=>k442 hu p4 p3 p0 a4
   let p6:=nn (fun hu=>k49 a3 p5 hu)
   let p7:=fun hu=>k154 hu p6
   let p8:=nn (fun hu=>k12 hu a2 p7)
   let p9:=fun hu=>k146 p8 hu
   let p10:=nn (fun hu=>k33 p9 hu a4)
   let p11:=fun hu=>k246 hu p10
   let p12:=fun hu=>k149 p8 hu
   let p13:=nn (fun hu=>k46 p12 p3 hu)
   let p14:=fun hu=>k253 hu p13
   k29 p0 p11 p14
  have k444:c 10 ≠ 1 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k441 hu a0 a1)
   let p1:=fun hu=>k104 hu p0
   let p2:=fun hu=>k332 hu
   let p3:=nn (fun hu=>k430 p0 hu a0 a1)
   let p4:=fun hu=>k257 p3 hu
   let p5:=nn (fun hu=>k51 p2 p4 hu)
   let p6:=fun hu=>k133 hu p5
   let p7:=fun hu=>k301 p0 hu
   let p8:=fun hu=>k411 hu
   let p9:=fun hu=>k428 hu a1
   let p10:=nn (fun hu=>k60 p8 p9 hu)
   let p11:=fun hu=>k324 p10 hu
   let p12:=nn (fun hu=>k67 p7 hu p11)
   let p13:=fun hu=>k156 hu p12
   let p14:=fun hu=>k298 p0 hu
   let p15:=fun hu=>k268 hu a1
   let p16:=fun hu=>k443 hu p6 p13 p14 p15
   let p17:=fun hu=>k436 hu a0 a1
   let p18:=nn (fun hu=>k61 p16 p17 hu)
   let p19:=fun hu=>k166 hu p18
   let p20:=nn (fun hu=>k14 hu a0 p19)
   let p21:=fun hu=>k293 hu a1
   let p22:=nn (fun hu=>k420 p20 hu p21)
   let p23:=fun hu=>k111 hu p22
   let p24:=fun hu=>k161 p20 hu
   let p25:=fun hu=>k260 p3 hu
   let p26:=nn (fun hu=>k59 p24 p25 hu)
   let p27:=fun hu=>k109 hu p26
   k6 p1 p23 p27
  have k445:c 36 = 0 → c 41 ≠ 1 → c 9 ≠ 0 → c 54 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a3)
   let p2:=fun hu=>k156 hu p1
   let p3:=fun hu=>k298 a0 hu
   let p4:=nn (fun hu=>k49 p3 a1 hu)
   let p5:=fun hu=>k154 hu p4
   k12 a2 p2 p5
  have k446:c 50 = 2 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k330 hu
   let p1:=nn (fun hu=>k444 hu a1)
   let p2:=fun hu=>k159 p1 hu
   let p3:=fun hu=>k293 hu a1
   let p4:=nn (fun hu=>k41 hu p2 p3)
   let p5:=fun hu=>k248 hu p4
   let p6:=fun hu=>k256 hu a0
   let p7:=nn (fun hu=>k29 p5 hu p6)
   let p8:=fun hu=>k252 p7 hu
   let p9:=fun hu=>k136 hu a0
   let p10:=fun hu=>k336 hu p8 p9
   let p11:=fun hu=>k268 hu a1
   let p12:=fun hu=>k442 hu p10 p8 p5 p11
   let p13:=fun hu=>k246 p7 hu
   let p14:=nn (fun hu=>k33 hu p13 p11)
   let p15:=fun hu=>k146 hu p14
   let p16:=fun hu=>k411 hu
   let p17:=fun hu=>k428 hu a1
   let p18:=nn (fun hu=>k60 p16 p17 hu)
   let p19:=fun hu=>k324 p18 hu
   let p20:=fun hu=>k445 hu p12 p15 p19
   let p21:=nn (fun hu=>k425 hu p20 p5 p15 p3)
   let p22:=fun hu=>k232 hu p21
   let p23:=nn (fun hu=>k426 p1 p9 hu p8 p10 p20 p15)
   let p24:=fun hu=>k176 p23 hu
   k26 p0 p22 p24
  have k447:c 36 ≠ 0 → c 55 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k444 hu a1)
   let p1:=fun hu=>k165 p0 hu
   let p2:=fun hu=>k446 hu a1
   let p3:=nn (fun hu=>k61 hu p1 p2)
   let p4:=fun hu=>k262 hu p3
   let p5:=fun hu=>k332 hu
   let p6:=nn (fun hu=>k417 p3 a0 hu)
   let p7:=fun hu=>k13 p6 hu
   let p8:=fun hu=>k152 p6 hu
   let p9:=fun hu=>k268 hu a1
   let p10:=nn (fun hu=>k443 p3 hu p7 p8 p9)
   let p11:=fun hu=>k133 p10 hu
   let p12:=nn (fun hu=>k51 p5 hu p11)
   let p13:=fun hu=>k257 hu p12
   let p14:=nn (fun hu=>k32 p4 p13 hu)
   let p15:=fun hu=>k155 p6 hu
   let p16:=fun hu=>k411 hu
   let p17:=fun hu=>k428 hu a1
   let p18:=nn (fun hu=>k60 p16 p17 hu)
   let p19:=fun hu=>k324 p18 hu
   let p20:=nn (fun hu=>k67 p15 hu p19)
   let p21:=fun hu=>k302 hu p20
   let p22:=nn (fun hu=>k45 a0 p21 hu)
   let p23:=fun hu=>k226 hu p22
   let p24:=fun hu=>k419 hu p13 p23
   let p25:=fun hu=>k162 p0 hu
   let p26:=nn (fun hu=>k59 p24 p25 hu)
   k261 p14 p26
  have k448:c 55 = 2 → False :=fun a0=>
   let p0:=fun hu=>k328 hu
   let p1:=nn (fun hu=>k447 hu a0)
   let p2:=fun hu=>k224 hu p1
   let p3:=fun hu=>k333 hu
   let p4:=fun hu=>k301 p1 hu
   let p5:=fun hu=>k411 hu
   let p6:=fun hu=>k428 hu a0
   let p7:=nn (fun hu=>k60 p5 p6 hu)
   let p8:=fun hu=>k324 p7 hu
   let p9:=nn (fun hu=>k67 p4 hu p8)
   let p10:=fun hu=>k315 hu p9
   let p11:=nn (fun hu=>k54 p3 p10 hu)
   let p12:=fun hu=>k228 hu p11
   let p13:=nn (fun hu=>k25 p2 hu p12)
   let p14:=fun hu=>k192 hu p13
   let p15:=nn (fun hu=>k20 p0 p14 hu)
   let p16:=nn (fun hu=>k444 hu a0)
   let p17:=fun hu=>k165 p16 hu
   let p18:=fun hu=>k446 hu a0
   let p19:=nn (fun hu=>k61 hu p17 p18)
   let p20:=fun hu=>k262 hu p19
   let p21:=fun hu=>k332 hu
   let p22:=fun hu=>k156 hu p9
   let p23:=fun hu=>k298 p1 hu
   let p24:=fun hu=>k268 hu a0
   let p25:=nn (fun hu=>k443 p19 hu p22 p23 p24)
   let p26:=fun hu=>k133 p25 hu
   let p27:=nn (fun hu=>k51 p21 hu p26)
   let p28:=fun hu=>k257 hu p27
   let p29:=nn (fun hu=>k32 p20 p28 hu)
   k195 p15 p29
  have k449:c 55 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k448 hu
   k68 p0 a0 p1
  have k450:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k267 a0 hu
   k449 p0
  have k451:c 33 = 1 → False :=fun a0=>
   let p0:=fun hu=>k292 a0 hu
   k449 p0
  have k452:c 50 = 0 → c 24 ≠ 2 → c 9 ≠ 1 → c 41 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k262 hu a0
   let p2:=nn (fun hu=>k32 p1 hu a1)
   let p3:=fun hu=>k257 p2 hu
   let p4:=nn (fun hu=>k443 a0 hu a2 a3 a4)
   let p5:=fun hu=>k133 p4 hu
   k51 p0 p3 p5
  have k453:c 7 = 2 → c 50 ≠ 0 → c 48 ≠ 1 → c 19 ≠ 2 → c 12 ≠ 1 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k133 a0 hu
   let p2:=nn (fun hu=>k51 p0 hu p1)
   let p3:=fun hu=>k257 hu p2
   let p4:=fun hu=>k419 hu p3 a3
   let p5:=fun hu=>k136 a0 hu
   let p6:=nn (fun hu=>k61 a1 hu p5)
   let p7:=fun hu=>k165 hu p6
   let p8:=nn (fun hu=>k59 p4 a2 hu)
   let p9:=fun hu=>k109 hu p8
   let p10:=fun hu=>k255 hu p6
   let p11:=nn (fun hu=>k29 a5 p10 hu)
   let p12:=fun hu=>k250 p11 hu
   let p13:=nn (fun hu=>k421 hu p4 p7 p9 p12)
   k440 p13 a4 p9
  have k454:c 37 ≠ 1 → c 7 ≠ 2 → c 41 = 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k336 hu a0 a1
   let p1:=nn (fun hu=>k442 a2 p0 a0 hu a3)
   let p2:=fun hu=>k450 hu
   let p3:=nn (fun hu=>k33 hu p2 a3)
   k245 p1 p3
  have k455:c 54 ≠ 2 → c 36 = 0 → c 25 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k451 hu
   let p1:=fun hu=>k450 hu
   let p2:=nn (fun hu=>k33 hu p1 a2)
   let p3:=fun hu=>k245 hu p2
   let p4:=fun hu=>k328 hu
   let p5:=fun hu=>k224 hu a1
   let p6:=fun hu=>k333 hu
   let p7:=fun hu=>k301 a1 hu
   let p8:=nn (fun hu=>k67 p7 hu a0)
   let p9:=fun hu=>k315 hu p8
   let p10:=nn (fun hu=>k54 p6 p9 hu)
   let p11:=fun hu=>k228 hu p10
   let p12:=nn (fun hu=>k25 p5 hu p11)
   let p13:=fun hu=>k192 hu p12
   let p14:=nn (fun hu=>k20 p4 p13 hu)
   let p15:=fun hu=>k195 p14 hu
   let p16:=fun hu=>k156 hu p8
   let p17:=fun hu=>k298 a1 hu
   let p18:=fun hu=>k452 hu p15 p16 p17 a2
   let p19:=fun hu=>k230 p12 hu
   let p20:=fun hu=>k146 hu p2
   let p21:=nn (fun hu=>k445 a1 hu p20 a0)
   let p22:=fun hu=>k178 hu p21
   let p23:=fun hu=>k453 hu p18 p19 p11 p22 p3
   let p24:=nn (fun hu=>k454 hu p23 p21 a2)
   let p25:=fun hu=>k252 hu p24
   let p26:=nn (fun hu=>k29 p3 p25 hu)
   let p27:=fun hu=>k250 p26 hu
   let p28:=nn (fun hu=>k41 hu p0 p27)
   let p29:=fun hu=>k158 hu p28
   let p30:=fun hu=>k256 p26 hu
   let p31:=nn (fun hu=>k61 p18 hu p30)
   let p32:=fun hu=>k165 hu p31
   let p33:=nn (fun hu=>k14 p29 p32 hu)
   let p34:=fun hu=>k263 hu p31
   let p35:=fun hu=>k419 hu p34 p11
   let p36:=nn (fun hu=>k59 p35 p19 hu)
   k163 p33 p36
  have k456:c 23 = 2 → c 19 = 2 → c 7 ≠ 2 → c 9 = 1 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k451 hu
   let p1:=fun hu=>k250 a0 hu
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k158 hu p2
   let p4:=fun hu=>k253 a0 hu
   let p5:=nn (fun hu=>k350 a3 a4 hu p4)
   let p6:=nn (fun hu=>k429 p5 p4 hu)
   let p7:=fun hu=>k135 p6 hu
   k367 a1 p3 p7 a2
  have k457:c 36 = 0 → c 25 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k224 hu a0
   let p1:=fun hu=>k333 hu
   let p2:=nn (fun hu=>k455 hu a0 a1)
   let p3:=fun hu=>k316 hu p2
   let p4:=nn (fun hu=>k54 p1 hu p3)
   let p5:=fun hu=>k227 hu p4
   let p6:=nn (fun hu=>k25 p0 p5 hu)
   let p7:=fun hu=>k450 hu
   let p8:=nn (fun hu=>k33 hu p7 a1)
   let p9:=fun hu=>k245 hu p8
   let p10:=fun hu=>k298 a0 hu
   let p11:=fun hu=>k146 hu p8
   let p12:=fun hu=>k157 hu p2
   let p13:=nn (fun hu=>k12 p11 hu p12)
   let p14:=fun hu=>k153 p13 hu
   let p15:=fun hu=>k412 p10 p14 hu p11
   let p16:=fun hu=>k456 hu p6 p15 p13 p10
   let p17:=nn (fun hu=>k29 p9 hu p16)
   let p18:=fun hu=>k255 p17 hu
   let p19:=nn (fun hu=>k367 p6 hu p18 p15)
   let p20:=fun hu=>k167 p19 hu
   let p21:=fun hu=>k325 hu
   let p22:=fun hu=>k158 p19 hu
   let p23:=fun hu=>k451 hu
   let p24:=nn (fun hu=>k41 p22 p23 hu)
   let p25:=fun hu=>k98 hu p24
   let p26:=nn (fun hu=>k5 p21 hu p25)
   let p27:=fun hu=>k99 p26 hu
   let p28:=fun hu=>k104 hu a0
   let p29:=fun hu=>k368 hu p18 p15
   let p30:=nn (fun hu=>k337 p6 p29 hu)
   let p31:=fun hu=>k108 hu p30
   let p32:=nn (fun hu=>k6 p28 p31 hu)
   let p33:=fun hu=>k112 p32 hu
   k65 p20 p27 p33
  have k458:c 23 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k457 hu a1
   let p1:=fun hu=>k450 hu
   let p2:=nn (fun hu=>k33 hu p1 a1)
   let p3:=fun hu=>k245 hu p2
   let p4:=fun hu=>k146 hu p2
   let p5:=nn (fun hu=>k29 p3 a0 hu)
   let p6:=fun hu=>k250 p5 hu
   let p7:=nn (fun hu=>k425 hu p0 p3 p4 p6)
   let p8:=fun hu=>k253 p5 hu
   let p9:=nn (fun hu=>k429 p7 p8 hu)
   let p10:=fun hu=>k417 hu p0 p4
   let p11:=fun hu=>k256 p5 hu
   let p12:=nn (fun hu=>k61 p10 hu p11)
   k135 p9 p12
  have k459:c 33 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k457 hu a1
   let p1:=fun hu=>k450 hu
   let p2:=nn (fun hu=>k33 hu p1 a1)
   let p3:=fun hu=>k146 hu p2
   let p4:=fun hu=>k417 hu p0 p3
   let p5:=nn (fun hu=>k458 hu a1)
   let p6:=fun hu=>k255 p5 hu
   let p7:=nn (fun hu=>k61 p4 p6 hu)
   let p8:=fun hu=>k30 hu p5
   let p9:=nn (fun hu=>k427 p7 hu p8 a0)
   let p10:=fun hu=>k136 hu p7
   let p11:=fun hu=>k330 hu
   let p12:=nn (fun hu=>k425 hu p0 p8 p3 a0)
   let p13:=fun hu=>k232 hu p12
   let p14:=nn (fun hu=>k26 p11 p13 hu)
   let p15:=fun hu=>k176 hu p14
   let p16:=fun hu=>k252 p5 hu
   let p17:=fun hu=>k53 p12 hu
   k426 p9 p10 p15 p16 p17 p0 p3
  have k460:c 12 ≠ 2 → c 25 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k457 hu a1
   let p1:=fun hu=>k329 hu
   let p2:=fun hu=>k450 hu
   let p3:=nn (fun hu=>k33 hu p2 a1)
   let p4:=fun hu=>k146 hu p3
   let p5:=fun hu=>k417 hu p0 p4
   let p6:=nn (fun hu=>k458 hu a1)
   let p7:=fun hu=>k255 p6 hu
   let p8:=nn (fun hu=>k61 p5 p7 hu)
   let p9:=fun hu=>k136 hu p8
   let p10:=fun hu=>k252 p6 hu
   let p11:=fun hu=>k336 hu p10 p9
   let p12:=fun hu=>k426 hu p9 a0 p10 p11 p0 p4
   let p13:=nn (fun hu=>k459 hu a1)
   let p14:=fun hu=>k160 hu p13
   let p15:=nn (fun hu=>k14 hu p12 p14)
   let p16:=fun hu=>k167 p15 hu
   let p17:=fun hu=>k325 hu
   let p18:=fun hu=>k98 hu p13
   let p19:=nn (fun hu=>k5 p17 hu p18)
   let p20:=fun hu=>k99 p19 hu
   let p21:=nn (fun hu=>k65 p16 p20 hu)
   let p22:=fun hu=>k207 hu p21
   let p23:=nn (fun hu=>k22 p1 hu p22)
   let p24:=fun hu=>k173 hu p23
   let p25:=nn (fun hu=>k17 hu p24 a0)
   let p26:=fun hu=>k101 hu p25
   let p27:=fun hu=>k112 hu p21
   let p28:=nn (fun hu=>k6 p26 hu p27)
   let p29:=fun hu=>k105 p28 hu
   let p30:=fun hu=>k177 p25 hu
   let p31:=fun hu=>k30 hu p6
   let p32:=fun hu=>k442 hu p11 p10 p31 a1
   let p33:=nn (fun hu=>k49 p30 p32 hu)
   let p34:=fun hu=>k300 hu p33
   k45 p0 p29 p34
  have k461:c 25 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k460 hu a0)
   let p1:=fun hu=>k179 p0 hu
   let p2:=nn (fun hu=>k458 hu a0)
   let p3:=fun hu=>k252 p2 hu
   let p4:=fun hu=>k450 hu
   let p5:=nn (fun hu=>k33 hu p4 a0)
   let p6:=fun hu=>k146 hu p5
   let p7:=fun hu=>k415 hu p1 p3 p6
   let p8:=fun hu=>k330 hu
   let p9:=fun hu=>k176 p0 hu
   let p10:=nn (fun hu=>k26 p8 hu p9)
   let p11:=fun hu=>k232 p10 hu
   let p12:=fun hu=>k457 hu a0
   let p13:=fun hu=>k417 hu p12 p6
   let p14:=fun hu=>k255 p2 hu
   let p15:=nn (fun hu=>k61 p13 p14 hu)
   let p16:=fun hu=>k136 hu p15
   let p17:=fun hu=>k336 hu p3 p16
   k52 p7 p11 p17
  have k462:c 9 = 2 → False :=fun a0=>
   let p0:=fun hu=>k148 a0 hu
   k461 p0
  have k463:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k31 hu a0
   let p1:=fun hu=>k247 a0 hu
   k458 p0 p1
  have k464:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k266 hu a0
   k461 p0
  have k465:c 49 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k411 hu
   let p1:=fun hu=>k464 hu
   k60 p0 a0 p1
  have k466:c 54 = 1 → False :=fun a0=>
   let p0:=fun hu=>k323 hu a0
   k465 p0
  have k467:c 12 = 2 → c 43 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=fun hu=>k462 hu
   let p2:=nn (fun hu=>k12 a2 hu p1)
   let p3:=fun hu=>k150 p2 hu
   let p4:=fun hu=>k415 hu p0 p3 a2
   let p5:=fun hu=>k330 hu
   let p6:=fun hu=>k176 a0 hu
   let p7:=nn (fun hu=>k26 p5 hu p6)
   let p8:=fun hu=>k232 p7 hu
   k52 p4 p8 a1
  have k468:c 10 = 0 → c 52 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k167 a0 hu
   let p2:=nn (fun hu=>k65 p1 hu a1)
   let p3:=fun hu=>k99 hu p2
   let p4:=fun hu=>k158 a0 hu
   let p5:=fun hu=>k451 hu
   let p6:=nn (fun hu=>k41 p4 p5 hu)
   let p7:=fun hu=>k98 hu p6
   k5 p0 p3 p7
  have k469:c 10 = 2 → c 50 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k451 hu
   let p1:=fun hu=>k160 a0 hu
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k248 hu p2
   let p4:=fun hu=>k166 a0 hu
   let p5:=nn (fun hu=>k61 a1 hu p4)
   let p6:=fun hu=>k255 hu p5
   let p7:=fun hu=>k463 hu
   k29 p3 p6 p7
  have k470:c 52 = 2 → c 12 ≠ 2 → c 36 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k207 hu a0
   let p2:=nn (fun hu=>k22 p0 hu p1)
   let p3:=fun hu=>k173 hu p2
   let p4:=nn (fun hu=>k17 hu p3 a1)
   let p5:=fun hu=>k101 hu p4
   let p6:=fun hu=>k112 hu a0
   let p7:=nn (fun hu=>k6 p5 hu p6)
   let p8:=fun hu=>k105 p7 hu
   let p9:=fun hu=>k177 p4 hu
   let p10:=nn (fun hu=>k49 p9 a3 hu)
   let p11:=fun hu=>k300 hu p10
   k45 a2 p8 p11
  have k471:c 7 ≠ 2 → c 36 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k462 hu
   let p1:=nn (fun hu=>k12 a2 hu p0)
   let p2:=fun hu=>k150 p1 hu
   let p3:=fun hu=>k336 hu p2 a0
   let p4:=fun hu=>k467 hu p3 a2
   let p5:=fun hu=>k153 p1 hu
   let p6:=fun hu=>k470 hu p4 a1 p5
   let p7:=fun hu=>k468 hu p6
   let p8:=fun hu=>k426 hu a0 p4 p2 p3 a1 a2
   let p9:=fun hu=>k417 hu a1 a2
   let p10:=fun hu=>k469 hu p9
   k14 p7 p8 p10
  have k472:c 36 ≠ 0 → c 9 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k462 hu
   let p1:=nn (fun hu=>k12 a1 hu p0)
   let p2:=fun hu=>k150 p1 hu
   let p3:=nn (fun hu=>k471 hu a0 a1)
   let p4:=fun hu=>k131 p3 hu
   let p5:=nn (fun hu=>k46 hu p2 p4)
   let p6:=fun hu=>k251 hu p5
   let p7:=fun hu=>k417 hu a0 a1
   let p8:=fun hu=>k136 p3 hu
   let p9:=nn (fun hu=>k61 p7 hu p8)
   let p10:=fun hu=>k255 hu p9
   let p11:=fun hu=>k463 hu
   k29 p6 p10 p11
  have k473:c 50 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k472 hu a1)
   let p1:=fun hu=>k104 hu p0
   let p2:=fun hu=>k224 hu p0
   let p3:=fun hu=>k333 hu
   let p4:=fun hu=>k462 hu
   let p5:=nn (fun hu=>k12 a1 hu p4)
   let p6:=fun hu=>k153 p5 hu
   let p7:=nn (fun hu=>k445 p0 p6 a1 hu)
   let p8:=fun hu=>k316 hu p7
   let p9:=nn (fun hu=>k54 p3 hu p8)
   let p10:=fun hu=>k227 hu p9
   let p11:=nn (fun hu=>k25 p2 p10 hu)
   let p12:=fun hu=>k298 p0 hu
   let p13:=fun hu=>k412 p12 p6 hu a1
   let p14:=fun hu=>k368 hu a0 p13
   let p15:=nn (fun hu=>k337 p11 p14 hu)
   let p16:=fun hu=>k108 hu p15
   let p17:=nn (fun hu=>k367 p11 hu a0 p13)
   let p18:=nn (fun hu=>k468 p17 hu)
   let p19:=fun hu=>k112 hu p18
   k6 p1 p16 p19
  have k474:c 9 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k473 hu a0)
   let p1:=fun hu=>k165 hu p0
   let p2:=fun hu=>k62 hu p0
   let p3:=fun hu=>k469 hu p2
   let p4:=nn (fun hu=>k14 hu p1 p3)
   let p5:=fun hu=>k161 p4 hu
   let p6:=nn (fun hu=>k472 hu a0)
   let p7:=fun hu=>k104 hu p6
   let p8:=nn (fun hu=>k468 p4 hu)
   let p9:=fun hu=>k112 hu p8
   let p10:=nn (fun hu=>k6 p7 hu p9)
   let p11:=fun hu=>k108 p10 hu
   let p12:=fun hu=>k224 hu p6
   let p13:=fun hu=>k333 hu
   let p14:=fun hu=>k462 hu
   let p15:=nn (fun hu=>k12 a0 hu p14)
   let p16:=fun hu=>k153 p15 hu
   let p17:=nn (fun hu=>k445 p6 p16 a0 hu)
   let p18:=fun hu=>k316 hu p17
   let p19:=nn (fun hu=>k54 p13 hu p18)
   let p20:=fun hu=>k227 hu p19
   let p21:=nn (fun hu=>k25 p12 p20 hu)
   let p22:=fun hu=>k231 p21 hu
   k59 p5 p11 p22
  have k475:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k149 hu a0
   k474 p0
  have k476:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k298 hu a0
   let p1:=fun hu=>k152 hu a0
   k472 p0 p1
  have k477:c 54 = 0 → False :=fun a0=>
   let p0:=fun hu=>k301 hu a0
   let p1:=fun hu=>k155 hu a0
   k472 p0 p1
  have k478:c 54 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k477 hu
   let p1:=fun hu=>k466 hu
   k67 p0 p1 a0
  have k479:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k303 a0 hu
   k478 p0
  have k480:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k316 a0 hu
   k478 p0
  have k481:c 44 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k480 hu
   k54 p0 a0 p1
  have k482:c 19 = 1 → False :=fun a0=>
   let p0:=fun hu=>k227 a0 hu
   k481 p0
  have k483:c 4 = 0 → c 12 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k476 hu
   let p1:=fun hu=>k104 a0 hu
   let p2:=fun hu=>k479 hu
   let p3:=nn (fun hu=>k45 p1 hu p2)
   let p4:=fun hu=>k299 p3 hu
   let p5:=fun hu=>k101 a0 hu
   let p6:=nn (fun hu=>k17 p5 a1 hu)
   let p7:=fun hu=>k179 p6 hu
   k49 p0 p4 p7
  have k484:c 10 = 0 → False :=fun a0=>
   let p0:=fun hu=>k329 hu
   let p1:=nn (fun hu=>k468 a0 hu)
   let p2:=fun hu=>k207 hu p1
   let p3:=nn (fun hu=>k22 p0 hu p2)
   let p4:=fun hu=>k173 hu p3
   let p5:=fun hu=>k483 hu p4
   let p6:=fun hu=>k112 hu p1
   let p7:=nn (fun hu=>k6 p5 hu p6)
   let p8:=fun hu=>k105 p7 hu
   let p9:=fun hu=>k479 hu
   let p10:=nn (fun hu=>k45 hu p8 p9)
   let p11:=fun hu=>k224 hu p10
   let p12:=fun hu=>k482 hu
   let p13:=fun hu=>k161 a0 hu
   let p14:=fun hu=>k108 p7 hu
   let p15:=nn (fun hu=>k59 p13 p14 hu)
   let p16:=fun hu=>k231 hu p15
   k25 p11 p12 p16
  have k485:c 23 = 0 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k482 hu
   let p1:=fun hu=>k484 hu
   let p2:=fun hu=>k254 a0 hu
   let p3:=fun hu=>k469 hu p2
   let p4:=nn (fun hu=>k14 p1 hu p3)
   let p5:=fun hu=>k165 p4 hu
   let p6:=fun hu=>k367 hu p1 p5 a1
   let p7:=nn (fun hu=>k25 hu p0 p6)
   let p8:=fun hu=>k224 p7 hu
   let p9:=fun hu=>k479 hu
   let p10:=nn (fun hu=>k45 p8 hu p9)
   let p11:=fun hu=>k105 hu p10
   let p12:=fun hu=>k229 p7 hu
   let p13:=fun hu=>k162 p4 hu
   let p14:=nn (fun hu=>k59 p12 p13 hu)
   let p15:=fun hu=>k109 hu p14
   let p16:=nn (fun hu=>k6 hu p11 p15)
   let p17:=fun hu=>k110 p16 hu
   let p18:=fun hu=>k168 p4 hu
   let p19:=fun hu=>k476 hu
   let p20:=fun hu=>k299 p10 hu
   let p21:=nn (fun hu=>k49 p19 p20 hu)
   let p22:=fun hu=>k179 hu p21
   let p23:=fun hu=>k470 hu p22 p8 p20
   k65 p17 p18 p23
  have k486:c 50 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k484 hu
   let p1:=fun hu=>k368 hu a0 a1
   let p2:=fun hu=>k482 hu
   let p3:=fun hu=>k367 hu p0 a0 a1
   let p4:=nn (fun hu=>k25 hu p2 p3)
   let p5:=fun hu=>k224 p4 hu
   let p6:=fun hu=>k479 hu
   let p7:=nn (fun hu=>k45 p5 hu p6)
   let p8:=fun hu=>k105 hu p7
   let p9:=fun hu=>k229 p4 hu
   let p10:=nn (fun hu=>k478 hu)
   let p11:=fun hu=>k369 hu p1 p8 p9 p0 p10
   let p12:=fun hu=>k469 hu p11
   let p13:=nn (fun hu=>k14 p0 hu p12)
   let p14:=fun hu=>k168 p13 hu
   let p15:=fun hu=>k476 hu
   let p16:=fun hu=>k299 p7 hu
   let p17:=nn (fun hu=>k49 p15 p16 hu)
   let p18:=fun hu=>k179 hu p17
   let p19:=fun hu=>k470 hu p18 p5 p16
   let p20:=nn (fun hu=>k65 hu p14 p19)
   let p21:=fun hu=>k110 hu p20
   let p22:=fun hu=>k162 p13 hu
   let p23:=nn (fun hu=>k59 p9 p22 hu)
   let p24:=fun hu=>k109 hu p23
   k6 p21 p8 p24
  have k487:c 7 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k485 hu a0
   let p1:=fun hu=>k463 hu
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=nn (fun hu=>k486 hu a0)
   k255 p2 p3
  have k488:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k131 hu a0
   k487 p0
  have k489:c 50 = 2 → False :=fun a0=>
   let p0:=fun hu=>k63 hu a0
   let p1:=fun hu=>k136 hu a0
   k486 p0 p1
  have k490:c 37 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k475 hu
   let p1:=fun hu=>k488 hu
   k46 p0 a0 p1
  have k491:c 23 = 1 → False :=fun a0=>
   let p0:=fun hu=>k252 a0 hu
   k490 p0
  have k492:c 23 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k491 hu
   let p1:=fun hu=>k463 hu
   k29 a0 p0 p1
  have k493:c 50 = 0 → False :=fun a0=>
   let p0:=fun hu=>k254 hu a0
   k492 p0
  have k494:c 10 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k469 a0 hu)
   k493 p0
  have k495:c 50 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k493 hu
   let p1:=fun hu=>k489 hu
   k61 p0 a0 p1
  have k496:c 10 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k484 hu
   let p1:=fun hu=>k494 hu
   k14 p0 a0 p1
  have k497:False :=
   let p0:=nn (fun hu=>k496 hu)
   let p1:=nn (fun hu=>k495 hu)
   k165 p0 p1
  exact k497
