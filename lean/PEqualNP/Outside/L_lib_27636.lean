import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27636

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

end PEqualNP.Outside.L_lib_27636

open PEqualNP.Outside.L_lib_27636 in
theorem PEqualNP.Outside.L_lib_27636 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 34), (0, 38), (0, 46), (1, 16), (1, 22), (1, 26), (2, 17), (2, 34), (2, 41), (2, 46), (3, 28), (3, 37), (3, 51), (4, 14), (4, 30), (4, 36), (4, 50), (5, 24), (5, 26), (5, 29), (6, 8), (6, 25), (6, 38), (6, 47), (7, 9), (7, 19), (7, 43), (7, 53), (8, 26), (9, 12), (9, 26), (10, 11), (10, 26), (10, 40), (11, 15), (11, 23), (11, 27), (12, 14), (12, 36), (12, 43), (13, 26), (13, 29), (13, 31), (14, 26), (15, 24), (15, 36), (15, 43), (16, 32), (16, 44), (16, 49), (17, 33), (17, 39), (17, 52), (18, 20), (18, 28), (18, 42), (19, 22), (19, 23), (19, 47), (20, 21), (20, 37), (21, 37), (21, 41), (22, 44), (22, 53), (23, 40), (23, 43), (24, 27), (24, 35), (25, 26), (25, 40), (26, 27), (26, 28), (26, 30), (26, 34), (26, 42), (26, 48), (26, 49), (26, 53), (28, 42), (28, 51), (29, 33), (29, 35), (30, 39), (31, 33), (31, 48), (31, 52), (32, 38), (32, 45), (32, 46), (33, 50), (35, 36), (35, 50), (37, 51), (38, 44), (39, 41), (39, 50), (40, 47), (44, 47), (45, 48), (45, 49), (45, 52), (46, 52)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 26) (col0 42) (col0 n)
  have h : ∀ e ∈ [(0, 8), (0, 34), (0, 38), (0, 46), (1, 16), (1, 22), (1, 26), (2, 17), (2, 34), (2, 41), (2, 46), (3, 28), (3, 37), (3, 51), (4, 14), (4, 30), (4, 36), (4, 50), (5, 24), (5, 26), (5, 29), (6, 8), (6, 25), (6, 38), (6, 47), (7, 9), (7, 19), (7, 43), (7, 53), (8, 26), (9, 12), (9, 26), (10, 11), (10, 26), (10, 40), (11, 15), (11, 23), (11, 27), (12, 14), (12, 36), (12, 43), (13, 26), (13, 29), (13, 31), (14, 26), (15, 24), (15, 36), (15, 43), (16, 32), (16, 44), (16, 49), (17, 33), (17, 39), (17, 52), (18, 20), (18, 28), (18, 42), (19, 22), (19, 23), (19, 47), (20, 21), (20, 37), (21, 37), (21, 41), (22, 44), (22, 53), (23, 40), (23, 43), (24, 27), (24, 35), (25, 26), (25, 40), (26, 27), (26, 28), (26, 30), (26, 34), (26, 42), (26, 48), (26, 49), (26, 53), (28, 42), (28, 51), (29, 33), (29, 35), (30, 39), (31, 33), (31, 48), (31, 52), (32, 38), (32, 45), (32, 46), (33, 50), (35, 36), (35, 50), (37, 51), (38, 44), (39, 41), (39, 50), (40, 47), (44, 47), (45, 48), (45, 49), (45, 52), (46, 52)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 26) (col0 42) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 26 = 0 := perm_left (col0 26) (col0 42)
  have cv0 : c 42 = 1 := perm_right (col0 26) (col0 42) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e103 := (peel h).1
  have k0 : c 26 ≠ 0 → False := fun h => h cu0
  have k1 : c 42 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k9 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k10 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k17 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k18 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k19 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k20 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k21 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k22 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k26 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k27 : c 19 = 0 → c 19 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k28 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k30 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k31 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k32 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k33 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k34 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k35 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k36 : c 24 = 1 → c 24 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k37 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k38 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k39 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k40 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k41 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k42 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k43 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k44 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k45 : c 32 = 0 → c 32 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k48 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k49 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k51 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k52 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k53 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k54 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k55 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k56 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k57 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k58 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k59 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k61 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k62 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k63 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k64 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k65 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k66 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k67 : c 46 = 1 → c 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k68 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k69 : c 47 = 0 → c 47 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k70 : c 47 = 0 → c 47 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k71 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k73 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k74 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k75 : c 50 = 0 → c 50 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k76 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k77 : c 52 ≠ 0 → c 52 ≠ 1 → c 52 ≠ 2 → False := fun h0 h1 h2 => fc (c 52) h0 h1 h2
  have k78 : c 52 = 0 → c 52 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k79 : c 53 ≠ 0 → c 53 ≠ 1 → c 53 ≠ 2 → False := fun h0 h1 h2 => fc (c 53) h0 h1 h2
  have k80 : c 10 = 0 → c 26 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k81 : c 2 = 0 → c 46 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k82 : c 2 = 1 → c 46 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k83 : c 2 = 2 → c 46 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k84 : c 12 = 0 → c 43 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k85 : c 12 = 1 → c 43 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k86 : c 12 = 2 → c 43 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k87 : c 5 = 0 → c 26 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k88 : c 38 = 0 → c 44 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k89 : c 38 = 1 → c 44 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k90 : c 38 = 2 → c 44 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k91 : c 28 = 2 → c 51 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k92 : c 5 = 1 → c 29 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k93 : c 5 = 2 → c 29 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k94 : c 35 = 0 → c 50 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k95 : c 35 = 1 → c 50 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k96 : c 35 = 2 → c 50 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k97 : c 6 = 0 → c 38 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k98 : c 6 = 1 → c 38 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k99 : c 6 = 2 → c 38 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k100 : c 6 = 1 → c 25 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k101 : c 6 = 2 → c 25 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k102 : c 11 = 1 → c 27 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k103 : c 11 = 2 → c 27 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k104 : c 11 = 0 → c 23 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k105 : c 11 = 1 → c 23 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k106 : c 11 = 2 → c 23 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k107 : c 33 = 0 → c 50 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k108 : c 33 = 1 → c 50 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k109 : c 33 = 2 → c 50 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k110 : c 26 = 0 → c 30 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k111 : c 4 = 1 → c 14 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k112 : c 4 = 2 → c 14 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k113 : c 45 = 1 → c 49 = 1 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k114 : c 45 = 2 → c 49 = 2 → False := fun hu hv => e101 (hu.trans hv.symm)
  have k115 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k116 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k117 : c 10 = 1 → c 11 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k118 : c 10 = 2 → c 11 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k119 : c 16 = 1 → c 49 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k120 : c 16 = 2 → c 49 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k121 : c 26 = 0 → c 48 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k122 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k123 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k124 : c 17 = 0 → c 33 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k125 : c 17 = 1 → c 33 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k126 : c 17 = 2 → c 33 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k127 : c 22 = 0 → c 44 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k128 : c 22 = 1 → c 44 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k129 : c 22 = 2 → c 44 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k130 : c 26 = 0 → c 53 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k131 : c 12 = 1 → c 14 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k132 : c 12 = 2 → c 14 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k133 : c 3 = 0 → c 51 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k134 : c 3 = 1 → c 51 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k135 : c 25 = 1 → c 40 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k136 : c 25 = 2 → c 40 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k137 : c 31 = 1 → c 48 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k138 : c 31 = 2 → c 48 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k139 : c 29 = 0 → c 33 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k140 : c 29 = 1 → c 33 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k141 : c 29 = 2 → c 33 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k142 : c 24 = 1 → c 27 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k143 : c 24 = 2 → c 27 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k144 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k145 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k146 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k147 : c 1 = 1 → c 22 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k148 : c 1 = 2 → c 22 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k149 : c 32 = 0 → c 45 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k150 : c 32 = 1 → c 45 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k151 : c 32 = 2 → c 45 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k152 : c 17 = 0 → c 52 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k153 : c 17 = 1 → c 52 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k154 : c 17 = 2 → c 52 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k155 : c 16 = 0 → c 44 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k156 : c 16 = 1 → c 44 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k157 : c 16 = 2 → c 44 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k158 : c 26 = 0 → c 49 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k159 : c 14 = 0 → c 26 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k160 : c 29 = 0 → c 35 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k161 : c 29 = 1 → c 35 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k162 : c 29 = 2 → c 35 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k163 : c 16 = 0 → c 32 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k164 : c 16 = 1 → c 32 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k165 : c 16 = 2 → c 32 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k166 : c 20 = 2 → c 37 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k167 : c 4 = 0 → c 50 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k168 : c 4 = 1 → c 50 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k169 : c 4 = 2 → c 50 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k170 : c 3 = 2 → c 28 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k171 : c 30 = 1 → c 39 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k172 : c 30 = 2 → c 39 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k173 : c 32 = 0 → c 46 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k174 : c 32 = 1 → c 46 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k175 : c 32 = 2 → c 46 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k176 : c 10 = 1 → c 40 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k177 : c 10 = 2 → c 40 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k178 : c 15 = 0 → c 43 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k179 : c 15 = 1 → c 43 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k180 : c 15 = 2 → c 43 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k181 : c 45 = 0 → c 52 = 0 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k182 : c 45 = 1 → c 52 = 1 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k183 : c 45 = 2 → c 52 = 2 → False := fun hu hv => e102 (hu.trans hv.symm)
  have k184 : c 45 = 1 → c 48 = 1 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k185 : c 45 = 2 → c 48 = 2 → False := fun hu hv => e100 (hu.trans hv.symm)
  have k186 : c 21 = 0 → c 41 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k187 : c 6 = 1 → c 8 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k188 : c 6 = 2 → c 8 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k189 : c 19 = 0 → c 47 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k190 : c 19 = 1 → c 47 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k191 : c 19 = 2 → c 47 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k192 : c 7 = 1 → c 9 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k193 : c 7 = 2 → c 9 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k194 : c 19 = 0 → c 23 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k195 : c 19 = 1 → c 23 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k196 : c 19 = 2 → c 23 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k197 : c 1 = 0 → c 26 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k198 : c 46 = 0 → c 52 = 0 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k199 : c 46 = 1 → c 52 = 1 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k200 : c 46 = 2 → c 52 = 2 → False := fun hu hv => e103 (hu.trans hv.symm)
  have k201 : c 13 = 0 → c 26 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k202 : c 39 = 1 → c 41 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k203 : c 39 = 2 → c 41 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k204 : c 0 = 0 → c 46 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k205 : c 0 = 1 → c 46 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k206 : c 0 = 2 → c 46 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k207 : c 15 = 0 → c 36 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k208 : c 15 = 1 → c 36 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k209 : c 15 = 2 → c 36 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k210 : c 31 = 0 → c 52 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k211 : c 31 = 1 → c 52 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k212 : c 31 = 2 → c 52 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k213 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k214 : c 31 = 1 → c 33 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k215 : c 31 = 2 → c 33 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k216 : c 7 = 0 → c 19 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k217 : c 7 = 1 → c 19 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k218 : c 7 = 2 → c 19 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k219 : c 18 = 0 → c 20 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k220 : c 15 = 0 → c 24 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k221 : c 15 = 1 → c 24 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k222 : c 15 = 2 → c 24 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k223 : c 18 = 2 → c 28 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k224 : c 23 = 0 → c 43 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k225 : c 23 = 1 → c 43 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k226 : c 23 = 2 → c 43 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k227 : c 3 = 0 → c 37 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k228 : c 3 = 1 → c 37 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k229 : c 6 = 0 → c 47 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k230 : c 6 = 1 → c 47 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k231 : c 6 = 2 → c 47 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k232 : c 17 = 0 → c 39 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k233 : c 17 = 1 → c 39 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k234 : c 17 = 2 → c 39 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k235 : c 26 = 0 → c 27 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k236 : c 44 = 0 → c 47 = 0 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k237 : c 44 = 1 → c 47 = 1 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k238 : c 44 = 2 → c 47 = 2 → False := fun hu hv => e99 (hu.trans hv.symm)
  have k239 : c 20 = 1 → c 21 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k240 : c 26 = 0 → c 28 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k241 : c 4 = 0 → c 36 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k242 : c 4 = 1 → c 36 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k243 : c 4 = 2 → c 36 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k244 : c 24 = 0 → c 35 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k245 : c 24 = 1 → c 35 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k246 : c 24 = 2 → c 35 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k247 : c 7 = 0 → c 43 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k248 : c 7 = 1 → c 43 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k249 : c 7 = 2 → c 43 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k250 : c 21 = 2 → c 37 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k251 : c 11 = 0 → c 15 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k252 : c 11 = 1 → c 15 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k253 : c 11 = 2 → c 15 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k254 : c 9 = 1 → c 12 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k255 : c 9 = 2 → c 12 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k256 : c 22 = 1 → c 53 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k257 : c 22 = 2 → c 53 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k258 : c 32 = 0 → c 38 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k259 : c 32 = 1 → c 38 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k260 : c 32 = 2 → c 38 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k261 : c 13 = 1 → c 29 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k262 : c 13 = 2 → c 29 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k263 : c 1 = 1 → c 16 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k264 : c 1 = 2 → c 16 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k265 : c 39 = 0 → c 50 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k266 : c 39 = 1 → c 50 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k267 : c 39 = 2 → c 50 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k268 : c 35 = 0 → c 36 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k269 : c 35 = 1 → c 36 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k270 : c 35 = 2 → c 36 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k271 : c 2 = 0 → c 17 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k272 : c 2 = 1 → c 17 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k273 : c 2 = 2 → c 17 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k274 : c 28 = 1 → c 42 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k275 : c 2 = 1 → c 41 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k276 : c 2 = 2 → c 41 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k277 : c 0 = 1 → c 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k278 : c 0 = 2 → c 8 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k279 : c 40 = 0 → c 47 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k280 : c 40 = 1 → c 47 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k281 : c 40 = 2 → c 47 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k282 : c 37 = 0 → c 51 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k283 : c 37 = 1 → c 51 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k284 : c 8 = 0 → c 26 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k285 : c 25 = 0 → c 26 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k286 : c 26 = 0 → c 34 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k287 : c 0 = 0 → c 38 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k288 : c 0 = 1 → c 38 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k289 : c 0 = 2 → c 38 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k290 : c 13 = 1 → c 31 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k291 : c 13 = 2 → c 31 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k292 : c 2 = 1 → c 34 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k293 : c 2 = 2 → c 34 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k294 : c 7 = 1 → c 53 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k295 : c 7 = 2 → c 53 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k296 : c 9 = 0 → c 26 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k297 : c 4 = 1 → c 30 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k298 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k299 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k300 : c 19 = 1 → c 22 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k301 : c 19 = 2 → c 22 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k302 : c 23 = 0 → c 40 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k303 : c 23 = 1 → c 40 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k304 : c 23 = 2 → c 40 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k305 : c 18 = 1 → c 42 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k306:c 10 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k80 a0 p0
  have k307:c 5 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k87 a0 p0
  have k308:c 30 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k110 p0 a0
  have k309:c 48 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k121 p0 a0
  have k310:c 53 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k130 p0 a0
  have k311:c 49 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k158 p0 a0
  have k312:c 14 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k159 a0 p0
  have k313:c 1 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k197 a0 p0
  have k314:c 13 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k201 a0 p0
  have k315:c 27 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k235 p0 a0
  have k316:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k240 p0 a0
  have k317:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k274 a0 p0
  have k318:c 28 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k316 hu
   let p1:=fun hu=>k317 hu
   k39 p0 p1 a0
  have k319:c 51 = 2 → False :=fun a0=>
   let p0:=fun hu=>k91 hu a0
   k318 p0
  have k320:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k170 a0 hu
   k318 p0
  have k321:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k223 a0 hu
   k318 p0
  have k322:c 8 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k284 a0 p0
  have k323:c 25 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k285 a0 p0
  have k324:c 34 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k286 p0 a0
  have k325:c 9 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k296 a0 p0
  have k326:c 18 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k305 a0 p0
  have k327:c 18 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k326 hu
   let p1:=fun hu=>k321 hu
   k25 a0 p0 p1
  have k328:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k219 hu a0
   k327 p0
  have k329:c 38 = 0 → c 0 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k97 hu a0
   let p2:=nn (fun hu=>k11 p1 hu a2)
   let p3:=fun hu=>k187 p2 hu
   let p4:=fun hu=>k287 hu a0
   let p5:=nn (fun hu=>k2 p4 a1 hu)
   let p6:=fun hu=>k278 p5 hu
   k14 p0 p3 p6
  have k330:c 24 = 1 → c 11 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k21 hu p0 a2)
   let p2:=fun hu=>k251 hu p1
   let p3:=fun hu=>k315 hu
   let p4:=fun hu=>k142 a0 hu
   let p5:=nn (fun hu=>k38 p3 p4 hu)
   let p6:=fun hu=>k103 hu p5
   k17 p2 a1 p6
  have k331:c 33 = 0 → c 29 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k314 hu
   let p1:=fun hu=>k213 hu a0
   let p2:=nn (fun hu=>k43 p1 hu a2)
   let p3:=fun hu=>k290 hu p2
   let p4:=fun hu=>k139 hu a0
   let p5:=nn (fun hu=>k40 p4 a1 hu)
   let p6:=fun hu=>k262 hu p5
   k19 p0 p3 p6
  have k332:c 17 = 0 → c 2 ≠ 1 → c 39 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=nn (fun hu=>k56 p0 hu a2)
   let p2:=fun hu=>k202 p1 hu
   let p3:=fun hu=>k271 hu a0
   let p4:=nn (fun hu=>k5 p3 a1 hu)
   let p5:=fun hu=>k276 p4 hu
   k60 a3 p2 p5
  have k333:c 43 = 2 → c 23 ≠ 0 → c 24 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k180 hu a0
   let p1:=nn (fun hu=>k330 a2 hu p0)
   let p2:=fun hu=>k226 hu a0
   let p3:=nn (fun hu=>k34 a1 hu p2)
   k105 p1 p3
  have k334:c 19 = 0 → c 24 = 1 → c 36 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k216 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a3)
   let p2:=fun hu=>k248 p1 hu
   let p3:=fun hu=>k194 a0 hu
   let p4:=fun hu=>k333 hu p3 a1
   let p5:=nn (fun hu=>k61 hu p2 p4)
   let p6:=fun hu=>k84 hu p5
   let p7:=fun hu=>k325 hu
   let p8:=fun hu=>k192 p1 hu
   let p9:=nn (fun hu=>k15 p7 p8 hu)
   let p10:=fun hu=>k255 p9 hu
   let p11:=nn (fun hu=>k18 p6 hu p10)
   let p12:=fun hu=>k145 p11 hu
   let p13:=fun hu=>k178 hu p5
   let p14:=fun hu=>k221 hu a1
   let p15:=nn (fun hu=>k21 p13 p14 hu)
   let p16:=fun hu=>k209 p15 hu
   k52 a2 p12 p16
  have k335:c 46 = 1 → c 47 = 2 → c 16 ≠ 2 → c 50 = 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k82 hu a0
   let p1:=fun hu=>k267 hu a3
   let p2:=fun hu=>k332 hu p0 p1 a4
   let p3:=fun hu=>k154 hu a5
   let p4:=nn (fun hu=>k23 p2 hu p3)
   let p5:=fun hu=>k125 p4 hu
   let p6:=fun hu=>k109 hu a3
   let p7:=nn (fun hu=>k47 hu p5 p6)
   let p8:=fun hu=>k212 hu a5
   let p9:=nn (fun hu=>k331 p7 hu p8)
   let p10:=fun hu=>k161 p9 hu
   let p11:=fun hu=>k96 hu a3
   let p12:=nn (fun hu=>k51 hu p10 p11)
   let p13:=fun hu=>k244 hu p12
   let p14:=fun hu=>k307 hu
   let p15:=fun hu=>k92 hu p9
   let p16:=nn (fun hu=>k10 p14 p15 hu)
   let p17:=fun hu=>k116 p16 hu
   let p18:=nn (fun hu=>k35 p13 hu p17)
   let p19:=fun hu=>k268 p12 hu
   let p20:=fun hu=>k295 hu a6
   let p21:=fun hu=>k334 hu p18 p19 p20
   let p22:=fun hu=>k191 hu a1
   let p23:=nn (fun hu=>k26 p21 hu p22)
   let p24:=fun hu=>k300 p23 hu
   let p25:=fun hu=>k257 hu a6
   let p26:=nn (fun hu=>k32 hu p24 p25)
   let p27:=fun hu=>k127 p26 hu
   let p28:=fun hu=>k238 hu a1
   let p29:=nn (fun hu=>k62 p27 hu p28)
   let p30:=fun hu=>k156 hu p29
   let p31:=nn (fun hu=>k22 hu p30 a2)
   let p32:=fun hu=>k163 p31 hu
   let p33:=fun hu=>k174 hu a0
   let p34:=fun hu=>k205 hu a0
   let p35:=fun hu=>k231 hu a1
   let p36:=fun hu=>k329 hu p34 p35
   let p37:=fun hu=>k89 hu p29
   let p38:=nn (fun hu=>k55 p36 p37 hu)
   let p39:=fun hu=>k260 hu p38
   k44 p32 p33 p39
  have k336:c 24 = 1 → c 0 ≠ 0 → c 2 ≠ 0 → c 44 ≠ 2 → c 6 ≠ 2 → c 19 ≠ 2 → c 50 = 2 → c 17 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k324 hu
   let p1:=fun hu=>k245 a0 hu
   let p2:=fun hu=>k96 hu a6
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k160 hu p3
   let p5:=fun hu=>k307 hu
   let p6:=fun hu=>k115 hu a0
   let p7:=nn (fun hu=>k10 p5 p6 hu)
   let p8:=fun hu=>k93 p7 hu
   let p9:=nn (fun hu=>k40 p4 hu p8)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k109 hu a6
   let p12:=nn (fun hu=>k47 hu p10 p11)
   let p13:=fun hu=>k124 hu p12
   let p14:=nn (fun hu=>k23 p13 hu a7)
   let p15:=fun hu=>k272 hu p14
   let p16:=nn (fun hu=>k5 a2 p15 hu)
   let p17:=fun hu=>k293 p16 hu
   let p18:=nn (fun hu=>k50 p0 hu p17)
   let p19:=fun hu=>k122 hu p18
   let p20:=nn (fun hu=>k2 a1 p19 hu)
   let p21:=fun hu=>k329 hu p19 a4
   let p22:=fun hu=>k268 p3 hu
   let p23:=fun hu=>k295 hu a8
   let p24:=fun hu=>k334 hu a0 p22 p23
   let p25:=nn (fun hu=>k26 p24 hu a5)
   let p26:=fun hu=>k300 p25 hu
   let p27:=fun hu=>k257 hu a8
   let p28:=nn (fun hu=>k32 hu p26 p27)
   let p29:=fun hu=>k127 p28 hu
   let p30:=nn (fun hu=>k62 p29 hu a3)
   let p31:=fun hu=>k89 hu p30
   let p32:=nn (fun hu=>k55 p21 p31 hu)
   k289 p20 p32
  have k337:c 15 = 1 → c 43 ≠ 0 → c 23 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k179 a0 hu
   let p2:=nn (fun hu=>k61 a1 p1 hu)
   let p3:=fun hu=>k226 hu p2
   let p4:=nn (fun hu=>k34 hu a2 p3)
   let p5:=fun hu=>k302 p4 hu
   let p6:=nn (fun hu=>k58 p5 hu a3)
   let p7:=fun hu=>k176 hu p6
   let p8:=fun hu=>k104 hu p4
   let p9:=fun hu=>k252 hu a0
   let p10:=nn (fun hu=>k17 p8 p9 hu)
   let p11:=fun hu=>k118 hu p10
   k16 p0 p7 p11
  have k338:c 19 = 1 → c 36 ≠ 1 → c 15 ≠ 0 → c 40 ≠ 2 → c 4 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k312 hu
   let p1:=fun hu=>k217 hu a0
   let p2:=nn (fun hu=>k13 hu p1 a5)
   let p3:=fun hu=>k247 p2 hu
   let p4:=fun hu=>k195 a0 hu
   let p5:=fun hu=>k337 hu p3 p4 a3
   let p6:=nn (fun hu=>k21 a2 p5 hu)
   let p7:=fun hu=>k209 p6 hu
   let p8:=nn (fun hu=>k52 hu a1 p7)
   let p9:=fun hu=>k241 hu p8
   let p10:=nn (fun hu=>k8 p9 hu a4)
   let p11:=fun hu=>k111 p10 hu
   let p12:=fun hu=>k144 hu p8
   let p13:=fun hu=>k180 p6 hu
   let p14:=nn (fun hu=>k61 p3 hu p13)
   let p15:=fun hu=>k85 hu p14
   let p16:=nn (fun hu=>k18 p12 p15 hu)
   let p17:=fun hu=>k132 p16 hu
   k20 p0 p11 p17
  have k339:c 24 = 0 → c 47 = 2 → c 16 ≠ 2 → c 50 = 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=fun hu=>k96 hu a3
   let p2:=nn (fun hu=>k51 p0 hu p1)
   let p3:=fun hu=>k269 p2 hu
   let p4:=fun hu=>k220 hu a0
   let p5:=fun hu=>k281 hu a1
   let p6:=fun hu=>k169 hu a3
   let p7:=fun hu=>k295 hu a6
   let p8:=fun hu=>k338 hu p3 p4 p5 p6 p7
   let p9:=fun hu=>k191 hu a1
   let p10:=nn (fun hu=>k26 hu p8 p9)
   let p11:=fun hu=>k299 p10 hu
   let p12:=fun hu=>k257 hu a6
   let p13:=nn (fun hu=>k32 p11 hu p12)
   let p14:=fun hu=>k128 p13 hu
   let p15:=fun hu=>k238 hu a1
   let p16:=nn (fun hu=>k62 hu p14 p15)
   let p17:=fun hu=>k88 hu p16
   let p18:=fun hu=>k335 hu a1 a2 a3 a4 a5 a6
   let p19:=fun hu=>k200 hu a5
   let p20:=nn (fun hu=>k65 hu p18 p19)
   let p21:=fun hu=>k204 hu p20
   let p22:=fun hu=>k324 hu
   let p23:=fun hu=>k161 hu p2
   let p24:=fun hu=>k212 hu a5
   let p25:=fun hu=>k331 hu p23 p24
   let p26:=fun hu=>k109 hu a3
   let p27:=nn (fun hu=>k47 p25 hu p26)
   let p28:=fun hu=>k125 hu p27
   let p29:=fun hu=>k154 hu a5
   let p30:=nn (fun hu=>k23 hu p28 p29)
   let p31:=fun hu=>k267 hu a3
   let p32:=nn (fun hu=>k332 p30 hu p31 a4)
   let p33:=fun hu=>k292 p32 hu
   let p34:=nn (fun hu=>k50 p22 p33 hu)
   let p35:=fun hu=>k123 hu p34
   let p36:=nn (fun hu=>k2 p21 hu p35)
   let p37:=fun hu=>k288 p36 hu
   let p38:=fun hu=>k173 hu p20
   let p39:=fun hu=>k155 hu p16
   let p40:=nn (fun hu=>k22 p39 hu a2)
   let p41:=fun hu=>k164 p40 hu
   let p42:=nn (fun hu=>k44 p38 p41 hu)
   let p43:=fun hu=>k260 p42 hu
   k55 p17 p37 p43
  have k340:c 44 = 0 → c 38 ≠ 1 → c 32 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k22 p0 hu a3)
   let p2:=fun hu=>k164 p1 hu
   let p3:=fun hu=>k88 hu a0
   let p4:=nn (fun hu=>k55 p3 a1 hu)
   let p5:=fun hu=>k260 hu p4
   k44 a2 p2 p5
  have k341:c 47 = 2 → c 16 ≠ 2 → c 50 = 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k335 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k200 hu a4
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k204 hu p2
   let p4:=fun hu=>k324 hu
   let p5:=fun hu=>k307 hu
   let p6:=fun hu=>k339 hu a0 a1 a2 a3 a4 a5
   let p7:=fun hu=>k81 hu p2
   let p8:=fun hu=>k238 hu a0
   let p9:=fun hu=>k231 hu a0
   let p10:=fun hu=>k191 hu a0
   let p11:=fun hu=>k154 hu a4
   let p12:=fun hu=>k336 hu p3 p7 p8 p9 p10 a2 p11 a5
   let p13:=nn (fun hu=>k35 p6 p12 hu)
   let p14:=fun hu=>k116 hu p13
   let p15:=nn (fun hu=>k10 p5 hu p14)
   let p16:=fun hu=>k92 p15 hu
   let p17:=fun hu=>k212 hu a4
   let p18:=fun hu=>k331 hu p16 p17
   let p19:=fun hu=>k109 hu a2
   let p20:=nn (fun hu=>k47 p18 hu p19)
   let p21:=fun hu=>k125 hu p20
   let p22:=nn (fun hu=>k23 hu p21 p11)
   let p23:=fun hu=>k267 hu a2
   let p24:=nn (fun hu=>k332 p22 hu p23 a3)
   let p25:=fun hu=>k292 p24 hu
   let p26:=nn (fun hu=>k50 p4 p25 hu)
   let p27:=fun hu=>k123 hu p26
   let p28:=nn (fun hu=>k2 p3 hu p27)
   let p29:=fun hu=>k288 p28 hu
   let p30:=fun hu=>k173 hu p2
   let p31:=fun hu=>k340 hu p29 p30 a1
   let p32:=nn (fun hu=>k62 p31 hu p8)
   let p33:=fun hu=>k128 hu p32
   let p34:=fun hu=>k257 hu a5
   let p35:=nn (fun hu=>k32 hu p33 p34)
   let p36:=fun hu=>k299 hu p35
   let p37:=nn (fun hu=>k26 p36 hu p10)
   let p38:=fun hu=>k195 p37 hu
   let p39:=fun hu=>k217 hu p37
   let p40:=fun hu=>k295 hu a5
   let p41:=nn (fun hu=>k13 hu p39 p40)
   let p42:=fun hu=>k247 p41 hu
   let p43:=fun hu=>k281 hu a0
   let p44:=fun hu=>k337 hu p42 p38 p43
   let p45:=fun hu=>k222 hu p13
   let p46:=nn (fun hu=>k21 hu p44 p45)
   let p47:=fun hu=>k251 hu p46
   let p48:=fun hu=>k315 hu
   let p49:=fun hu=>k143 p13 hu
   let p50:=nn (fun hu=>k38 p48 hu p49)
   let p51:=fun hu=>k102 hu p50
   let p52:=nn (fun hu=>k17 p47 p51 hu)
   let p53:=fun hu=>k106 p52 hu
   let p54:=nn (fun hu=>k34 hu p38 p53)
   let p55:=fun hu=>k302 p54 hu
   let p56:=fun hu=>k306 hu
   let p57:=fun hu=>k118 hu p52
   let p58:=nn (fun hu=>k16 p56 hu p57)
   let p59:=fun hu=>k176 p58 hu
   k58 p55 p59 p43
  have k342:c 15 = 0 → c 24 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k315 hu
   let p1:=fun hu=>k251 hu a0
   let p2:=nn (fun hu=>k17 p1 hu a2)
   let p3:=fun hu=>k102 p2 hu
   let p4:=fun hu=>k220 a0 hu
   let p5:=nn (fun hu=>k35 p4 a1 hu)
   let p6:=fun hu=>k143 p5 hu
   k38 p0 p3 p6
  have k343:c 19 = 1 → c 11 ≠ 2 → c 23 ≠ 1 → c 40 ≠ 2 → c 44 ≠ 2 → c 6 ≠ 2 → c 2 ≠ 0 → c 0 ≠ 0 → c 50 = 2 → c 17 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k29 a0 hu
   let p1:=fun hu=>k336 hu a7 a6 a4 a5 p0 a8 a9 a10
   let p2:=fun hu=>k342 hu p1 a1
   let p3:=fun hu=>k217 hu a0
   let p4:=fun hu=>k295 hu a10
   let p5:=nn (fun hu=>k13 hu p3 p4)
   let p6:=fun hu=>k247 p5 hu
   let p7:=fun hu=>k337 hu p6 a2 a3
   let p8:=nn (fun hu=>k21 p2 p7 hu)
   let p9:=fun hu=>k222 p8 hu
   let p10:=nn (fun hu=>k35 hu p1 p9)
   let p11:=fun hu=>k169 hu a8
   let p12:=nn (fun hu=>k338 a0 hu p2 a3 p11 p4)
   let p13:=fun hu=>k269 hu p12
   let p14:=fun hu=>k96 hu a8
   let p15:=nn (fun hu=>k51 hu p13 p14)
   k244 p10 p15
  have k344:c 36 = 0 → c 12 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k312 hu
   let p1:=fun hu=>k241 hu a0
   let p2:=nn (fun hu=>k8 p1 hu a2)
   let p3:=fun hu=>k111 p2 hu
   let p4:=fun hu=>k144 hu a0
   let p5:=nn (fun hu=>k18 p4 a1 hu)
   let p6:=fun hu=>k132 p5 hu
   k20 p0 p3 p6
  have k345:c 35 = 0 → c 24 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k307 hu
   let p1:=fun hu=>k244 hu a0
   let p2:=nn (fun hu=>k35 p1 hu a1)
   let p3:=fun hu=>k115 hu p2
   let p4:=fun hu=>k160 hu a0
   let p5:=nn (fun hu=>k40 p4 a2 hu)
   let p6:=fun hu=>k93 hu p5
   k10 p0 p3 p6
  have k346:c 44 ≠ 2 → c 29 ≠ 1 → c 44 ≠ 0 → c 6 ≠ 2 → c 2 ≠ 0 → c 0 ≠ 0 → c 47 ≠ 2 → c 50 = 2 → c 17 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k315 hu
   let p1:=nn (fun hu=>k62 a2 hu a0)
   let p2:=fun hu=>k237 p1 hu
   let p3:=nn (fun hu=>k68 hu p2 a6)
   let p4:=fun hu=>k279 hu p3
   let p5:=fun hu=>k323 hu
   let p6:=fun hu=>k229 hu p3
   let p7:=nn (fun hu=>k11 p6 hu a3)
   let p8:=fun hu=>k100 p7 hu
   let p9:=nn (fun hu=>k37 p5 p8 hu)
   let p10:=fun hu=>k136 p9 hu
   let p11:=nn (fun hu=>k58 p4 hu p10)
   let p12:=fun hu=>k303 hu p11
   let p13:=fun hu=>k189 hu p3
   let p14:=fun hu=>k306 hu
   let p15:=fun hu=>k176 hu p11
   let p16:=nn (fun hu=>k16 p14 p15 hu)
   let p17:=fun hu=>k118 p16 hu
   let p18:=fun hu=>k343 hu p17 p12 p10 a0 a3 a4 a5 a7 a8 a9
   let p19:=nn (fun hu=>k26 p13 p18 hu)
   let p20:=fun hu=>k196 p19 hu
   let p21:=nn (fun hu=>k34 hu p12 p20)
   let p22:=fun hu=>k104 hu p21
   let p23:=nn (fun hu=>k17 p22 hu p17)
   let p24:=fun hu=>k102 p23 hu
   let p25:=nn (fun hu=>k38 p0 p24 hu)
   let p26:=fun hu=>k143 hu p25
   let p27:=fun hu=>k345 hu p26 a1
   let p28:=fun hu=>k96 hu a7
   let p29:=nn (fun hu=>k51 p27 hu p28)
   let p30:=fun hu=>k269 p29 hu
   let p31:=fun hu=>k245 hu p29
   let p32:=fun hu=>k342 hu p31 p17
   let p33:=fun hu=>k224 p21 hu
   let p34:=fun hu=>k337 hu p33 p12 p10
   let p35:=nn (fun hu=>k21 p32 p34 hu)
   let p36:=fun hu=>k209 p35 hu
   let p37:=nn (fun hu=>k52 hu p30 p36)
   let p38:=fun hu=>k180 p35 hu
   let p39:=nn (fun hu=>k61 p33 hu p38)
   let p40:=fun hu=>k85 hu p39
   let p41:=fun hu=>k169 hu a7
   k344 p37 p40 p41
  have k347:c 36 ≠ 1 → c 15 ≠ 0 → c 23 ≠ 1 → c 19 ≠ 0 → c 40 ≠ 2 → c 4 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k338 hu a0 a1 a4 a5 a6
   let p1:=nn (fun hu=>k26 a3 p0 hu)
   let p2:=fun hu=>k196 p1 hu
   let p3:=nn (fun hu=>k34 hu a2 p2)
   let p4:=fun hu=>k224 p3 hu
   let p5:=fun hu=>k337 hu p4 a2 a4
   let p6:=nn (fun hu=>k21 a1 p5 hu)
   let p7:=fun hu=>k209 p6 hu
   let p8:=nn (fun hu=>k52 hu a0 p7)
   let p9:=fun hu=>k180 p6 hu
   let p10:=nn (fun hu=>k61 p4 hu p9)
   let p11:=fun hu=>k85 hu p10
   k344 p8 p11 a5
  have k348:c 15 ≠ 0 → c 23 ≠ 1 → c 19 ≠ 0 → c 40 ≠ 2 → c 29 ≠ 1 → c 50 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k169 hu a5
   let p1:=nn (fun hu=>k347 hu a0 a1 a2 a3 p0 a6)
   let p2:=fun hu=>k269 hu p1
   let p3:=fun hu=>k96 hu a5
   let p4:=nn (fun hu=>k51 hu p2 p3)
   let p5:=fun hu=>k208 hu p1
   let p6:=nn (fun hu=>k21 a0 p5 hu)
   let p7:=fun hu=>k222 p6 hu
   k345 p4 p7 a4
  have k349:c 0 = 1 → c 38 ≠ 1 → c 47 ≠ 2 → c 16 ≠ 2 → c 50 = 2 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=fun hu=>k200 hu a5
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k81 hu p2
   let p4:=fun hu=>k324 hu
   let p5:=fun hu=>k122 a0 hu
   let p6:=nn (fun hu=>k50 p4 p5 hu)
   let p7:=fun hu=>k293 hu p6
   let p8:=nn (fun hu=>k5 p3 hu p7)
   let p9:=fun hu=>k272 p8 hu
   let p10:=fun hu=>k154 hu a5
   let p11:=nn (fun hu=>k23 hu p9 p10)
   let p12:=fun hu=>k124 p11 hu
   let p13:=fun hu=>k109 hu a4
   let p14:=nn (fun hu=>k47 p12 hu p13)
   let p15:=fun hu=>k140 hu p14
   let p16:=fun hu=>k173 hu p2
   let p17:=fun hu=>k340 hu a1 p16 a3
   let p18:=fun hu=>k322 hu
   let p19:=fun hu=>k277 a0 hu
   let p20:=nn (fun hu=>k14 p18 p19 hu)
   let p21:=fun hu=>k188 hu p20
   let p22:=fun hu=>k3 hu a0
   let p23:=nn (fun hu=>k346 hu p15 p17 p21 p3 p22 a2 a4 p10 a6)
   let p24:=fun hu=>k90 hu p23
   let p25:=nn (fun hu=>k55 hu a1 p24)
   let p26:=fun hu=>k97 hu p25
   let p27:=nn (fun hu=>k11 p26 hu p21)
   let p28:=fun hu=>k230 p27 hu
   let p29:=nn (fun hu=>k68 hu p28 a2)
   let p30:=fun hu=>k279 hu p29
   let p31:=fun hu=>k323 hu
   let p32:=fun hu=>k100 p27 hu
   let p33:=nn (fun hu=>k37 p31 p32 hu)
   let p34:=fun hu=>k136 p33 hu
   let p35:=nn (fun hu=>k58 p30 hu p34)
   let p36:=fun hu=>k303 hu p35
   let p37:=fun hu=>k189 hu p29
   let p38:=fun hu=>k295 hu a6
   let p39:=nn (fun hu=>k348 hu p36 p37 p34 p15 a4 p38)
   let p40:=fun hu=>k306 hu
   let p41:=fun hu=>k176 hu p35
   let p42:=nn (fun hu=>k16 p40 p41 hu)
   let p43:=fun hu=>k118 p42 hu
   let p44:=nn (fun hu=>k342 p39 hu p43)
   let p45:=fun hu=>k36 p44 hu
   let p46:=fun hu=>k345 hu p45 p15
   let p47:=fun hu=>k245 p44 hu
   let p48:=fun hu=>k96 hu a4
   k51 p46 p47 p48
  have k350:c 40 = 1 → c 0 ≠ 1 → c 38 ≠ 1 → c 47 ≠ 2 → c 16 ≠ 2 → c 46 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k280 a0 hu
   let p1:=nn (fun hu=>k68 hu p0 a3)
   let p2:=fun hu=>k236 hu p1
   let p3:=fun hu=>k323 hu
   let p4:=fun hu=>k135 hu a0
   let p5:=nn (fun hu=>k37 p3 p4 hu)
   let p6:=fun hu=>k101 hu p5
   let p7:=fun hu=>k329 hu a1 p6
   let p8:=nn (fun hu=>k55 p7 a2 hu)
   let p9:=fun hu=>k90 p8 hu
   let p10:=nn (fun hu=>k62 p2 hu p9)
   let p11:=fun hu=>k156 hu p10
   let p12:=nn (fun hu=>k22 hu p11 a4)
   let p13:=fun hu=>k163 p12 hu
   let p14:=fun hu=>k289 hu p8
   let p15:=nn (fun hu=>k2 hu a1 p14)
   let p16:=fun hu=>k204 p15 hu
   let p17:=nn (fun hu=>k65 p16 hu a5)
   let p18:=fun hu=>k174 hu p17
   let p19:=fun hu=>k260 hu p8
   k44 p13 p18 p19
  have k351:c 11 = 1 → c 19 ≠ 0 → c 40 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k117 hu a0
   let p2:=nn (fun hu=>k16 p0 p1 hu)
   let p3:=fun hu=>k177 p2 hu
   let p4:=nn (fun hu=>k58 hu a2 p3)
   let p5:=fun hu=>k279 p4 hu
   let p6:=nn (fun hu=>k68 p5 hu a3)
   let p7:=fun hu=>k190 hu p6
   let p8:=fun hu=>k302 hu p4
   let p9:=fun hu=>k105 a0 hu
   let p10:=nn (fun hu=>k34 p8 p9 hu)
   let p11:=fun hu=>k196 hu p10
   k26 a1 p7 p11
  have k352:c 43 = 0 → c 12 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k247 hu a0
   let p2:=nn (fun hu=>k13 p1 hu a2)
   let p3:=fun hu=>k192 p2 hu
   let p4:=fun hu=>k84 hu a0
   let p5:=nn (fun hu=>k18 p4 a1 hu)
   let p6:=fun hu=>k255 hu p5
   k15 p0 p3 p6
  have k353:c 24 = 1 → c 40 ≠ 1 → c 47 ≠ 2 → c 35 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=nn (fun hu=>k51 hu p0 a3)
   let p2:=fun hu=>k268 p1 hu
   let p3:=fun hu=>k334 hu a0 p2 a4
   let p4:=fun hu=>k351 hu p3 a1 a2
   let p5:=fun hu=>k315 hu
   let p6:=fun hu=>k142 a0 hu
   let p7:=nn (fun hu=>k38 p5 p6 hu)
   let p8:=fun hu=>k103 hu p7
   let p9:=nn (fun hu=>k17 hu p4 p8)
   let p10:=fun hu=>k104 p9 hu
   let p11:=nn (fun hu=>k330 a0 p4 hu)
   let p12:=fun hu=>k209 p11 hu
   let p13:=nn (fun hu=>k52 p2 hu p12)
   let p14:=fun hu=>k145 hu p13
   let p15:=fun hu=>k352 hu p14 a4
   let p16:=fun hu=>k333 hu p10 a0
   let p17:=nn (fun hu=>k61 p15 hu p16)
   let p18:=fun hu=>k225 hu p17
   let p19:=nn (fun hu=>k34 p10 p18 hu)
   let p20:=fun hu=>k304 p19 hu
   let p21:=nn (fun hu=>k58 hu a1 p20)
   let p22:=fun hu=>k279 p21 hu
   let p23:=fun hu=>k196 hu p19
   let p24:=nn (fun hu=>k26 p3 hu p23)
   let p25:=fun hu=>k190 p24 hu
   k68 p22 p25 a2
  have k354:c 2 = 1 → c 0 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k82 a0 hu
   let p1:=nn (fun hu=>k65 hu p0 a2)
   let p2:=fun hu=>k204 hu p1
   let p3:=fun hu=>k324 hu
   let p4:=fun hu=>k292 a0 hu
   let p5:=nn (fun hu=>k50 p3 p4 hu)
   let p6:=fun hu=>k123 hu p5
   k2 p2 a1 p6
  have k355:c 38 ≠ 1 → c 16 ≠ 2 → c 50 = 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k341 hu a1 a2 a3 a4 a5
   let p1:=fun hu=>k349 hu a0 p0 a1 a2 a4 a5
   let p2:=fun hu=>k200 hu a4
   let p3:=fun hu=>k354 hu p1 p2
   let p4:=fun hu=>k267 hu a2
   let p5:=fun hu=>k332 hu p3 p4 a3
   let p6:=fun hu=>k154 hu a4
   let p7:=nn (fun hu=>k23 p5 hu p6)
   let p8:=fun hu=>k125 p7 hu
   let p9:=fun hu=>k109 hu a2
   let p10:=nn (fun hu=>k47 hu p8 p9)
   let p11:=fun hu=>k212 hu a4
   let p12:=nn (fun hu=>k331 p10 hu p11)
   let p13:=fun hu=>k161 p12 hu
   let p14:=fun hu=>k96 hu a2
   let p15:=nn (fun hu=>k51 hu p13 p14)
   let p16:=fun hu=>k244 hu p15
   let p17:=fun hu=>k350 hu p1 a0 p0 a1 p2
   let p18:=fun hu=>k295 hu a5
   let p19:=fun hu=>k353 hu p17 p0 p14 p18
   let p20:=fun hu=>k307 hu
   let p21:=fun hu=>k92 hu p12
   let p22:=nn (fun hu=>k10 p20 p21 hu)
   let p23:=fun hu=>k116 p22 hu
   k35 p16 p19 p23
  have k356:c 16 ≠ 2 → c 50 = 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k355 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k288 hu p0
   let p2:=fun hu=>k200 hu a3
   let p3:=fun hu=>k354 hu p1 p2
   let p4:=fun hu=>k267 hu a1
   let p5:=fun hu=>k332 hu p3 p4 a2
   let p6:=fun hu=>k154 hu a3
   let p7:=nn (fun hu=>k23 p5 hu p6)
   let p8:=fun hu=>k125 p7 hu
   let p9:=fun hu=>k109 hu a1
   let p10:=nn (fun hu=>k47 hu p8 p9)
   let p11:=fun hu=>k212 hu a3
   let p12:=nn (fun hu=>k331 p10 hu p11)
   let p13:=fun hu=>k161 p12 hu
   let p14:=fun hu=>k96 hu a1
   let p15:=nn (fun hu=>k51 hu p13 p14)
   let p16:=fun hu=>k244 hu p15
   let p17:=fun hu=>k307 hu
   let p18:=fun hu=>k92 hu p12
   let p19:=nn (fun hu=>k10 p17 p18 hu)
   let p20:=fun hu=>k116 p19 hu
   let p21:=nn (fun hu=>k35 p16 hu p20)
   let p22:=fun hu=>k341 hu a0 a1 a2 a3 a4
   let p23:=fun hu=>k295 hu a4
   let p24:=nn (fun hu=>k353 p21 hu p22 p14 p23)
   let p25:=fun hu=>k280 p24 hu
   let p26:=nn (fun hu=>k68 hu p25 p22)
   let p27:=fun hu=>k229 hu p26
   let p28:=fun hu=>k98 hu p0
   let p29:=fun hu=>k323 hu
   let p30:=fun hu=>k135 hu p24
   let p31:=nn (fun hu=>k37 p29 p30 hu)
   let p32:=fun hu=>k101 hu p31
   k11 p27 p28 p32
  have k357:c 0 ≠ 1 → c 0 ≠ 0 → c 38 ≠ 1 → c 39 ≠ 2 → c 33 ≠ 2 → c 35 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k200 hu a7
   let p1:=fun hu=>k354 hu a0 p0
   let p2:=fun hu=>k332 hu p1 a3 a6
   let p3:=fun hu=>k154 hu a7
   let p4:=nn (fun hu=>k23 p2 hu p3)
   let p5:=fun hu=>k125 p4 hu
   let p6:=nn (fun hu=>k47 hu p5 a4)
   let p7:=fun hu=>k212 hu a7
   let p8:=nn (fun hu=>k331 p6 hu p7)
   let p9:=fun hu=>k161 p8 hu
   let p10:=nn (fun hu=>k51 hu p9 a5)
   let p11:=fun hu=>k244 hu p10
   let p12:=fun hu=>k323 hu
   let p13:=nn (fun hu=>k2 a1 a0 hu)
   let p14:=fun hu=>k289 p13 hu
   let p15:=nn (fun hu=>k55 hu a2 p14)
   let p16:=nn (fun hu=>k329 p15 a0 hu)
   let p17:=fun hu=>k101 p16 hu
   let p18:=nn (fun hu=>k37 p12 hu p17)
   let p19:=fun hu=>k135 p18 hu
   let p20:=fun hu=>k231 p16 hu
   let p21:=fun hu=>k353 hu p19 p20 a5 a8
   let p22:=fun hu=>k307 hu
   let p23:=fun hu=>k92 hu p8
   let p24:=nn (fun hu=>k10 p22 p23 hu)
   let p25:=fun hu=>k116 p24 hu
   k35 p11 p21 p25
  have k358:c 23 ≠ 1 → c 2 ≠ 0 → c 53 = 2 → c 40 ≠ 2 → c 19 = 1 → c 6 ≠ 2 → c 44 ≠ 2 → c 0 ≠ 0 → c 50 = 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k343 a4 hu a0 a3 a6 a5 a1 a7 a8 a9 a2)
   let p1:=fun hu=>k106 p0 hu
   let p2:=nn (fun hu=>k34 hu a0 p1)
   let p3:=fun hu=>k302 p2 hu
   let p4:=fun hu=>k306 hu
   let p5:=fun hu=>k118 hu p0
   let p6:=nn (fun hu=>k16 p4 hu p5)
   let p7:=fun hu=>k176 p6 hu
   k58 p3 p7 a3
  have k359:c 50 = 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 hu
   let p1:=nn (fun hu=>k356 hu a0 a1 a2 a3)
   let p2:=fun hu=>k264 hu p1
   let p3:=nn (fun hu=>k4 p0 hu p2)
   let p4:=fun hu=>k147 p3 hu
   let p5:=fun hu=>k257 hu a3
   let p6:=nn (fun hu=>k32 hu p4 p5)
   let p7:=fun hu=>k299 hu p6
   let p8:=fun hu=>k157 p1 hu
   let p9:=fun hu=>k311 hu
   let p10:=fun hu=>k120 p1 hu
   let p11:=nn (fun hu=>k73 p9 hu p10)
   let p12:=fun hu=>k113 hu p11
   let p13:=fun hu=>k183 hu a2
   let p14:=nn (fun hu=>k63 hu p12 p13)
   let p15:=fun hu=>k149 hu p14
   let p16:=fun hu=>k165 p1 hu
   let p17:=nn (fun hu=>k44 p15 hu p16)
   let p18:=fun hu=>k174 p17 hu
   let p19:=fun hu=>k200 hu a2
   let p20:=nn (fun hu=>k65 hu p18 p19)
   let p21:=fun hu=>k81 hu p20
   let p22:=fun hu=>k324 hu
   let p23:=fun hu=>k204 hu p20
   let p24:=fun hu=>k127 p6 hu
   let p25:=nn (fun hu=>k62 p24 hu p8)
   let p26:=fun hu=>k89 hu p25
   let p27:=fun hu=>k267 hu a0
   let p28:=fun hu=>k109 hu a0
   let p29:=fun hu=>k96 hu a0
   let p30:=fun hu=>k295 hu a3
   let p31:=nn (fun hu=>k357 hu p23 p26 p27 p28 p29 a1 a2 p30)
   let p32:=fun hu=>k122 p31 hu
   let p33:=nn (fun hu=>k50 p22 p32 hu)
   let p34:=fun hu=>k293 hu p33
   let p35:=nn (fun hu=>k5 p21 hu p34)
   let p36:=fun hu=>k272 p35 hu
   let p37:=fun hu=>k154 hu a2
   let p38:=nn (fun hu=>k23 hu p36 p37)
   let p39:=fun hu=>k124 p38 hu
   let p40:=nn (fun hu=>k47 p39 hu p28)
   let p41:=fun hu=>k140 hu p40
   let p42:=fun hu=>k322 hu
   let p43:=fun hu=>k277 p31 hu
   let p44:=nn (fun hu=>k14 p42 p43 hu)
   let p45:=fun hu=>k188 hu p44
   let p46:=nn (fun hu=>k346 p8 p41 p24 p45 p21 p23 hu a0 p37 a3)
   let p47:=fun hu=>k191 hu p46
   let p48:=nn (fun hu=>k26 p7 hu p47)
   let p49:=fun hu=>k195 p48 hu
   let p50:=fun hu=>k281 hu p46
   k358 p49 p21 a3 p50 p48 p45 p8 p23 a0 p37
  have k360:c 11 = 2 → c 23 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 a0 hu
   let p1:=nn (fun hu=>k34 hu a1 p0)
   let p2:=fun hu=>k302 p1 hu
   let p3:=fun hu=>k306 hu
   let p4:=fun hu=>k118 hu a0
   let p5:=nn (fun hu=>k16 p3 hu p4)
   let p6:=fun hu=>k176 p5 hu
   k58 p2 p6 a2
  have k361:c 39 = 1 → c 15 ≠ 0 → c 19 ≠ 0 → c 23 ≠ 1 → c 40 ≠ 2 → c 50 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=nn (fun hu=>k74 hu p0 a5)
   let p2:=fun hu=>k167 hu p1
   let p3:=fun hu=>k308 hu
   let p4:=fun hu=>k171 hu a0
   let p5:=nn (fun hu=>k42 p3 p4 hu)
   let p6:=fun hu=>k298 hu p5
   let p7:=nn (fun hu=>k8 p2 hu p6)
   let p8:=nn (fun hu=>k347 hu a1 a3 a2 a4 p6 a6)
   k242 p7 p8
  have k362:c 0 ≠ 1 → c 38 ≠ 1 → c 0 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a0 a3
   let p1:=nn (fun hu=>k2 a2 a0 hu)
   let p2:=fun hu=>k289 p1 hu
   k55 p0 a1 p2
  have k363:c 39 = 1 → c 19 ≠ 0 → c 23 ≠ 1 → c 40 ≠ 2 → c 50 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=nn (fun hu=>k74 hu p0 a4)
   let p2:=fun hu=>k94 hu p1
   let p3:=nn (fun hu=>k361 a0 hu a1 a2 a3 a4 a5)
   let p4:=fun hu=>k360 hu a2 a3
   let p5:=nn (fun hu=>k342 p3 hu p4)
   let p6:=fun hu=>k245 p5 hu
   let p7:=nn (fun hu=>k51 p2 p6 hu)
   let p8:=fun hu=>k207 p3 hu
   let p9:=fun hu=>k167 hu p1
   let p10:=fun hu=>k308 hu
   let p11:=fun hu=>k171 hu a0
   let p12:=nn (fun hu=>k42 p10 p11 hu)
   let p13:=fun hu=>k298 hu p12
   let p14:=nn (fun hu=>k8 p9 hu p13)
   let p15:=fun hu=>k242 p14 hu
   let p16:=nn (fun hu=>k52 p8 p15 hu)
   k270 p7 p16
  have k364:c 2 = 1 → c 39 ≠ 1 → c 41 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=nn (fun hu=>k23 hu p0 a3)
   let p2:=fun hu=>k232 p1 hu
   let p3:=fun hu=>k275 a0 hu
   let p4:=nn (fun hu=>k60 a2 p3 hu)
   let p5:=fun hu=>k203 hu p4
   k56 p2 a1 p5
  have k365:c 38 = 1 → c 44 ≠ 0 → c 47 ≠ 1 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k98 hu a0
   let p1:=nn (fun hu=>k11 hu p0 a3)
   let p2:=fun hu=>k229 p1 hu
   let p3:=fun hu=>k89 a0 hu
   let p4:=nn (fun hu=>k62 a1 p3 hu)
   let p5:=fun hu=>k238 p4 hu
   k68 p2 a2 p5
  have k366:c 19 = 1 → c 23 ≠ 1 → c 40 ≠ 2 → c 0 ≠ 0 → c 6 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k300 a0 hu
   let p1:=fun hu=>k257 hu a7
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=fun hu=>k190 a0 hu
   let p5:=fun hu=>k365 hu p3 p4 a4
   let p6:=nn (fun hu=>k362 hu p5 a3 a4)
   let p7:=fun hu=>k205 p6 hu
   let p8:=fun hu=>k200 hu a6
   let p9:=nn (fun hu=>k65 hu p7 p8)
   let p10:=fun hu=>k81 hu p9
   let p11:=fun hu=>k27 hu a0
   let p12:=fun hu=>k359 hu a5 a6 a7
   let p13:=fun hu=>k295 hu a7
   let p14:=fun hu=>k363 hu p11 a1 a2 p12 p13
   let p15:=fun hu=>k154 hu a6
   let p16:=fun hu=>k364 hu p14 a5 p15
   let p17:=fun hu=>k324 hu
   let p18:=fun hu=>k122 p6 hu
   let p19:=nn (fun hu=>k50 p17 p18 hu)
   let p20:=fun hu=>k293 hu p19
   k5 p10 p16 p20
  have k367:c 0 = 1 → c 23 ≠ 1 → c 40 ≠ 2 → c 6 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k288 a0 hu
   let p1:=fun hu=>k205 a0 hu
   let p2:=fun hu=>k200 hu a5
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k173 hu p3
   let p5:=fun hu=>k313 hu
   let p6:=fun hu=>k81 hu p3
   let p7:=fun hu=>k324 hu
   let p8:=fun hu=>k122 a0 hu
   let p9:=nn (fun hu=>k50 p7 p8 hu)
   let p10:=fun hu=>k293 hu p9
   let p11:=nn (fun hu=>k5 p6 hu p10)
   let p12:=fun hu=>k154 hu a5
   let p13:=nn (fun hu=>k364 p11 hu a4 p12)
   let p14:=fun hu=>k359 hu a4 a5 a6
   let p15:=fun hu=>k295 hu a6
   let p16:=nn (fun hu=>k363 p13 hu a1 a2 p14 p15)
   let p17:=fun hu=>k299 p16 hu
   let p18:=fun hu=>k257 hu a6
   let p19:=nn (fun hu=>k32 p17 hu p18)
   let p20:=fun hu=>k147 hu p19
   let p21:=nn (fun hu=>k4 p5 p20 hu)
   let p22:=fun hu=>k264 p21 hu
   let p23:=fun hu=>k340 hu p0 p4 p22
   let p24:=fun hu=>k128 p19 hu
   let p25:=nn (fun hu=>k62 p23 p24 hu)
   let p26:=fun hu=>k90 hu p25
   let p27:=nn (fun hu=>k55 hu p0 p26)
   let p28:=fun hu=>k97 hu p27
   let p29:=fun hu=>k189 p16 hu
   let p30:=fun hu=>k238 p25 hu
   let p31:=nn (fun hu=>k68 p29 hu p30)
   let p32:=fun hu=>k230 hu p31
   k11 p28 p32 a3
  have k368:c 39 = 1 → c 2 ≠ 1 → c 41 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k57 a0 hu
   let p1:=fun hu=>k332 hu a1 p0 a2
   let p2:=fun hu=>k233 hu a0
   k23 p1 p2 a3
  have k369:c 39 ≠ 2 → c 4 ≠ 2 → c 36 ≠ 1 → c 19 = 0 → c 2 ≠ 1 → c 50 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k154 hu a7
   let p1:=fun hu=>k368 hu a4 a6 p0
   let p2:=nn (fun hu=>k56 hu p1 a0)
   let p3:=fun hu=>k265 p2 hu
   let p4:=nn (fun hu=>k74 p3 hu a5)
   let p5:=fun hu=>k95 hu p4
   let p6:=fun hu=>k168 hu p4
   let p7:=nn (fun hu=>k8 hu p6 a1)
   let p8:=fun hu=>k241 p7 hu
   let p9:=nn (fun hu=>k52 p8 a2 hu)
   let p10:=fun hu=>k270 hu p9
   let p11:=nn (fun hu=>k51 hu p5 p10)
   let p12:=fun hu=>k160 hu p11
   let p13:=fun hu=>k307 hu
   let p14:=fun hu=>k244 hu p11
   let p15:=fun hu=>k334 a3 hu p8 a8
   let p16:=nn (fun hu=>k35 p14 p15 hu)
   let p17:=fun hu=>k116 hu p16
   let p18:=nn (fun hu=>k10 p13 hu p17)
   let p19:=fun hu=>k92 p18 hu
   let p20:=nn (fun hu=>k40 p12 p19 hu)
   let p21:=fun hu=>k212 hu a7
   let p22:=fun hu=>k331 hu p19 p21
   let p23:=fun hu=>k332 hu a4 a0 a6
   let p24:=nn (fun hu=>k23 p23 hu p0)
   let p25:=fun hu=>k125 p24 hu
   let p26:=nn (fun hu=>k47 p22 p25 hu)
   k141 p20 p26
  have k370:c 23 = 2 → c 2 ≠ 1 → c 19 ≠ 1 → c 50 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k312 hu
   let p2:=fun hu=>k196 hu a0
   let p3:=nn (fun hu=>k26 hu a2 p2)
   let p4:=fun hu=>k216 hu p3
   let p5:=nn (fun hu=>k13 p4 hu a6)
   let p6:=fun hu=>k248 p5 hu
   let p7:=fun hu=>k226 a0 hu
   let p8:=nn (fun hu=>k61 hu p6 p7)
   let p9:=nn (fun hu=>k352 p8 hu a6)
   let p10:=fun hu=>k131 p9 hu
   let p11:=nn (fun hu=>k20 p1 p10 hu)
   let p12:=fun hu=>k112 hu p11
   let p13:=fun hu=>k145 p9 hu
   let p14:=nn (fun hu=>k369 hu p12 p13 p3 a1 a3 a4 a5 a6)
   let p15:=fun hu=>k172 hu p14
   let p16:=nn (fun hu=>k42 p0 hu p15)
   let p17:=fun hu=>k297 hu p16
   let p18:=nn (fun hu=>k8 hu p17 p12)
   let p19:=fun hu=>k167 p18 hu
   let p20:=nn (fun hu=>k74 p19 hu a3)
   let p21:=fun hu=>k95 hu p20
   let p22:=fun hu=>k241 p18 hu
   let p23:=nn (fun hu=>k52 p22 p13 hu)
   let p24:=fun hu=>k270 hu p23
   let p25:=nn (fun hu=>k51 hu p21 p24)
   let p26:=fun hu=>k160 hu p25
   let p27:=fun hu=>k307 hu
   let p28:=fun hu=>k244 hu p25
   let p29:=fun hu=>k334 p3 hu p22 a6
   let p30:=nn (fun hu=>k35 p28 p29 hu)
   let p31:=fun hu=>k116 hu p30
   let p32:=nn (fun hu=>k10 p27 hu p31)
   let p33:=fun hu=>k92 p32 hu
   let p34:=nn (fun hu=>k40 p26 p33 hu)
   let p35:=fun hu=>k212 hu a5
   let p36:=fun hu=>k331 hu p33 p35
   let p37:=fun hu=>k108 hu p20
   let p38:=nn (fun hu=>k47 p36 p37 hu)
   k141 p34 p38
  have k371:c 23 ≠ 1 → c 40 ≠ 2 → c 0 ≠ 0 → c 6 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k367 hu a0 a1 a3 a4 a5 a6
   let p1:=nn (fun hu=>k362 p0 hu a2 a3)
   let p2:=fun hu=>k98 hu p1
   let p3:=nn (fun hu=>k11 hu p2 a3)
   let p4:=fun hu=>k229 p3 hu
   let p5:=fun hu=>k200 hu a5
   let p6:=fun hu=>k354 hu p0 p5
   let p7:=fun hu=>k366 hu a0 a1 a2 a3 a4 a5 a6
   let p8:=fun hu=>k359 hu a4 a5 a6
   let p9:=fun hu=>k295 hu a6
   let p10:=fun hu=>k370 hu p6 p7 p8 a4 a5 p9
   let p11:=nn (fun hu=>k34 hu a0 p10)
   let p12:=fun hu=>k302 p11 hu
   let p13:=nn (fun hu=>k58 p12 hu a1)
   let p14:=fun hu=>k280 p13 hu
   let p15:=fun hu=>k194 hu p11
   let p16:=nn (fun hu=>k26 p15 p7 hu)
   let p17:=fun hu=>k191 p16 hu
   k68 p4 p14 p17
  have k372:c 4 = 0 → c 36 ≠ 1 → c 11 ≠ 1 → c 50 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k167 a0 hu
   let p1:=nn (fun hu=>k74 p0 hu a3)
   let p2:=fun hu=>k95 hu p1
   let p3:=fun hu=>k241 a0 hu
   let p4:=nn (fun hu=>k52 p3 a1 hu)
   let p5:=fun hu=>k270 hu p4
   let p6:=nn (fun hu=>k51 hu p2 p5)
   let p7:=fun hu=>k160 hu p6
   let p8:=fun hu=>k307 hu
   let p9:=fun hu=>k244 hu p6
   let p10:=fun hu=>k209 hu p4
   let p11:=fun hu=>k330 hu a2 p10
   let p12:=nn (fun hu=>k35 p9 p11 hu)
   let p13:=fun hu=>k116 hu p12
   let p14:=nn (fun hu=>k10 p8 hu p13)
   let p15:=fun hu=>k92 p14 hu
   let p16:=nn (fun hu=>k40 p7 p15 hu)
   let p17:=fun hu=>k331 hu p15 a4
   let p18:=fun hu=>k108 hu p1
   let p19:=nn (fun hu=>k47 p17 p18 hu)
   k141 p16 p19
  have k373:c 36 ≠ 1 → c 4 ≠ 1 → c 23 = 1 → c 50 ≠ 2 → c 31 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k105 hu a2
   let p1:=fun hu=>k372 hu a0 p0 a3 a4
   let p2:=nn (fun hu=>k8 p1 a1 hu)
   let p3:=fun hu=>k243 p2 hu
   let p4:=nn (fun hu=>k52 hu a0 p3)
   let p5:=fun hu=>k144 hu p4
   let p6:=fun hu=>k312 hu
   let p7:=fun hu=>k112 p2 hu
   let p8:=nn (fun hu=>k20 p6 hu p7)
   let p9:=fun hu=>k131 hu p8
   let p10:=nn (fun hu=>k18 p5 p9 hu)
   let p11:=fun hu=>k352 hu p9 a5
   let p12:=fun hu=>k225 a2 hu
   let p13:=nn (fun hu=>k61 p11 p12 hu)
   k86 p10 p13
  have k374:c 36 = 1 → c 23 = 1 → c 50 ≠ 2 → c 31 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k307 hu
   let p1:=fun hu=>k208 hu a0
   let p2:=fun hu=>k145 hu a0
   let p3:=fun hu=>k352 hu p2 a4
   let p4:=fun hu=>k225 a1 hu
   let p5:=nn (fun hu=>k61 p3 p4 hu)
   let p6:=fun hu=>k180 hu p5
   let p7:=nn (fun hu=>k21 hu p1 p6)
   let p8:=fun hu=>k220 p7 hu
   let p9:=fun hu=>k105 hu a1
   let p10:=fun hu=>k330 hu p9 p6
   let p11:=nn (fun hu=>k35 p8 p10 hu)
   let p12:=fun hu=>k116 hu p11
   let p13:=nn (fun hu=>k10 p0 hu p12)
   let p14:=fun hu=>k92 p13 hu
   let p15:=fun hu=>k331 hu p14 a3
   let p16:=fun hu=>k269 hu a0
   let p17:=fun hu=>k246 p11 hu
   let p18:=nn (fun hu=>k51 hu p16 p17)
   let p19:=fun hu=>k94 p18 hu
   let p20:=nn (fun hu=>k74 p19 hu a2)
   let p21:=fun hu=>k108 hu p20
   let p22:=fun hu=>k160 hu p18
   let p23:=nn (fun hu=>k40 p22 p14 hu)
   let p24:=fun hu=>k141 p23 hu
   k47 p15 p21 p24
  have k375:c 44 = 0 → c 32 ≠ 0 → c 38 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 hu
   let p1:=fun hu=>k127 hu a0
   let p2:=nn (fun hu=>k32 p1 hu a3)
   let p3:=fun hu=>k147 hu p2
   let p4:=nn (fun hu=>k340 a0 a2 a1 hu)
   let p5:=fun hu=>k264 hu p4
   k4 p0 p3 p5
  have k376:c 44 = 2 → c 38 ≠ 1 → c 47 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k90 hu a0
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k97 hu p1
   let p3:=fun hu=>k238 a0 hu
   let p4:=nn (fun hu=>k68 a2 hu p3)
   let p5:=fun hu=>k230 hu p4
   k11 p2 p5 a3
  have k377:c 40 ≠ 2 → c 0 ≠ 0 → c 6 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k371 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k359 hu a3 a4 a5
   let p2:=fun hu=>k212 hu a4
   let p3:=fun hu=>k295 hu a5
   let p4:=fun hu=>k374 hu p0 p1 p2 p3
   let p5:=nn (fun hu=>k373 p4 hu p0 p1 p2 p3)
   let p6:=fun hu=>k168 p5 hu
   let p7:=nn (fun hu=>k74 hu p6 p1)
   let p8:=fun hu=>k265 hu p7
   let p9:=fun hu=>k308 hu
   let p10:=fun hu=>k297 p5 hu
   let p11:=nn (fun hu=>k42 p9 p10 hu)
   let p12:=fun hu=>k172 p11 hu
   let p13:=nn (fun hu=>k56 p8 hu p12)
   let p14:=fun hu=>k154 hu a4
   let p15:=nn (fun hu=>k368 p13 hu a3 p14)
   let p16:=fun hu=>k82 p15 hu
   let p17:=fun hu=>k200 hu a4
   let p18:=nn (fun hu=>k65 hu p16 p17)
   let p19:=fun hu=>k173 hu p18
   let p20:=nn (fun hu=>k354 p15 hu p17)
   let p21:=fun hu=>k288 p20 hu
   let p22:=fun hu=>k257 hu a5
   let p23:=fun hu=>k375 hu p19 p21 p22
   let p24:=fun hu=>k303 p0 hu
   let p25:=nn (fun hu=>k58 hu p24 a0)
   let p26:=fun hu=>k279 p25 hu
   let p27:=fun hu=>k376 hu p21 p26 a2
   let p28:=nn (fun hu=>k62 p23 hu p27)
   let p29:=fun hu=>k128 hu p28
   let p30:=nn (fun hu=>k32 hu p29 p22)
   let p31:=fun hu=>k299 hu p30
   let p32:=fun hu=>k195 hu p0
   let p33:=fun hu=>k237 p28 hu
   let p34:=nn (fun hu=>k68 p26 p33 hu)
   let p35:=fun hu=>k191 hu p34
   k26 p31 p32 p35
  have k378:c 0 = 1 → c 40 = 2 → c 6 ≠ 2 → c 46 ≠ 2 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k65 hu p0 a3)
   let p2:=fun hu=>k173 hu p1
   let p3:=fun hu=>k288 a0 hu
   let p4:=fun hu=>k375 hu p2 p3 a4
   let p5:=fun hu=>k323 hu
   let p6:=fun hu=>k136 hu a1
   let p7:=nn (fun hu=>k37 p5 hu p6)
   let p8:=fun hu=>k100 hu p7
   let p9:=nn (fun hu=>k11 hu p8 a2)
   let p10:=fun hu=>k229 p9 hu
   let p11:=fun hu=>k376 hu p3 p10 a2
   let p12:=nn (fun hu=>k62 p4 hu p11)
   let p13:=fun hu=>k281 a1 hu
   let p14:=nn (fun hu=>k68 p10 hu p13)
   k237 p12 p14
  have k379:c 4 = 1 → c 39 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k74 hu p0 a2)
   let p2:=fun hu=>k265 hu p1
   let p3:=fun hu=>k308 hu
   let p4:=fun hu=>k297 a0 hu
   let p5:=nn (fun hu=>k42 p3 p4 hu)
   let p6:=fun hu=>k172 p5 hu
   k56 p2 a1 p6
  have k380:c 23 = 1 → c 4 ≠ 1 → c 50 ≠ 2 → c 31 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k373 hu a1 a0 a2 a3 a4)
   k374 p0 a0 a2 a3 a4
  have k381:c 36 ≠ 1 → c 15 ≠ 2 → c 43 ≠ 0 → c 4 ≠ 1 → c 11 ≠ 1 → c 50 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k372 hu a0 a4 a5 a6
   let p1:=nn (fun hu=>k8 p0 a3 hu)
   let p2:=fun hu=>k243 p1 hu
   let p3:=nn (fun hu=>k52 hu a0 p2)
   let p4:=fun hu=>k207 hu p3
   let p5:=nn (fun hu=>k21 p4 hu a1)
   let p6:=fun hu=>k179 p5 hu
   let p7:=fun hu=>k144 hu p3
   let p8:=fun hu=>k312 hu
   let p9:=fun hu=>k112 p1 hu
   let p10:=nn (fun hu=>k20 p8 hu p9)
   let p11:=fun hu=>k131 hu p10
   let p12:=nn (fun hu=>k18 p7 p11 hu)
   let p13:=fun hu=>k86 p12 hu
   k61 a2 p6 p13
  have k382:c 40 = 2 → c 6 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k307 hu
   let p1:=fun hu=>k200 hu a3
   let p2:=fun hu=>k257 hu a4
   let p3:=fun hu=>k378 hu a0 a1 p1 p2
   let p4:=fun hu=>k354 hu p3 p1
   let p5:=fun hu=>k154 hu a3
   let p6:=fun hu=>k368 hu p4 a2 p5
   let p7:=fun hu=>k359 hu a2 a3 a4
   let p8:=fun hu=>k379 hu p6 p7
   let p9:=fun hu=>k212 hu a3
   let p10:=fun hu=>k295 hu a4
   let p11:=fun hu=>k380 hu p8 p7 p9 p10
   let p12:=fun hu=>k304 hu a0
   let p13:=nn (fun hu=>k34 hu p11 p12)
   let p14:=fun hu=>k104 hu p13
   let p15:=fun hu=>k306 hu
   let p16:=fun hu=>k177 hu a0
   let p17:=nn (fun hu=>k16 p15 hu p16)
   let p18:=fun hu=>k117 p17 hu
   let p19:=nn (fun hu=>k17 p14 p18 hu)
   let p20:=fun hu=>k253 p19 hu
   let p21:=fun hu=>k224 p13 hu
   let p22:=nn (fun hu=>k381 hu p20 p21 p8 p18 p7 p9)
   let p23:=fun hu=>k208 hu p22
   let p24:=nn (fun hu=>k21 hu p23 p20)
   let p25:=fun hu=>k220 p24 hu
   let p26:=fun hu=>k330 hu p18 p20
   let p27:=nn (fun hu=>k35 p25 p26 hu)
   let p28:=fun hu=>k116 hu p27
   let p29:=nn (fun hu=>k10 p0 hu p28)
   let p30:=fun hu=>k92 p29 hu
   let p31:=fun hu=>k331 hu p30 p9
   let p32:=fun hu=>k269 hu p22
   let p33:=fun hu=>k246 p27 hu
   let p34:=nn (fun hu=>k51 hu p32 p33)
   let p35:=fun hu=>k94 p34 hu
   let p36:=nn (fun hu=>k74 p35 hu p7)
   let p37:=fun hu=>k108 hu p36
   let p38:=fun hu=>k160 hu p34
   let p39:=nn (fun hu=>k40 p38 p30 hu)
   let p40:=fun hu=>k141 p39 hu
   k47 p31 p37 p40
  have k383:c 44 = 0 → c 47 ≠ 1 → c 19 ≠ 0 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a3)
   let p2:=fun hu=>k300 hu p1
   let p3:=fun hu=>k236 a0 hu
   let p4:=nn (fun hu=>k68 p3 a1 hu)
   let p5:=fun hu=>k191 hu p4
   k26 a2 p2 p5
  have k384:c 47 ≠ 1 → c 19 ≠ 0 → c 32 ≠ 1 → c 38 ≠ 0 → c 6 ≠ 2 → c 45 ≠ 2 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k383 hu a0 a1 a6
   let p2:=fun hu=>k365 hu p1 a0 a4
   let p3:=nn (fun hu=>k55 a3 p2 hu)
   let p4:=fun hu=>k260 hu p3
   let p5:=nn (fun hu=>k44 hu a2 p4)
   let p6:=fun hu=>k149 p5 hu
   let p7:=nn (fun hu=>k63 p6 hu a5)
   let p8:=fun hu=>k113 p7 hu
   let p9:=fun hu=>k163 hu p5
   let p10:=fun hu=>k90 p3 hu
   let p11:=nn (fun hu=>k62 p1 hu p10)
   let p12:=fun hu=>k156 hu p11
   let p13:=nn (fun hu=>k22 p9 p12 hu)
   let p14:=fun hu=>k120 p13 hu
   k73 p0 p8 p14
  have k385:c 47 = 1 → c 2 ≠ 1 → c 40 ≠ 2 → c 50 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k154 hu a5
   let p1:=fun hu=>k368 hu a1 a4 p0
   let p2:=fun hu=>k379 hu p1 a3
   let p3:=fun hu=>k212 hu a5
   let p4:=fun hu=>k380 hu p2 a3 p3 a6
   let p5:=fun hu=>k190 hu a0
   let p6:=fun hu=>k370 hu a1 p5 a3 a4 a5 a6
   let p7:=nn (fun hu=>k34 hu p4 p6)
   let p8:=fun hu=>k280 hu a0
   let p9:=nn (fun hu=>k58 hu p8 a2)
   k302 p7 p9
  have k386:c 6 ≠ 2 → c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k382 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k377 p0 hu a0 a1 a2 a3)
   let p2:=fun hu=>k3 p1 hu
   let p3:=fun hu=>k200 hu a2
   let p4:=fun hu=>k354 hu p2 p3
   let p5:=fun hu=>k359 hu a1 a2 a3
   let p6:=fun hu=>k295 hu a3
   let p7:=fun hu=>k385 hu p4 p0 p5 a1 a2 p6
   let p8:=fun hu=>k204 p1 hu
   let p9:=nn (fun hu=>k65 p8 hu p3)
   let p10:=fun hu=>k174 hu p9
   let p11:=fun hu=>k287 p1 hu
   let p12:=fun hu=>k183 hu a2
   let p13:=fun hu=>k257 hu a3
   let p14:=nn (fun hu=>k384 p7 hu p10 p11 a0 p12 p13)
   let p15:=fun hu=>k194 p14 hu
   let p16:=fun hu=>k154 hu a2
   let p17:=fun hu=>k368 hu p4 a1 p16
   let p18:=fun hu=>k379 hu p17 p5
   let p19:=fun hu=>k212 hu a2
   let p20:=fun hu=>k380 hu p18 p5 p19 p6
   let p21:=fun hu=>k27 p14 hu
   let p22:=fun hu=>k370 hu p4 p21 p5 a1 a2 p6
   k34 p15 p20 p22
  have k387:c 15 ≠ 2 → c 43 ≠ 0 → c 31 ≠ 2 → c 4 ≠ 1 → c 11 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k307 hu
   let p1:=nn (fun hu=>k381 hu a0 a1 a3 a4 a5 a2)
   let p2:=fun hu=>k208 hu p1
   let p3:=nn (fun hu=>k21 hu p2 a0)
   let p4:=fun hu=>k220 p3 hu
   let p5:=fun hu=>k330 hu a4 a0
   let p6:=nn (fun hu=>k35 p4 p5 hu)
   let p7:=fun hu=>k116 hu p6
   let p8:=nn (fun hu=>k10 p0 hu p7)
   let p9:=fun hu=>k92 p8 hu
   let p10:=fun hu=>k331 hu p9 a2
   let p11:=fun hu=>k269 hu p1
   let p12:=fun hu=>k246 p6 hu
   let p13:=nn (fun hu=>k51 hu p11 p12)
   let p14:=fun hu=>k94 p13 hu
   let p15:=nn (fun hu=>k74 p14 hu a5)
   let p16:=fun hu=>k108 hu p15
   let p17:=fun hu=>k160 hu p13
   let p18:=nn (fun hu=>k40 p17 p9 hu)
   let p19:=fun hu=>k141 p18 hu
   k47 p10 p16 p19
  have k388:c 47 = 0 → c 23 ≠ 1 → c 4 ≠ 1 → c 40 ≠ 1 → c 47 ≠ 2 → c 50 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k279 hu a0
   let p1:=nn (fun hu=>k58 p0 a3 hu)
   let p2:=fun hu=>k304 hu p1
   let p3:=nn (fun hu=>k34 hu a1 p2)
   let p4:=fun hu=>k104 hu p3
   let p5:=fun hu=>k189 hu a0
   let p6:=fun hu=>k351 hu p5 a3 a4
   let p7:=nn (fun hu=>k17 p4 p6 hu)
   let p8:=fun hu=>k224 p3 hu
   let p9:=nn (fun hu=>k387 hu p8 a6 a2 p6 a5)
   k253 p7 p9
  have k389:c 41 ≠ 0 → c 52 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k322 hu
   let p1:=nn (fun hu=>k386 hu a0 a1 a2)
   let p2:=fun hu=>k188 p1 hu
   let p3:=nn (fun hu=>k14 p0 hu p2)
   let p4:=fun hu=>k277 hu p3
   let p5:=fun hu=>k200 hu a1
   let p6:=fun hu=>k354 hu p4 p5
   let p7:=fun hu=>k154 hu a1
   let p8:=fun hu=>k368 hu p6 a0 p7
   let p9:=fun hu=>k359 hu a0 a1 a2
   let p10:=fun hu=>k379 hu p8 p9
   let p11:=fun hu=>k212 hu a1
   let p12:=fun hu=>k295 hu a2
   let p13:=fun hu=>k380 hu p10 p9 p11 p12
   let p14:=fun hu=>k323 hu
   let p15:=fun hu=>k101 p1 hu
   let p16:=nn (fun hu=>k37 p14 hu p15)
   let p17:=fun hu=>k135 p16 hu
   let p18:=fun hu=>k231 p1 hu
   let p19:=fun hu=>k388 hu p13 p10 p17 p18 p9 p11
   let p20:=nn (fun hu=>k68 p19 hu p18)
   let p21:=fun hu=>k190 hu p20
   let p22:=fun hu=>k370 hu p6 p21 p9 a0 a1 p12
   let p23:=nn (fun hu=>k34 hu p13 p22)
   let p24:=fun hu=>k104 hu p23
   let p25:=fun hu=>k194 hu p23
   let p26:=fun hu=>k351 hu p25 p17 p18
   let p27:=nn (fun hu=>k17 p24 p26 hu)
   let p28:=fun hu=>k224 p23 hu
   let p29:=nn (fun hu=>k387 hu p28 p11 p10 p26 p9)
   k253 p27 p29
  have k390:c 6 = 2 → c 47 ≠ 1 → c 23 ≠ 1 → c 4 ≠ 1 → c 50 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=nn (fun hu=>k68 hu a1 p0)
   let p2:=fun hu=>k323 hu
   let p3:=fun hu=>k101 a0 hu
   let p4:=nn (fun hu=>k37 p2 hu p3)
   let p5:=fun hu=>k135 p4 hu
   k388 p1 a2 a3 p5 p0 a4 a5
  have k391:c 37 = 2 → c 21 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k166 hu a0
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k250 hu a0
   let p4:=nn (fun hu=>k31 a1 hu p3)
   k239 p2 p4
  have k392:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k227 hu a0
   let p1:=fun hu=>k320 hu
   let p2:=nn (fun hu=>k7 p0 hu p1)
   let p3:=fun hu=>k282 a0 hu
   let p4:=fun hu=>k319 hu
   let p5:=nn (fun hu=>k76 p3 hu p4)
   k134 p2 p5
  have k393:c 21 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k392 hu
   let p1:=fun hu=>k391 hu a0
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k320 hu
   let p5:=nn (fun hu=>k7 hu p3 p4)
   let p6:=fun hu=>k283 p2 hu
   let p7:=fun hu=>k319 hu
   let p8:=nn (fun hu=>k76 hu p6 p7)
   k133 p5 p8
  have k394:c 41 = 0 → False :=fun a0=>
   let p0:=fun hu=>k186 hu a0
   k393 p0
  have k395:c 31 = 1 → c 19 ≠ 0 → c 38 ≠ 0 → c 47 ≠ 1 → c 6 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=fun hu=>k394 hu
   let p2:=fun hu=>k389 p1 hu a5
   let p3:=nn (fun hu=>k77 hu p0 p2)
   let p4:=fun hu=>k181 hu p3
   let p5:=fun hu=>k309 hu
   let p6:=fun hu=>k137 a0 hu
   let p7:=nn (fun hu=>k72 p5 p6 hu)
   let p8:=fun hu=>k185 hu p7
   let p9:=fun hu=>k257 hu a5
   let p10:=nn (fun hu=>k384 a3 a1 hu a2 a4 p8 p9)
   let p11:=fun hu=>k150 p10 hu
   k63 p4 p11 p8
  have k396:c 17 = 2 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=nn (fun hu=>k56 hu a2 p0)
   let p2:=fun hu=>k265 p1 hu
   let p3:=fun hu=>k126 a0 hu
   let p4:=nn (fun hu=>k47 a1 hu p3)
   let p5:=fun hu=>k108 p4 hu
   k74 p2 p5 a3
  have k397:c 19 ≠ 0 → c 38 ≠ 0 → c 40 ≠ 2 → c 47 ≠ 1 → c 6 ≠ 2 → c 23 ≠ 1 → c 31 ≠ 2 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k324 hu
   let p1:=fun hu=>k395 hu a0 a1 a3 a4 a8
   let p2:=nn (fun hu=>k43 hu p1 a6)
   let p3:=fun hu=>k210 p2 hu
   let p4:=fun hu=>k394 hu
   let p5:=fun hu=>k389 p4 hu a8
   let p6:=nn (fun hu=>k77 p3 hu p5)
   let p7:=fun hu=>k153 hu p6
   let p8:=fun hu=>k213 p2 hu
   let p9:=fun hu=>k295 hu a8
   let p10:=fun hu=>k363 hu a0 a5 a2 a7 p9
   let p11:=fun hu=>k396 hu p8 p10 a7
   let p12:=nn (fun hu=>k23 hu p7 p11)
   let p13:=fun hu=>k271 hu p12
   let p14:=fun hu=>k364 hu p10 p4 p11
   let p15:=nn (fun hu=>k5 p13 p14 hu)
   let p16:=fun hu=>k293 p15 hu
   let p17:=nn (fun hu=>k50 p0 hu p16)
   let p18:=fun hu=>k122 hu p17
   let p19:=fun hu=>k257 hu a8
   let p20:=fun hu=>k383 hu a3 a0 p19
   let p21:=fun hu=>k365 hu p20 a3 a4
   let p22:=fun hu=>k199 hu p6
   let p23:=fun hu=>k83 p15 hu
   let p24:=nn (fun hu=>k65 hu p22 p23)
   let p25:=fun hu=>k204 hu p24
   k362 p18 p21 p25 a4
  have k398:c 43 = 0 → c 31 ≠ 2 → c 4 ≠ 1 → c 50 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k312 hu
   let p2:=nn (fun hu=>k352 a0 hu a4)
   let p3:=fun hu=>k131 p2 hu
   let p4:=nn (fun hu=>k20 p1 p3 hu)
   let p5:=fun hu=>k112 hu p4
   let p6:=nn (fun hu=>k8 hu a2 p5)
   let p7:=fun hu=>k145 p2 hu
   let p8:=nn (fun hu=>k372 p6 p7 hu a3 a1)
   let p9:=fun hu=>k252 p8 hu
   let p10:=fun hu=>k241 p6 hu
   let p11:=nn (fun hu=>k52 p10 p7 hu)
   let p12:=fun hu=>k209 hu p11
   k21 p0 p9 p12
  have k399:c 31 = 0 → c 2 ≠ 2 → c 39 ≠ 1 → c 50 ≠ 2 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k213 a0 hu
   let p2:=fun hu=>k396 hu p1 a2 a3
   let p3:=fun hu=>k364 hu a2 p0 p2
   let p4:=nn (fun hu=>k5 hu p3 a1)
   let p5:=fun hu=>k210 a0 hu
   let p6:=nn (fun hu=>k77 p5 hu a4)
   let p7:=fun hu=>k153 hu p6
   let p8:=nn (fun hu=>k23 hu p7 p2)
   k271 p4 p8
  have k400:c 19 ≠ 0 → c 40 ≠ 2 → c 47 ≠ 1 → c 6 ≠ 2 → c 23 ≠ 1 → c 31 ≠ 2 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k397 a0 hu a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k258 hu p0
   let p2:=fun hu=>k324 hu
   let p3:=nn (fun hu=>k329 p0 hu a3)
   let p4:=fun hu=>k122 p3 hu
   let p5:=nn (fun hu=>k50 p2 p4 hu)
   let p6:=fun hu=>k293 hu p5
   let p7:=fun hu=>k295 hu a7
   let p8:=fun hu=>k363 hu a0 a4 a1 a6 p7
   let p9:=fun hu=>k394 hu
   let p10:=fun hu=>k389 p9 hu a7
   let p11:=fun hu=>k399 hu p6 p8 a6 p10
   let p12:=nn (fun hu=>k43 p11 hu a5)
   let p13:=fun hu=>k211 p12 hu
   let p14:=nn (fun hu=>k77 hu p13 p10)
   let p15:=fun hu=>k181 hu p14
   let p16:=fun hu=>k309 hu
   let p17:=fun hu=>k137 p12 hu
   let p18:=nn (fun hu=>k72 p16 p17 hu)
   let p19:=fun hu=>k185 hu p18
   let p20:=nn (fun hu=>k63 p15 hu p19)
   let p21:=fun hu=>k150 hu p20
   let p22:=fun hu=>k198 hu p14
   let p23:=fun hu=>k205 p3 hu
   let p24:=nn (fun hu=>k65 p22 p23 hu)
   let p25:=fun hu=>k175 hu p24
   k44 p1 p21 p25
  have k401:c 19 = 0 → c 43 ≠ 0 → c 23 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k216 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a3)
   let p2:=fun hu=>k248 p1 hu
   let p3:=fun hu=>k194 a0 hu
   let p4:=nn (fun hu=>k34 p3 a2 hu)
   let p5:=fun hu=>k226 p4 hu
   k61 a1 p2 p5
  have k402:c 40 ≠ 2 → c 6 ≠ 2 → c 19 ≠ 0 → c 53 = 2 → c 23 ≠ 1 → c 31 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k400 a2 a0 hu a1 a4 a5 a6 a3)
   let p1:=fun hu=>k280 hu p0
   let p2:=fun hu=>k71 p0 hu
   let p3:=fun hu=>k351 hu a2 p1 p2
   let p4:=fun hu=>k360 hu a4 a0
   let p5:=nn (fun hu=>k17 hu p3 p4)
   let p6:=fun hu=>k104 p5 hu
   let p7:=fun hu=>k190 hu p0
   let p8:=nn (fun hu=>k26 a2 p7 hu)
   let p9:=fun hu=>k196 p8 hu
   k34 p6 a4 p9
  have k403:c 40 = 2 → c 19 ≠ 0 → c 43 ≠ 0 → c 23 ≠ 1 → c 31 ≠ 2 → c 4 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k304 hu a0
   let p1:=nn (fun hu=>k34 hu a3 p0)
   let p2:=fun hu=>k104 hu p1
   let p3:=fun hu=>k59 hu a0
   let p4:=fun hu=>k281 a0 hu
   let p5:=fun hu=>k351 hu a1 p3 p4
   let p6:=nn (fun hu=>k387 hu a2 a4 a5 p5 a6)
   let p7:=fun hu=>k253 hu p6
   k17 p2 p5 p7
  have k404:c 31 ≠ 2 → c 4 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k295 hu a3
   let p1:=fun hu=>k398 hu a0 a1 a2 p0
   let p2:=fun hu=>k380 hu a1 a2 a0 p0
   let p3:=fun hu=>k401 hu p1 p2 p0
   let p4:=fun hu=>k323 hu
   let p5:=fun hu=>k403 hu p3 p1 p2 a0 a1 a2
   let p6:=nn (fun hu=>k402 p5 hu p3 a3 p2 a0 a2)
   let p7:=fun hu=>k101 p6 hu
   let p8:=nn (fun hu=>k37 p4 hu p7)
   let p9:=fun hu=>k135 p8 hu
   let p10:=fun hu=>k231 p6 hu
   let p11:=fun hu=>k351 hu p3 p9 p10
   let p12:=fun hu=>k360 hu p2 p5
   let p13:=nn (fun hu=>k17 hu p11 p12)
   let p14:=fun hu=>k104 p13 hu
   let p15:=nn (fun hu=>k390 p6 hu p2 a1 a2 a0)
   let p16:=fun hu=>k190 hu p15
   let p17:=nn (fun hu=>k26 p3 p16 hu)
   let p18:=fun hu=>k196 p17 hu
   k34 p14 p2 p18
  have k405:c 52 = 0 → c 16 ≠ 2 → c 0 ≠ 1 → c 38 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k181 hu a0
   let p2:=nn (fun hu=>k63 p1 a4 hu)
   let p3:=fun hu=>k114 p2 hu
   let p4:=nn (fun hu=>k73 p0 hu p3)
   let p5:=fun hu=>k119 hu p4
   let p6:=nn (fun hu=>k22 hu p5 a1)
   let p7:=fun hu=>k163 p6 hu
   let p8:=fun hu=>k151 hu p2
   let p9:=nn (fun hu=>k44 p7 hu p8)
   let p10:=fun hu=>k259 p9 hu
   let p11:=nn (fun hu=>k55 hu p10 a3)
   let p12:=fun hu=>k287 hu p11
   let p13:=fun hu=>k198 hu a0
   let p14:=fun hu=>k174 p9 hu
   let p15:=nn (fun hu=>k65 p13 p14 hu)
   let p16:=fun hu=>k206 hu p15
   k2 p12 a2 p16
  have k406:c 46 ≠ 2 → c 2 ≠ 2 → c 46 ≠ 1 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k65 hu a2 a0)
   let p1:=fun hu=>k81 hu p0
   let p2:=fun hu=>k354 hu a3 a0
   k5 p1 p2 a1
  have k407:c 6 = 2 → c 40 ≠ 2 → c 23 ≠ 1 → c 4 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k322 hu
   let p2:=fun hu=>k188 a0 hu
   let p3:=nn (fun hu=>k14 p1 hu p2)
   let p4:=fun hu=>k277 hu p3
   let p5:=fun hu=>k312 hu
   let p6:=fun hu=>k323 hu
   let p7:=fun hu=>k101 a0 hu
   let p8:=nn (fun hu=>k37 p6 hu p7)
   let p9:=fun hu=>k135 p8 hu
   let p10:=nn (fun hu=>k58 hu p9 a1)
   let p11:=fun hu=>k279 p10 hu
   let p12:=fun hu=>k231 a0 hu
   let p13:=nn (fun hu=>k68 p11 hu p12)
   let p14:=fun hu=>k190 hu p13
   let p15:=fun hu=>k302 hu p10
   let p16:=nn (fun hu=>k34 p15 a2 hu)
   let p17:=fun hu=>k196 hu p16
   let p18:=nn (fun hu=>k26 hu p14 p17)
   let p19:=fun hu=>k295 hu a5
   let p20:=nn (fun hu=>k401 p18 hu a2 p19)
   let p21:=nn (fun hu=>k352 p20 hu p19)
   let p22:=fun hu=>k131 p21 hu
   let p23:=nn (fun hu=>k20 p5 p22 hu)
   let p24:=fun hu=>k112 hu p23
   let p25:=nn (fun hu=>k8 hu a3 p24)
   let p26:=fun hu=>k167 p25 hu
   let p27:=nn (fun hu=>k74 p26 hu a4)
   let p28:=fun hu=>k108 hu p27
   let p29:=nn (fun hu=>k404 hu a3 a4 a5)
   let p30:=fun hu=>k215 p29 hu
   let p31:=nn (fun hu=>k47 hu p28 p30)
   let p32:=fun hu=>k124 hu p31
   let p33:=fun hu=>k313 hu
   let p34:=fun hu=>k299 p18 hu
   let p35:=fun hu=>k257 hu a5
   let p36:=nn (fun hu=>k32 p34 hu p35)
   let p37:=fun hu=>k147 hu p36
   let p38:=nn (fun hu=>k4 p33 p37 hu)
   let p39:=fun hu=>k264 p38 hu
   let p40:=fun hu=>k99 a0 hu
   let p41:=fun hu=>k309 hu
   let p42:=fun hu=>k138 p29 hu
   let p43:=nn (fun hu=>k72 p41 hu p42)
   let p44:=fun hu=>k184 hu p43
   let p45:=fun hu=>k405 hu p39 p4 p40 p44
   let p46:=fun hu=>k212 p29 hu
   let p47:=nn (fun hu=>k77 p45 hu p46)
   let p48:=fun hu=>k153 hu p47
   let p49:=nn (fun hu=>k23 p32 p48 hu)
   let p50:=fun hu=>k273 hu p49
   let p51:=fun hu=>k199 hu p47
   let p52:=nn (fun hu=>k406 hu p50 p51 p4)
   let p53:=fun hu=>k206 hu p52
   let p54:=nn (fun hu=>k2 hu p4 p53)
   let p55:=fun hu=>k287 p54 hu
   let p56:=nn (fun hu=>k55 p55 hu p40)
   let p57:=fun hu=>k259 hu p56
   let p58:=fun hu=>k175 hu p52
   let p59:=nn (fun hu=>k44 hu p57 p58)
   let p60:=fun hu=>k163 hu p59
   let p61:=nn (fun hu=>k22 p60 hu p39)
   let p62:=fun hu=>k119 p61 hu
   let p63:=fun hu=>k149 p59 hu
   let p64:=nn (fun hu=>k63 p63 p44 hu)
   let p65:=fun hu=>k114 p64 hu
   k73 p0 p62 p65
  have k408:c 16 = 2 → c 17 = 2 → c 47 ≠ 0 → c 40 ≠ 2 → c 23 ≠ 1 → c 29 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k307 hu
   let p1:=fun hu=>k313 hu
   let p2:=fun hu=>k264 hu a0
   let p3:=nn (fun hu=>k4 p1 hu p2)
   let p4:=fun hu=>k147 p3 hu
   let p5:=fun hu=>k257 hu a7
   let p6:=nn (fun hu=>k32 hu p4 p5)
   let p7:=fun hu=>k299 hu p6
   let p8:=fun hu=>k295 hu a7
   let p9:=fun hu=>k363 hu p7 a4 a3 a6 p8
   let p10:=nn (fun hu=>k396 a1 hu p9 a6)
   let p11:=fun hu=>k139 hu p10
   let p12:=nn (fun hu=>k40 p11 a5 hu)
   let p13:=fun hu=>k93 hu p12
   let p14:=nn (fun hu=>k10 p0 hu p13)
   let p15:=fun hu=>k115 p14 hu
   let p16:=fun hu=>k360 hu a4 a3
   let p17:=fun hu=>k342 hu p15 p16
   let p18:=fun hu=>k127 p6 hu
   let p19:=fun hu=>k157 a0 hu
   let p20:=nn (fun hu=>k62 p18 hu p19)
   let p21:=fun hu=>k237 p20 hu
   let p22:=nn (fun hu=>k68 a2 p21 hu)
   let p23:=fun hu=>k191 hu p22
   let p24:=nn (fun hu=>k26 p7 hu p23)
   let p25:=fun hu=>k217 hu p24
   let p26:=nn (fun hu=>k13 hu p25 p8)
   let p27:=fun hu=>k247 p26 hu
   let p28:=fun hu=>k337 hu p27 a4 a3
   let p29:=fun hu=>k107 p10 hu
   let p30:=nn (fun hu=>k74 p29 hu a6)
   let p31:=fun hu=>k95 hu p30
   let p32:=fun hu=>k162 p12 hu
   let p33:=nn (fun hu=>k51 hu p31 p32)
   let p34:=nn (fun hu=>k345 p33 hu a5)
   let p35:=fun hu=>k222 hu p34
   k21 p17 p28 p35
  have k409:c 44 = 1 → c 17 = 2 → c 47 ≠ 0 → c 40 ≠ 2 → c 23 ≠ 1 → c 29 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k307 hu
   let p1:=fun hu=>k128 hu a0
   let p2:=fun hu=>k257 hu a7
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k299 hu p3
   let p5:=fun hu=>k295 hu a7
   let p6:=fun hu=>k363 hu p4 a4 a3 a6 p5
   let p7:=nn (fun hu=>k396 a1 hu p6 a6)
   let p8:=fun hu=>k139 hu p7
   let p9:=nn (fun hu=>k40 p8 a5 hu)
   let p10:=fun hu=>k93 hu p9
   let p11:=nn (fun hu=>k10 p0 hu p10)
   let p12:=fun hu=>k115 p11 hu
   let p13:=fun hu=>k360 hu a4 a3
   let p14:=fun hu=>k342 hu p12 p13
   let p15:=fun hu=>k237 a0 hu
   let p16:=nn (fun hu=>k68 a2 p15 hu)
   let p17:=fun hu=>k191 hu p16
   let p18:=nn (fun hu=>k26 p4 hu p17)
   let p19:=fun hu=>k217 hu p18
   let p20:=nn (fun hu=>k13 hu p19 p5)
   let p21:=fun hu=>k247 p20 hu
   let p22:=fun hu=>k337 hu p21 a4 a3
   let p23:=nn (fun hu=>k21 p14 p22 hu)
   let p24:=fun hu=>k107 p7 hu
   let p25:=nn (fun hu=>k74 p24 hu a6)
   let p26:=fun hu=>k95 hu p25
   let p27:=fun hu=>k162 p9 hu
   let p28:=nn (fun hu=>k51 hu p26 p27)
   let p29:=nn (fun hu=>k345 p28 hu a5)
   k222 p23 p29
  have k410:c 19 ≠ 0 → c 17 = 2 → c 40 ≠ 2 → c 23 ≠ 1 → c 29 ≠ 1 → c 50 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k307 hu
   let p1:=fun hu=>k363 hu a0 a3 a2 a5 a6
   let p2:=nn (fun hu=>k396 a1 hu p1 a5)
   let p3:=fun hu=>k139 hu p2
   let p4:=nn (fun hu=>k40 p3 a4 hu)
   let p5:=fun hu=>k93 hu p4
   let p6:=nn (fun hu=>k10 p0 hu p5)
   let p7:=fun hu=>k115 p6 hu
   let p8:=fun hu=>k360 hu a3 a2
   let p9:=fun hu=>k342 hu p7 p8
   let p10:=fun hu=>k107 p2 hu
   let p11:=nn (fun hu=>k74 p10 hu a5)
   let p12:=fun hu=>k95 hu p11
   let p13:=fun hu=>k162 p4 hu
   let p14:=nn (fun hu=>k51 hu p12 p13)
   let p15:=nn (fun hu=>k345 p14 hu a4)
   let p16:=fun hu=>k222 hu p15
   let p17:=nn (fun hu=>k21 p9 hu p16)
   let p18:=fun hu=>k208 p17 hu
   let p19:=nn (fun hu=>k347 p18 p9 a3 a0 a2 hu a6)
   let p20:=fun hu=>k268 p14 hu
   let p21:=nn (fun hu=>k52 p20 p18 hu)
   k243 p19 p21
  have k411:c 16 = 1 → c 32 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=nn (fun hu=>k44 hu p0 a1)
   let p2:=fun hu=>k149 p1 hu
   let p3:=fun hu=>k311 hu
   let p4:=fun hu=>k119 a0 hu
   let p5:=nn (fun hu=>k73 p3 p4 hu)
   let p6:=fun hu=>k114 hu p5
   k63 p2 a2 p6
  have k412:c 17 = 2 → c 47 ≠ 0 → c 16 ≠ 1 → c 32 ≠ 2 → c 6 ≠ 2 → c 40 ≠ 2 → c 23 ≠ 1 → c 29 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k408 hu a0 a1 a5 a6 a7 a8 a9
   let p1:=nn (fun hu=>k22 hu a2 p0)
   let p2:=fun hu=>k155 p1 hu
   let p3:=fun hu=>k409 hu a0 a1 a5 a6 a7 a8 a9
   let p4:=nn (fun hu=>k62 p2 p3 hu)
   let p5:=fun hu=>k163 p1 hu
   let p6:=nn (fun hu=>k44 p5 hu a3)
   let p7:=fun hu=>k259 p6 hu
   k376 p4 p7 a1 a4
  have k413:c 17 ≠ 2 → c 2 ≠ 2 → c 17 ≠ 1 → c 33 ≠ 2 → c 4 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k23 hu a2 a0)
   let p1:=fun hu=>k124 p0 hu
   let p2:=nn (fun hu=>k47 p1 hu a3)
   let p3:=fun hu=>k108 p2 hu
   let p4:=nn (fun hu=>k74 hu p3 a5)
   let p5:=fun hu=>k167 hu p4
   let p6:=nn (fun hu=>k8 p5 a4 hu)
   let p7:=fun hu=>k308 hu
   let p8:=fun hu=>k271 hu p0
   let p9:=nn (fun hu=>k5 p8 hu a1)
   let p10:=fun hu=>k394 hu
   let p11:=nn (fun hu=>k364 p9 hu p10 a0)
   let p12:=fun hu=>k171 hu p11
   let p13:=nn (fun hu=>k42 p7 p12 hu)
   k298 p6 p13
  have k414:c 46 = 2 → c 17 ≠ 1 → c 40 ≠ 2 → c 23 ≠ 1 → c 4 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k83 hu a0
   let p1:=nn (fun hu=>k404 hu a4 a5 a6)
   let p2:=fun hu=>k215 p1 hu
   let p3:=nn (fun hu=>k413 hu p0 a1 p2 a4 a5)
   let p4:=fun hu=>k314 hu
   let p5:=fun hu=>k291 hu p1
   let p6:=nn (fun hu=>k19 p4 hu p5)
   let p7:=fun hu=>k261 p6 hu
   let p8:=fun hu=>k295 hu a6
   let p9:=nn (fun hu=>k410 hu p3 a2 a3 p7 a5 p8)
   let p10:=fun hu=>k175 hu a0
   let p11:=fun hu=>k309 hu
   let p12:=fun hu=>k138 p1 hu
   let p13:=nn (fun hu=>k72 p11 hu p12)
   let p14:=fun hu=>k184 hu p13
   let p15:=fun hu=>k411 hu p10 p14
   let p16:=fun hu=>k407 hu a2 a3 a4 a5 a6
   let p17:=nn (fun hu=>k412 p3 hu p15 p10 p16 a2 a3 p7 a5 a6)
   k189 p9 p17
  have k415:c 0 ≠ 1 → c 52 = 1 → c 40 ≠ 2 → c 23 ≠ 1 → c 4 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k312 hu
   let p1:=fun hu=>k153 hu a1
   let p2:=fun hu=>k414 hu p1 a2 a3 a4 a5 a6
   let p3:=fun hu=>k199 hu a1
   let p4:=nn (fun hu=>k406 p2 hu p3 a0)
   let p5:=fun hu=>k273 p4 hu
   let p6:=nn (fun hu=>k23 hu p1 p5)
   let p7:=fun hu=>k124 p6 hu
   let p8:=nn (fun hu=>k404 hu a4 a5 a6)
   let p9:=fun hu=>k215 p8 hu
   let p10:=nn (fun hu=>k47 p7 hu p9)
   let p11:=fun hu=>k108 p10 hu
   let p12:=nn (fun hu=>k74 hu p11 a5)
   let p13:=fun hu=>k167 hu p12
   let p14:=nn (fun hu=>k8 p13 a4 hu)
   let p15:=fun hu=>k112 p14 hu
   let p16:=nn (fun hu=>k20 p0 hu p15)
   let p17:=fun hu=>k131 hu p16
   let p18:=fun hu=>k295 hu a6
   let p19:=fun hu=>k352 hu p17 p18
   let p20:=fun hu=>k401 hu p19 a3 p18
   let p21:=nn (fun hu=>k65 hu p3 p2)
   let p22:=fun hu=>k204 hu p21
   let p23:=fun hu=>k407 hu a2 a3 a4 a5 a6
   let p24:=nn (fun hu=>k362 a0 hu p22 p23)
   let p25:=fun hu=>k259 hu p24
   let p26:=fun hu=>k329 hu a0 p23
   let p27:=fun hu=>k173 hu p21
   let p28:=nn (fun hu=>k44 p27 p25 hu)
   let p29:=fun hu=>k151 p28 hu
   let p30:=fun hu=>k257 hu a6
   let p31:=nn (fun hu=>k384 hu p20 p25 p26 p23 p29 p30)
   let p32:=fun hu=>k280 hu p31
   let p33:=fun hu=>k71 p31 hu
   let p34:=fun hu=>k351 hu p20 p32 p33
   let p35:=fun hu=>k360 hu a3 a2
   let p36:=nn (fun hu=>k17 hu p34 p35)
   let p37:=fun hu=>k104 p36 hu
   let p38:=fun hu=>k190 hu p31
   let p39:=nn (fun hu=>k26 p20 p38 hu)
   let p40:=fun hu=>k196 p39 hu
   k34 p37 a3 p40
  have k416:c 52 = 1 → c 40 ≠ 2 → c 23 ≠ 1 → c 4 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k199 hu a0
   let p1:=fun hu=>k153 hu a0
   let p2:=fun hu=>k414 hu p1 a1 a2 a3 a4 a5
   let p3:=nn (fun hu=>k65 hu p0 p2)
   let p4:=fun hu=>k173 hu p3
   let p5:=nn (fun hu=>k415 hu a0 a1 a2 a3 a4 a5)
   let p6:=fun hu=>k288 p5 hu
   let p7:=fun hu=>k257 hu a5
   let p8:=fun hu=>k375 hu p4 p6 p7
   let p9:=fun hu=>k324 hu
   let p10:=fun hu=>k122 p5 hu
   let p11:=nn (fun hu=>k50 p9 p10 hu)
   let p12:=fun hu=>k293 hu p11
   let p13:=nn (fun hu=>k404 hu a3 a4 a5)
   let p14:=fun hu=>k215 p13 hu
   let p15:=nn (fun hu=>k413 hu p12 p1 p14 a3 a4)
   let p16:=fun hu=>k314 hu
   let p17:=fun hu=>k291 hu p13
   let p18:=nn (fun hu=>k19 p16 hu p17)
   let p19:=fun hu=>k261 p18 hu
   let p20:=fun hu=>k295 hu a5
   let p21:=nn (fun hu=>k410 hu p15 a1 a2 p19 a4 p20)
   let p22:=fun hu=>k189 p21 hu
   let p23:=fun hu=>k409 hu p15 p22 a1 a2 p19 a4 a5
   let p24:=fun hu=>k407 hu a1 a2 a3 a4 a5
   let p25:=fun hu=>k376 hu p6 p22 p24
   k62 p8 p23 p25
  have k417:c 19 ≠ 0 → c 17 ≠ 0 → c 40 ≠ 2 → c 23 ≠ 1 → c 31 = 2 → c 50 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k307 hu
   let p1:=fun hu=>k314 hu
   let p2:=fun hu=>k291 hu a4
   let p3:=nn (fun hu=>k19 p1 hu p2)
   let p4:=fun hu=>k261 p3 hu
   let p5:=fun hu=>k410 a0 hu a2 a3 p4 a5 a6
   let p6:=nn (fun hu=>k23 a1 hu p5)
   let p7:=fun hu=>k125 p6 hu
   let p8:=fun hu=>k215 a4 hu
   let p9:=nn (fun hu=>k47 hu p7 p8)
   let p10:=fun hu=>k139 hu p9
   let p11:=nn (fun hu=>k40 p10 p4 hu)
   let p12:=fun hu=>k93 hu p11
   let p13:=nn (fun hu=>k10 p0 hu p12)
   let p14:=fun hu=>k115 p13 hu
   let p15:=fun hu=>k360 hu a3 a2
   let p16:=fun hu=>k342 hu p14 p15
   let p17:=fun hu=>k107 p9 hu
   let p18:=nn (fun hu=>k74 p17 hu a5)
   let p19:=fun hu=>k95 hu p18
   let p20:=fun hu=>k162 p11 hu
   let p21:=nn (fun hu=>k51 hu p19 p20)
   let p22:=nn (fun hu=>k345 p21 hu p4)
   let p23:=fun hu=>k222 hu p22
   let p24:=nn (fun hu=>k21 p16 hu p23)
   let p25:=fun hu=>k208 p24 hu
   let p26:=nn (fun hu=>k347 p25 p16 a3 a0 a2 hu a6)
   let p27:=fun hu=>k268 p21 hu
   let p28:=nn (fun hu=>k52 p27 p25 hu)
   k243 p26 p28
  have k418:c 40 ≠ 2 → c 23 ≠ 1 → c 4 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k416 hu a0 a1 a2 a3 a4
   let p1:=nn (fun hu=>k404 hu a2 a3 a4)
   let p2:=fun hu=>k212 p1 hu
   let p3:=nn (fun hu=>k77 hu p0 p2)
   let p4:=fun hu=>k181 hu p3
   let p5:=fun hu=>k309 hu
   let p6:=fun hu=>k138 p1 hu
   let p7:=nn (fun hu=>k72 p5 hu p6)
   let p8:=fun hu=>k184 hu p7
   let p9:=nn (fun hu=>k63 p4 p8 hu)
   let p10:=fun hu=>k151 hu p9
   let p11:=fun hu=>k411 hu p10 p8
   let p12:=fun hu=>k313 hu
   let p13:=fun hu=>k152 hu p3
   let p14:=fun hu=>k295 hu a4
   let p15:=nn (fun hu=>k417 hu p13 a0 a1 p1 a3 p14)
   let p16:=fun hu=>k299 p15 hu
   let p17:=fun hu=>k257 hu a4
   let p18:=nn (fun hu=>k32 p16 hu p17)
   let p19:=fun hu=>k147 hu p18
   let p20:=nn (fun hu=>k4 p12 p19 hu)
   let p21:=fun hu=>k264 p20 hu
   let p22:=nn (fun hu=>k22 hu p11 p21)
   let p23:=fun hu=>k155 p22 hu
   let p24:=fun hu=>k128 p18 hu
   let p25:=nn (fun hu=>k62 p23 p24 hu)
   let p26:=fun hu=>k163 p22 hu
   let p27:=nn (fun hu=>k44 p26 hu p10)
   let p28:=fun hu=>k259 p27 hu
   let p29:=fun hu=>k189 p15 hu
   let p30:=fun hu=>k407 hu a0 a1 a2 a3 a4
   k376 p25 p28 p29 p30
  have k419:c 52 = 0 → c 22 = 1 → c 6 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k181 hu a0
   let p1:=nn (fun hu=>k63 p0 a3 hu)
   let p2:=fun hu=>k151 hu p1
   let p3:=fun hu=>k411 hu p2 a3
   let p4:=fun hu=>k313 hu
   let p5:=fun hu=>k147 hu a1
   let p6:=nn (fun hu=>k4 p4 p5 hu)
   let p7:=fun hu=>k264 p6 hu
   let p8:=nn (fun hu=>k22 hu p3 p7)
   let p9:=fun hu=>k163 p8 hu
   let p10:=nn (fun hu=>k44 p9 hu p2)
   let p11:=fun hu=>k259 p10 hu
   let p12:=fun hu=>k155 p8 hu
   let p13:=fun hu=>k128 a1 hu
   let p14:=nn (fun hu=>k62 p12 p13 hu)
   let p15:=fun hu=>k90 hu p14
   let p16:=nn (fun hu=>k55 hu p11 p15)
   let p17:=fun hu=>k97 hu p16
   let p18:=nn (fun hu=>k11 p17 a2 hu)
   let p19:=fun hu=>k322 hu
   let p20:=nn (fun hu=>k405 a0 p7 hu p15 a3)
   let p21:=fun hu=>k277 p20 hu
   let p22:=nn (fun hu=>k14 p19 p21 hu)
   k188 p18 p22
  have k420:c 6 = 2 → c 2 ≠ 2 → c 46 ≠ 1 → c 16 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k188 a0 hu
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k277 hu p2
   let p4:=nn (fun hu=>k406 hu a1 a2 p3)
   let p5:=fun hu=>k175 hu p4
   let p6:=fun hu=>k411 hu p5 a4
   let p7:=nn (fun hu=>k22 hu p6 a3)
   let p8:=fun hu=>k163 p7 hu
   let p9:=nn (fun hu=>k44 p8 hu p5)
   let p10:=fun hu=>k206 hu p4
   let p11:=nn (fun hu=>k2 hu p3 p10)
   let p12:=fun hu=>k287 p11 hu
   let p13:=fun hu=>k99 a0 hu
   let p14:=nn (fun hu=>k55 p12 hu p13)
   k259 p9 p14
  have k421:c 38 = 1 → c 32 ≠ 0 → c 2 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k259 hu a0
   let p1:=nn (fun hu=>k44 a1 p0 hu)
   let p2:=fun hu=>k288 hu a0
   let p3:=nn (fun hu=>k406 hu a2 a3 p2)
   k175 p1 p3
  have k422:c 32 ≠ 0 → c 47 ≠ 0 → c 6 ≠ 2 → c 2 ≠ 2 → c 46 ≠ 1 → c 44 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k421 hu a0 a3 a4
   let p1:=fun hu=>k375 hu a0 p0 a6
   let p2:=fun hu=>k376 hu p0 a1 a2
   k62 p1 a5 p2
  have k423:c 22 = 1 → c 17 ≠ 0 → c 6 ≠ 1 → c 45 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k419 hu a0 a2 a3
   let p1:=fun hu=>k394 hu
   let p2:=fun hu=>k389 p1 hu a4
   let p3:=nn (fun hu=>k77 p0 hu p2)
   let p4:=fun hu=>k153 hu p3
   let p5:=nn (fun hu=>k23 a1 p4 hu)
   let p6:=fun hu=>k273 hu p5
   let p7:=fun hu=>k199 hu p3
   let p8:=fun hu=>k313 hu
   let p9:=fun hu=>k147 hu a0
   let p10:=nn (fun hu=>k4 p8 p9 hu)
   let p11:=fun hu=>k264 p10 hu
   let p12:=fun hu=>k420 hu p6 p7 p11 a3
   let p13:=nn (fun hu=>k11 hu a2 p12)
   let p14:=fun hu=>k229 p13 hu
   let p15:=fun hu=>k128 a0 hu
   let p16:=fun hu=>k33 a0 hu
   let p17:=nn (fun hu=>k422 hu p14 p12 p6 p7 p15 p16)
   let p18:=fun hu=>k163 hu p17
   let p19:=fun hu=>k46 p17 hu
   let p20:=fun hu=>k411 hu p19 a3
   k22 p18 p20 p11
  have k424:c 32 = 0 → c 44 ≠ 0 → c 40 = 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 hu a0
   let p1:=fun hu=>k46 a0 hu
   let p2:=fun hu=>k411 hu p1 a3
   let p3:=nn (fun hu=>k22 p0 p2 hu)
   let p4:=fun hu=>k157 p3 hu
   let p5:=nn (fun hu=>k62 a1 hu p4)
   let p6:=fun hu=>k237 p5 hu
   let p7:=fun hu=>k281 a2 hu
   let p8:=nn (fun hu=>k68 hu p6 p7)
   let p9:=fun hu=>k229 hu p8
   let p10:=fun hu=>k323 hu
   let p11:=fun hu=>k136 hu a2
   let p12:=nn (fun hu=>k37 p10 hu p11)
   let p13:=fun hu=>k100 hu p12
   let p14:=fun hu=>k258 a0 hu
   let p15:=fun hu=>k89 hu p5
   let p16:=nn (fun hu=>k55 p14 p15 hu)
   let p17:=fun hu=>k99 hu p16
   k11 p9 p13 p17
  have k425:c 6 ≠ 2 → c 17 ≠ 0 → c 40 = 2 → c 45 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k323 hu
   let p1:=fun hu=>k136 hu a2
   let p2:=nn (fun hu=>k37 p0 hu p1)
   let p3:=fun hu=>k100 hu p2
   let p4:=fun hu=>k423 hu a1 p3 a3 a4
   let p5:=fun hu=>k257 hu a4
   let p6:=nn (fun hu=>k32 hu p4 p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k424 hu p7 a2 a3
   let p9:=nn (fun hu=>k11 hu p3 a0)
   let p10:=fun hu=>k229 p9 hu
   let p11:=fun hu=>k281 a2 hu
   let p12:=nn (fun hu=>k68 p10 hu p11)
   let p13:=fun hu=>k237 hu p12
   let p14:=nn (fun hu=>k62 p7 p13 hu)
   let p15:=nn (fun hu=>k376 p14 hu p10 a0)
   let p16:=fun hu=>k259 hu p15
   let p17:=nn (fun hu=>k44 p8 p16 hu)
   let p18:=fun hu=>k175 p17 hu
   let p19:=fun hu=>k157 hu p14
   let p20:=fun hu=>k288 hu p15
   let p21:=fun hu=>k90 hu p14
   let p22:=fun hu=>k405 hu p19 p20 p21 a3
   let p23:=fun hu=>k394 hu
   let p24:=fun hu=>k389 p23 hu a4
   let p25:=nn (fun hu=>k77 p22 hu p24)
   let p26:=fun hu=>k199 hu p25
   let p27:=nn (fun hu=>k406 p18 hu p26 p20)
   let p28:=fun hu=>k153 hu p25
   let p29:=nn (fun hu=>k23 a1 p28 hu)
   k273 p27 p29
  have k426:c 16 ≠ 2 → c 6 = 2 → c 17 ≠ 0 → c 45 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k188 a1 hu
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k277 hu p2
   let p4:=fun hu=>k99 a1 hu
   let p5:=fun hu=>k405 hu a0 p3 p4 a3
   let p6:=nn (fun hu=>k77 p5 hu a4)
   let p7:=fun hu=>k199 hu p6
   let p8:=nn (fun hu=>k420 a1 hu p7 a0 a3)
   let p9:=fun hu=>k153 hu p6
   let p10:=nn (fun hu=>k23 a2 p9 hu)
   k273 p8 p10
  have k427:c 17 ≠ 0 → c 40 = 2 → c 45 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k425 hu a0 a1 a2 a3)
   let p1:=fun hu=>k12 hu p0
   let p2:=fun hu=>k423 hu a0 p1 a2 a3
   let p3:=fun hu=>k257 hu a3
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k127 p4 hu
   let p6:=fun hu=>k394 hu
   let p7:=fun hu=>k389 p6 hu a3
   let p8:=nn (fun hu=>k426 hu p0 a0 a2 p7)
   let p9:=fun hu=>k157 p8 hu
   let p10:=nn (fun hu=>k62 p5 hu p9)
   let p11:=fun hu=>k89 hu p10
   let p12:=fun hu=>k99 p0 hu
   let p13:=nn (fun hu=>k55 hu p11 p12)
   let p14:=fun hu=>k287 hu p13
   let p15:=fun hu=>k322 hu
   let p16:=fun hu=>k188 p0 hu
   let p17:=nn (fun hu=>k14 p15 hu p16)
   let p18:=fun hu=>k277 hu p17
   let p19:=nn (fun hu=>k2 p14 p18 hu)
   let p20:=fun hu=>k206 p19 hu
   let p21:=fun hu=>k424 hu p5 a1 a2
   let p22:=fun hu=>k165 p8 hu
   let p23:=nn (fun hu=>k44 p21 hu p22)
   let p24:=fun hu=>k174 p23 hu
   let p25:=nn (fun hu=>k406 p20 hu p24 p18)
   let p26:=fun hu=>k273 p25 hu
   let p27:=nn (fun hu=>k23 a0 hu p26)
   let p28:=nn (fun hu=>k65 hu p24 p20)
   let p29:=fun hu=>k198 p28 hu
   let p30:=nn (fun hu=>k77 p29 hu p7)
   k153 p27 p30
  have k428:c 15 = 1 → c 12 ≠ 1 → c 36 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=nn (fun hu=>k52 hu p0 a2)
   let p2:=fun hu=>k144 hu p1
   let p3:=fun hu=>k179 a0 hu
   let p4:=nn (fun hu=>k61 a3 p3 hu)
   let p5:=fun hu=>k86 hu p4
   k18 p2 a1 p5
  have k429:c 23 ≠ 1 → c 4 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k418 hu a0 a1 a2 a3)
   let p1:=fun hu=>k309 hu
   let p2:=nn (fun hu=>k404 hu a1 a2 a3)
   let p3:=fun hu=>k138 p2 hu
   let p4:=nn (fun hu=>k72 p1 hu p3)
   let p5:=fun hu=>k184 hu p4
   let p6:=nn (fun hu=>k427 hu p0 p5 a3)
   let p7:=fun hu=>k124 p6 hu
   let p8:=fun hu=>k215 p2 hu
   let p9:=nn (fun hu=>k47 p7 hu p8)
   let p10:=fun hu=>k108 p9 hu
   let p11:=nn (fun hu=>k74 hu p10 a2)
   let p12:=fun hu=>k94 hu p11
   let p13:=fun hu=>k312 hu
   let p14:=fun hu=>k167 hu p11
   let p15:=nn (fun hu=>k8 p14 a1 hu)
   let p16:=fun hu=>k112 p15 hu
   let p17:=nn (fun hu=>k20 p13 hu p16)
   let p18:=fun hu=>k131 hu p17
   let p19:=fun hu=>k243 p15 hu
   let p20:=fun hu=>k304 hu p0
   let p21:=nn (fun hu=>k34 hu a0 p20)
   let p22:=fun hu=>k224 p21 hu
   let p23:=fun hu=>k428 hu p18 p19 p22
   let p24:=fun hu=>k104 hu p21
   let p25:=fun hu=>k306 hu
   let p26:=fun hu=>k177 hu p0
   let p27:=nn (fun hu=>k16 p25 hu p26)
   let p28:=fun hu=>k117 p27 hu
   let p29:=nn (fun hu=>k17 p24 p28 hu)
   let p30:=fun hu=>k253 p29 hu
   let p31:=nn (fun hu=>k21 hu p23 p30)
   let p32:=fun hu=>k207 p31 hu
   let p33:=nn (fun hu=>k52 p32 hu p19)
   let p34:=fun hu=>k269 hu p33
   let p35:=fun hu=>k220 p31 hu
   let p36:=fun hu=>k330 hu p28 p30
   let p37:=nn (fun hu=>k35 p35 p36 hu)
   let p38:=fun hu=>k246 p37 hu
   k51 p12 p34 p38
  have k430:c 6 = 2 → c 47 ≠ 0 → c 17 ≠ 0 → c 45 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k394 hu
   let p1:=fun hu=>k389 p0 hu a4
   let p2:=nn (fun hu=>k426 hu a0 a2 a3 p1)
   let p3:=fun hu=>k12 hu a0
   let p4:=fun hu=>k423 hu a2 p3 a3 a4
   let p5:=fun hu=>k257 hu a4
   let p6:=nn (fun hu=>k32 hu p4 p5)
   let p7:=fun hu=>k127 p6 hu
   let p8:=fun hu=>k231 a0 hu
   let p9:=nn (fun hu=>k68 a1 hu p8)
   let p10:=fun hu=>k237 hu p9
   let p11:=nn (fun hu=>k62 p7 p10 hu)
   k157 p2 p11
  have k431:c 16 = 2 → c 47 ≠ 0 → c 19 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 hu
   let p1:=fun hu=>k264 hu a0
   let p2:=nn (fun hu=>k4 p0 hu p1)
   let p3:=fun hu=>k147 p2 hu
   let p4:=nn (fun hu=>k32 hu p3 a3)
   let p5:=fun hu=>k127 p4 hu
   let p6:=fun hu=>k157 a0 hu
   let p7:=nn (fun hu=>k62 p5 hu p6)
   let p8:=fun hu=>k237 p7 hu
   let p9:=fun hu=>k299 hu p4
   let p10:=nn (fun hu=>k26 p9 a2 hu)
   let p11:=fun hu=>k191 p10 hu
   k68 a1 p8 p11
  have k432:c 44 = 1 → c 47 ≠ 0 → c 19 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k128 hu a0
   let p1:=nn (fun hu=>k32 hu p0 a3)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k237 a0 hu
   let p4:=nn (fun hu=>k68 a1 p3 hu)
   let p5:=fun hu=>k191 hu p4
   k26 p2 a2 p5
  have k433:c 32 = 0 → c 16 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 hu a0
   let p1:=fun hu=>k46 a0 hu
   let p2:=fun hu=>k411 hu p1 a2
   k22 p0 p2 a1
  have k434:c 46 = 1 → c 16 ≠ 2 → c 45 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=nn (fun hu=>k77 hu p0 a3)
   let p2:=fun hu=>k205 hu a0
   let p3:=fun hu=>k433 hu a1 a2
   let p4:=fun hu=>k174 hu a0
   let p5:=nn (fun hu=>k44 p3 p4 hu)
   let p6:=fun hu=>k260 p5 hu
   k405 p1 a1 p2 p6 a2
  have k435:c 17 ≠ 0 → c 40 ≠ 1 → c 19 ≠ 1 → c 45 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k427 a0 hu a3 a4
   let p1:=nn (fun hu=>k58 hu a1 p0)
   let p2:=fun hu=>k279 p1 hu
   let p3:=fun hu=>k257 hu a4
   let p4:=fun hu=>k431 hu p2 a2 p3
   let p5:=fun hu=>k394 hu
   let p6:=fun hu=>k389 p5 hu a4
   let p7:=fun hu=>k434 hu p4 a3 p6
   let p8:=fun hu=>k433 hu p4 a3
   let p9:=fun hu=>k430 hu p2 a0 a3 a4
   let p10:=fun hu=>k432 hu p2 a2 p3
   let p11:=nn (fun hu=>k422 p8 p2 p9 hu p7 p10 p3)
   let p12:=fun hu=>k83 p11 hu
   let p13:=nn (fun hu=>k65 hu p7 p12)
   let p14:=fun hu=>k198 p13 hu
   let p15:=fun hu=>k273 p11 hu
   let p16:=nn (fun hu=>k23 a0 hu p15)
   let p17:=fun hu=>k153 p16 hu
   k77 p14 p17 p6
  have k436:c 4 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k429 hu a0 a1 a2)
   let p1:=fun hu=>k303 p0 hu
   let p2:=fun hu=>k195 hu p0
   let p3:=fun hu=>k309 hu
   let p4:=nn (fun hu=>k404 hu a0 a1 a2)
   let p5:=fun hu=>k138 p4 hu
   let p6:=nn (fun hu=>k72 p3 hu p5)
   let p7:=fun hu=>k184 hu p6
   let p8:=nn (fun hu=>k435 hu p1 p2 p7 a2)
   let p9:=fun hu=>k124 p8 hu
   let p10:=fun hu=>k215 p4 hu
   let p11:=nn (fun hu=>k47 p9 hu p10)
   let p12:=fun hu=>k108 p11 hu
   let p13:=nn (fun hu=>k74 hu p12 a1)
   let p14:=fun hu=>k94 hu p13
   let p15:=fun hu=>k312 hu
   let p16:=fun hu=>k167 hu p13
   let p17:=nn (fun hu=>k8 p16 a0 hu)
   let p18:=fun hu=>k112 p17 hu
   let p19:=nn (fun hu=>k20 p15 hu p18)
   let p20:=fun hu=>k131 hu p19
   let p21:=fun hu=>k295 hu a2
   let p22:=fun hu=>k352 hu p20 p21
   let p23:=fun hu=>k225 p0 hu
   let p24:=nn (fun hu=>k61 p22 p23 hu)
   let p25:=fun hu=>k86 hu p24
   let p26:=nn (fun hu=>k18 hu p20 p25)
   let p27:=fun hu=>k144 p26 hu
   let p28:=fun hu=>k243 p17 hu
   let p29:=nn (fun hu=>k52 p27 hu p28)
   let p30:=fun hu=>k269 hu p29
   let p31:=fun hu=>k428 hu p20 p28 p22
   let p32:=fun hu=>k180 hu p24
   let p33:=nn (fun hu=>k21 hu p31 p32)
   let p34:=fun hu=>k220 p33 hu
   let p35:=fun hu=>k105 hu p0
   let p36:=fun hu=>k330 hu p35 p32
   let p37:=nn (fun hu=>k35 p34 p36 hu)
   let p38:=fun hu=>k246 p37 hu
   k51 p14 p30 p38
  have k437:c 47 ≠ 0 → c 46 ≠ 1 → c 45 ≠ 1 → c 19 ≠ 1 → c 2 ≠ 2 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k431 hu a0 a3 a5
   let p1:=fun hu=>k433 hu p0 a2
   let p2:=fun hu=>k420 hu a4 a1 p0 a2
   let p3:=fun hu=>k432 hu a0 a3 a5
   k422 p1 a0 p2 a4 a1 p3 a5
  have k438:c 40 ≠ 1 → c 45 ≠ 1 → c 19 ≠ 1 → c 39 = 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k435 hu a0 a2 a1 a4)
   let p1:=fun hu=>k57 a3 hu
   let p2:=fun hu=>k394 hu
   let p3:=nn (fun hu=>k332 p0 hu p1 p2)
   let p4:=fun hu=>k82 p3 hu
   let p5:=fun hu=>k202 a3 hu
   let p6:=nn (fun hu=>k60 p2 p5 hu)
   let p7:=fun hu=>k276 hu p6
   let p8:=fun hu=>k257 hu a4
   let p9:=nn (fun hu=>k437 hu p4 a1 a2 p7 p8)
   let p10:=fun hu=>k236 hu p9
   let p11:=fun hu=>k279 hu p9
   let p12:=nn (fun hu=>k58 p11 a0 hu)
   let p13:=fun hu=>k424 hu p10 p12 a1
   let p14:=fun hu=>k421 hu p13 p7 p4
   let p15:=fun hu=>k229 hu p9
   let p16:=fun hu=>k323 hu
   let p17:=fun hu=>k136 hu p12
   let p18:=nn (fun hu=>k37 p16 hu p17)
   let p19:=fun hu=>k100 hu p18
   let p20:=nn (fun hu=>k11 p15 p19 hu)
   let p21:=fun hu=>k99 p20 hu
   let p22:=nn (fun hu=>k55 hu p14 p21)
   let p23:=fun hu=>k287 hu p22
   let p24:=fun hu=>k322 hu
   let p25:=fun hu=>k188 p20 hu
   let p26:=nn (fun hu=>k14 p24 hu p25)
   let p27:=fun hu=>k277 hu p26
   let p28:=fun hu=>k324 hu
   let p29:=fun hu=>k292 p3 hu
   let p30:=nn (fun hu=>k50 p28 p29 hu)
   let p31:=fun hu=>k123 hu p30
   k2 p23 p27 p31
  have k439:c 45 ≠ 1 → c 19 ≠ 1 → c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k436 hu a2 a3)
   let p1:=nn (fun hu=>k379 p0 hu a2)
   let p2:=nn (fun hu=>k438 hu a0 a1 p1 a3)
   let p3:=fun hu=>k303 hu p2
   let p4:=fun hu=>k59 p2 hu
   let p5:=fun hu=>k295 hu a3
   let p6:=nn (fun hu=>k363 p1 hu p3 p4 a2 p5)
   let p7:=fun hu=>k189 p6 hu
   let p8:=fun hu=>k257 hu a3
   let p9:=fun hu=>k431 hu p7 a1 p8
   let p10:=fun hu=>k394 hu
   let p11:=fun hu=>k389 p10 hu a3
   let p12:=fun hu=>k434 hu p9 a0 p11
   let p13:=fun hu=>k202 p1 hu
   let p14:=nn (fun hu=>k60 p10 p13 hu)
   let p15:=fun hu=>k276 hu p14
   k437 p7 p12 a0 a1 p15 p8
  have k440:c 45 = 1 → c 33 ≠ 0 → c 17 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=nn (fun hu=>k77 hu p0 a3)
   let p2:=fun hu=>k210 hu p1
   let p3:=fun hu=>k309 hu
   let p4:=fun hu=>k184 a0 hu
   let p5:=nn (fun hu=>k72 p3 p4 hu)
   let p6:=fun hu=>k138 hu p5
   let p7:=nn (fun hu=>k43 p2 hu p6)
   let p8:=fun hu=>k214 p7 hu
   let p9:=fun hu=>k152 hu p1
   let p10:=nn (fun hu=>k23 p9 a2 hu)
   let p11:=fun hu=>k126 p10 hu
   k47 a1 p8 p11
  have k441:c 50 ≠ 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k436 hu a0 a1)
   let p1:=fun hu=>k168 p0 hu
   let p2:=nn (fun hu=>k74 hu p1 a0)
   let p3:=fun hu=>k107 hu p2
   let p4:=nn (fun hu=>k379 p0 hu a0)
   let p5:=fun hu=>k233 hu p4
   let p6:=fun hu=>k394 hu
   let p7:=fun hu=>k389 p6 hu a1
   let p8:=fun hu=>k440 hu p3 p5 p7
   let p9:=nn (fun hu=>k439 p8 hu a0 a1)
   let p10:=fun hu=>k190 p9 hu
   let p11:=fun hu=>k27 hu p9
   let p12:=fun hu=>k257 hu a1
   let p13:=fun hu=>k383 hu p10 p11 p12
   let p14:=fun hu=>k195 p9 hu
   let p15:=fun hu=>k295 hu a1
   let p16:=nn (fun hu=>k363 p4 p11 p14 hu a0 p15)
   let p17:=fun hu=>k424 hu p13 p16 p8
   let p18:=fun hu=>k202 p4 hu
   let p19:=nn (fun hu=>k60 p6 p18 hu)
   let p20:=fun hu=>k276 hu p19
   let p21:=nn (fun hu=>k427 hu p16 p8 a1)
   let p22:=fun hu=>k57 p4 hu
   let p23:=nn (fun hu=>k332 p21 hu p22 p6)
   let p24:=fun hu=>k82 p23 hu
   let p25:=fun hu=>k421 hu p17 p20 p24
   let p26:=fun hu=>k281 p16 hu
   let p27:=nn (fun hu=>k68 hu p10 p26)
   let p28:=fun hu=>k229 hu p27
   let p29:=fun hu=>k323 hu
   let p30:=fun hu=>k136 hu p16
   let p31:=nn (fun hu=>k37 p29 hu p30)
   let p32:=fun hu=>k100 hu p31
   let p33:=nn (fun hu=>k11 p28 p32 hu)
   let p34:=fun hu=>k99 p33 hu
   let p35:=nn (fun hu=>k55 hu p25 p34)
   let p36:=fun hu=>k287 hu p35
   let p37:=fun hu=>k322 hu
   let p38:=fun hu=>k188 p33 hu
   let p39:=nn (fun hu=>k14 p37 hu p38)
   let p40:=fun hu=>k277 hu p39
   let p41:=fun hu=>k324 hu
   let p42:=fun hu=>k292 p23 hu
   let p43:=nn (fun hu=>k50 p41 p42 hu)
   let p44:=fun hu=>k123 hu p43
   k2 p36 p40 p44
  have k442:c 40 = 2 → c 6 ≠ 0 → c 2 = 1 → c 2 ≠ 2 → c 45 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k424 hu a5 a0 a4
   let p1:=fun hu=>k82 a2 hu
   let p2:=fun hu=>k421 hu p0 a3 p1
   let p3:=fun hu=>k323 hu
   let p4:=fun hu=>k136 hu a0
   let p5:=nn (fun hu=>k37 p3 hu p4)
   let p6:=fun hu=>k100 hu p5
   let p7:=nn (fun hu=>k11 a1 p6 hu)
   let p8:=fun hu=>k99 p7 hu
   let p9:=nn (fun hu=>k55 hu p2 p8)
   let p10:=fun hu=>k287 hu p9
   let p11:=fun hu=>k322 hu
   let p12:=fun hu=>k188 p7 hu
   let p13:=nn (fun hu=>k14 p11 hu p12)
   let p14:=fun hu=>k277 hu p13
   let p15:=fun hu=>k324 hu
   let p16:=fun hu=>k292 a2 hu
   let p17:=nn (fun hu=>k50 p15 p16 hu)
   let p18:=fun hu=>k123 hu p17
   k2 p10 p14 p18
  have k443:c 24 = 1 → c 29 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k36 a0 hu
   let p1:=fun hu=>k345 hu p0 a1
   let p2:=fun hu=>k245 a0 hu
   k51 p1 p2 a2
  have k444:c 40 = 2 → c 2 = 1 → c 2 ≠ 2 → c 45 ≠ 1 → c 44 ≠ 0 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k442 a0 hu a1 a2 a3 a4)
   let p1:=fun hu=>k281 a0 hu
   let p2:=nn (fun hu=>k68 hu a5 p1)
   k229 p0 p2
  have k445:c 17 = 0 → c 2 ≠ 2 → c 45 ≠ 1 → c 19 = 1 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k195 a3 hu
   let p1:=fun hu=>k27 hu a3
   let p2:=fun hu=>k271 hu a0
   let p3:=nn (fun hu=>k5 p2 hu a1)
   let p4:=fun hu=>k190 a3 hu
   let p5:=fun hu=>k257 hu a4
   let p6:=fun hu=>k383 hu p4 p1 p5
   let p7:=fun hu=>k444 hu p3 a1 a2 p6 p4
   let p8:=fun hu=>k124 a0 hu
   let p9:=nn (fun hu=>k441 hu a4)
   let p10:=fun hu=>k109 hu p9
   let p11:=nn (fun hu=>k47 p8 hu p10)
   let p12:=fun hu=>k140 hu p11
   let p13:=fun hu=>k295 hu a4
   let p14:=nn (fun hu=>k348 hu p0 p1 p7 p12 p9 p13)
   let p15:=fun hu=>k96 hu p9
   let p16:=fun hu=>k443 hu p12 p15
   let p17:=fun hu=>k360 hu p0 p7
   k342 p14 p16 p17
  have k446:c 29 ≠ 1 → c 40 ≠ 2 → c 19 = 1 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k195 a2 hu
   let p1:=fun hu=>k27 hu a2
   let p2:=nn (fun hu=>k441 hu a3)
   let p3:=fun hu=>k295 hu a3
   let p4:=nn (fun hu=>k348 hu p0 p1 a1 a0 p2 p3)
   let p5:=fun hu=>k96 hu p2
   let p6:=fun hu=>k443 hu a0 p5
   let p7:=fun hu=>k360 hu p0 a1
   k342 p4 p6 p7
  have k447:c 31 = 1 → c 45 ≠ 1 → c 52 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=nn (fun hu=>k77 hu p0 a2)
   let p2:=fun hu=>k181 hu p1
   let p3:=fun hu=>k309 hu
   let p4:=fun hu=>k137 a0 hu
   let p5:=nn (fun hu=>k72 p3 p4 hu)
   let p6:=fun hu=>k185 hu p5
   k63 p2 a1 p6
  have k448:c 17 = 0 → c 45 ≠ 1 → c 19 = 1 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k445 a0 hu a1 a2 a3)
   let p1:=fun hu=>k6 hu p0
   let p2:=nn (fun hu=>k441 hu a3)
   let p3:=fun hu=>k267 hu p2
   let p4:=fun hu=>k394 hu
   k332 a0 p1 p3 p4
  have k449:c 45 ≠ 1 → c 19 = 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k448 hu a0 a1 a2
   let p1:=fun hu=>k427 p0 hu a0 a2
   let p2:=nn (fun hu=>k446 hu p1 a1 a2)
   let p3:=fun hu=>k140 p2 hu
   let p4:=nn (fun hu=>k441 hu a2)
   let p5:=fun hu=>k109 hu p4
   let p6:=nn (fun hu=>k47 hu p3 p5)
   let p7:=fun hu=>k213 hu p6
   let p8:=fun hu=>k394 hu
   let p9:=fun hu=>k359 p4 p8 hu a2
   let p10:=fun hu=>k447 hu a0 p9
   let p11:=fun hu=>k314 hu
   let p12:=fun hu=>k261 hu p2
   let p13:=nn (fun hu=>k19 p11 p12 hu)
   let p14:=fun hu=>k291 p13 hu
   k43 p7 p10 p14
  have k450:c 47 ≠ 2 → c 46 ≠ 2 → c 19 = 1 → c 53 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k449 hu a2 a3)
   let p1:=fun hu=>k182 p0 hu
   let p2:=nn (fun hu=>k441 hu a3)
   let p3:=fun hu=>k394 hu
   let p4:=fun hu=>k359 p2 p3 hu a3
   let p5:=nn (fun hu=>k77 hu p1 p4)
   let p6:=fun hu=>k210 hu p5
   let p7:=fun hu=>k309 hu
   let p8:=fun hu=>k184 p0 hu
   let p9:=nn (fun hu=>k72 p7 p8 hu)
   let p10:=fun hu=>k138 hu p9
   let p11:=nn (fun hu=>k43 p6 hu p10)
   let p12:=fun hu=>k214 p11 hu
   let p13:=fun hu=>k109 hu p2
   let p14:=nn (fun hu=>k47 hu p12 p13)
   let p15:=nn (fun hu=>k331 p14 hu p10)
   let p16:=fun hu=>k161 p15 hu
   let p17:=fun hu=>k96 hu p2
   let p18:=nn (fun hu=>k51 hu p16 p17)
   let p19:=fun hu=>k244 hu p18
   let p20:=fun hu=>k307 hu
   let p21:=fun hu=>k92 hu p15
   let p22:=nn (fun hu=>k10 p20 p21 hu)
   let p23:=fun hu=>k116 p22 hu
   let p24:=nn (fun hu=>k35 p19 hu p23)
   let p25:=fun hu=>k295 hu a3
   let p26:=nn (fun hu=>k353 p24 hu a0 p17 p25)
   let p27:=fun hu=>k198 hu p5
   let p28:=nn (fun hu=>k65 p27 hu a1)
   let p29:=fun hu=>k205 hu p28
   let p30:=fun hu=>k311 hu
   let p31:=fun hu=>k113 p0 hu
   let p32:=nn (fun hu=>k73 p30 p31 hu)
   let p33:=fun hu=>k120 hu p32
   let p34:=nn (fun hu=>k350 p26 p29 hu a0 p33 a1)
   let p35:=fun hu=>k190 a2 hu
   let p36:=fun hu=>k27 hu a2
   let p37:=fun hu=>k257 hu a3
   let p38:=fun hu=>k383 hu p35 p36 p37
   let p39:=nn (fun hu=>k365 p34 p38 p35 hu)
   let p40:=fun hu=>k323 hu
   let p41:=fun hu=>k135 hu p26
   let p42:=nn (fun hu=>k37 p40 p41 hu)
   k101 p39 p42
  have k451:c 46 ≠ 2 → c 19 = 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k190 a1 hu
   let p1:=fun hu=>k27 hu a1
   let p2:=nn (fun hu=>k449 hu a1 a2)
   let p3:=fun hu=>k150 hu p2
   let p4:=nn (fun hu=>k450 hu a0 a1 a2)
   let p5:=fun hu=>k231 hu p4
   let p6:=fun hu=>k64 p2 hu
   let p7:=fun hu=>k257 hu a2
   let p8:=nn (fun hu=>k384 p0 p1 p3 hu p5 p6 p7)
   let p9:=nn (fun hu=>k329 p8 hu p5)
   let p10:=fun hu=>k182 p2 hu
   let p11:=nn (fun hu=>k441 hu a2)
   let p12:=fun hu=>k394 hu
   let p13:=fun hu=>k359 p11 p12 hu a2
   let p14:=nn (fun hu=>k77 hu p10 p13)
   let p15:=fun hu=>k198 hu p14
   let p16:=nn (fun hu=>k65 p15 hu a0)
   k205 p9 p16
  have k452:c 19 = 1 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k449 hu a0 a1)
   let p1:=fun hu=>k182 p0 hu
   let p2:=nn (fun hu=>k451 hu a0 a1)
   let p3:=fun hu=>k200 p2 hu
   let p4:=nn (fun hu=>k77 hu p1 p3)
   let p5:=fun hu=>k210 hu p4
   let p6:=fun hu=>k309 hu
   let p7:=fun hu=>k184 p0 hu
   let p8:=nn (fun hu=>k72 p6 p7 hu)
   let p9:=fun hu=>k138 hu p8
   let p10:=nn (fun hu=>k43 p5 hu p9)
   let p11:=fun hu=>k214 p10 hu
   let p12:=nn (fun hu=>k441 hu a1)
   let p13:=fun hu=>k109 hu p12
   let p14:=nn (fun hu=>k47 hu p11 p13)
   let p15:=nn (fun hu=>k331 p14 hu p9)
   let p16:=fun hu=>k161 p15 hu
   let p17:=fun hu=>k96 hu p12
   let p18:=nn (fun hu=>k51 hu p16 p17)
   let p19:=fun hu=>k244 hu p18
   let p20:=fun hu=>k323 hu
   let p21:=fun hu=>k190 a0 hu
   let p22:=fun hu=>k27 hu a0
   let p23:=fun hu=>k150 hu p0
   let p24:=fun hu=>k175 hu p2
   let p25:=nn (fun hu=>k44 hu p23 p24)
   let p26:=fun hu=>k258 p25 hu
   let p27:=fun hu=>k64 p0 hu
   let p28:=fun hu=>k257 hu a1
   let p29:=nn (fun hu=>k384 p21 p22 p23 p26 hu p27 p28)
   let p30:=fun hu=>k101 p29 hu
   let p31:=nn (fun hu=>k37 p20 hu p30)
   let p32:=fun hu=>k135 p31 hu
   let p33:=fun hu=>k231 p29 hu
   let p34:=fun hu=>k295 hu a1
   let p35:=fun hu=>k353 hu p32 p33 p17 p34
   let p36:=fun hu=>k307 hu
   let p37:=fun hu=>k92 hu p15
   let p38:=nn (fun hu=>k10 p36 p37 hu)
   let p39:=fun hu=>k116 p38 hu
   k35 p19 p35 p39
  have k453:c 29 = 1 → c 24 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=nn (fun hu=>k51 hu p0 a2)
   let p2:=fun hu=>k244 hu p1
   let p3:=fun hu=>k307 hu
   let p4:=fun hu=>k92 hu a0
   let p5:=nn (fun hu=>k10 p3 p4 hu)
   let p6:=fun hu=>k116 p5 hu
   k35 p2 a1 p6
  have k454:c 45 ≠ 1 → c 40 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k452 hu a2
   let p1:=nn (fun hu=>k435 hu a1 p0 a0 a2)
   let p2:=fun hu=>k438 a1 a0 p0 hu a2
   let p3:=nn (fun hu=>k441 hu a2)
   let p4:=fun hu=>k267 hu p3
   let p5:=nn (fun hu=>k56 hu p2 p4)
   k232 p1 p5
  have k455:c 40 ≠ 1 → c 47 ≠ 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k454 hu a0 a2)
   let p1:=nn (fun hu=>k441 hu a2)
   let p2:=fun hu=>k96 hu p1
   let p3:=fun hu=>k295 hu a2
   let p4:=fun hu=>k353 hu a0 a1 p2 p3
   let p5:=fun hu=>k453 hu p4 p2
   let p6:=fun hu=>k309 hu
   let p7:=fun hu=>k184 p0 hu
   let p8:=nn (fun hu=>k72 p6 p7 hu)
   let p9:=fun hu=>k138 hu p8
   let p10:=fun hu=>k331 hu p5 p9
   let p11:=fun hu=>k394 hu
   let p12:=fun hu=>k359 p1 p11 hu a2
   let p13:=nn (fun hu=>k440 p0 p10 hu p12)
   let p14:=fun hu=>k109 hu p1
   let p15:=nn (fun hu=>k47 p10 hu p14)
   k125 p13 p15
  have k456:c 29 ≠ 1 → c 23 ≠ 1 → c 40 ≠ 2 → c 19 ≠ 0 → c 53 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k441 hu a4)
   let p1:=fun hu=>k295 hu a4
   let p2:=nn (fun hu=>k348 hu a1 a3 a2 a0 p0 p1)
   let p3:=fun hu=>k96 hu p0
   let p4:=fun hu=>k443 hu a0 p3
   let p5:=fun hu=>k360 hu a1 a2
   k342 p2 p4 p5
  have k457:c 47 ≠ 2 → c 47 ≠ 1 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k455 hu a0 a2)
   let p1:=fun hu=>k303 hu p0
   let p2:=fun hu=>k59 p0 hu
   let p3:=nn (fun hu=>k68 hu a1 a0)
   let p4:=fun hu=>k189 hu p3
   let p5:=nn (fun hu=>k456 hu p1 p2 p4 a2)
   let p6:=fun hu=>k140 p5 hu
   let p7:=nn (fun hu=>k441 hu a2)
   let p8:=fun hu=>k109 hu p7
   let p9:=nn (fun hu=>k47 hu p6 p8)
   let p10:=fun hu=>k213 hu p9
   let p11:=fun hu=>k314 hu
   let p12:=fun hu=>k261 hu p5
   let p13:=nn (fun hu=>k19 p11 p12 hu)
   let p14:=fun hu=>k291 p13 hu
   let p15:=nn (fun hu=>k43 p10 hu p14)
   let p16:=fun hu=>k211 p15 hu
   let p17:=fun hu=>k394 hu
   let p18:=fun hu=>k359 p7 p17 hu a2
   let p19:=nn (fun hu=>k77 hu p16 p18)
   let p20:=fun hu=>k198 hu p19
   let p21:=fun hu=>k323 hu
   let p22:=fun hu=>k135 hu p0
   let p23:=nn (fun hu=>k37 p21 p22 hu)
   let p24:=fun hu=>k101 hu p23
   let p25:=nn (fun hu=>k395 p15 p4 hu a1 p24 a2)
   let p26:=nn (fun hu=>k329 p25 hu p24)
   let p27:=fun hu=>k205 p26 hu
   let p28:=fun hu=>k258 hu p25
   let p29:=nn (fun hu=>k447 p15 hu p18)
   let p30:=fun hu=>k150 hu p29
   let p31:=nn (fun hu=>k44 p28 p30 hu)
   let p32:=fun hu=>k175 p31 hu
   k65 p20 p27 p32
  have k458:c 29 = 1 → c 19 = 0 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k441 hu a2)
   let p1:=fun hu=>k96 hu p0
   let p2:=nn (fun hu=>k453 a0 hu p1)
   let p3:=fun hu=>k161 a0 hu
   let p4:=nn (fun hu=>k51 hu p3 p1)
   let p5:=fun hu=>k268 p4 hu
   let p6:=fun hu=>k295 hu a2
   k334 a1 p2 p5 p6
  have k459:c 33 = 0 → c 47 = 2 → c 53 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k70 hu a1
   let p1:=fun hu=>k452 hu a2
   let p2:=fun hu=>k257 hu a2
   let p3:=fun hu=>k432 hu p0 p1 p2
   let p4:=fun hu=>k238 hu a1
   let p5:=nn (fun hu=>k62 hu p3 p4)
   let p6:=fun hu=>k191 hu a1
   let p7:=nn (fun hu=>k26 hu p1 p6)
   let p8:=fun hu=>k299 p7 hu
   let p9:=nn (fun hu=>k32 p8 hu p2)
   let p10:=fun hu=>k124 hu a0
   let p11:=fun hu=>k309 hu
   let p12:=fun hu=>k458 hu p7 a2
   let p13:=nn (fun hu=>k331 a0 p12 hu)
   let p14:=fun hu=>k138 p13 hu
   let p15:=nn (fun hu=>k72 p11 hu p14)
   let p16:=fun hu=>k184 hu p15
   let p17:=nn (fun hu=>k423 p9 p10 hu p16 a2)
   let p18:=fun hu=>k98 p17 hu
   let p19:=fun hu=>k431 hu p0 p1 p2
   let p20:=fun hu=>k433 hu p19 p16
   k340 p5 p18 p20 p19
  have k460:c 47 = 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k70 hu a0
   let p1:=fun hu=>k452 hu a1
   let p2:=fun hu=>k257 hu a1
   let p3:=fun hu=>k431 hu p0 p1 p2
   let p4:=fun hu=>k459 hu a0 a1
   let p5:=nn (fun hu=>k441 hu a1)
   let p6:=fun hu=>k109 hu p5
   let p7:=nn (fun hu=>k47 p4 hu p6)
   let p8:=fun hu=>k125 hu p7
   let p9:=fun hu=>k394 hu
   let p10:=fun hu=>k359 p5 p9 hu a1
   let p11:=fun hu=>k440 hu p4 p8 p10
   let p12:=fun hu=>k434 hu p3 p11 p10
   let p13:=nn (fun hu=>k437 p0 p12 p11 p1 hu p2)
   let p14:=fun hu=>k6 hu p13
   let p15:=fun hu=>k267 hu p5
   let p16:=fun hu=>k332 hu p14 p15 p9
   let p17:=fun hu=>k273 p13 hu
   k23 p16 p8 p17
  have k461:c 47 ≠ 2 → c 53 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k455 hu a0 a1)
   let p1:=nn (fun hu=>k457 a0 hu a1)
   k280 p0 p1
  have k462:c 53 = 2 → False :=fun a0=>
   let p0:=fun hu=>k460 hu a0
   k461 p0 a0
  have k463:c 53 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k310 hu
   let p1:=fun hu=>k462 hu
   k79 p0 a0 p1
  have k464:c 22 = 1 → False :=fun a0=>
   let p0:=fun hu=>k256 a0 hu
   k463 p0
  have k465:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k294 a0 hu
   k463 p0
  have k466:c 16 ≠ 2 → c 17 = 2 → c 32 ≠ 0 → c 45 ≠ 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k237 hu a4
   let p1:=fun hu=>k69 hu a4
   let p2:=fun hu=>k154 a1 hu
   let p3:=fun hu=>k434 hu a0 a3 p2
   let p4:=fun hu=>k190 hu a4
   let p5:=fun hu=>k273 hu a1
   let p6:=nn (fun hu=>k437 p1 p3 a3 p4 p5 hu)
   let p7:=fun hu=>k129 p6 hu
   let p8:=nn (fun hu=>k62 hu p0 p7)
   let p9:=fun hu=>k421 hu a2 p5 p3
   k340 p8 p9 a2 a0
  have k467:c 23 ≠ 1 → c 40 ≠ 2 → c 15 ≠ 2 → c 36 ≠ 0 → c 24 ≠ 1 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k360 hu a0 a1
   let p1:=fun hu=>k342 hu a4 p0
   let p2:=nn (fun hu=>k21 p1 hu a2)
   let p3:=nn (fun hu=>k337 p2 hu a0 a1)
   let p4:=fun hu=>k84 hu p3
   let p5:=fun hu=>k208 p2 hu
   let p6:=nn (fun hu=>k52 a3 p5 hu)
   let p7:=fun hu=>k146 hu p6
   k18 p4 a5 p7
  have k468:c 43 = 0 → c 15 ≠ 2 → c 36 ≠ 0 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a0
   let p1:=nn (fun hu=>k21 p0 hu a1)
   let p2:=fun hu=>k208 p1 hu
   let p3:=fun hu=>k84 hu a0
   let p4:=nn (fun hu=>k18 p3 a3 hu)
   let p5:=fun hu=>k146 p4 hu
   k52 a2 p2 p5
  have k469:c 35 = 0 → c 24 ≠ 1 → c 19 = 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 a2 hu
   let p1:=nn (fun hu=>k345 a0 hu a3)
   let p2:=fun hu=>k222 hu p1
   let p3:=fun hu=>k268 a0 hu
   let p4:=fun hu=>k325 hu
   let p5:=fun hu=>k216 hu a2
   let p6:=fun hu=>k465 hu
   let p7:=nn (fun hu=>k13 p5 p6 hu)
   let p8:=fun hu=>k193 p7 hu
   let p9:=nn (fun hu=>k15 p4 hu p8)
   let p10:=fun hu=>k254 p9 hu
   let p11:=fun hu=>k468 hu p2 p3 p10
   let p12:=fun hu=>k249 p7 hu
   let p13:=nn (fun hu=>k61 p11 hu p12)
   let p14:=fun hu=>k225 hu p13
   let p15:=nn (fun hu=>k34 p0 p14 hu)
   let p16:=nn (fun hu=>k467 p14 hu p2 p3 a1 p10)
   k304 p15 p16
  have k470:c 36 ≠ 0 → c 36 ≠ 1 → c 24 ≠ 1 → c 19 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 a3 hu
   let p1:=nn (fun hu=>k52 a0 a1 hu)
   let p2:=fun hu=>k209 hu p1
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k216 hu a3
   let p5:=fun hu=>k465 hu
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k193 p6 hu
   let p8:=nn (fun hu=>k15 p3 hu p7)
   let p9:=fun hu=>k254 p8 hu
   let p10:=fun hu=>k468 hu p2 a0 p9
   let p11:=fun hu=>k249 p6 hu
   let p12:=nn (fun hu=>k61 p10 hu p11)
   let p13:=fun hu=>k225 hu p12
   let p14:=nn (fun hu=>k34 p0 p13 hu)
   let p15:=nn (fun hu=>k467 p13 hu p2 a0 a2 p9)
   k304 p14 p15
  have k471:c 4 = 2 → c 17 = 2 → c 33 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k308 hu
   let p1:=fun hu=>k298 a0 hu
   let p2:=nn (fun hu=>k42 p0 hu p1)
   let p3:=fun hu=>k169 a0 hu
   let p4:=nn (fun hu=>k396 a1 a2 hu p3)
   k171 p2 p4
  have k472:c 24 ≠ 1 → c 4 ≠ 2 → c 19 = 0 → c 33 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k216 hu a2
   let p2:=fun hu=>k465 hu
   let p3:=nn (fun hu=>k13 p1 p2 hu)
   let p4:=fun hu=>k193 p3 hu
   let p5:=nn (fun hu=>k15 p0 hu p4)
   let p6:=fun hu=>k254 p5 hu
   let p7:=fun hu=>k344 hu p6 a1
   let p8:=nn (fun hu=>k470 p7 hu a0 a2)
   let p9:=fun hu=>k242 hu p8
   let p10:=nn (fun hu=>k8 hu p9 a1)
   let p11:=fun hu=>k167 p10 hu
   let p12:=fun hu=>k108 a3 hu
   let p13:=fun hu=>k140 hu a3
   let p14:=fun hu=>k469 hu a0 a2 p13
   let p15:=fun hu=>k269 hu p8
   let p16:=nn (fun hu=>k51 p14 p15 hu)
   let p17:=fun hu=>k96 p16 hu
   k74 p11 p12 p17
  have k473:c 17 = 2 → c 32 ≠ 0 → c 45 ≠ 1 → c 33 = 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k108 a3 hu
   let p1:=fun hu=>k48 hu a3
   let p2:=fun hu=>k471 hu a0 p1
   let p3:=fun hu=>k190 hu a4
   let p4:=nn (fun hu=>k466 hu a0 a1 a2 a4)
   let p5:=fun hu=>k69 hu a4
   let p6:=nn (fun hu=>k431 p4 p5 p3 hu)
   let p7:=fun hu=>k301 hu p6
   let p8:=nn (fun hu=>k26 hu p3 p7)
   let p9:=nn (fun hu=>k472 hu p2 p8 a3)
   let p10:=fun hu=>k140 hu a3
   let p11:=nn (fun hu=>k443 p9 p10 hu)
   let p12:=fun hu=>k96 p11 hu
   let p13:=nn (fun hu=>k74 hu p0 p12)
   let p14:=fun hu=>k167 hu p13
   let p15:=fun hu=>k325 hu
   let p16:=fun hu=>k216 hu p8
   let p17:=fun hu=>k465 hu
   let p18:=nn (fun hu=>k13 p16 p17 hu)
   let p19:=fun hu=>k193 p18 hu
   let p20:=nn (fun hu=>k15 p15 hu p19)
   let p21:=fun hu=>k254 p20 hu
   let p22:=fun hu=>k344 hu p21 p2
   let p23:=fun hu=>k270 p11 hu
   let p24:=nn (fun hu=>k52 p22 hu p23)
   let p25:=fun hu=>k242 hu p24
   k8 p14 p25 p2
  have k474:c 4 ≠ 2 → c 50 ≠ 2 → c 36 ≠ 0 → c 17 ≠ 2 → c 45 ≠ 1 → c 33 = 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k69 hu a6
   let p1:=fun hu=>k125 hu a5
   let p2:=nn (fun hu=>k23 hu p1 a3)
   let p3:=fun hu=>k108 a5 hu
   let p4:=nn (fun hu=>k74 hu p3 a1)
   let p5:=fun hu=>k167 hu p4
   let p6:=nn (fun hu=>k8 p5 hu a0)
   let p7:=nn (fun hu=>k379 p6 hu a1)
   let p8:=fun hu=>k57 p7 hu
   let p9:=fun hu=>k394 hu
   let p10:=nn (fun hu=>k332 p2 hu p8 p9)
   let p11:=fun hu=>k82 p10 hu
   let p12:=fun hu=>k190 hu a6
   let p13:=fun hu=>k6 p10 hu
   let p14:=fun hu=>k242 p6 hu
   let p15:=fun hu=>k140 hu a5
   let p16:=nn (fun hu=>k52 a2 p14 hu)
   let p17:=fun hu=>k270 hu p16
   let p18:=fun hu=>k443 hu p15 p17
   let p19:=fun hu=>k470 a2 p14 p18 hu
   let p20:=nn (fun hu=>k26 p19 p12 hu)
   let p21:=fun hu=>k301 p20 hu
   k437 p0 p11 a4 p12 p13 p21
  have k475:c 19 ≠ 0 → c 15 = 2 → c 12 ≠ 1 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k280 hu a3
   let p1:=fun hu=>k351 hu a0 p0 a4
   let p2:=fun hu=>k253 hu a1
   let p3:=nn (fun hu=>k17 hu p1 p2)
   let p4:=fun hu=>k104 p3 hu
   let p5:=fun hu=>k190 hu a3
   let p6:=nn (fun hu=>k26 a0 p5 hu)
   let p7:=fun hu=>k196 p6 hu
   let p8:=nn (fun hu=>k34 p4 hu p7)
   let p9:=fun hu=>k218 hu p6
   let p10:=fun hu=>k352 hu a2 p9
   let p11:=fun hu=>k180 a1 hu
   let p12:=nn (fun hu=>k61 p10 hu p11)
   k225 p8 p12
  have k476:c 22 = 2 → c 2 = 2 → c 32 ≠ 0 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k324 hu
   let p1:=fun hu=>k293 a1 hu
   let p2:=nn (fun hu=>k50 p0 hu p1)
   let p3:=fun hu=>k122 hu p2
   let p4:=fun hu=>k129 a0 hu
   let p5:=nn (fun hu=>k62 hu a3 p4)
   let p6:=fun hu=>k155 hu p5
   let p7:=fun hu=>k313 hu
   let p8:=fun hu=>k148 hu a0
   let p9:=nn (fun hu=>k4 p7 hu p8)
   let p10:=fun hu=>k263 p9 hu
   let p11:=nn (fun hu=>k22 p6 p10 hu)
   let p12:=fun hu=>k165 p11 hu
   let p13:=nn (fun hu=>k44 a2 hu p12)
   let p14:=fun hu=>k259 p13 hu
   let p15:=fun hu=>k174 p13 hu
   let p16:=fun hu=>k83 a1 hu
   let p17:=nn (fun hu=>k65 hu p15 p16)
   let p18:=fun hu=>k204 hu p17
   let p19:=fun hu=>k88 hu p5
   let p20:=nn (fun hu=>k55 p19 p14 hu)
   let p21:=fun hu=>k99 hu p20
   k362 p3 p14 p18 p21
  have k477:c 50 ≠ 2 → c 36 ≠ 0 → c 32 ≠ 0 → c 45 ≠ 1 → c 33 = 1 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k473 hu a2 a3 a4 a5
   let p1:=nn (fun hu=>k474 hu a0 a1 p0 a3 a4 a5)
   let p2:=fun hu=>k243 p1 hu
   let p3:=nn (fun hu=>k52 a1 hu p2)
   let p4:=fun hu=>k208 hu p3
   let p5:=fun hu=>k464 hu
   let p6:=fun hu=>k125 hu a4
   let p7:=fun hu=>k49 a4 hu
   let p8:=fun hu=>k9 hu p1
   let p9:=nn (fun hu=>k413 p0 hu p6 p7 p8 a0)
   let p10:=fun hu=>k237 hu a5
   let p11:=fun hu=>k476 hu p9 a2 p10
   let p12:=nn (fun hu=>k32 hu p5 p11)
   let p13:=fun hu=>k299 hu p12
   let p14:=fun hu=>k312 hu
   let p15:=fun hu=>k112 p1 hu
   let p16:=nn (fun hu=>k20 p14 hu p15)
   let p17:=fun hu=>k131 hu p16
   let p18:=fun hu=>k475 p13 hu p17 a5 a6
   let p19:=nn (fun hu=>k21 hu p4 p18)
   let p20:=fun hu=>k220 p19 hu
   let p21:=fun hu=>k280 hu a5
   let p22:=fun hu=>k351 hu p13 p21 a6
   let p23:=fun hu=>k330 hu p22 p18
   let p24:=fun hu=>k108 a4 hu
   let p25:=nn (fun hu=>k74 hu p24 a0)
   let p26:=fun hu=>k94 hu p25
   let p27:=fun hu=>k269 hu p3
   let p28:=nn (fun hu=>k51 p26 p27 hu)
   let p29:=fun hu=>k246 hu p28
   k35 p20 p23 p29
  have k478:c 50 = 2 → c 17 = 0 → c 45 ≠ 1 → c 33 = 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k69 hu a4
   let p1:=fun hu=>k190 hu a4
   let p2:=fun hu=>k140 hu a3
   let p3:=fun hu=>k96 hu a0
   let p4:=fun hu=>k443 hu p2 p3
   let p5:=fun hu=>k169 hu a0
   let p6:=fun hu=>k472 p4 p5 hu a3
   let p7:=nn (fun hu=>k26 p6 p1 hu)
   let p8:=fun hu=>k301 p7 hu
   let p9:=fun hu=>k431 hu p0 p1 p8
   let p10:=fun hu=>k433 hu p9 a2
   let p11:=fun hu=>k267 hu a0
   let p12:=fun hu=>k394 hu
   let p13:=nn (fun hu=>k332 a1 hu p11 p12)
   let p14:=fun hu=>k6 p13 hu
   let p15:=fun hu=>k82 p13 hu
   let p16:=fun hu=>k420 hu p14 p15 p9 a2
   let p17:=fun hu=>k237 hu a4
   k422 p10 p0 p16 p14 p15 p17 p8
  have k479:c 22 = 2 → c 36 = 0 → c 50 ≠ 2 → c 17 ≠ 2 → c 32 ≠ 0 → c 33 = 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k190 hu a6
   let p2:=fun hu=>k301 hu a0
   let p3:=nn (fun hu=>k26 hu p1 p2)
   let p4:=fun hu=>k216 hu p3
   let p5:=fun hu=>k465 hu
   let p6:=nn (fun hu=>k13 p4 p5 hu)
   let p7:=fun hu=>k193 p6 hu
   let p8:=nn (fun hu=>k15 p0 hu p7)
   let p9:=fun hu=>k237 hu a6
   let p10:=fun hu=>k476 a0 hu a4 p9
   let p11:=fun hu=>k125 hu a5
   let p12:=fun hu=>k49 a5 hu
   let p13:=nn (fun hu=>k413 a3 p10 p11 p12 hu a2)
   let p14:=fun hu=>k9 p13 hu
   let p15:=nn (fun hu=>k344 a1 hu p14)
   k254 p8 p15
  have k480:c 2 ≠ 2 → c 22 ≠ 2 → c 2 ≠ 0 → c 45 ≠ 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k69 hu a4
   let p1:=nn (fun hu=>k5 a2 hu a0)
   let p2:=fun hu=>k82 p1 hu
   let p3:=fun hu=>k190 hu a4
   k437 p0 p2 a3 p3 a0 a1
  have k481:c 32 ≠ 0 → c 45 ≠ 1 → c 33 = 1 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k125 hu a2
   let p1:=fun hu=>k473 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k478 hu p2 a1 a2 a3
   let p4:=nn (fun hu=>k477 p3 hu a0 a1 a2 a3 a4)
   let p5:=fun hu=>k207 hu p4
   let p6:=fun hu=>k312 hu
   let p7:=fun hu=>k108 a2 hu
   let p8:=nn (fun hu=>k74 hu p7 p3)
   let p9:=fun hu=>k167 hu p8
   let p10:=fun hu=>k479 hu p4 p3 p1 a0 a2 a3
   let p11:=fun hu=>k271 hu p2
   let p12:=nn (fun hu=>k480 hu p10 p11 a1 a3)
   let p13:=fun hu=>k6 hu p12
   let p14:=fun hu=>k394 hu
   let p15:=fun hu=>k368 hu p13 p14 p1
   let p16:=fun hu=>k379 hu p15 p3
   let p17:=nn (fun hu=>k8 p9 p16 hu)
   let p18:=fun hu=>k112 p17 hu
   let p19:=nn (fun hu=>k20 p6 hu p18)
   let p20:=fun hu=>k131 hu p19
   let p21:=fun hu=>k53 p4 hu
   let p22:=fun hu=>k465 hu
   let p23:=fun hu=>k464 hu
   let p24:=nn (fun hu=>k32 hu p23 p10)
   let p25:=fun hu=>k299 hu p24
   let p26:=fun hu=>k190 hu a3
   let p27:=nn (fun hu=>k26 p25 p26 hu)
   let p28:=fun hu=>k218 hu p27
   let p29:=nn (fun hu=>k13 hu p22 p28)
   let p30:=fun hu=>k247 p29 hu
   let p31:=fun hu=>k428 hu p20 p21 p30
   let p32:=fun hu=>k475 p25 hu p20 a3 a4
   k21 p5 p31 p32
  have k482:c 17 ≠ 2 → c 12 ≠ 1 → c 52 ≠ 2 → c 46 ≠ 0 → c 45 ≠ 1 → c 33 = 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k125 hu a5
   let p1:=nn (fun hu=>k23 hu p0 a0)
   let p2:=fun hu=>k152 p1 hu
   let p3:=nn (fun hu=>k77 p2 hu a2)
   let p4:=fun hu=>k199 hu p3
   let p5:=nn (fun hu=>k65 a3 p4 hu)
   let p6:=fun hu=>k83 hu p5
   let p7:=fun hu=>k49 a5 hu
   let p8:=fun hu=>k478 hu p1 a4 a5 a6
   let p9:=nn (fun hu=>k413 a0 p6 p0 p7 hu p8)
   let p10:=fun hu=>k9 p9 hu
   let p11:=fun hu=>k344 hu a1 p10
   k474 p10 p8 p11 a0 a4 a5 a6
  have k483:c 45 ≠ 1 → c 33 = 1 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 a1 hu
   let p1:=fun hu=>k325 hu
   let p2:=fun hu=>k190 hu a2
   let p3:=nn (fun hu=>k481 hu a0 a1 a2 a3)
   let p4:=nn (fun hu=>k433 p3 hu a0)
   let p5:=fun hu=>k69 hu a2
   let p6:=nn (fun hu=>k431 p4 p5 p2 hu)
   let p7:=fun hu=>k301 hu p6
   let p8:=nn (fun hu=>k26 hu p2 p7)
   let p9:=fun hu=>k216 hu p8
   let p10:=fun hu=>k465 hu
   let p11:=nn (fun hu=>k13 p9 p10 hu)
   let p12:=fun hu=>k193 p11 hu
   let p13:=nn (fun hu=>k15 p1 hu p12)
   let p14:=fun hu=>k254 p13 hu
   let p15:=fun hu=>k149 p3 hu
   let p16:=nn (fun hu=>k63 p15 a0 hu)
   let p17:=fun hu=>k183 p16 hu
   let p18:=fun hu=>k173 p3 hu
   let p19:=nn (fun hu=>k482 hu p14 p17 p18 a0 a1 a2)
   let p20:=fun hu=>k48 hu a1
   let p21:=fun hu=>k471 hu p19 p20
   let p22:=nn (fun hu=>k472 hu p21 p8 a1)
   let p23:=fun hu=>k140 hu a1
   let p24:=nn (fun hu=>k443 p22 p23 hu)
   let p25:=fun hu=>k96 p24 hu
   let p26:=nn (fun hu=>k74 hu p0 p25)
   let p27:=fun hu=>k167 hu p26
   let p28:=fun hu=>k344 hu p14 p21
   let p29:=fun hu=>k270 p24 hu
   let p30:=nn (fun hu=>k52 p28 hu p29)
   let p31:=fun hu=>k242 hu p30
   k8 p27 p31 p21
  have k484:c 32 = 0 → c 50 ≠ 2 → c 16 ≠ 2 → c 52 = 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=fun hu=>k200 hu a3
   let p2:=nn (fun hu=>k65 p0 hu p1)
   let p3:=fun hu=>k82 hu p2
   let p4:=fun hu=>k394 hu
   let p5:=fun hu=>k464 hu
   let p6:=fun hu=>k313 hu
   let p7:=fun hu=>k163 hu a0
   let p8:=nn (fun hu=>k22 p7 hu a2)
   let p9:=fun hu=>k263 hu p8
   let p10:=nn (fun hu=>k4 p6 p9 hu)
   let p11:=fun hu=>k148 p10 hu
   let p12:=nn (fun hu=>k32 hu p5 p11)
   let p13:=fun hu=>k299 hu p12
   let p14:=fun hu=>k190 hu a4
   let p15:=nn (fun hu=>k26 p13 p14 hu)
   let p16:=fun hu=>k218 hu p15
   let p17:=nn (fun hu=>k385 a4 p3 hu a1 p4 a3 p16)
   let p18:=fun hu=>k212 hu a3
   let p19:=fun hu=>k154 hu a3
   let p20:=fun hu=>k368 hu p3 p4 p19
   let p21:=fun hu=>k379 hu p20 a1
   let p22:=fun hu=>k398 hu p18 p21 a1 p16
   let p23:=fun hu=>k380 hu p21 a1 p18 p16
   k403 p17 p13 p22 p23 p18 p21 a1
  have k485:c 4 ≠ 1 → c 50 ≠ 2 → c 33 = 1 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k464 hu
   let p1:=nn (fun hu=>k483 hu a2 a3 a4)
   let p2:=fun hu=>k48 hu a2
   let p3:=fun hu=>k125 hu a2
   let p4:=nn (fun hu=>k440 p1 p2 p3 hu)
   let p5:=fun hu=>k154 hu p4
   let p6:=fun hu=>k49 a2 hu
   let p7:=nn (fun hu=>k413 p5 hu p3 p6 a0 a1)
   let p8:=fun hu=>k311 hu
   let p9:=fun hu=>k113 p1 hu
   let p10:=nn (fun hu=>k73 p8 p9 hu)
   let p11:=fun hu=>k120 hu p10
   let p12:=fun hu=>k484 hu a1 p11 p4 a3
   let p13:=fun hu=>k237 hu a3
   let p14:=fun hu=>k476 hu p7 p12 p13
   let p15:=nn (fun hu=>k32 hu p0 p14)
   let p16:=fun hu=>k299 hu p15
   let p17:=fun hu=>k312 hu
   let p18:=fun hu=>k108 a2 hu
   let p19:=nn (fun hu=>k74 hu p18 a1)
   let p20:=fun hu=>k167 hu p19
   let p21:=nn (fun hu=>k8 p20 a0 hu)
   let p22:=fun hu=>k112 p21 hu
   let p23:=nn (fun hu=>k20 p17 hu p22)
   let p24:=fun hu=>k131 hu p23
   let p25:=fun hu=>k475 p16 hu p24 a3 a4
   let p26:=fun hu=>k190 hu a3
   let p27:=nn (fun hu=>k26 p16 p26 hu)
   let p28:=fun hu=>k218 hu p27
   let p29:=fun hu=>k352 hu p24 p28
   let p30:=fun hu=>k309 hu
   let p31:=fun hu=>k184 p1 hu
   let p32:=nn (fun hu=>k72 p30 p31 hu)
   let p33:=fun hu=>k138 hu p32
   let p34:=fun hu=>k280 hu a3
   let p35:=fun hu=>k351 hu p16 p34 a4
   k387 p25 p29 p33 a0 p35 a1
  have k486:c 50 ≠ 2 → c 33 = 1 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k311 hu
   let p1:=nn (fun hu=>k483 hu a1 a2 a3)
   let p2:=fun hu=>k113 p1 hu
   let p3:=nn (fun hu=>k73 p0 p2 hu)
   let p4:=fun hu=>k120 hu p3
   let p5:=fun hu=>k48 hu a1
   let p6:=fun hu=>k125 hu a1
   let p7:=nn (fun hu=>k440 p1 p5 p6 hu)
   let p8:=fun hu=>k484 hu a0 p4 p7 a2
   let p9:=nn (fun hu=>k485 hu a0 a1 a2 a3)
   let p10:=nn (fun hu=>k379 p9 hu a0)
   let p11:=fun hu=>k394 hu
   let p12:=fun hu=>k154 hu p7
   let p13:=nn (fun hu=>k368 p10 hu p11 p12)
   let p14:=fun hu=>k6 p13 hu
   let p15:=fun hu=>k82 p13 hu
   let p16:=fun hu=>k421 hu p8 p14 p15
   let p17:=fun hu=>k150 hu p1
   let p18:=nn (fun hu=>k44 p8 p17 hu)
   let p19:=fun hu=>k260 p18 hu
   let p20:=nn (fun hu=>k55 hu p16 p19)
   let p21:=fun hu=>k97 hu p20
   let p22:=fun hu=>k230 hu a2
   let p23:=nn (fun hu=>k11 p21 p22 hu)
   let p24:=fun hu=>k322 hu
   let p25:=fun hu=>k200 hu p7
   let p26:=nn (fun hu=>k354 p13 hu p25)
   let p27:=fun hu=>k277 p26 hu
   let p28:=nn (fun hu=>k14 p24 p27 hu)
   k188 p23 p28
  have k487:c 33 = 1 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k140 hu a0
   let p2:=nn (fun hu=>k486 hu a0 a1 a2)
   let p3:=fun hu=>k96 hu p2
   let p4:=fun hu=>k443 hu p1 p3
   let p5:=fun hu=>k169 hu p2
   let p6:=fun hu=>k472 p4 p5 hu a0
   let p7:=fun hu=>k190 hu a1
   let p8:=nn (fun hu=>k26 p6 p7 hu)
   let p9:=fun hu=>k301 p8 hu
   let p10:=nn (fun hu=>k32 hu p0 p9)
   let p11:=fun hu=>k127 p10 hu
   let p12:=fun hu=>k237 hu a1
   let p13:=nn (fun hu=>k62 p11 p12 hu)
   let p14:=fun hu=>k125 hu a0
   let p15:=nn (fun hu=>k483 hu a0 a1 a2)
   let p16:=fun hu=>k48 hu a0
   let p17:=nn (fun hu=>k440 p15 p16 p14 hu)
   let p18:=fun hu=>k154 hu p17
   let p19:=nn (fun hu=>k23 hu p14 p18)
   let p20:=fun hu=>k267 hu p2
   let p21:=fun hu=>k394 hu
   let p22:=nn (fun hu=>k332 p19 hu p20 p21)
   let p23:=fun hu=>k200 hu p17
   let p24:=nn (fun hu=>k354 p22 hu p23)
   let p25:=fun hu=>k288 p24 hu
   let p26:=fun hu=>k69 hu a1
   let p27:=nn (fun hu=>k376 p13 p25 p26 hu)
   let p28:=fun hu=>k322 hu
   let p29:=fun hu=>k277 p24 hu
   let p30:=nn (fun hu=>k14 p28 p29 hu)
   k188 p27 p30
  have k488:c 52 = 2 → c 46 ≠ 0 → c 32 ≠ 0 → c 50 = 2 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k237 hu a4
   let p1:=fun hu=>k190 hu a4
   let p2:=fun hu=>k487 hu a4 a5
   let p3:=fun hu=>k109 hu a3
   let p4:=nn (fun hu=>k47 hu p2 p3)
   let p5:=fun hu=>k212 hu a0
   let p6:=nn (fun hu=>k331 p4 hu p5)
   let p7:=fun hu=>k96 hu a3
   let p8:=nn (fun hu=>k453 p6 hu p7)
   let p9:=fun hu=>k280 hu a4
   let p10:=nn (fun hu=>k353 p8 p9 a5 p7 hu)
   let p11:=fun hu=>k218 p10 hu
   let p12:=nn (fun hu=>k26 hu p1 p11)
   let p13:=fun hu=>k299 p12 hu
   let p14:=fun hu=>k464 hu
   let p15:=nn (fun hu=>k32 p13 p14 hu)
   let p16:=fun hu=>k129 p15 hu
   let p17:=nn (fun hu=>k62 hu p0 p16)
   let p18:=fun hu=>k155 hu p17
   let p19:=fun hu=>k313 hu
   let p20:=fun hu=>k148 hu p15
   let p21:=nn (fun hu=>k4 p19 hu p20)
   let p22:=fun hu=>k263 p21 hu
   let p23:=fun hu=>k200 hu a0
   let p24:=nn (fun hu=>k65 a1 hu p23)
   let p25:=fun hu=>k174 hu p24
   let p26:=nn (fun hu=>k44 a2 p25 hu)
   let p27:=fun hu=>k165 hu p26
   k22 p18 p22 p27
  have k489:c 32 = 2 → c 45 ≠ 0 → c 50 = 2 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k237 hu a3
   let p1:=fun hu=>k190 hu a3
   let p2:=fun hu=>k487 hu a3 a4
   let p3:=fun hu=>k109 hu a2
   let p4:=nn (fun hu=>k47 hu p2 p3)
   let p5:=fun hu=>k309 hu
   let p6:=fun hu=>k151 a0 hu
   let p7:=nn (fun hu=>k63 a1 hu p6)
   let p8:=fun hu=>k184 p7 hu
   let p9:=nn (fun hu=>k72 p5 p8 hu)
   let p10:=fun hu=>k138 hu p9
   let p11:=nn (fun hu=>k331 p4 hu p10)
   let p12:=fun hu=>k96 hu a2
   let p13:=nn (fun hu=>k453 p11 hu p12)
   let p14:=fun hu=>k280 hu a3
   let p15:=nn (fun hu=>k353 p13 p14 a4 p12 hu)
   let p16:=fun hu=>k218 p15 hu
   let p17:=nn (fun hu=>k26 hu p1 p16)
   let p18:=fun hu=>k299 p17 hu
   let p19:=fun hu=>k464 hu
   let p20:=nn (fun hu=>k32 p18 p19 hu)
   let p21:=fun hu=>k129 p20 hu
   let p22:=nn (fun hu=>k62 hu p0 p21)
   let p23:=fun hu=>k155 hu p22
   let p24:=fun hu=>k313 hu
   let p25:=fun hu=>k148 hu p20
   let p26:=nn (fun hu=>k4 p24 hu p25)
   let p27:=fun hu=>k263 p26 hu
   let p28:=fun hu=>k165 hu a0
   k22 p23 p27 p28
  have k490:c 2 ≠ 2 → c 32 ≠ 0 → c 2 ≠ 1 → c 52 ≠ 1 → c 50 = 2 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k314 hu
   let p1:=nn (fun hu=>k5 hu a2 a0)
   let p2:=fun hu=>k81 p1 hu
   let p3:=fun hu=>k488 hu p2 a1 a4 a5 a6
   let p4:=nn (fun hu=>k77 hu a3 p3)
   let p5:=fun hu=>k210 hu p4
   let p6:=fun hu=>k181 hu p4
   let p7:=fun hu=>k489 hu p6 a4 a5 a6
   let p8:=nn (fun hu=>k44 a1 hu p7)
   let p9:=fun hu=>k150 p8 hu
   let p10:=fun hu=>k447 hu p9 p3
   let p11:=nn (fun hu=>k43 p5 p10 hu)
   let p12:=fun hu=>k291 hu p11
   let p13:=nn (fun hu=>k19 p0 hu p12)
   let p14:=fun hu=>k261 p13 hu
   let p15:=fun hu=>k96 hu a4
   let p16:=fun hu=>k443 hu p14 p15
   let p17:=fun hu=>k190 hu a5
   let p18:=fun hu=>k69 hu a5
   let p19:=fun hu=>k174 p8 hu
   let p20:=nn (fun hu=>k437 p18 p19 p9 p17 a0 hu)
   let p21:=fun hu=>k301 hu p20
   let p22:=nn (fun hu=>k26 hu p17 p21)
   let p23:=fun hu=>k469 hu p16 p22 p14
   let p24:=nn (fun hu=>k51 p23 hu p15)
   let p25:=fun hu=>k269 p24 hu
   let p26:=nn (fun hu=>k470 hu p25 p16 p22)
   let p27:=fun hu=>k325 hu
   let p28:=fun hu=>k216 hu p22
   let p29:=fun hu=>k465 hu
   let p30:=nn (fun hu=>k13 p28 p29 hu)
   let p31:=fun hu=>k193 p30 hu
   let p32:=nn (fun hu=>k15 p27 hu p31)
   let p33:=fun hu=>k254 p32 hu
   let p34:=fun hu=>k169 hu a4
   k344 p26 p33 p34
  have k491:c 32 ≠ 0 → c 2 ≠ 1 → c 52 ≠ 1 → c 50 = 2 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k487 hu a4 a5
   let p1:=fun hu=>k109 hu a3
   let p2:=nn (fun hu=>k47 hu p0 p1)
   let p3:=fun hu=>k280 hu a4
   let p4:=fun hu=>k96 hu a3
   let p5:=fun hu=>k464 hu
   let p6:=nn (fun hu=>k490 hu a0 a1 a2 a3 a4 a5)
   let p7:=fun hu=>k237 hu a4
   let p8:=fun hu=>k476 hu p6 a0 p7
   let p9:=nn (fun hu=>k32 hu p5 p8)
   let p10:=fun hu=>k299 hu p9
   let p11:=fun hu=>k190 hu a4
   let p12:=nn (fun hu=>k26 p10 p11 hu)
   let p13:=fun hu=>k218 hu p12
   let p14:=fun hu=>k353 hu p3 a5 p4 p13
   let p15:=fun hu=>k453 hu p14 p4
   let p16:=nn (fun hu=>k331 p2 p15 hu)
   let p17:=fun hu=>k212 p16 hu
   let p18:=nn (fun hu=>k77 hu a2 p17)
   let p19:=fun hu=>k69 hu a4
   let p20:=fun hu=>k431 hu p19 p11 p8
   let p21:=fun hu=>k324 hu
   let p22:=fun hu=>k293 p6 hu
   let p23:=nn (fun hu=>k50 p21 hu p22)
   let p24:=fun hu=>k122 hu p23
   let p25:=fun hu=>k127 p9 hu
   let p26:=nn (fun hu=>k62 p25 p7 hu)
   let p27:=fun hu=>k90 hu p26
   let p28:=fun hu=>k309 hu
   let p29:=fun hu=>k138 p16 hu
   let p30:=nn (fun hu=>k72 p28 hu p29)
   let p31:=fun hu=>k184 hu p30
   k405 p18 p20 p24 p27 p31
  have k492:c 22 ≠ 2 → c 32 = 0 → c 33 = 0 → c 35 ≠ 2 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k309 hu
   let p1:=fun hu=>k69 hu a4
   let p2:=fun hu=>k190 hu a4
   let p3:=fun hu=>k431 hu p1 p2 a0
   let p4:=nn (fun hu=>k433 a1 p3 hu)
   let p5:=fun hu=>k184 p4 hu
   let p6:=nn (fun hu=>k72 p0 p5 hu)
   let p7:=fun hu=>k138 hu p6
   let p8:=nn (fun hu=>k331 a2 hu p7)
   let p9:=fun hu=>k280 hu a4
   let p10:=fun hu=>k464 hu
   let p11:=nn (fun hu=>k32 hu p10 a0)
   let p12:=fun hu=>k299 hu p11
   let p13:=nn (fun hu=>k26 p12 p2 hu)
   let p14:=fun hu=>k218 hu p13
   let p15:=fun hu=>k353 hu p9 a5 a3 p14
   k453 p8 p15 a3
  have k493:c 50 = 2 → c 17 ≠ 2 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 hu
   let p1:=fun hu=>k487 hu a2 a3
   let p2:=fun hu=>k109 hu a0
   let p3:=nn (fun hu=>k47 hu p1 p2)
   let p4:=fun hu=>k213 hu p3
   let p5:=fun hu=>k311 hu
   let p6:=fun hu=>k124 hu p3
   let p7:=nn (fun hu=>k23 p6 hu a1)
   let p8:=fun hu=>k272 hu p7
   let p9:=fun hu=>k153 p7 hu
   let p10:=nn (fun hu=>k491 hu p8 p9 a0 a2 a3)
   let p11:=fun hu=>k163 hu p10
   let p12:=fun hu=>k313 hu
   let p13:=fun hu=>k96 hu a0
   let p14:=nn (fun hu=>k492 hu p10 p3 p13 a2 a3)
   let p15:=fun hu=>k148 hu p14
   let p16:=nn (fun hu=>k4 p12 hu p15)
   let p17:=fun hu=>k263 p16 hu
   let p18:=nn (fun hu=>k22 p11 p17 hu)
   let p19:=fun hu=>k120 p18 hu
   let p20:=nn (fun hu=>k73 p5 hu p19)
   let p21:=fun hu=>k113 hu p20
   let p22:=fun hu=>k149 p10 hu
   let p23:=nn (fun hu=>k63 p22 p21 hu)
   let p24:=fun hu=>k183 p23 hu
   let p25:=fun hu=>k447 hu p21 p24
   let p26:=nn (fun hu=>k43 p4 p25 hu)
   let p27:=fun hu=>k291 hu p26
   let p28:=nn (fun hu=>k19 p0 hu p27)
   let p29:=fun hu=>k261 p28 hu
   let p30:=fun hu=>k443 hu p29 p13
   let p31:=fun hu=>k190 hu a2
   let p32:=fun hu=>k301 hu p14
   let p33:=nn (fun hu=>k26 hu p31 p32)
   let p34:=fun hu=>k469 hu p30 p33 p29
   let p35:=nn (fun hu=>k51 p34 hu p13)
   let p36:=fun hu=>k325 hu
   let p37:=fun hu=>k216 hu p33
   let p38:=fun hu=>k465 hu
   let p39:=nn (fun hu=>k13 p37 p38 hu)
   let p40:=fun hu=>k193 p39 hu
   let p41:=nn (fun hu=>k15 p36 hu p40)
   let p42:=fun hu=>k254 p41 hu
   let p43:=fun hu=>k169 hu a0
   let p44:=fun hu=>k344 hu p42 p43
   let p45:=nn (fun hu=>k470 p44 hu p30 p33)
   k269 p35 p45
  have k494:c 35 = 1 → c 24 ≠ 1 → c 31 ≠ 1 → c 52 ≠ 2 → c 19 = 0 → c 46 ≠ 0 → c 50 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k95 a0 hu
   let p1:=nn (fun hu=>k74 hu p0 a6)
   let p2:=fun hu=>k107 hu p1
   let p3:=nn (fun hu=>k47 p2 a7 hu)
   let p4:=fun hu=>k215 hu p3
   let p5:=nn (fun hu=>k43 hu a2 p4)
   let p6:=fun hu=>k308 hu
   let p7:=fun hu=>k269 a0 hu
   let p8:=nn (fun hu=>k470 hu p7 a1 a4)
   let p9:=fun hu=>k325 hu
   let p10:=fun hu=>k216 hu a4
   let p11:=fun hu=>k465 hu
   let p12:=nn (fun hu=>k13 p10 p11 hu)
   let p13:=fun hu=>k193 p12 hu
   let p14:=nn (fun hu=>k15 p9 hu p13)
   let p15:=fun hu=>k254 p14 hu
   let p16:=nn (fun hu=>k344 p8 p15 hu)
   let p17:=fun hu=>k298 p16 hu
   let p18:=nn (fun hu=>k42 p6 hu p17)
   let p19:=fun hu=>k171 p18 hu
   let p20:=nn (fun hu=>k399 p5 hu p19 a6 a3)
   let p21:=fun hu=>k210 p5 hu
   let p22:=nn (fun hu=>k77 p21 hu a3)
   let p23:=fun hu=>k199 hu p22
   let p24:=nn (fun hu=>k65 a5 p23 hu)
   k83 p20 p24
  have k495:c 35 ≠ 2 → c 35 ≠ 1 → c 24 ≠ 1 → c 19 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k51 hu a1 a0)
   let p1:=fun hu=>k453 hu a2 a0
   k469 p0 a2 a3 p1
  have k496:c 39 = 1 → c 24 ≠ 1 → c 19 = 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k216 hu a2
   let p2:=fun hu=>k465 hu
   let p3:=nn (fun hu=>k13 p1 p2 hu)
   let p4:=fun hu=>k193 p3 hu
   let p5:=nn (fun hu=>k15 p0 hu p4)
   let p6:=fun hu=>k254 p5 hu
   let p7:=fun hu=>k308 hu
   let p8:=fun hu=>k171 hu a0
   let p9:=nn (fun hu=>k42 p7 p8 hu)
   let p10:=fun hu=>k298 hu p9
   let p11:=fun hu=>k344 hu p6 p10
   let p12:=fun hu=>k266 a0 hu
   let p13:=nn (fun hu=>k74 hu p12 a3)
   let p14:=fun hu=>k167 hu p13
   let p15:=nn (fun hu=>k8 p14 hu p10)
   let p16:=fun hu=>k242 p15 hu
   k470 p11 p16 a1 a2
  have k497:c 31 = 0 → c 39 ≠ 1 → c 52 ≠ 2 → c 46 ≠ 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=nn (fun hu=>k77 p0 hu a2)
   let p2:=fun hu=>k199 hu p1
   let p3:=nn (fun hu=>k399 a0 hu a1 a4 a2)
   let p4:=fun hu=>k83 p3 hu
   k65 a3 p2 p4
  have k498:c 24 ≠ 1 → c 31 ≠ 1 → c 33 ≠ 1 → c 52 ≠ 2 → c 19 = 0 → c 46 ≠ 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k496 hu a0 a4 a6
   let p1:=fun hu=>k497 hu p0 a3 a5 a6
   let p2:=nn (fun hu=>k43 p1 a1 hu)
   let p3:=fun hu=>k215 p2 hu
   let p4:=nn (fun hu=>k47 hu a2 p3)
   let p5:=fun hu=>k139 hu p4
   let p6:=fun hu=>k314 hu
   let p7:=fun hu=>k291 hu p2
   let p8:=nn (fun hu=>k19 p6 hu p7)
   let p9:=fun hu=>k261 p8 hu
   let p10:=fun hu=>k494 hu a0 a1 a3 a4 a5 a6 a2
   let p11:=nn (fun hu=>k495 hu p10 a0 a4)
   let p12:=fun hu=>k162 hu p11
   k40 p5 p9 p12
  have k499:c 31 = 2 → c 29 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k215 a0 hu
   let p1:=nn (fun hu=>k47 hu a2 p0)
   let p2:=fun hu=>k139 hu p1
   let p3:=fun hu=>k314 hu
   let p4:=fun hu=>k291 hu a0
   let p5:=nn (fun hu=>k19 p3 hu p4)
   let p6:=fun hu=>k261 p5 hu
   k40 p2 p6 a1
  have k500:c 22 = 2 → c 32 = 0 → c 50 ≠ 2 → c 33 ≠ 1 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k301 hu a0
   let p2:=nn (fun hu=>k26 hu a4 p1)
   let p3:=fun hu=>k216 hu p2
   let p4:=fun hu=>k465 hu
   let p5:=nn (fun hu=>k13 p3 p4 hu)
   let p6:=fun hu=>k193 p5 hu
   let p7:=nn (fun hu=>k15 p0 hu p6)
   let p8:=fun hu=>k254 p7 hu
   let p9:=fun hu=>k308 hu
   let p10:=fun hu=>k311 hu
   let p11:=fun hu=>k163 hu a1
   let p12:=fun hu=>k313 hu
   let p13:=fun hu=>k148 hu a0
   let p14:=nn (fun hu=>k4 p12 hu p13)
   let p15:=fun hu=>k263 p14 hu
   let p16:=nn (fun hu=>k22 p11 p15 hu)
   let p17:=fun hu=>k120 p16 hu
   let p18:=nn (fun hu=>k73 p10 hu p17)
   let p19:=fun hu=>k113 hu p18
   let p20:=fun hu=>k149 a1 hu
   let p21:=nn (fun hu=>k63 p20 p19 hu)
   let p22:=fun hu=>k183 p21 hu
   let p23:=fun hu=>k447 hu p19 p22
   let p24:=fun hu=>k307 hu
   let p25:=fun hu=>k173 a1 hu
   let p26:=nn (fun hu=>k498 hu p23 a3 p22 p2 p25 a2)
   let p27:=fun hu=>k115 hu p26
   let p28:=nn (fun hu=>k10 p24 p27 hu)
   let p29:=fun hu=>k93 p28 hu
   let p30:=fun hu=>k499 hu p29 a3
   let p31:=nn (fun hu=>k43 hu p23 p30)
   let p32:=nn (fun hu=>k497 p31 hu p22 p25 a2)
   let p33:=fun hu=>k171 hu p32
   let p34:=nn (fun hu=>k42 p9 p33 hu)
   let p35:=fun hu=>k298 hu p34
   let p36:=fun hu=>k344 hu p8 p35
   let p37:=fun hu=>k266 p32 hu
   let p38:=nn (fun hu=>k74 hu p37 a2)
   let p39:=fun hu=>k167 hu p38
   let p40:=nn (fun hu=>k8 p39 hu p35)
   let p41:=fun hu=>k242 p40 hu
   let p42:=fun hu=>k94 hu p38
   let p43:=fun hu=>k245 p26 hu
   let p44:=nn (fun hu=>k51 p42 p43 hu)
   let p45:=fun hu=>k270 p44 hu
   k52 p36 p41 p45
  have k501:c 32 = 0 → c 50 ≠ 2 → c 17 ≠ 2 → c 33 ≠ 1 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k69 hu a4
   let p1:=fun hu=>k190 hu a4
   let p2:=fun hu=>k500 hu a0 a1 a3 p1
   let p3:=fun hu=>k431 hu p0 p1 p2
   let p4:=nn (fun hu=>k433 a0 p3 hu)
   let p5:=fun hu=>k182 p4 hu
   let p6:=fun hu=>k484 a0 a1 p3 hu a4
   let p7:=nn (fun hu=>k77 hu p5 p6)
   let p8:=fun hu=>k152 hu p7
   let p9:=nn (fun hu=>k23 p8 hu a2)
   let p10:=fun hu=>k233 p9 hu
   let p11:=fun hu=>k379 hu p10 a1
   let p12:=fun hu=>k309 hu
   let p13:=fun hu=>k184 p4 hu
   let p14:=nn (fun hu=>k72 p12 p13 hu)
   let p15:=fun hu=>k138 hu p14
   let p16:=fun hu=>k464 hu
   let p17:=nn (fun hu=>k32 hu p16 p2)
   let p18:=fun hu=>k299 hu p17
   let p19:=nn (fun hu=>k26 p18 p1 hu)
   let p20:=fun hu=>k218 hu p19
   let p21:=fun hu=>k380 hu p11 a1 p15 p20
   let p22:=fun hu=>k196 p19 hu
   let p23:=nn (fun hu=>k34 hu p21 p22)
   let p24:=fun hu=>k280 hu a4
   let p25:=fun hu=>k465 hu
   let p26:=nn (fun hu=>k13 hu p25 p20)
   let p27:=fun hu=>k247 p26 hu
   let p28:=fun hu=>k403 hu p18 p27 p21 p15 p11 a1
   let p29:=nn (fun hu=>k58 hu p24 p28)
   k302 p23 p29
  have k502:c 4 ≠ 1 → c 7 ≠ 2 → c 23 ≠ 2 → c 19 ≠ 0 → c 31 ≠ 2 → c 50 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k380 hu a0 a5 a4 a1
   let p1:=nn (fun hu=>k34 hu p0 a2)
   let p2:=fun hu=>k398 hu a4 a0 a5 a1
   let p3:=fun hu=>k403 hu a3 p2 p0 a4 a0 a5
   let p4:=nn (fun hu=>k58 hu a6 p3)
   k302 p1 p4
  have k503:c 19 ≠ 0 → c 31 ≠ 2 → c 32 ≠ 0 → c 50 ≠ 2 → c 17 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k190 hu a5
   let p1:=nn (fun hu=>k26 a0 p0 hu)
   let p2:=fun hu=>k218 hu p1
   let p3:=fun hu=>k196 p1 hu
   let p4:=fun hu=>k280 hu a5
   let p5:=nn (fun hu=>k502 hu p2 p3 a0 a1 a3 p4)
   let p6:=nn (fun hu=>k379 p5 hu a3)
   let p7:=fun hu=>k394 hu
   let p8:=nn (fun hu=>k368 p6 hu p7 a4)
   let p9:=fun hu=>k69 hu a5
   let p10:=fun hu=>k82 p8 hu
   let p11:=fun hu=>k6 p8 hu
   let p12:=fun hu=>k301 p1 hu
   let p13:=nn (fun hu=>k437 p9 p10 hu p0 p11 p12)
   let p14:=fun hu=>k168 p5 hu
   let p15:=nn (fun hu=>k74 hu p14 a3)
   let p16:=fun hu=>k107 hu p15
   let p17:=fun hu=>k233 hu p6
   let p18:=nn (fun hu=>k440 p13 p16 p17 hu)
   let p19:=fun hu=>k200 hu p18
   let p20:=nn (fun hu=>k354 p8 hu p19)
   let p21:=fun hu=>k322 hu
   let p22:=fun hu=>k237 hu a5
   let p23:=nn (fun hu=>k422 a2 p9 hu p11 p10 p22 p12)
   let p24:=fun hu=>k188 p23 hu
   let p25:=nn (fun hu=>k14 p21 hu p24)
   k277 p20 p25
  have k504:c 39 = 1 → c 19 = 0 → c 50 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k216 hu a1
   let p2:=fun hu=>k465 hu
   let p3:=nn (fun hu=>k13 p1 p2 hu)
   let p4:=fun hu=>k193 p3 hu
   let p5:=nn (fun hu=>k15 p0 hu p4)
   let p6:=fun hu=>k254 p5 hu
   let p7:=fun hu=>k308 hu
   let p8:=fun hu=>k171 hu a0
   let p9:=nn (fun hu=>k42 p7 p8 hu)
   let p10:=fun hu=>k298 hu p9
   let p11:=fun hu=>k344 hu p6 p10
   let p12:=fun hu=>k266 a0 hu
   let p13:=nn (fun hu=>k74 hu p12 a2)
   let p14:=fun hu=>k167 hu p13
   let p15:=nn (fun hu=>k8 p14 hu p10)
   let p16:=fun hu=>k242 p15 hu
   let p17:=fun hu=>k94 hu p13
   let p18:=nn (fun hu=>k496 a0 hu a1 a2)
   let p19:=fun hu=>k245 p18 hu
   let p20:=nn (fun hu=>k51 p17 p19 hu)
   let p21:=fun hu=>k270 p20 hu
   k52 p11 p16 p21
  have k505:c 31 ≠ 2 → c 32 ≠ 0 → c 50 ≠ 2 → c 17 ≠ 2 → c 47 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k503 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k299 p0 hu
   let p2:=fun hu=>k464 hu
   let p3:=nn (fun hu=>k32 p1 p2 hu)
   let p4:=fun hu=>k237 hu a4
   let p5:=fun hu=>k476 p3 hu a1 p4
   let p6:=fun hu=>k504 hu p0 a2
   let p7:=fun hu=>k394 hu
   let p8:=fun hu=>k364 hu p6 p7 a3
   let p9:=nn (fun hu=>k5 hu p8 p5)
   let p10:=fun hu=>k81 p9 hu
   let p11:=fun hu=>k129 p3 hu
   let p12:=nn (fun hu=>k62 hu p4 p11)
   let p13:=fun hu=>k155 hu p12
   let p14:=fun hu=>k313 hu
   let p15:=fun hu=>k148 hu p3
   let p16:=nn (fun hu=>k4 p14 hu p15)
   let p17:=fun hu=>k263 p16 hu
   let p18:=nn (fun hu=>k22 p13 p17 hu)
   let p19:=fun hu=>k165 p18 hu
   let p20:=nn (fun hu=>k44 a1 hu p19)
   let p21:=fun hu=>k174 p20 hu
   let p22:=nn (fun hu=>k65 p10 p21 hu)
   let p23:=fun hu=>k200 p22 hu
   let p24:=fun hu=>k399 hu p5 p6 a2 p23
   let p25:=fun hu=>k311 hu
   let p26:=fun hu=>k120 p18 hu
   let p27:=nn (fun hu=>k73 p25 hu p26)
   let p28:=fun hu=>k113 hu p27
   let p29:=fun hu=>k447 hu p28 p23
   k43 p24 p29 a0
  have k506:c 17 ≠ 2 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k69 hu a1
   let p1:=fun hu=>k190 hu a1
   let p2:=fun hu=>k493 hu a0 a1 a2
   let p3:=fun hu=>k487 hu a1 a2
   let p4:=fun hu=>k501 hu p2 a0 p3 a1
   let p5:=nn (fun hu=>k505 hu p4 p2 a0 a1)
   let p6:=nn (fun hu=>k499 p5 hu p3)
   let p7:=fun hu=>k162 p6 hu
   let p8:=fun hu=>k215 p5 hu
   let p9:=nn (fun hu=>k47 hu p3 p8)
   let p10:=fun hu=>k107 p9 hu
   let p11:=nn (fun hu=>k74 p10 hu p2)
   let p12:=fun hu=>k95 hu p11
   let p13:=fun hu=>k41 hu p6
   let p14:=fun hu=>k443 hu p13 p7
   let p15:=fun hu=>k495 p7 p12 p14 hu
   let p16:=nn (fun hu=>k26 p15 p1 hu)
   let p17:=fun hu=>k301 p16 hu
   let p18:=fun hu=>k431 hu p0 p1 p17
   let p19:=fun hu=>k309 hu
   let p20:=fun hu=>k138 p5 hu
   let p21:=nn (fun hu=>k72 p19 hu p20)
   let p22:=fun hu=>k184 hu p21
   let p23:=fun hu=>k212 p5 hu
   let p24:=fun hu=>k434 hu p18 p22 p23
   let p25:=nn (fun hu=>k437 p0 p24 p22 p1 hu p17)
   let p26:=fun hu=>k124 hu p9
   let p27:=nn (fun hu=>k23 p26 hu a0)
   let p28:=fun hu=>k153 p27 hu
   let p29:=nn (fun hu=>k77 hu p28 p23)
   let p30:=fun hu=>k198 hu p29
   let p31:=nn (fun hu=>k65 p30 p24 hu)
   k83 p25 p31
  have k507:c 22 ≠ 2 → c 31 = 2 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k69 hu a2
   let p1:=fun hu=>k190 hu a2
   let p2:=fun hu=>k431 hu p0 p1 a0
   let p3:=fun hu=>k309 hu
   let p4:=fun hu=>k138 a1 hu
   let p5:=nn (fun hu=>k72 p3 hu p4)
   let p6:=fun hu=>k184 hu p5
   let p7:=fun hu=>k212 a1 hu
   let p8:=fun hu=>k434 hu p2 p6 p7
   let p9:=nn (fun hu=>k506 hu a2 a3)
   let p10:=fun hu=>k273 hu p9
   k437 p0 p8 p6 p1 p10 a0
  have k508:c 31 = 2 → c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k487 hu a1 a2
   let p1:=nn (fun hu=>k499 a0 hu p0)
   let p2:=fun hu=>k162 p1 hu
   let p3:=fun hu=>k41 hu p1
   let p4:=fun hu=>k443 hu p3 p2
   let p5:=fun hu=>k190 hu a1
   let p6:=nn (fun hu=>k507 hu a0 a1 a2)
   let p7:=fun hu=>k301 hu p6
   let p8:=nn (fun hu=>k26 hu p5 p7)
   let p9:=nn (fun hu=>k495 p2 hu p4 p8)
   let p10:=fun hu=>k269 p9 hu
   let p11:=nn (fun hu=>k470 hu p10 p4 p8)
   let p12:=fun hu=>k325 hu
   let p13:=fun hu=>k216 hu p8
   let p14:=fun hu=>k465 hu
   let p15:=nn (fun hu=>k13 p13 p14 hu)
   let p16:=fun hu=>k193 p15 hu
   let p17:=nn (fun hu=>k15 p12 hu p16)
   let p18:=fun hu=>k254 p17 hu
   let p19:=fun hu=>k215 a0 hu
   let p20:=nn (fun hu=>k47 hu p0 p19)
   let p21:=fun hu=>k107 p20 hu
   let p22:=fun hu=>k95 p9 hu
   let p23:=nn (fun hu=>k74 p21 p22 hu)
   let p24:=fun hu=>k169 hu p23
   k344 p11 p18 p24
  have k509:c 22 = 2 → c 16 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k62 hu a2 p0)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k313 hu
   let p4:=fun hu=>k148 hu a0
   let p5:=nn (fun hu=>k4 p3 hu p4)
   let p6:=fun hu=>k263 p5 hu
   k22 p2 p6 a1
  have k510:c 50 ≠ 2 → c 7 ≠ 2 → c 23 ≠ 2 → c 19 ≠ 0 → c 31 ≠ 2 → c 50 ≠ 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k74 a5 hu a0)
   let p1:=fun hu=>k168 hu p0
   k502 p1 a1 a2 a3 a4 a0 a6
  have k511:c 47 = 1 → c 47 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k487 hu a0 a1
   let p1:=nn (fun hu=>k506 hu a0 a1)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k47 hu p0 p2)
   let p4:=fun hu=>k508 hu a0 a1
   let p5:=nn (fun hu=>k331 p3 hu p4)
   let p6:=fun hu=>k280 hu a0
   let p7:=fun hu=>k464 hu
   let p8:=fun hu=>k311 hu
   let p9:=fun hu=>k213 hu p3
   let p10:=nn (fun hu=>k43 p9 hu p4)
   let p11:=fun hu=>k154 p1 hu
   let p12:=nn (fun hu=>k447 p10 hu p11)
   let p13:=fun hu=>k113 p12 hu
   let p14:=nn (fun hu=>k73 p8 p13 hu)
   let p15:=fun hu=>k120 hu p14
   let p16:=fun hu=>k237 hu a0
   let p17:=fun hu=>k509 hu p15 p16
   let p18:=nn (fun hu=>k32 hu p7 p17)
   let p19:=fun hu=>k299 hu p18
   let p20:=fun hu=>k190 hu a0
   let p21:=nn (fun hu=>k26 p19 p20 hu)
   let p22:=fun hu=>k218 hu p21
   let p23:=fun hu=>k196 p21 hu
   let p24:=fun hu=>k107 p3 hu
   let p25:=nn (fun hu=>k510 hu p22 p23 p19 p4 p24 p6)
   let p26:=fun hu=>k96 hu p25
   let p27:=fun hu=>k353 hu p6 a1 p26 p22
   k453 p5 p27 p26
  have k512:c 52 ≠ 2 → c 46 ≠ 1 → c 32 ≠ 0 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k447 a3 hu a0)
   let p1:=fun hu=>k150 hu p0
   let p2:=nn (fun hu=>k44 a2 p1 hu)
   let p3:=fun hu=>k211 a3 hu
   let p4:=nn (fun hu=>k77 hu p3 a0)
   let p5:=fun hu=>k198 hu p4
   let p6:=nn (fun hu=>k65 p5 a1 hu)
   k175 p2 p6
  have k513:c 38 = 0 → c 6 ≠ 2 → c 31 = 1 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k329 a0 hu a1)
   let p1:=fun hu=>k205 p0 hu
   let p2:=fun hu=>k258 hu a0
   let p3:=nn (fun hu=>k512 hu p1 p2 a2)
   let p4:=fun hu=>k200 hu p3
   let p5:=nn (fun hu=>k65 hu p1 p4)
   let p6:=fun hu=>k81 hu p5
   let p7:=fun hu=>k154 hu p3
   let p8:=nn (fun hu=>k23 a3 hu p7)
   let p9:=fun hu=>k272 hu p8
   let p10:=fun hu=>k324 hu
   let p11:=fun hu=>k122 p0 hu
   let p12:=nn (fun hu=>k50 p10 p11 hu)
   let p13:=fun hu=>k293 hu p12
   k5 p6 p9 p13
  have k514:c 33 = 0 → c 35 ≠ 2 → c 19 = 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k324 hu
   let p1:=fun hu=>k464 hu
   let p2:=fun hu=>k301 a2 hu
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k127 p3 hu
   let p5:=fun hu=>k511 hu a4
   let p6:=fun hu=>k323 hu
   let p7:=nn (fun hu=>k331 a0 hu a3)
   let p8:=nn (fun hu=>k453 p7 hu a1)
   let p9:=fun hu=>k218 hu a2
   let p10:=nn (fun hu=>k353 p8 hu a4 a1 p9)
   let p11:=fun hu=>k135 hu p10
   let p12:=nn (fun hu=>k37 p6 p11 hu)
   let p13:=fun hu=>k101 hu p12
   let p14:=fun hu=>k365 hu p4 p5 p13
   let p15:=fun hu=>k28 hu a2
   let p16:=fun hu=>k213 hu a0
   let p17:=nn (fun hu=>k43 p16 hu a3)
   let p18:=fun hu=>k124 hu a0
   let p19:=fun hu=>k513 hu p13 p17 p18
   let p20:=fun hu=>k309 hu
   let p21:=fun hu=>k137 p17 hu
   let p22:=nn (fun hu=>k72 p20 p21 hu)
   let p23:=fun hu=>k185 hu p22
   let p24:=nn (fun hu=>k384 p5 p15 hu p19 p13 p23 p2)
   let p25:=fun hu=>k174 p24 hu
   let p26:=fun hu=>k150 p24 hu
   let p27:=nn (fun hu=>k447 p17 p26 hu)
   let p28:=fun hu=>k200 hu p27
   let p29:=nn (fun hu=>k65 hu p25 p28)
   let p30:=fun hu=>k204 hu p29
   let p31:=nn (fun hu=>k362 hu p14 p30 p13)
   let p32:=fun hu=>k122 p31 hu
   let p33:=fun hu=>k81 hu p29
   let p34:=fun hu=>k154 hu p27
   let p35:=nn (fun hu=>k23 p18 hu p34)
   let p36:=fun hu=>k272 hu p35
   let p37:=nn (fun hu=>k5 p33 p36 hu)
   let p38:=fun hu=>k293 p37 hu
   k50 p0 p32 p38
  have k515:c 40 ≠ 2 → c 29 ≠ 1 → c 50 = 2 → c 7 ≠ 2 → c 47 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k279 hu a4
   let p1:=nn (fun hu=>k58 p0 hu a0)
   let p2:=fun hu=>k303 hu p1
   let p3:=fun hu=>k189 hu a4
   let p4:=nn (fun hu=>k348 hu p2 p3 a0 a1 a2 a3)
   let p5:=fun hu=>k96 hu a2
   let p6:=fun hu=>k443 hu a1 p5
   let p7:=fun hu=>k360 hu p2 a0
   k342 p4 p6 p7
  have k516:c 46 ≠ 2 → c 0 ≠ 1 → c 52 ≠ 0 → c 17 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 hu a1 a0
   let p1:=fun hu=>k394 hu
   let p2:=fun hu=>k332 hu p0 a4 p1
   let p3:=nn (fun hu=>k23 p2 a3 hu)
   let p4:=fun hu=>k273 hu p3
   let p5:=nn (fun hu=>k406 a0 p4 hu a1)
   let p6:=fun hu=>k154 p3 hu
   let p7:=nn (fun hu=>k77 a2 hu p6)
   k199 p5 p7
  have k517:c 50 = 2 → c 19 = 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k301 a1 hu
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=fun hu=>k96 hu a0
   let p5:=fun hu=>k514 hu p4 a1 a2 a3
   let p6:=fun hu=>k109 hu a0
   let p7:=nn (fun hu=>k47 p5 hu p6)
   let p8:=fun hu=>k140 hu p7
   let p9:=fun hu=>k218 hu a1
   let p10:=fun hu=>k511 hu a3
   let p11:=nn (fun hu=>k68 hu p10 a3)
   let p12:=nn (fun hu=>k515 hu p8 a0 p9 p11)
   let p13:=fun hu=>k125 hu p7
   let p14:=fun hu=>k322 hu
   let p15:=fun hu=>k229 hu p11
   let p16:=fun hu=>k323 hu
   let p17:=fun hu=>k136 hu p12
   let p18:=nn (fun hu=>k37 p16 hu p17)
   let p19:=fun hu=>k100 hu p18
   let p20:=nn (fun hu=>k11 p15 p19 hu)
   let p21:=fun hu=>k188 p20 hu
   let p22:=nn (fun hu=>k14 p14 hu p21)
   let p23:=fun hu=>k277 hu p22
   let p24:=fun hu=>k214 hu p7
   let p25:=nn (fun hu=>k43 hu p24 a2)
   let p26:=fun hu=>k210 p25 hu
   let p27:=fun hu=>k267 hu a0
   let p28:=nn (fun hu=>k516 hu p23 p26 p13 p27)
   let p29:=fun hu=>k200 p28 hu
   let p30:=fun hu=>k440 hu p5 p13 p29
   let p31:=fun hu=>k424 hu p3 p12 p30
   let p32:=fun hu=>k175 hu p28
   let p33:=nn (fun hu=>k44 p31 hu p32)
   let p34:=fun hu=>k206 hu p28
   let p35:=nn (fun hu=>k2 hu p23 p34)
   let p36:=fun hu=>k287 p35 hu
   let p37:=fun hu=>k99 p20 hu
   let p38:=nn (fun hu=>k55 p36 hu p37)
   k259 p33 p38
  have k518:c 6 = 2 → c 45 ≠ 1 → c 38 ≠ 0 → c 46 = 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=fun hu=>k511 hu p0
   let p2:=nn (fun hu=>k68 hu p1 p0)
   let p3:=fun hu=>k279 hu p2
   let p4:=fun hu=>k323 hu
   let p5:=fun hu=>k101 a0 hu
   let p6:=nn (fun hu=>k37 p4 hu p5)
   let p7:=fun hu=>k135 p6 hu
   let p8:=fun hu=>k99 a0 hu
   let p9:=nn (fun hu=>k55 a2 hu p8)
   let p10:=fun hu=>k83 hu a3
   let p11:=fun hu=>k67 hu a3
   let p12:=nn (fun hu=>k421 p9 hu p10 p11)
   let p13:=fun hu=>k424 p12 a4 hu a1
   k58 p3 p7 p13
  have k519:c 6 ≠ 2 → c 38 ≠ 0 → c 46 = 2 → c 19 = 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k511 hu a5
   let p1:=fun hu=>k28 hu a3
   let p2:=fun hu=>k200 a2 hu
   let p3:=fun hu=>k67 hu a2
   let p4:=fun hu=>k83 hu a2
   let p5:=nn (fun hu=>k68 hu p0 a5)
   let p6:=fun hu=>k279 hu p5
   let p7:=fun hu=>k323 hu
   let p8:=fun hu=>k229 hu p5
   let p9:=nn (fun hu=>k11 p8 hu a0)
   let p10:=fun hu=>k100 p9 hu
   let p11:=nn (fun hu=>k37 p7 p10 hu)
   let p12:=fun hu=>k136 p11 hu
   let p13:=nn (fun hu=>k58 p6 hu p12)
   let p14:=fun hu=>k303 hu p13
   let p15:=fun hu=>k517 hu a3 a4 a5
   let p16:=fun hu=>k218 hu a3
   let p17:=fun hu=>k363 hu p1 p14 p12 p15 p16
   let p18:=fun hu=>k399 hu p4 p17 p15 p2
   let p19:=nn (fun hu=>k43 p18 hu a4)
   let p20:=nn (fun hu=>k512 p2 p3 hu p19)
   let p21:=fun hu=>k45 p20 hu
   let p22:=nn (fun hu=>k447 p19 hu p2)
   let p23:=fun hu=>k64 p22 hu
   let p24:=fun hu=>k301 a3 hu
   k384 p0 p1 p21 a1 a0 p23 p24
  have k520:c 38 ≠ 0 → c 46 = 2 → c 19 = 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k519 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k464 hu
   let p2:=fun hu=>k301 a2 hu
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k127 p3 hu
   let p5:=nn (fun hu=>k518 p0 hu a0 a1 p4)
   let p6:=fun hu=>k517 hu a2 a3 a4
   let p7:=fun hu=>k218 hu a2
   let p8:=fun hu=>k196 a2 hu
   let p9:=fun hu=>k28 hu a2
   let p10:=fun hu=>k323 hu
   let p11:=fun hu=>k101 p0 hu
   let p12:=nn (fun hu=>k37 p10 hu p11)
   let p13:=fun hu=>k135 p12 hu
   let p14:=nn (fun hu=>k510 p6 p7 p8 p9 a3 hu p13)
   let p15:=fun hu=>k107 hu p14
   let p16:=fun hu=>k200 a1 hu
   let p17:=nn (fun hu=>k440 p5 p15 hu p16)
   let p18:=nn (fun hu=>k502 hu p7 p8 p9 a3 p6 p13)
   let p19:=nn (fun hu=>k379 p18 hu p6)
   k233 p17 p19
  have k521:c 46 = 2 → c 19 = 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 a0 hu
   let p1:=fun hu=>k67 hu a0
   let p2:=nn (fun hu=>k520 hu a0 a1 a2 a3)
   let p3:=fun hu=>k258 hu p2
   let p4:=fun hu=>k512 p0 p1 p3 hu
   let p5:=nn (fun hu=>k43 hu p4 a2)
   let p6:=fun hu=>k83 hu a0
   let p7:=fun hu=>k517 hu a1 a2 a3
   let p8:=nn (fun hu=>k399 p5 p6 hu p7 p0)
   let p9:=fun hu=>k28 hu a1
   let p10:=fun hu=>k323 hu
   let p11:=fun hu=>k97 hu p2
   let p12:=fun hu=>k322 hu
   let p13:=fun hu=>k287 hu p2
   let p14:=fun hu=>k206 hu a0
   let p15:=nn (fun hu=>k2 p13 hu p14)
   let p16:=fun hu=>k277 p15 hu
   let p17:=nn (fun hu=>k14 p12 p16 hu)
   let p18:=fun hu=>k188 hu p17
   let p19:=nn (fun hu=>k11 p11 hu p18)
   let p20:=fun hu=>k100 p19 hu
   let p21:=nn (fun hu=>k37 p10 p20 hu)
   let p22:=fun hu=>k136 p21 hu
   let p23:=fun hu=>k218 hu a1
   let p24:=nn (fun hu=>k363 p8 p9 hu p22 p7 p23)
   let p25:=fun hu=>k511 hu a3
   let p26:=nn (fun hu=>k68 hu p25 a3)
   let p27:=fun hu=>k279 hu p26
   let p28:=nn (fun hu=>k58 p27 hu p22)
   k303 p24 p28
  have k522:c 38 = 0 → c 39 ≠ 1 → c 6 ≠ 2 → c 52 ≠ 2 → c 50 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k329 a0 hu a2)
   let p1:=fun hu=>k205 p0 hu
   let p2:=fun hu=>k258 hu a0
   let p3:=fun hu=>k512 a3 p1 p2 hu
   let p4:=nn (fun hu=>k43 hu p3 a5)
   let p5:=fun hu=>k324 hu
   let p6:=fun hu=>k122 p0 hu
   let p7:=nn (fun hu=>k50 p5 p6 hu)
   let p8:=fun hu=>k293 hu p7
   k399 p4 p8 a1 a4 a3
  have k523:c 31 = 0 → c 39 ≠ 1 → c 0 ≠ 2 → c 52 ≠ 2 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k497 a0 a1 a3 hu a4)
   let p1:=fun hu=>k204 hu p0
   let p2:=nn (fun hu=>k2 p1 hu a2)
   let p3:=fun hu=>k324 hu
   let p4:=nn (fun hu=>k399 a0 hu a1 a4 a3)
   let p5:=fun hu=>k293 p4 hu
   let p6:=nn (fun hu=>k50 p3 hu p5)
   k122 p2 p6
  have k524:c 6 ≠ 2 → c 52 ≠ 2 → c 19 = 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k511 hu a4
   let p1:=fun hu=>k28 hu a2
   let p2:=nn (fun hu=>k68 hu p0 a4)
   let p3:=fun hu=>k279 hu p2
   let p4:=fun hu=>k323 hu
   let p5:=fun hu=>k229 hu p2
   let p6:=nn (fun hu=>k11 p5 hu a0)
   let p7:=fun hu=>k100 p6 hu
   let p8:=nn (fun hu=>k37 p4 p7 hu)
   let p9:=fun hu=>k136 p8 hu
   let p10:=nn (fun hu=>k58 p3 hu p9)
   let p11:=fun hu=>k303 hu p10
   let p12:=fun hu=>k517 hu a2 a3 a4
   let p13:=fun hu=>k218 hu a2
   let p14:=fun hu=>k363 hu p1 p11 p9 p12 p13
   let p15:=fun hu=>k322 hu
   let p16:=fun hu=>k187 p6 hu
   let p17:=nn (fun hu=>k14 p15 p16 hu)
   let p18:=fun hu=>k278 hu p17
   let p19:=fun hu=>k523 hu p14 p18 a1 p12
   let p20:=nn (fun hu=>k43 p19 hu a3)
   let p21:=nn (fun hu=>k447 p20 hu a1)
   let p22:=fun hu=>k150 hu p21
   let p23:=fun hu=>k522 hu p14 a0 a1 p12 a3
   let p24:=fun hu=>k64 p21 hu
   let p25:=fun hu=>k301 a2 hu
   k384 p0 p1 p22 p23 a0 p24 p25
  have k525:c 52 ≠ 2 → c 19 = 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k517 hu a1 a2 a3
   let p1:=fun hu=>k218 hu a1
   let p2:=fun hu=>k196 a1 hu
   let p3:=fun hu=>k28 hu a1
   let p4:=fun hu=>k323 hu
   let p5:=nn (fun hu=>k524 hu a0 a1 a2 a3)
   let p6:=fun hu=>k101 p5 hu
   let p7:=nn (fun hu=>k37 p4 hu p6)
   let p8:=fun hu=>k135 p7 hu
   let p9:=nn (fun hu=>k510 p0 p1 p2 p3 a2 hu p8)
   let p10:=fun hu=>k107 hu p9
   let p11:=nn (fun hu=>k502 hu p1 p2 p3 a2 p0 p8)
   let p12:=nn (fun hu=>k379 p11 hu p0)
   let p13:=fun hu=>k233 hu p12
   let p14:=fun hu=>k440 hu p10 p13 a0
   let p15:=fun hu=>k447 hu p14 a0
   let p16:=nn (fun hu=>k43 hu p15 a2)
   let p17:=fun hu=>k521 hu a1 a2 a3
   let p18:=fun hu=>k322 hu
   let p19:=fun hu=>k188 p5 hu
   let p20:=nn (fun hu=>k14 p18 hu p19)
   let p21:=fun hu=>k277 hu p20
   let p22:=fun hu=>k57 p12 hu
   let p23:=nn (fun hu=>k516 p17 p21 hu p13 p22)
   k210 p16 p23
  have k526:c 39 = 1 → c 52 ≠ 0 → c 46 ≠ 2 → c 50 ≠ 2 → c 22 ≠ 2 → c 7 ≠ 2 → c 47 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k189 hu a6
   let p1:=fun hu=>k279 hu a6
   let p2:=fun hu=>k233 hu a0
   let p3:=fun hu=>k57 a0 hu
   let p4:=nn (fun hu=>k516 a2 hu a1 p2 p3)
   let p5:=fun hu=>k322 hu
   let p6:=fun hu=>k277 p4 hu
   let p7:=nn (fun hu=>k14 p5 p6 hu)
   let p8:=fun hu=>k188 hu p7
   let p9:=fun hu=>k378 p4 hu p8 a2 a4
   let p10:=nn (fun hu=>k58 p1 hu p9)
   let p11:=fun hu=>k303 hu p10
   k363 a0 p0 p11 p9 a3 a5
  have k527:c 0 = 1 → c 2 ≠ 1 → c 46 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k65 hu p0 a2)
   let p2:=fun hu=>k81 hu p1
   let p3:=fun hu=>k324 hu
   let p4:=fun hu=>k122 a0 hu
   let p5:=nn (fun hu=>k50 p3 p4 hu)
   let p6:=fun hu=>k293 hu p5
   k5 p2 a1 p6
  have k528:c 19 = 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k525 hu a0 a1 a2)
   let p1:=fun hu=>k78 hu p0
   let p2:=fun hu=>k521 hu a0 a1 a2
   let p3:=fun hu=>k517 hu a0 a1 a2
   let p4:=fun hu=>k301 a0 hu
   let p5:=fun hu=>k218 hu a0
   let p6:=fun hu=>k511 hu a2
   let p7:=nn (fun hu=>k68 hu p6 a2)
   let p8:=fun hu=>k526 hu p1 p2 p3 p4 p5 p7
   let p9:=fun hu=>k394 hu
   let p10:=fun hu=>k154 hu p0
   let p11:=fun hu=>k364 hu p8 p9 p10
   let p12:=fun hu=>k527 hu p11 p2
   let p13:=fun hu=>k229 hu p7
   let p14:=fun hu=>k379 hu p8 p3
   let p15:=fun hu=>k380 hu p14 p3 a1 p5
   let p16:=fun hu=>k390 hu p6 p15 p14 p3 a1
   let p17:=nn (fun hu=>k11 p13 hu p16)
   let p18:=fun hu=>k98 p17 hu
   let p19:=nn (fun hu=>k362 p12 p18 hu p16)
   let p20:=fun hu=>k204 p19 hu
   let p21:=fun hu=>k28 hu a0
   let p22:=fun hu=>k329 hu p12 p16
   let p23:=fun hu=>k183 hu p0
   let p24:=nn (fun hu=>k384 p6 p21 hu p22 p16 p23 p4)
   let p25:=fun hu=>k174 p24 hu
   k65 p20 p25 p2
  have k529:c 16 = 2 → c 45 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k44 hu a2 p0)
   let p2:=fun hu=>k149 p1 hu
   let p3:=fun hu=>k311 hu
   let p4:=fun hu=>k120 a0 hu
   let p5:=nn (fun hu=>k73 p3 hu p4)
   let p6:=fun hu=>k113 hu p5
   k63 p2 p6 a1
  have k530:c 50 ≠ 2 → c 40 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k511 hu a4
   let p1:=nn (fun hu=>k68 hu p0 a4)
   let p2:=fun hu=>k189 hu p1
   let p3:=fun hu=>k528 hu a3 a4
   let p4:=nn (fun hu=>k26 p2 hu p3)
   let p5:=fun hu=>k379 hu a2 a0
   let p6:=nn (fun hu=>k388 p1 hu p5 a1 a4 a0 a3)
   k195 p4 p6
  have k531:c 40 ≠ 1 → c 52 ≠ 0 → c 46 ≠ 2 → c 0 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k530 hu a0 a4 a5 a6)
   let p1:=fun hu=>k267 hu p0
   let p2:=nn (fun hu=>k516 a2 a3 a1 hu p1)
   let p3:=fun hu=>k125 p2 hu
   let p4:=fun hu=>k109 hu p0
   let p5:=nn (fun hu=>k47 hu p3 p4)
   let p6:=nn (fun hu=>k331 p5 hu a5)
   let p7:=fun hu=>k96 hu p0
   let p8:=nn (fun hu=>k453 p6 hu p7)
   let p9:=fun hu=>k511 hu a6
   let p10:=nn (fun hu=>k68 hu p9 a6)
   let p11:=fun hu=>k189 hu p10
   let p12:=fun hu=>k351 hu p11 a0 a6
   let p13:=fun hu=>k528 hu a5 a6
   let p14:=nn (fun hu=>k26 p11 hu p13)
   let p15:=fun hu=>k195 p14 hu
   let p16:=fun hu=>k279 hu p10
   let p17:=nn (fun hu=>k58 p16 a0 hu)
   let p18:=fun hu=>k304 hu p17
   let p19:=nn (fun hu=>k34 hu p15 p18)
   let p20:=fun hu=>k104 hu p19
   let p21:=nn (fun hu=>k17 p20 p12 hu)
   let p22:=fun hu=>k253 p21 hu
   k330 p8 p12 p22
  have k532:c 52 = 2 → c 32 ≠ 1 → c 46 ≠ 2 → c 0 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k78 hu a0
   let p1:=nn (fun hu=>k531 hu p0 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k183 hu a0
   let p3:=fun hu=>k529 hu p2 a1
   let p4:=nn (fun hu=>k350 p1 a3 hu a6 p3 a2)
   let p5:=fun hu=>k511 hu a6
   let p6:=nn (fun hu=>k68 hu p5 a6)
   let p7:=fun hu=>k236 hu p6
   let p8:=nn (fun hu=>k365 p4 p7 p5 hu)
   let p9:=fun hu=>k323 hu
   let p10:=fun hu=>k135 hu p1
   let p11:=nn (fun hu=>k37 p9 p10 hu)
   k101 p8 p11
  have k533:c 40 ≠ 1 → c 33 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k511 hu a4
   let p1:=nn (fun hu=>k68 hu p0 a4)
   let p2:=fun hu=>k189 hu p1
   let p3:=fun hu=>k528 hu a3 a4
   let p4:=nn (fun hu=>k26 p2 hu p3)
   let p5:=fun hu=>k195 p4 hu
   let p6:=fun hu=>k279 hu p1
   let p7:=nn (fun hu=>k58 p6 a0 hu)
   let p8:=fun hu=>k304 hu p7
   let p9:=nn (fun hu=>k34 hu p5 p8)
   let p10:=fun hu=>k104 hu p9
   let p11:=fun hu=>k351 hu p2 a0 a4
   let p12:=nn (fun hu=>k17 p10 p11 hu)
   let p13:=fun hu=>k315 hu
   let p14:=nn (fun hu=>k530 hu a0 a2 a3 a4)
   let p15:=fun hu=>k109 hu p14
   let p16:=nn (fun hu=>k47 hu a1 p15)
   let p17:=nn (fun hu=>k331 p16 hu a3)
   let p18:=fun hu=>k96 hu p14
   let p19:=nn (fun hu=>k453 p17 hu p18)
   let p20:=fun hu=>k142 p19 hu
   let p21:=nn (fun hu=>k38 p13 p20 hu)
   k103 p12 p21
  have k534:c 40 = 1 → c 16 ≠ 2 → c 46 ≠ 2 → c 0 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k350 a0 a3 hu a4 a1 a2)
   let p1:=fun hu=>k280 a0 hu
   let p2:=nn (fun hu=>k68 hu p1 a4)
   let p3:=fun hu=>k236 hu p2
   let p4:=fun hu=>k323 hu
   let p5:=fun hu=>k135 hu a0
   let p6:=nn (fun hu=>k37 p4 p5 hu)
   let p7:=fun hu=>k101 hu p6
   k365 p0 p3 p1 p7
  have k535:c 46 = 1 → c 46 ≠ 2 → c 0 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=fun hu=>k174 hu a0
   let p2:=fun hu=>k532 hu p1 a1 a2 a3 a4 a5
   let p3:=nn (fun hu=>k77 hu p0 p2)
   let p4:=fun hu=>k210 hu p3
   let p5:=nn (fun hu=>k43 p4 hu a4)
   let p6:=fun hu=>k214 p5 hu
   let p7:=nn (fun hu=>k533 hu p6 a3 a4 a5)
   let p8:=nn (fun hu=>k534 p7 hu a1 a2 a5)
   let p9:=nn (fun hu=>k447 p5 hu p2)
   let p10:=fun hu=>k64 p9 hu
   k529 p8 p10 p1
  have k536:c 46 ≠ 2 → c 0 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k511 hu a4
   let p1:=nn (fun hu=>k68 hu p0 a4)
   let p2:=fun hu=>k236 hu p1
   let p3:=fun hu=>k535 hu a0 a1 a2 a3 a4
   let p4:=nn (fun hu=>k65 hu p3 a0)
   let p5:=fun hu=>k198 p4 hu
   let p6:=nn (fun hu=>k531 hu p5 a0 a1 a2 a3 a4)
   let p7:=nn (fun hu=>k534 p6 hu a0 a1 a4)
   let p8:=fun hu=>k157 p7 hu
   let p9:=nn (fun hu=>k62 p2 hu p8)
   let p10:=fun hu=>k89 hu p9
   let p11:=fun hu=>k204 hu p4
   let p12:=fun hu=>k323 hu
   let p13:=fun hu=>k135 hu p6
   let p14:=nn (fun hu=>k37 p12 p13 hu)
   let p15:=fun hu=>k101 hu p14
   k362 a1 p10 p11 p15
  have k537:c 31 = 0 → c 40 ≠ 2 → c 46 = 2 → c 39 ≠ 1 → c 23 ≠ 1 → c 47 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k213 a0 hu
   let p2:=fun hu=>k83 hu a2
   let p3:=fun hu=>k200 a2 hu
   let p4:=nn (fun hu=>k399 a0 p2 a3 hu p3)
   let p5:=fun hu=>k109 hu p4
   let p6:=nn (fun hu=>k47 p1 hu p5)
   let p7:=fun hu=>k140 hu p6
   let p8:=nn (fun hu=>k515 a1 p7 p4 hu a5)
   let p9:=fun hu=>k193 p8 hu
   let p10:=nn (fun hu=>k15 p0 hu p9)
   let p11:=fun hu=>k254 p10 hu
   let p12:=fun hu=>k169 hu p4
   let p13:=fun hu=>k344 hu p11 p12
   let p14:=fun hu=>k96 hu p4
   let p15:=fun hu=>k443 hu p7 p14
   let p16:=nn (fun hu=>k467 a4 a1 hu p13 p15 p11)
   let p17:=fun hu=>k222 p16 hu
   let p18:=fun hu=>k345 hu p17 p7
   let p19:=nn (fun hu=>k51 p18 hu p14)
   let p20:=fun hu=>k209 p16 hu
   let p21:=nn (fun hu=>k52 p13 hu p20)
   k269 p19 p21
  have k538:c 40 = 1 → c 0 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k536 hu a1 a2 a3 a4)
   let p1:=fun hu=>k200 p0 hu
   let p2:=fun hu=>k67 hu p0
   let p3:=fun hu=>k59 a0 hu
   let p4:=fun hu=>k303 hu a0
   let p5:=fun hu=>k280 a0 hu
   let p6:=nn (fun hu=>k68 hu p5 a4)
   let p7:=fun hu=>k537 hu p3 p0 a2 p4 p6
   let p8:=nn (fun hu=>k43 p7 hu a3)
   let p9:=nn (fun hu=>k512 p1 p2 hu p8)
   let p10:=fun hu=>k163 hu p9
   let p11:=fun hu=>k236 hu p6
   let p12:=fun hu=>k323 hu
   let p13:=fun hu=>k135 hu a0
   let p14:=nn (fun hu=>k37 p12 p13 hu)
   let p15:=fun hu=>k101 hu p14
   let p16:=fun hu=>k329 hu a1 p15
   let p17:=fun hu=>k365 hu p11 p5 p15
   let p18:=nn (fun hu=>k55 p16 p17 hu)
   let p19:=fun hu=>k90 p18 hu
   let p20:=nn (fun hu=>k62 p11 hu p19)
   let p21:=fun hu=>k156 hu p20
   let p22:=nn (fun hu=>k447 p8 hu p1)
   let p23:=fun hu=>k64 p22 hu
   let p24:=fun hu=>k45 p9 hu
   let p25:=fun hu=>k529 hu p23 p24
   k22 p10 p21 p25
  have k539:c 0 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k511 hu a3
   let p1:=nn (fun hu=>k68 hu p0 a3)
   let p2:=fun hu=>k229 hu p1
   let p3:=fun hu=>k538 hu a0 a1 a2 a3
   let p4:=nn (fun hu=>k533 p3 hu a1 a2 a3)
   let p5:=fun hu=>k48 hu p4
   let p6:=fun hu=>k125 hu p4
   let p7:=nn (fun hu=>k536 hu a0 a1 a2 a3)
   let p8:=fun hu=>k200 p7 hu
   let p9:=fun hu=>k440 hu p5 p6 p8
   let p10:=fun hu=>k206 hu p7
   let p11:=nn (fun hu=>k2 hu a0 p10)
   let p12:=fun hu=>k287 p11 hu
   let p13:=fun hu=>k236 hu p1
   let p14:=fun hu=>k518 hu p9 p12 p7 p13
   let p15:=nn (fun hu=>k11 p2 hu p14)
   let p16:=fun hu=>k323 hu
   let p17:=fun hu=>k279 hu p1
   let p18:=nn (fun hu=>k58 p17 p3 hu)
   let p19:=fun hu=>k136 hu p18
   let p20:=nn (fun hu=>k37 p16 hu p19)
   k100 p15 p20
  have k540:c 46 = 2 → c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k511 hu a3
   let p1:=nn (fun hu=>k68 hu p0 a3)
   let p2:=fun hu=>k189 hu p1
   let p3:=fun hu=>k200 a0 hu
   let p4:=fun hu=>k67 hu a0
   let p5:=fun hu=>k323 hu
   let p6:=fun hu=>k229 hu p1
   let p7:=fun hu=>k322 hu
   let p8:=nn (fun hu=>k539 hu a1 a2 a3)
   let p9:=fun hu=>k277 p8 hu
   let p10:=nn (fun hu=>k14 p7 p9 hu)
   let p11:=fun hu=>k188 hu p10
   let p12:=nn (fun hu=>k11 p6 hu p11)
   let p13:=fun hu=>k100 p12 hu
   let p14:=nn (fun hu=>k37 p5 p13 hu)
   let p15:=fun hu=>k136 p14 hu
   let p16:=fun hu=>k528 hu a2 a3
   let p17:=nn (fun hu=>k26 p2 hu p16)
   let p18:=fun hu=>k195 p17 hu
   let p19:=fun hu=>k537 hu p15 a0 a1 p18 p1
   let p20:=nn (fun hu=>k43 p19 hu a2)
   let p21:=nn (fun hu=>k512 p3 p4 hu p20)
   let p22:=fun hu=>k45 p21 hu
   let p23:=fun hu=>k258 p21 hu
   let p24:=nn (fun hu=>k447 p20 hu p3)
   let p25:=fun hu=>k64 p24 hu
   let p26:=nn (fun hu=>k384 p0 p2 p22 p23 p11 p25 hu)
   let p27:=fun hu=>k529 hu p25 p22
   let p28:=fun hu=>k163 hu p21
   let p29:=nn (fun hu=>k22 p28 hu p27)
   let p30:=fun hu=>k156 p29 hu
   k509 p26 p27 p30
  have k541:c 39 ≠ 1 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k511 hu a2
   let p1:=nn (fun hu=>k68 hu p0 a2)
   let p2:=fun hu=>k189 hu p1
   let p3:=fun hu=>k528 hu a1 a2
   let p4:=nn (fun hu=>k26 p2 hu p3)
   let p5:=fun hu=>k195 p4 hu
   let p6:=fun hu=>k323 hu
   let p7:=fun hu=>k229 hu p1
   let p8:=fun hu=>k322 hu
   let p9:=nn (fun hu=>k539 hu a0 a1 a2)
   let p10:=fun hu=>k277 p9 hu
   let p11:=nn (fun hu=>k14 p8 p10 hu)
   let p12:=fun hu=>k188 hu p11
   let p13:=nn (fun hu=>k11 p7 hu p12)
   let p14:=fun hu=>k100 p13 hu
   let p15:=nn (fun hu=>k37 p6 p14 hu)
   let p16:=fun hu=>k136 p15 hu
   let p17:=fun hu=>k325 hu
   let p18:=fun hu=>k540 hu a0 a1 a2
   let p19:=nn (fun hu=>k527 p9 hu p18)
   let p20:=fun hu=>k394 hu
   let p21:=nn (fun hu=>k364 p19 a0 p20 hu)
   let p22:=fun hu=>k154 p21 hu
   let p23:=fun hu=>k205 p9 hu
   let p24:=nn (fun hu=>k65 hu p23 p18)
   let p25:=fun hu=>k173 hu p24
   let p26:=fun hu=>k512 p22 p23 p25 hu
   let p27:=nn (fun hu=>k43 hu p26 a1)
   let p28:=fun hu=>k213 p27 hu
   let p29:=fun hu=>k126 p21 hu
   let p30:=nn (fun hu=>k47 p28 hu p29)
   let p31:=fun hu=>k140 hu p30
   let p32:=nn (fun hu=>k396 p21 p28 a0 hu)
   let p33:=nn (fun hu=>k515 p16 p31 p32 hu p1)
   let p34:=fun hu=>k193 p33 hu
   let p35:=nn (fun hu=>k15 p17 hu p34)
   let p36:=fun hu=>k254 p35 hu
   let p37:=fun hu=>k471 hu p21 p28
   let p38:=fun hu=>k344 hu p36 p37
   let p39:=fun hu=>k96 hu p32
   let p40:=fun hu=>k443 hu p31 p39
   let p41:=nn (fun hu=>k467 p5 p16 hu p38 p40 p36)
   let p42:=fun hu=>k222 p41 hu
   let p43:=fun hu=>k345 hu p42 p31
   let p44:=nn (fun hu=>k51 p43 hu p39)
   let p45:=fun hu=>k209 p41 hu
   let p46:=nn (fun hu=>k52 p38 hu p45)
   k269 p44 p46
  have k542:c 50 = 2 → c 29 ≠ 1 → c 40 ≠ 2 → c 4 ≠ 2 → c 23 ≠ 1 → c 47 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k325 hu
   let p1:=nn (fun hu=>k515 a2 a1 a0 hu a5)
   let p2:=fun hu=>k193 p1 hu
   let p3:=nn (fun hu=>k15 p0 hu p2)
   let p4:=fun hu=>k254 p3 hu
   let p5:=fun hu=>k344 hu p4 a3
   let p6:=fun hu=>k96 hu a0
   let p7:=fun hu=>k443 hu a1 p6
   let p8:=nn (fun hu=>k467 a4 a2 hu p5 p7 p4)
   let p9:=fun hu=>k222 p8 hu
   let p10:=fun hu=>k345 hu p9 a1
   let p11:=nn (fun hu=>k51 p10 hu p6)
   let p12:=fun hu=>k209 p8 hu
   let p13:=nn (fun hu=>k52 p5 hu p12)
   k269 p11 p13
  have k543:c 29 ≠ 1 → c 40 ≠ 2 → c 39 = 1 → c 23 ≠ 1 → c 47 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k189 hu a4
   let p2:=fun hu=>k308 hu
   let p3:=fun hu=>k171 hu a2
   let p4:=nn (fun hu=>k42 p2 p3 hu)
   let p5:=fun hu=>k298 hu p4
   let p6:=fun hu=>k542 hu a0 a1 p5 a3 a4
   let p7:=nn (fun hu=>k363 a2 p1 a3 a1 p6 hu)
   let p8:=fun hu=>k193 p7 hu
   let p9:=nn (fun hu=>k15 p0 hu p8)
   let p10:=fun hu=>k254 p9 hu
   let p11:=fun hu=>k344 hu p10 p5
   let p12:=fun hu=>k266 a2 hu
   let p13:=nn (fun hu=>k74 hu p12 p6)
   let p14:=fun hu=>k167 hu p13
   let p15:=nn (fun hu=>k8 p14 hu p5)
   let p16:=fun hu=>k242 p15 hu
   let p17:=nn (fun hu=>k52 p11 p16 hu)
   let p18:=fun hu=>k209 hu p17
   let p19:=fun hu=>k270 hu p17
   let p20:=fun hu=>k443 hu a0 p19
   k467 a3 a1 p18 p11 p20 p10
  have k544:c 50 ≠ 2 → c 35 ≠ 1 → c 40 ≠ 2 → c 39 = 1 → c 23 ≠ 1 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k325 hu
   let p1:=nn (fun hu=>k363 a3 a5 a4 a2 a0 hu)
   let p2:=fun hu=>k193 p1 hu
   let p3:=nn (fun hu=>k15 p0 hu p2)
   let p4:=fun hu=>k254 p3 hu
   let p5:=fun hu=>k308 hu
   let p6:=fun hu=>k171 hu a3
   let p7:=nn (fun hu=>k42 p5 p6 hu)
   let p8:=fun hu=>k298 hu p7
   let p9:=fun hu=>k344 hu p4 p8
   let p10:=fun hu=>k266 a3 hu
   let p11:=nn (fun hu=>k74 hu p10 a0)
   let p12:=fun hu=>k167 hu p11
   let p13:=nn (fun hu=>k8 p12 hu p8)
   let p14:=fun hu=>k242 p13 hu
   let p15:=fun hu=>k94 hu p11
   let p16:=nn (fun hu=>k51 p15 a1 hu)
   let p17:=fun hu=>k270 p16 hu
   k52 p9 p14 p17
  have k545:c 40 ≠ 2 → c 52 ≠ 2 → c 46 ≠ 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k511 hu a4
   let p1:=nn (fun hu=>k68 hu p0 a4)
   let p2:=fun hu=>k279 hu p1
   let p3:=nn (fun hu=>k58 p2 hu a0)
   let p4:=nn (fun hu=>k541 hu a3 a4)
   let p5:=fun hu=>k189 hu p1
   let p6:=fun hu=>k528 hu a3 a4
   let p7:=nn (fun hu=>k26 p5 hu p6)
   let p8:=fun hu=>k195 p7 hu
   let p9:=nn (fun hu=>k543 hu a0 p4 p8 p1)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k161 p9 hu
   let p12:=nn (fun hu=>k544 hu p11 a0 p4 p8 p5)
   let p13:=fun hu=>k109 hu p12
   let p14:=nn (fun hu=>k47 hu p10 p13)
   let p15:=fun hu=>k213 hu p14
   let p16:=nn (fun hu=>k43 p15 hu a3)
   let p17:=nn (fun hu=>k447 p16 hu a1)
   let p18:=fun hu=>k64 p17 hu
   let p19:=fun hu=>k150 hu p17
   let p20:=fun hu=>k529 hu p18 p19
   let p21:=nn (fun hu=>k534 p3 p20 a2 hu a4)
   let p22:=fun hu=>k211 p16 hu
   let p23:=nn (fun hu=>k77 hu p22 a1)
   let p24:=fun hu=>k198 hu p23
   let p25:=nn (fun hu=>k65 p24 hu a2)
   k205 p21 p25
  have k546:c 40 = 2 → c 46 ≠ 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k322 hu
   let p1:=fun hu=>k511 hu a3
   let p2:=nn (fun hu=>k68 hu p1 a3)
   let p3:=fun hu=>k229 hu p2
   let p4:=fun hu=>k323 hu
   let p5:=fun hu=>k136 hu a0
   let p6:=nn (fun hu=>k37 p4 hu p5)
   let p7:=fun hu=>k100 hu p6
   let p8:=nn (fun hu=>k11 p3 p7 hu)
   let p9:=fun hu=>k188 p8 hu
   let p10:=nn (fun hu=>k14 p0 hu p9)
   let p11:=fun hu=>k277 hu p10
   let p12:=nn (fun hu=>k541 hu a2 a3)
   let p13:=fun hu=>k233 hu p12
   let p14:=fun hu=>k57 p12 hu
   let p15:=nn (fun hu=>k516 a1 p11 hu p13 p14)
   let p16:=fun hu=>k210 hu p15
   let p17:=nn (fun hu=>k43 p16 hu a2)
   let p18:=fun hu=>k214 p17 hu
   let p19:=fun hu=>k354 hu p11 a1
   let p20:=fun hu=>k394 hu
   let p21:=nn (fun hu=>k368 p12 p19 p20 hu)
   let p22:=fun hu=>k126 p21 hu
   let p23:=nn (fun hu=>k47 hu p18 p22)
   let p24:=nn (fun hu=>k331 p23 hu a2)
   let p25:=fun hu=>k306 hu
   let p26:=fun hu=>k177 hu a0
   let p27:=nn (fun hu=>k16 p25 hu p26)
   let p28:=fun hu=>k117 p27 hu
   let p29:=fun hu=>k189 hu p2
   let p30:=fun hu=>k528 hu a2 a3
   let p31:=nn (fun hu=>k26 p29 hu p30)
   let p32:=fun hu=>k195 p31 hu
   let p33:=fun hu=>k304 hu a0
   let p34:=nn (fun hu=>k34 hu p32 p33)
   let p35:=fun hu=>k104 hu p34
   let p36:=nn (fun hu=>k17 p35 p28 hu)
   let p37:=fun hu=>k253 p36 hu
   let p38:=fun hu=>k330 hu p28 p37
   let p39:=nn (fun hu=>k453 p24 p38 hu)
   let p40:=fun hu=>k107 p23 hu
   let p41:=fun hu=>k266 p12 hu
   let p42:=nn (fun hu=>k74 p40 p41 hu)
   k96 p39 p42
  have k547:c 46 ≠ 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k541 hu a1 a2)
   let p1:=fun hu=>k233 hu p0
   let p2:=fun hu=>k546 hu a0 a1 a2
   let p3:=nn (fun hu=>k545 p2 hu a0 a1 a2)
   let p4:=fun hu=>k154 hu p3
   let p5:=nn (fun hu=>k23 hu p1 p4)
   let p6:=fun hu=>k124 p5 hu
   let p7:=fun hu=>k511 hu a2
   let p8:=nn (fun hu=>k68 hu p7 a2)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k528 hu a1 a2
   let p11:=nn (fun hu=>k26 p9 hu p10)
   let p12:=fun hu=>k195 p11 hu
   let p13:=nn (fun hu=>k543 hu p2 p0 p12 p8)
   let p14:=fun hu=>k140 p13 hu
   let p15:=nn (fun hu=>k47 p6 p14 hu)
   let p16:=fun hu=>k161 p13 hu
   let p17:=nn (fun hu=>k544 hu p16 p2 p0 p12 p9)
   k109 p15 p17
  have k548:c 40 ≠ 2 → c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k547 hu a1 a2)
   let p1:=fun hu=>k200 p0 hu
   let p2:=fun hu=>k67 hu p0
   let p3:=nn (fun hu=>k541 hu a1 a2)
   let p4:=fun hu=>k511 hu a2
   let p5:=nn (fun hu=>k68 hu p4 a2)
   let p6:=fun hu=>k189 hu p5
   let p7:=fun hu=>k528 hu a1 a2
   let p8:=nn (fun hu=>k26 p6 hu p7)
   let p9:=fun hu=>k195 p8 hu
   let p10:=nn (fun hu=>k543 hu a0 p3 p9 p5)
   let p11:=fun hu=>k140 p10 hu
   let p12:=fun hu=>k161 p10 hu
   let p13:=nn (fun hu=>k544 hu p12 a0 p3 p9 p6)
   let p14:=fun hu=>k109 hu p13
   let p15:=nn (fun hu=>k47 hu p11 p14)
   let p16:=fun hu=>k213 hu p15
   let p17:=nn (fun hu=>k43 p16 hu a1)
   let p18:=nn (fun hu=>k512 p1 p2 hu p17)
   let p19:=fun hu=>k163 hu p18
   let p20:=nn (fun hu=>k447 p17 hu p1)
   let p21:=fun hu=>k64 p20 hu
   let p22:=fun hu=>k45 p18 hu
   let p23:=fun hu=>k529 hu p21 p22
   let p24:=nn (fun hu=>k22 p19 hu p23)
   let p25:=fun hu=>k236 hu p5
   let p26:=fun hu=>k323 hu
   let p27:=fun hu=>k279 hu p5
   let p28:=nn (fun hu=>k58 p27 hu a0)
   let p29:=fun hu=>k135 hu p28
   let p30:=nn (fun hu=>k37 p26 p29 hu)
   let p31:=fun hu=>k101 hu p30
   let p32:=fun hu=>k124 hu p15
   let p33:=fun hu=>k513 hu p31 p17 p32
   let p34:=fun hu=>k365 hu p25 p4 p31
   let p35:=nn (fun hu=>k55 p33 p34 hu)
   let p36:=fun hu=>k90 p35 hu
   let p37:=nn (fun hu=>k62 p25 hu p36)
   k156 p24 p37
  have k549:c 31 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k511 hu a1
   let p1:=nn (fun hu=>k68 hu p0 a1)
   let p2:=fun hu=>k229 hu p1
   let p3:=fun hu=>k323 hu
   let p4:=nn (fun hu=>k548 hu a0 a1)
   let p5:=fun hu=>k136 hu p4
   let p6:=nn (fun hu=>k37 p3 hu p5)
   let p7:=fun hu=>k100 hu p6
   let p8:=nn (fun hu=>k11 p2 p7 hu)
   let p9:=fun hu=>k322 hu
   let p10:=fun hu=>k188 p8 hu
   let p11:=nn (fun hu=>k14 p9 hu p10)
   let p12:=fun hu=>k277 hu p11
   let p13:=nn (fun hu=>k547 hu a0 a1)
   let p14:=fun hu=>k206 hu p13
   let p15:=nn (fun hu=>k2 hu p12 p14)
   let p16:=fun hu=>k287 p15 hu
   let p17:=fun hu=>k236 hu p1
   let p18:=nn (fun hu=>k518 p8 hu p16 p13 p17)
   let p19:=nn (fun hu=>k541 hu a0 a1)
   let p20:=fun hu=>k233 hu p19
   let p21:=fun hu=>k200 p13 hu
   let p22:=nn (fun hu=>k440 p18 hu p20 p21)
   let p23:=nn (fun hu=>k331 p22 hu a0)
   let p24:=fun hu=>k189 hu p1
   let p25:=fun hu=>k59 hu p4
   let p26:=fun hu=>k351 hu p24 p25 a1
   let p27:=fun hu=>k528 hu a0 a1
   let p28:=nn (fun hu=>k26 p24 hu p27)
   let p29:=fun hu=>k195 p28 hu
   let p30:=fun hu=>k304 hu p4
   let p31:=nn (fun hu=>k34 hu p29 p30)
   let p32:=fun hu=>k104 hu p31
   let p33:=nn (fun hu=>k17 p32 p26 hu)
   let p34:=fun hu=>k253 p33 hu
   let p35:=fun hu=>k330 hu p26 p34
   let p36:=nn (fun hu=>k453 p23 p35 hu)
   let p37:=fun hu=>k107 p22 hu
   let p38:=fun hu=>k266 p19 hu
   let p39:=nn (fun hu=>k74 p37 p38 hu)
   k96 p36 p39
  have k550:c 2 ≠ 2 → c 39 ≠ 2 → c 40 = 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k511 hu a3
   let p1:=nn (fun hu=>k68 hu p0 a3)
   let p2:=fun hu=>k229 hu p1
   let p3:=fun hu=>k323 hu
   let p4:=fun hu=>k136 hu a2
   let p5:=nn (fun hu=>k37 p3 hu p4)
   let p6:=fun hu=>k100 hu p5
   let p7:=nn (fun hu=>k11 p2 p6 hu)
   let p8:=fun hu=>k309 hu
   let p9:=nn (fun hu=>k549 hu a3)
   let p10:=fun hu=>k138 p9 hu
   let p11:=nn (fun hu=>k72 p8 hu p10)
   let p12:=fun hu=>k184 hu p11
   let p13:=fun hu=>k236 hu p1
   let p14:=fun hu=>k424 hu p13 a2 p12
   let p15:=fun hu=>k442 a2 p2 hu a0 p12 p13
   let p16:=nn (fun hu=>k5 hu p15 a0)
   let p17:=fun hu=>k271 p16 hu
   let p18:=fun hu=>k212 p9 hu
   let p19:=nn (fun hu=>k426 hu p7 p17 p12 p18)
   let p20:=fun hu=>k165 p19 hu
   let p21:=nn (fun hu=>k44 p14 hu p20)
   let p22:=fun hu=>k174 p21 hu
   let p23:=fun hu=>k322 hu
   let p24:=fun hu=>k188 p7 hu
   let p25:=nn (fun hu=>k14 p23 hu p24)
   let p26:=fun hu=>k277 hu p25
   let p27:=nn (fun hu=>k406 hu a0 p22 p26)
   let p28:=nn (fun hu=>k518 p7 p12 hu p27 p13)
   let p29:=fun hu=>k287 hu p28
   let p30:=fun hu=>k206 hu p27
   k2 p29 p26 p30
  have k551:c 39 ≠ 2 → c 40 = 2 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k511 hu a2
   let p1:=nn (fun hu=>k68 hu p0 a2)
   let p2:=fun hu=>k236 hu p1
   let p3:=fun hu=>k309 hu
   let p4:=nn (fun hu=>k549 hu a2)
   let p5:=fun hu=>k138 p4 hu
   let p6:=nn (fun hu=>k72 p3 hu p5)
   let p7:=fun hu=>k184 hu p6
   let p8:=fun hu=>k424 hu p2 a1 p7
   let p9:=fun hu=>k229 hu p1
   let p10:=fun hu=>k323 hu
   let p11:=fun hu=>k136 hu a1
   let p12:=nn (fun hu=>k37 p10 hu p11)
   let p13:=fun hu=>k100 hu p12
   let p14:=nn (fun hu=>k11 p9 p13 hu)
   let p15:=nn (fun hu=>k550 hu a0 a1 a2)
   let p16:=fun hu=>k6 hu p15
   let p17:=fun hu=>k394 hu
   let p18:=fun hu=>k332 hu p16 a0 p17
   let p19:=fun hu=>k212 p4 hu
   let p20:=nn (fun hu=>k426 hu p14 p18 p7 p19)
   let p21:=fun hu=>k165 p20 hu
   let p22:=nn (fun hu=>k44 p8 hu p21)
   let p23:=fun hu=>k273 p15 hu
   let p24:=nn (fun hu=>k23 p18 hu p23)
   let p25:=fun hu=>k153 p24 hu
   let p26:=nn (fun hu=>k77 hu p25 p19)
   let p27:=fun hu=>k198 hu p26
   let p28:=fun hu=>k83 p15 hu
   let p29:=nn (fun hu=>k65 p27 hu p28)
   k174 p22 p29
  have k552:c 17 ≠ 0 → c 46 ≠ 2 → c 17 ≠ 2 → c 6 = 2 → c 32 ≠ 0 → c 31 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k23 a0 hu a2)
   let p1:=fun hu=>k153 p0 hu
   let p2:=fun hu=>k212 a5 hu
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k198 hu p3
   let p5:=nn (fun hu=>k65 p4 hu a1)
   let p6:=fun hu=>k174 hu p5
   let p7:=fun hu=>k181 hu p3
   let p8:=fun hu=>k309 hu
   let p9:=fun hu=>k138 a5 hu
   let p10:=nn (fun hu=>k72 p8 hu p9)
   let p11:=fun hu=>k184 hu p10
   let p12:=nn (fun hu=>k63 p7 p11 hu)
   let p13:=fun hu=>k151 hu p12
   k44 a4 p6 p13
  have k553:c 50 = 0 → c 24 ≠ 1 → c 15 ≠ 2 → c 43 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k94 hu a0
   let p1:=fun hu=>k312 hu
   let p2:=fun hu=>k167 hu a0
   let p3:=nn (fun hu=>k8 p2 a4 hu)
   let p4:=fun hu=>k112 p3 hu
   let p5:=nn (fun hu=>k20 p1 hu p4)
   let p6:=fun hu=>k131 hu p5
   let p7:=fun hu=>k243 p3 hu
   let p8:=fun hu=>k428 hu p6 p7 a3
   let p9:=nn (fun hu=>k21 hu p8 a2)
   let p10:=fun hu=>k207 p9 hu
   let p11:=nn (fun hu=>k52 p10 hu p7)
   let p12:=fun hu=>k269 hu p11
   let p13:=fun hu=>k220 p9 hu
   let p14:=nn (fun hu=>k35 p13 a1 hu)
   let p15:=fun hu=>k246 p14 hu
   k51 p0 p12 p15
  have k554:c 46 = 2 → c 6 = 2 → c 47 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k309 hu
   let p1:=nn (fun hu=>k549 hu a2)
   let p2:=fun hu=>k138 p1 hu
   let p3:=nn (fun hu=>k72 p0 hu p2)
   let p4:=fun hu=>k184 hu p3
   let p5:=fun hu=>k322 hu
   let p6:=fun hu=>k188 a1 hu
   let p7:=nn (fun hu=>k14 p5 hu p6)
   let p8:=fun hu=>k277 hu p7
   let p9:=fun hu=>k206 hu a0
   let p10:=nn (fun hu=>k2 hu p8 p9)
   let p11:=fun hu=>k287 p10 hu
   let p12:=fun hu=>k511 hu a2
   let p13:=nn (fun hu=>k68 hu p12 a2)
   let p14:=fun hu=>k236 hu p13
   k518 a1 p4 p11 a0 p14
  have k555:c 43 = 0 → c 12 ≠ 1 → c 23 ≠ 2 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k224 hu a0
   let p1:=nn (fun hu=>k34 p0 hu a2)
   let p2:=fun hu=>k195 hu p1
   let p3:=nn (fun hu=>k352 a0 a1 hu)
   let p4:=fun hu=>k218 p3 hu
   k26 a3 p2 p4
  have k556:c 15 = 2 → c 43 ≠ 0 → c 11 ≠ 1 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k253 hu a0
   let p1:=nn (fun hu=>k17 hu a2 p0)
   let p2:=fun hu=>k104 p1 hu
   let p3:=fun hu=>k180 a0 hu
   let p4:=nn (fun hu=>k61 a1 hu p3)
   let p5:=fun hu=>k225 hu p4
   k34 p2 p5 a3
  have k557:c 40 = 2 → c 47 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k511 hu a1
   let p1:=nn (fun hu=>k68 hu p0 a1)
   let p2:=fun hu=>k229 hu p1
   let p3:=fun hu=>k323 hu
   let p4:=fun hu=>k136 hu a0
   let p5:=nn (fun hu=>k37 p3 hu p4)
   let p6:=fun hu=>k100 hu p5
   let p7:=nn (fun hu=>k11 p2 p6 hu)
   let p8:=fun hu=>k554 hu p7 a1
   let p9:=nn (fun hu=>k551 hu a0 a1)
   let p10:=fun hu=>k234 hu p9
   let p11:=fun hu=>k236 hu p1
   let p12:=fun hu=>k309 hu
   let p13:=nn (fun hu=>k549 hu a1)
   let p14:=fun hu=>k138 p13 hu
   let p15:=nn (fun hu=>k72 p12 hu p14)
   let p16:=fun hu=>k184 hu p15
   let p17:=fun hu=>k424 hu p11 a0 p16
   let p18:=nn (fun hu=>k552 hu p8 p10 p7 p17 p13)
   let p19:=fun hu=>k124 p18 hu
   let p20:=fun hu=>k215 p13 hu
   let p21:=nn (fun hu=>k47 p19 hu p20)
   let p22:=fun hu=>k108 p21 hu
   let p23:=fun hu=>k267 p9 hu
   let p24:=nn (fun hu=>k74 hu p22 p23)
   let p25:=fun hu=>k306 hu
   let p26:=fun hu=>k177 hu a0
   let p27:=nn (fun hu=>k16 p25 hu p26)
   let p28:=fun hu=>k117 p27 hu
   let p29:=fun hu=>k312 hu
   let p30:=fun hu=>k167 hu p24
   let p31:=fun hu=>k57 hu p9
   let p32:=fun hu=>k379 hu p31 p23
   let p33:=nn (fun hu=>k8 p30 p32 hu)
   let p34:=fun hu=>k112 p33 hu
   let p35:=nn (fun hu=>k20 p29 hu p34)
   let p36:=fun hu=>k131 hu p35
   let p37:=fun hu=>k304 hu a0
   let p38:=fun hu=>k189 hu p1
   let p39:=fun hu=>k555 hu p36 p37 p38
   let p40:=fun hu=>k556 hu p39 p28 p37
   let p41:=fun hu=>k330 hu p28 p40
   k553 p24 p41 p40 p39 p32
  have k558:c 50 = 0 → c 47 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k549 hu a1)
   let p2:=fun hu=>k215 p1 hu
   let p3:=nn (fun hu=>k47 p0 hu p2)
   let p4:=fun hu=>k140 hu p3
   let p5:=fun hu=>k557 hu a1
   let p6:=fun hu=>k511 hu a1
   let p7:=nn (fun hu=>k68 hu p6 a1)
   let p8:=fun hu=>k279 hu p7
   let p9:=nn (fun hu=>k58 p8 hu p5)
   let p10:=fun hu=>k303 hu p9
   let p11:=fun hu=>k543 p4 p5 hu p10 p7
   let p12:=fun hu=>k394 hu
   let p13:=fun hu=>k265 hu a0
   let p14:=nn (fun hu=>k56 p13 p11 hu)
   let p15:=fun hu=>k234 hu p14
   let p16:=fun hu=>k364 hu p11 p12 p15
   let p17:=fun hu=>k125 hu p3
   let p18:=fun hu=>k75 a0 hu
   let p19:=fun hu=>k379 hu p11 p18
   let p20:=nn (fun hu=>k413 p15 hu p17 p2 p19 p18)
   let p21:=fun hu=>k83 p20 hu
   let p22:=fun hu=>k527 hu p16 p21
   let p23:=fun hu=>k236 hu p7
   let p24:=fun hu=>k323 hu
   let p25:=fun hu=>k135 hu p9
   let p26:=nn (fun hu=>k37 p24 p25 hu)
   let p27:=fun hu=>k101 hu p26
   let p28:=fun hu=>k365 hu p23 p6 p27
   let p29:=nn (fun hu=>k362 p22 p28 hu p27)
   let p30:=nn (fun hu=>k23 hu p17 p15)
   let p31:=fun hu=>k152 p30 hu
   let p32:=fun hu=>k212 p1 hu
   let p33:=nn (fun hu=>k77 p31 hu p32)
   let p34:=fun hu=>k199 hu p33
   let p35:=nn (fun hu=>k65 hu p34 p21)
   k204 p29 p35
  have k559:c 50 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k511 hu a1
   let p1:=nn (fun hu=>k68 hu p0 a1)
   let p2:=fun hu=>k279 hu p1
   let p3:=fun hu=>k557 hu a1
   let p4:=nn (fun hu=>k58 p2 hu p3)
   let p5:=fun hu=>k303 hu p4
   let p6:=fun hu=>k558 hu a1
   let p7:=nn (fun hu=>k74 p6 hu a0)
   let p8:=fun hu=>k95 hu p7
   let p9:=nn (fun hu=>k549 hu a1)
   let p10:=fun hu=>k108 hu p7
   let p11:=nn (fun hu=>k499 p9 hu p10)
   let p12:=fun hu=>k162 p11 hu
   let p13:=nn (fun hu=>k51 hu p8 p12)
   let p14:=fun hu=>k41 hu p11
   let p15:=nn (fun hu=>k345 p13 hu p14)
   let p16:=fun hu=>k222 hu p15
   let p17:=fun hu=>k268 p13 hu
   let p18:=fun hu=>k443 hu p14 p12
   let p19:=fun hu=>k325 hu
   let p20:=fun hu=>k189 hu p1
   let p21:=fun hu=>k215 p9 hu
   let p22:=nn (fun hu=>k47 hu p10 p21)
   let p23:=fun hu=>k124 hu p22
   let p24:=nn (fun hu=>k417 p20 p23 p3 p5 p9 a0 hu)
   let p25:=fun hu=>k193 p24 hu
   let p26:=nn (fun hu=>k15 p19 hu p25)
   let p27:=fun hu=>k254 p26 hu
   k467 p5 p3 p16 p17 p18 p27
  have k560:c 47 ≠ 1 → c 47 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k314 hu
   let p1:=nn (fun hu=>k549 hu a1)
   let p2:=fun hu=>k291 hu p1
   let p3:=nn (fun hu=>k19 p0 hu p2)
   let p4:=nn (fun hu=>k559 hu a1)
   let p5:=fun hu=>k557 hu a1
   let p6:=fun hu=>k169 hu p4
   let p7:=nn (fun hu=>k68 hu a0 a1)
   let p8:=fun hu=>k279 hu p7
   let p9:=nn (fun hu=>k58 p8 hu p5)
   let p10:=fun hu=>k303 hu p9
   let p11:=nn (fun hu=>k542 p4 hu p5 p6 p10 p7)
   k261 p3 p11
  have k561:c 47 = 1 → False :=fun a0=>
   let p0:=fun hu=>k71 a0 hu
   k511 a0 p0
  have k562:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=fun hu=>k511 hu p0
   k560 p1 p0
  have k563:c 6 = 2 → False :=fun a0=>
   let p0:=fun hu=>k231 a0 hu
   let p1:=fun hu=>k511 hu p0
   k560 p1 p0
  have k564:c 40 = 2 → False :=fun a0=>
   let p0:=fun hu=>k281 a0 hu
   k557 a0 p0
  have k565:c 15 ≠ 2 → c 23 ≠ 1 → c 24 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k564 hu
   let p1:=fun hu=>k325 hu
   let p2:=fun hu=>k360 hu a1 p0
   let p3:=fun hu=>k342 hu a2 p2
   let p4:=nn (fun hu=>k21 p3 hu a0)
   let p5:=nn (fun hu=>k337 p4 hu a1 p0)
   let p6:=fun hu=>k247 hu p5
   let p7:=fun hu=>k465 hu
   let p8:=nn (fun hu=>k13 p6 p7 hu)
   let p9:=fun hu=>k193 p8 hu
   let p10:=nn (fun hu=>k15 p1 hu p9)
   let p11:=fun hu=>k254 p10 hu
   let p12:=fun hu=>k344 hu p11 a3
   k467 a1 p0 a0 p12 a2 p11
  have k566:c 15 = 2 → c 29 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=fun hu=>k345 hu p0 a1
   let p2:=fun hu=>k96 hu a2
   let p3:=nn (fun hu=>k51 p1 hu p2)
   let p4:=fun hu=>k269 p3 hu
   let p5:=fun hu=>k209 a0 hu
   let p6:=nn (fun hu=>k52 hu p4 p5)
   let p7:=fun hu=>k169 hu a2
   let p8:=nn (fun hu=>k344 p6 hu p7)
   let p9:=fun hu=>k85 p8 hu
   let p10:=fun hu=>k180 a0 hu
   let p11:=nn (fun hu=>k61 hu p9 p10)
   let p12:=fun hu=>k247 hu p11
   let p13:=fun hu=>k465 hu
   let p14:=fun hu=>k325 hu
   let p15:=fun hu=>k254 hu p8
   let p16:=nn (fun hu=>k15 p14 p15 hu)
   let p17:=fun hu=>k193 hu p16
   k13 p12 p13 p17
  have k567:c 29 ≠ 1 → c 50 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k96 hu a1
   let p1:=fun hu=>k443 hu a0 p0
   let p2:=fun hu=>k566 hu a0 a1
   let p3:=fun hu=>k169 hu a1
   let p4:=nn (fun hu=>k565 p2 hu p1 p3)
   let p5:=fun hu=>k195 hu p4
   let p6:=fun hu=>k562 hu
   let p7:=nn (fun hu=>k26 hu p5 p6)
   let p8:=nn (fun hu=>k495 p0 hu p1 p7)
   let p9:=fun hu=>k269 p8 hu
   let p10:=nn (fun hu=>k470 hu p9 p1 p7)
   let p11:=fun hu=>k325 hu
   let p12:=fun hu=>k216 hu p7
   let p13:=fun hu=>k465 hu
   let p14:=nn (fun hu=>k13 p12 p13 hu)
   let p15:=fun hu=>k193 p14 hu
   let p16:=nn (fun hu=>k15 p11 hu p15)
   let p17:=fun hu=>k254 p16 hu
   k344 p10 p17 p3
  have k568:c 32 ≠ 1 → c 22 = 2 → c 50 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k313 hu
   let p1:=fun hu=>k148 hu a1
   let p2:=nn (fun hu=>k4 p0 hu p1)
   let p3:=fun hu=>k263 p2 hu
   let p4:=fun hu=>k309 hu
   let p5:=nn (fun hu=>k567 hu a2)
   let p6:=fun hu=>k140 p5 hu
   let p7:=fun hu=>k109 hu a2
   let p8:=nn (fun hu=>k47 hu p6 p7)
   let p9:=fun hu=>k213 hu p8
   let p10:=fun hu=>k41 p5 hu
   let p11:=fun hu=>k499 hu p10 p6
   let p12:=nn (fun hu=>k43 p9 hu p11)
   let p13:=fun hu=>k137 p12 hu
   let p14:=nn (fun hu=>k72 p4 p13 hu)
   let p15:=fun hu=>k185 hu p14
   let p16:=fun hu=>k529 hu p15 a0
   let p17:=nn (fun hu=>k22 hu p3 p16)
   let p18:=fun hu=>k163 p17 hu
   let p19:=nn (fun hu=>k44 p18 a0 hu)
   let p20:=fun hu=>k563 hu
   let p21:=fun hu=>k124 hu p8
   let p22:=fun hu=>k513 hu p20 p12 p21
   let p23:=fun hu=>k155 p17 hu
   let p24:=fun hu=>k561 hu
   let p25:=fun hu=>k365 hu p23 p24 p20
   let p26:=nn (fun hu=>k55 p22 p25 hu)
   k260 p19 p26
  have k569:c 46 ≠ 2 → c 2 ≠ 1 → c 32 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k527 hu a1 a0
   let p1:=fun hu=>k259 a2 hu
   let p2:=fun hu=>k174 a2 hu
   let p3:=nn (fun hu=>k65 hu p2 a0)
   let p4:=fun hu=>k204 hu p3
   let p5:=fun hu=>k563 hu
   k362 p0 p1 p4 p5
  have k570:c 32 = 1 → c 50 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k567 hu a1)
   let p1:=fun hu=>k140 p0 hu
   let p2:=fun hu=>k109 hu a1
   let p3:=nn (fun hu=>k47 hu p1 p2)
   let p4:=fun hu=>k213 hu p3
   let p5:=fun hu=>k41 p0 hu
   let p6:=fun hu=>k499 hu p5 p1
   let p7:=nn (fun hu=>k43 p4 hu p6)
   let p8:=fun hu=>k150 a0 hu
   let p9:=nn (fun hu=>k447 p7 p8 hu)
   let p10:=fun hu=>k200 hu p9
   let p11:=nn (fun hu=>k569 p10 hu a0)
   let p12:=fun hu=>k124 hu p3
   let p13:=fun hu=>k154 hu p9
   let p14:=nn (fun hu=>k23 p12 hu p13)
   k272 p11 p14
  have k571:c 50 = 2 → False :=fun a0=>
   let p0:=fun hu=>k561 hu
   let p1:=fun hu=>k464 hu
   let p2:=fun hu=>k570 hu a0
   let p3:=fun hu=>k568 p2 hu a0
   let p4:=nn (fun hu=>k32 hu p1 p3)
   let p5:=fun hu=>k299 hu p4
   let p6:=fun hu=>k563 hu
   let p7:=nn (fun hu=>k567 hu a0)
   let p8:=fun hu=>k140 p7 hu
   let p9:=fun hu=>k109 hu a0
   let p10:=nn (fun hu=>k47 hu p8 p9)
   let p11:=fun hu=>k213 hu p10
   let p12:=fun hu=>k41 p7 hu
   let p13:=fun hu=>k499 hu p12 p8
   let p14:=nn (fun hu=>k43 p11 hu p13)
   let p15:=fun hu=>k124 hu p10
   let p16:=fun hu=>k513 hu p6 p14 p15
   let p17:=fun hu=>k309 hu
   let p18:=fun hu=>k137 p14 hu
   let p19:=nn (fun hu=>k72 p17 p18 hu)
   let p20:=fun hu=>k185 hu p19
   k384 p0 p5 p2 p16 p6 p20 p3
  have k572:c 2 ≠ 1 → c 17 ≠ 2 → c 46 ≠ 2 → c 22 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k464 hu
   let p1:=nn (fun hu=>k32 hu p0 a3)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k562 hu
   let p4:=nn (fun hu=>k26 p2 hu p3)
   let p5:=fun hu=>k195 p4 hu
   let p6:=fun hu=>k564 hu
   let p7:=fun hu=>k561 hu
   let p8:=fun hu=>k527 hu a0 a2
   let p9:=fun hu=>k563 hu
   let p10:=fun hu=>k329 hu p8 p9
   let p11:=nn (fun hu=>k384 p7 p2 a4 p10 p9 hu a3)
   let p12:=fun hu=>k151 hu p11
   let p13:=nn (fun hu=>k44 hu a4 p12)
   let p14:=fun hu=>k173 p13 hu
   let p15:=nn (fun hu=>k65 p14 hu a2)
   let p16:=fun hu=>k199 p15 hu
   let p17:=fun hu=>k183 p11 hu
   let p18:=nn (fun hu=>k77 hu p16 p17)
   let p19:=fun hu=>k152 hu p18
   let p20:=nn (fun hu=>k23 p19 hu a1)
   let p21:=fun hu=>k125 p20 hu
   let p22:=fun hu=>k394 hu
   let p23:=fun hu=>k368 hu a0 p22 a1
   let p24:=fun hu=>k127 p1 hu
   let p25:=fun hu=>k365 hu p24 p7 p9
   let p26:=nn (fun hu=>k55 p10 p25 hu)
   let p27:=fun hu=>k289 hu p26
   let p28:=fun hu=>k571 hu
   let p29:=fun hu=>k523 hu p23 p27 p17 p28
   let p30:=fun hu=>k64 hu p11
   let p31:=fun hu=>k447 hu p30 p17
   let p32:=nn (fun hu=>k43 p29 p31 hu)
   let p33:=fun hu=>k215 p32 hu
   let p34:=nn (fun hu=>k47 hu p21 p33)
   let p35:=fun hu=>k107 p34 hu
   let p36:=nn (fun hu=>k74 p35 hu p28)
   let p37:=fun hu=>k95 hu p36
   let p38:=nn (fun hu=>k499 p32 hu p21)
   let p39:=fun hu=>k162 p38 hu
   let p40:=nn (fun hu=>k51 hu p37 p39)
   let p41:=fun hu=>k268 p40 hu
   let p42:=fun hu=>k314 hu
   let p43:=fun hu=>k291 hu p32
   let p44:=nn (fun hu=>k19 p42 hu p43)
   let p45:=fun hu=>k261 p44 hu
   let p46:=fun hu=>k443 hu p45 p39
   let p47:=fun hu=>k325 hu
   let p48:=nn (fun hu=>k417 p2 p19 p6 p5 p32 p28 hu)
   let p49:=fun hu=>k193 p48 hu
   let p50:=nn (fun hu=>k15 p47 hu p49)
   let p51:=fun hu=>k254 p50 hu
   let p52:=nn (fun hu=>k467 p5 p6 hu p41 p46 p51)
   let p53:=nn (fun hu=>k345 p40 hu p45)
   k222 p52 p53
  have k573:c 39 = 1 → c 19 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k562 hu
   let p2:=nn (fun hu=>k26 a1 hu p1)
   let p3:=fun hu=>k195 p2 hu
   let p4:=fun hu=>k564 hu
   let p5:=fun hu=>k571 hu
   let p6:=nn (fun hu=>k363 a0 a1 p3 p4 p5 hu)
   let p7:=fun hu=>k193 p6 hu
   let p8:=nn (fun hu=>k15 p0 hu p7)
   let p9:=fun hu=>k254 p8 hu
   let p10:=fun hu=>k308 hu
   let p11:=fun hu=>k171 hu a0
   let p12:=nn (fun hu=>k42 p10 p11 hu)
   let p13:=fun hu=>k298 hu p12
   let p14:=fun hu=>k344 hu p9 p13
   let p15:=fun hu=>k266 a0 hu
   let p16:=nn (fun hu=>k74 hu p15 p5)
   let p17:=fun hu=>k167 hu p16
   let p18:=nn (fun hu=>k8 p17 hu p13)
   let p19:=fun hu=>k242 p18 hu
   let p20:=nn (fun hu=>k544 p5 hu p4 a0 p3 a1)
   let p21:=fun hu=>k245 hu p20
   let p22:=nn (fun hu=>k565 hu p3 p21 p13)
   let p23:=fun hu=>k209 p22 hu
   k52 p14 p19 p23
  have k574:c 17 ≠ 2 → c 46 ≠ 2 → c 22 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k572 hu a0 a1 a2 a3)
   let p1:=fun hu=>k394 hu
   let p2:=nn (fun hu=>k364 p0 hu p1 a0)
   let p3:=fun hu=>k464 hu
   let p4:=nn (fun hu=>k32 hu p3 a2)
   let p5:=fun hu=>k299 hu p4
   k573 p2 p5
  have k575:c 31 = 2 → c 17 = 2 → c 19 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k562 hu
   let p1:=nn (fun hu=>k26 a2 hu p0)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k564 hu
   let p4:=fun hu=>k573 hu a2
   let p5:=fun hu=>k234 a1 hu
   let p6:=nn (fun hu=>k56 hu p4 p5)
   let p7:=fun hu=>k265 p6 hu
   let p8:=fun hu=>k571 hu
   let p9:=nn (fun hu=>k74 p7 hu p8)
   let p10:=fun hu=>k95 hu p9
   let p11:=nn (fun hu=>k396 a1 hu p4 p8)
   let p12:=fun hu=>k48 p11 hu
   let p13:=nn (fun hu=>k499 a0 hu p12)
   let p14:=fun hu=>k162 p13 hu
   let p15:=nn (fun hu=>k51 hu p10 p14)
   let p16:=fun hu=>k268 p15 hu
   let p17:=fun hu=>k314 hu
   let p18:=fun hu=>k291 hu a0
   let p19:=nn (fun hu=>k19 p17 hu p18)
   let p20:=fun hu=>k261 p19 hu
   let p21:=fun hu=>k443 hu p20 p14
   let p22:=fun hu=>k325 hu
   let p23:=nn (fun hu=>k410 a2 a1 p3 p2 p20 p8 hu)
   let p24:=fun hu=>k193 p23 hu
   let p25:=nn (fun hu=>k15 p22 hu p24)
   let p26:=fun hu=>k254 p25 hu
   let p27:=nn (fun hu=>k467 p2 p3 hu p16 p21 p26)
   let p28:=nn (fun hu=>k345 p15 hu p20)
   k222 p27 p28
  have k576:c 17 = 2 → c 22 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k273 hu a0
   let p1:=fun hu=>k464 hu
   let p2:=nn (fun hu=>k32 hu p1 a1)
   let p3:=fun hu=>k299 hu p2
   let p4:=fun hu=>k573 hu p3
   let p5:=fun hu=>k571 hu
   let p6:=fun hu=>k154 a0 hu
   let p7:=fun hu=>k399 hu p0 p4 p5 p6
   let p8:=fun hu=>k575 hu a0 p3
   let p9:=nn (fun hu=>k43 p7 hu p8)
   let p10:=nn (fun hu=>k447 p9 hu p6)
   let p11:=fun hu=>k561 hu
   let p12:=fun hu=>k563 hu
   let p13:=fun hu=>k522 hu p4 p12 p6 p5 p8
   let p14:=nn (fun hu=>k384 p11 p3 a2 p13 p12 hu a1)
   k64 p10 p14
  have k577:c 22 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k464 hu
   let p1:=nn (fun hu=>k32 hu p0 a0)
   let p2:=fun hu=>k299 hu p1
   let p3:=fun hu=>k562 hu
   let p4:=nn (fun hu=>k26 p2 hu p3)
   let p5:=fun hu=>k195 p4 hu
   let p6:=fun hu=>k564 hu
   let p7:=fun hu=>k573 hu p2
   let p8:=fun hu=>k394 hu
   let p9:=fun hu=>k576 hu a0 a1
   let p10:=fun hu=>k364 hu p7 p8 p9
   let p11:=nn (fun hu=>k574 p9 hu a0 a1)
   let p12:=fun hu=>k83 hu p11
   let p13:=nn (fun hu=>k5 hu p10 p12)
   let p14:=fun hu=>k271 p13 hu
   let p15:=nn (fun hu=>k23 p14 hu p9)
   let p16:=fun hu=>k125 p15 hu
   let p17:=fun hu=>k571 hu
   let p18:=fun hu=>k200 p11 hu
   let p19:=fun hu=>k399 hu p12 p7 p17 p18
   let p20:=fun hu=>k561 hu
   let p21:=fun hu=>k175 hu p11
   let p22:=nn (fun hu=>k44 hu a1 p21)
   let p23:=fun hu=>k258 p22 hu
   let p24:=fun hu=>k563 hu
   let p25:=nn (fun hu=>k384 p20 p2 a1 p23 p24 hu a0)
   let p26:=fun hu=>k64 hu p25
   let p27:=fun hu=>k447 hu p26 p18
   let p28:=nn (fun hu=>k43 p19 p27 hu)
   let p29:=fun hu=>k215 p28 hu
   let p30:=nn (fun hu=>k47 hu p16 p29)
   let p31:=fun hu=>k107 p30 hu
   let p32:=nn (fun hu=>k74 p31 hu p17)
   let p33:=fun hu=>k95 hu p32
   let p34:=nn (fun hu=>k499 p28 hu p16)
   let p35:=fun hu=>k162 p34 hu
   let p36:=nn (fun hu=>k51 hu p33 p35)
   let p37:=fun hu=>k268 p36 hu
   let p38:=fun hu=>k41 hu p34
   let p39:=fun hu=>k443 hu p38 p35
   let p40:=fun hu=>k325 hu
   let p41:=nn (fun hu=>k417 p2 p14 p6 p5 p28 p17 hu)
   let p42:=fun hu=>k193 p41 hu
   let p43:=nn (fun hu=>k15 p40 hu p42)
   let p44:=fun hu=>k254 p43 hu
   let p45:=nn (fun hu=>k467 p5 p6 hu p37 p39 p44)
   let p46:=nn (fun hu=>k345 p36 hu p38)
   k222 p45 p46
  have k578:c 19 ≠ 0 → c 31 ≠ 1 → c 52 ≠ 2 → c 2 ≠ 2 → c 46 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k562 hu
   let p1:=nn (fun hu=>k26 a0 hu p0)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k564 hu
   let p4:=fun hu=>k573 hu a0
   let p5:=fun hu=>k571 hu
   let p6:=fun hu=>k399 hu a3 p4 p5 a2
   let p7:=nn (fun hu=>k43 p6 a1 hu)
   let p8:=fun hu=>k215 p7 hu
   let p9:=fun hu=>k379 hu p4 p5
   let p10:=nn (fun hu=>k413 a5 a3 hu p8 p9 p5)
   let p11:=fun hu=>k125 p10 hu
   let p12:=nn (fun hu=>k47 hu p11 p8)
   let p13:=fun hu=>k107 p12 hu
   let p14:=nn (fun hu=>k74 p13 hu p5)
   let p15:=fun hu=>k95 hu p14
   let p16:=nn (fun hu=>k499 p7 hu p11)
   let p17:=fun hu=>k162 p16 hu
   let p18:=nn (fun hu=>k51 hu p15 p17)
   let p19:=fun hu=>k268 p18 hu
   let p20:=fun hu=>k314 hu
   let p21:=fun hu=>k291 hu p7
   let p22:=nn (fun hu=>k19 p20 hu p21)
   let p23:=fun hu=>k261 p22 hu
   let p24:=fun hu=>k443 hu p23 p17
   let p25:=fun hu=>k325 hu
   let p26:=fun hu=>k394 hu
   let p27:=fun hu=>k364 hu p4 p26 a5
   let p28:=nn (fun hu=>k5 hu p27 a3)
   let p29:=fun hu=>k271 p28 hu
   let p30:=nn (fun hu=>k417 a0 p29 p3 p2 p7 p5 hu)
   let p31:=fun hu=>k193 p30 hu
   let p32:=nn (fun hu=>k15 p25 hu p31)
   let p33:=fun hu=>k254 p32 hu
   let p34:=nn (fun hu=>k467 p2 p3 hu p19 p24 p33)
   let p35:=nn (fun hu=>k345 p18 hu p23)
   k222 p34 p35
  have k579:c 46 = 2 → c 17 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k83 hu a0
   let p1:=nn (fun hu=>k577 hu a2)
   let p2:=fun hu=>k175 hu a0
   let p3:=nn (fun hu=>k44 hu a2 p2)
   let p4:=fun hu=>k571 hu
   let p5:=fun hu=>k163 hu p3
   let p6:=fun hu=>k313 hu
   let p7:=fun hu=>k148 hu p1
   let p8:=nn (fun hu=>k4 p6 hu p7)
   let p9:=fun hu=>k263 p8 hu
   let p10:=nn (fun hu=>k22 p5 p9 hu)
   let p11:=nn (fun hu=>k529 p10 hu a2)
   let p12:=fun hu=>k64 hu p11
   let p13:=fun hu=>k200 a0 hu
   let p14:=fun hu=>k447 hu p12 p13
   let p15:=fun hu=>k66 hu a0
   let p16:=nn (fun hu=>k578 hu p14 p13 p0 p15 a1)
   let p17:=fun hu=>k27 p16 hu
   let p18:=nn (fun hu=>k500 p1 p3 p4 hu p17)
   let p19:=fun hu=>k125 hu p18
   let p20:=fun hu=>k49 p18 hu
   let p21:=fun hu=>k504 hu p16 p4
   let p22:=fun hu=>k379 hu p21 p4
   k413 a1 p0 p19 p20 p22 p4
  have k580:c 32 = 0 → c 52 ≠ 2 → c 19 ≠ 1 → c 46 ≠ 2 → c 17 ≠ 2 → c 22 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k65 p0 hu a3)
   let p2:=fun hu=>k199 p1 hu
   let p3:=nn (fun hu=>k77 hu p2 a1)
   let p4:=fun hu=>k152 hu p3
   let p5:=fun hu=>k45 a0 hu
   let p6:=fun hu=>k568 p5 a5 hu
   let p7:=nn (fun hu=>k500 a5 a0 p6 hu a2)
   let p8:=fun hu=>k125 hu p7
   k23 p4 p8 a4
  have k581:c 32 = 2 → c 38 ≠ 0 → c 22 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k260 a0 hu
   let p1:=nn (fun hu=>k55 a1 hu p0)
   let p2:=fun hu=>k165 hu a0
   let p3:=nn (fun hu=>k509 a2 p2 hu)
   k89 p1 p3
  have k582:c 19 = 0 → c 17 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k571 hu
   let p1:=fun hu=>k504 hu a0 p0
   let p2:=fun hu=>k394 hu
   let p3:=fun hu=>k364 hu p1 p2 a1
   let p4:=fun hu=>k579 hu a1 a2
   let p5:=fun hu=>k527 hu p3 p4
   let p6:=fun hu=>k563 hu
   let p7:=fun hu=>k329 hu p5 p6
   let p8:=nn (fun hu=>k577 hu a2)
   let p9:=fun hu=>k581 hu p7 p8
   let p10:=nn (fun hu=>k44 hu a2 p9)
   let p11:=fun hu=>k163 hu p10
   let p12:=fun hu=>k313 hu
   let p13:=fun hu=>k148 hu p8
   let p14:=nn (fun hu=>k4 p12 hu p13)
   let p15:=fun hu=>k263 p14 hu
   let p16:=nn (fun hu=>k22 p11 p15 hu)
   let p17:=fun hu=>k27 a0 hu
   let p18:=nn (fun hu=>k580 p10 hu p17 p4 a1 p8)
   let p19:=fun hu=>k183 hu p18
   k529 p16 p19 a2
  have k583:c 17 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k582 hu a0 a1
   let p1:=fun hu=>k562 hu
   let p2:=nn (fun hu=>k26 p0 hu p1)
   let p3:=fun hu=>k195 p2 hu
   let p4:=fun hu=>k564 hu
   let p5:=fun hu=>k573 hu p0
   let p6:=fun hu=>k394 hu
   let p7:=fun hu=>k364 hu p5 p6 a0
   let p8:=fun hu=>k579 hu a0 a1
   let p9:=fun hu=>k527 hu p7 p8
   let p10:=fun hu=>k563 hu
   let p11:=fun hu=>k329 hu p9 p10
   let p12:=nn (fun hu=>k577 hu a1)
   let p13:=fun hu=>k581 hu p11 p12
   let p14:=nn (fun hu=>k44 hu a1 p13)
   let p15:=fun hu=>k173 p14 hu
   let p16:=nn (fun hu=>k65 p15 hu p8)
   let p17:=fun hu=>k199 p16 hu
   let p18:=fun hu=>k163 hu p14
   let p19:=fun hu=>k313 hu
   let p20:=fun hu=>k148 hu p12
   let p21:=nn (fun hu=>k4 p19 hu p20)
   let p22:=fun hu=>k263 p21 hu
   let p23:=nn (fun hu=>k22 p18 p22 hu)
   let p24:=nn (fun hu=>k529 p23 hu a1)
   let p25:=fun hu=>k183 p24 hu
   let p26:=nn (fun hu=>k77 hu p17 p25)
   let p27:=fun hu=>k152 hu p26
   let p28:=nn (fun hu=>k23 p27 hu a0)
   let p29:=fun hu=>k125 p28 hu
   let p30:=fun hu=>k571 hu
   let p31:=fun hu=>k497 hu p5 p25 p15 p30
   let p32:=fun hu=>k64 hu p24
   let p33:=fun hu=>k447 hu p32 p25
   let p34:=nn (fun hu=>k43 p31 p33 hu)
   let p35:=fun hu=>k215 p34 hu
   let p36:=nn (fun hu=>k47 hu p29 p35)
   let p37:=fun hu=>k107 p36 hu
   let p38:=nn (fun hu=>k74 p37 hu p30)
   let p39:=fun hu=>k95 hu p38
   let p40:=nn (fun hu=>k499 p34 hu p29)
   let p41:=fun hu=>k162 p40 hu
   let p42:=nn (fun hu=>k51 hu p39 p41)
   let p43:=fun hu=>k268 p42 hu
   let p44:=fun hu=>k314 hu
   let p45:=fun hu=>k291 hu p34
   let p46:=nn (fun hu=>k19 p44 hu p45)
   let p47:=fun hu=>k261 p46 hu
   let p48:=fun hu=>k443 hu p47 p41
   let p49:=fun hu=>k325 hu
   let p50:=nn (fun hu=>k417 p0 p27 p4 p3 p34 p30 hu)
   let p51:=fun hu=>k193 p50 hu
   let p52:=nn (fun hu=>k15 p49 hu p51)
   let p53:=fun hu=>k254 p52 hu
   let p54:=nn (fun hu=>k467 p3 p4 hu p43 p48 p53)
   let p55:=nn (fun hu=>k345 p42 hu p47)
   k222 p54 p55
  have k584:c 19 ≠ 0 → c 31 ≠ 1 → c 17 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k575 hu a2 a0
   let p1:=nn (fun hu=>k43 hu a1 p0)
   let p2:=fun hu=>k213 p1 hu
   let p3:=fun hu=>k573 hu a0
   let p4:=fun hu=>k571 hu
   k396 a2 p2 p3 p4
  have k585:c 32 = 0 → c 32 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k583 hu a1)
   let p1:=nn (fun hu=>k577 hu a1)
   let p2:=fun hu=>k571 hu
   let p3:=fun hu=>k163 hu a0
   let p4:=fun hu=>k313 hu
   let p5:=fun hu=>k148 hu p1
   let p6:=nn (fun hu=>k4 p4 hu p5)
   let p7:=fun hu=>k263 p6 hu
   let p8:=nn (fun hu=>k22 p3 p7 hu)
   let p9:=nn (fun hu=>k529 p8 hu a1)
   let p10:=fun hu=>k64 hu p9
   let p11:=fun hu=>k154 p0 hu
   let p12:=fun hu=>k447 hu p10 p11
   let p13:=nn (fun hu=>k584 hu p12 p0)
   let p14:=fun hu=>k27 p13 hu
   let p15:=nn (fun hu=>k500 p1 a0 p2 hu p14)
   let p16:=fun hu=>k48 hu p15
   let p17:=fun hu=>k504 hu p13 p2
   k396 p0 p16 p17 p2
  have k586:c 32 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k585 hu a0
   let p1:=nn (fun hu=>k44 p0 a0 hu)
   let p2:=nn (fun hu=>k577 hu a0)
   let p3:=nn (fun hu=>k581 p1 hu p2)
   let p4:=fun hu=>k563 hu
   let p5:=nn (fun hu=>k583 hu a0)
   let p6:=fun hu=>k24 hu p5
   let p7:=fun hu=>k513 p3 p4 hu p6
   let p8:=nn (fun hu=>k584 hu p7 p5)
   let p9:=fun hu=>k571 hu
   let p10:=fun hu=>k504 hu p8 p9
   let p11:=fun hu=>k154 p5 hu
   let p12:=nn (fun hu=>k522 p3 p10 p4 p11 p9 hu)
   let p13:=nn (fun hu=>k396 p5 hu p10 p9)
   let p14:=fun hu=>k48 p13 hu
   let p15:=nn (fun hu=>k499 p12 hu p14)
   let p16:=fun hu=>k162 p15 hu
   let p17:=fun hu=>k234 p5 hu
   let p18:=nn (fun hu=>k56 hu p10 p17)
   let p19:=fun hu=>k265 p18 hu
   let p20:=nn (fun hu=>k74 p19 hu p9)
   let p21:=fun hu=>k95 hu p20
   let p22:=fun hu=>k314 hu
   let p23:=fun hu=>k291 hu p12
   let p24:=nn (fun hu=>k19 p22 hu p23)
   let p25:=fun hu=>k261 p24 hu
   let p26:=fun hu=>k443 hu p25 p16
   k495 p16 p21 p26 p8
  have k587:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k150 hu a0
   k586 p0
  have k588:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k174 hu a0
   k586 p0
  have k589:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k259 hu a0
   k586 p0
  have k590:c 17 = 2 → False :=fun a0=>
   let p0:=fun hu=>k273 hu a0
   let p1:=fun hu=>k587 hu
   let p2:=fun hu=>k154 a0 hu
   let p3:=fun hu=>k447 hu p1 p2
   let p4:=nn (fun hu=>k584 hu p3 a0)
   let p5:=fun hu=>k571 hu
   let p6:=fun hu=>k504 hu p4 p5
   let p7:=fun hu=>k399 hu p0 p6 p5 p2
   let p8:=nn (fun hu=>k43 p7 p3 hu)
   let p9:=nn (fun hu=>k396 a0 hu p6 p5)
   let p10:=fun hu=>k48 p9 hu
   let p11:=nn (fun hu=>k499 p8 hu p10)
   let p12:=fun hu=>k162 p11 hu
   let p13:=fun hu=>k234 a0 hu
   let p14:=nn (fun hu=>k56 hu p6 p13)
   let p15:=fun hu=>k265 p14 hu
   let p16:=nn (fun hu=>k74 p15 hu p5)
   let p17:=fun hu=>k95 hu p16
   let p18:=fun hu=>k41 hu p11
   let p19:=fun hu=>k443 hu p18 p12
   k495 p12 p17 p19 p4
  have k591:c 19 = 0 → False :=fun a0=>
   let p0:=fun hu=>k587 hu
   let p1:=fun hu=>k571 hu
   let p2:=fun hu=>k504 hu a0 p1
   let p3:=fun hu=>k394 hu
   let p4:=fun hu=>k590 hu
   let p5:=fun hu=>k364 hu p2 p3 p4
   let p6:=nn (fun hu=>k586 hu)
   let p7:=nn (fun hu=>k569 hu p5 p6)
   let p8:=fun hu=>k200 p7 hu
   let p9:=fun hu=>k447 hu p0 p8
   let p10:=fun hu=>k83 hu p7
   let p11:=fun hu=>k399 hu p10 p2 p1 p8
   let p12:=nn (fun hu=>k43 p11 p9 hu)
   let p13:=fun hu=>k215 p12 hu
   let p14:=fun hu=>k379 hu p2 p1
   let p15:=nn (fun hu=>k413 p4 p10 hu p13 p14 p1)
   let p16:=fun hu=>k125 p15 hu
   let p17:=fun hu=>k66 hu p7
   let p18:=nn (fun hu=>k498 hu p9 p16 p8 a0 p17 p1)
   let p19:=fun hu=>k314 hu
   let p20:=fun hu=>k291 hu p12
   let p21:=nn (fun hu=>k19 p19 hu p20)
   let p22:=fun hu=>k261 p21 hu
   let p23:=nn (fun hu=>k499 p12 hu p16)
   let p24:=fun hu=>k162 p23 hu
   k443 p18 p22 p24
  have k592:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k573 a0 hu)
   k591 p0
  have k593:c 2 = 1 → False :=fun a0=>
   let p0:=fun hu=>k592 hu
   let p1:=fun hu=>k394 hu
   let p2:=fun hu=>k590 hu
   k364 a0 p0 p1 p2
  have k594:c 46 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k589 hu
   let p1:=fun hu=>k588 hu
   let p2:=nn (fun hu=>k65 hu p1 a0)
   let p3:=fun hu=>k204 hu p2
   let p4:=fun hu=>k563 hu
   let p5:=nn (fun hu=>k362 hu p0 p3 p4)
   let p6:=fun hu=>k593 hu
   k527 p5 p6 a0
  have k595:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k66 a0 hu
   k594 p0
  have k596:c 2 = 2 → False :=fun a0=>
   let p0:=fun hu=>k273 a0 hu
   let p1:=fun hu=>k83 a0 hu
   let p2:=fun hu=>k6 hu a0
   let p3:=fun hu=>k569 p1 p2 hu
   k583 p0 p3
  have k597:c 52 = 2 → False :=fun a0=>
   let p0:=fun hu=>k200 hu a0
   k594 p0
  have k598:c 31 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k591 hu
   let p1:=fun hu=>k597 hu
   let p2:=fun hu=>k596 hu
   let p3:=fun hu=>k595 hu
   let p4:=fun hu=>k590 hu
   k578 p0 a0 p1 p2 p3 p4
  have k599:False :=
   let p0:=nn (fun hu=>k598 hu)
   let p1:=fun hu=>k587 hu
   let p2:=fun hu=>k597 hu
   k447 p0 p1 p2
  exact k599
