import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27606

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

end PEqualNP.Outside.L_lib_27606

open PEqualNP.Outside.L_lib_27606 in
theorem PEqualNP.Outside.L_lib_27606 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 8), (0, 25), (0, 35), (0, 39), (1, 14), (1, 28), (1, 33), (1, 48), (2, 28), (2, 35), (2, 39), (2, 48), (3, 5), (3, 10), (3, 44), (4, 6), (4, 12), (4, 23), (4, 46), (5, 13), (5, 19), (5, 24), (5, 31), (5, 47), (5, 50), (6, 8), (6, 35), (6, 43), (7, 17), (7, 23), (7, 24), (7, 47), (8, 19), (8, 31), (9, 11), (9, 20), (9, 42), (10, 26), (10, 41), (10, 50), (11, 27), (11, 49), (12, 28), (12, 29), (12, 35), (13, 30), (13, 44), (14, 21), (14, 38), (14, 45), (15, 21), (15, 30), (15, 38), (15, 44), (16, 18), (16, 29), (16, 36), (16, 40), (17, 30), (17, 37), (17, 38), (18, 21), (18, 22), (18, 45), (19, 25), (20, 26), (20, 32), (20, 42), (21, 26), (22, 26), (22, 40), (22, 41), (23, 37), (23, 43), (24, 43), (25, 41), (25, 50), (27, 32), (27, 34), (28, 45), (29, 45), (29, 46), (30, 47), (31, 43), (32, 42), (33, 36), (33, 37), (33, 38), (34, 42), (34, 44), (36, 46), (36, 48), (37, 46), (39, 40), (39, 41), (40, 48), (42, 44), (42, 49), (44, 49)] →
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
  let c : ℕ → Fin 3 := fun n => perm (col0 34) (col0 42) (col0 n)
  have h : ∀ e ∈ [(0, 8), (0, 25), (0, 35), (0, 39), (1, 14), (1, 28), (1, 33), (1, 48), (2, 28), (2, 35), (2, 39), (2, 48), (3, 5), (3, 10), (3, 44), (4, 6), (4, 12), (4, 23), (4, 46), (5, 13), (5, 19), (5, 24), (5, 31), (5, 47), (5, 50), (6, 8), (6, 35), (6, 43), (7, 17), (7, 23), (7, 24), (7, 47), (8, 19), (8, 31), (9, 11), (9, 20), (9, 42), (10, 26), (10, 41), (10, 50), (11, 27), (11, 49), (12, 28), (12, 29), (12, 35), (13, 30), (13, 44), (14, 21), (14, 38), (14, 45), (15, 21), (15, 30), (15, 38), (15, 44), (16, 18), (16, 29), (16, 36), (16, 40), (17, 30), (17, 37), (17, 38), (18, 21), (18, 22), (18, 45), (19, 25), (20, 26), (20, 32), (20, 42), (21, 26), (22, 26), (22, 40), (22, 41), (23, 37), (23, 43), (24, 43), (25, 41), (25, 50), (27, 32), (27, 34), (28, 45), (29, 45), (29, 46), (30, 47), (31, 43), (32, 42), (33, 36), (33, 37), (33, 38), (34, 42), (34, 44), (36, 46), (36, 48), (37, 46), (39, 40), (39, 41), (40, 48), (42, 44), (42, 49), (44, 49)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 34) (col0 42) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 34 = 0 := perm_left (col0 34) (col0 42)
  have cv0 : c 42 = 1 := perm_right (col0 34) (col0 42) h_uv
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
  have e98 := (peel h).1
  have k0 : c 34 ≠ 0 → False := fun h => h cu0
  have k1 : c 42 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 0 = 1 → c 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k6 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k7 : c 1 = 1 → c 1 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k9 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k10 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k11 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k12 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k13 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k14 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k15 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k16 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k18 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k19 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k20 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k21 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k22 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k23 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k24 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k25 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k26 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k27 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k28 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k30 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k31 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k32 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k33 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k35 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k36 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k37 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k38 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k39 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k40 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k41 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k42 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k45 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k46 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k47 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k48 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k49 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k50 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k51 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k52 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k53 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k54 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k55 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k56 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k58 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k59 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k60 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k61 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k62 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k63 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k64 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k65 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k66 : c 29 = 0 → c 29 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k67 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k68 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k69 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k70 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k71 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k72 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k73 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k74 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k75 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k76 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k77 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k78 : c 35 = 0 → c 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k79 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k80 : c 35 = 1 → c 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k81 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k82 : c 36 = 0 → c 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k83 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k84 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k85 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k86 : c 37 = 0 → c 37 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k87 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k88 : c 37 = 1 → c 37 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k90 : c 38 = 0 → c 38 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k91 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k92 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k93 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k94 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k95 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k96 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k97 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k98 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k99 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k100 : c 43 = 0 → c 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k101 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k102 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k103 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k104 : c 46 = 0 → c 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k105 : c 46 = 1 → c 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k106 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k107 : c 47 = 0 → c 47 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k108 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k109 : c 48 = 0 → c 48 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k110 : c 48 = 0 → c 48 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k111 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k112 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k113 : c 42 = 1 → c 49 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k114 : c 3 = 2 → c 44 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k115 : c 22 = 0 → c 41 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k116 : c 22 = 1 → c 41 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k117 : c 22 = 2 → c 41 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k118 : c 22 = 0 → c 40 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k119 : c 22 = 1 → c 40 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k120 : c 22 = 2 → c 40 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k121 : c 18 = 0 → c 45 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k122 : c 18 = 1 → c 45 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k123 : c 18 = 2 → c 45 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k124 : c 0 = 0 → c 35 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k125 : c 0 = 1 → c 35 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k126 : c 0 = 2 → c 35 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k127 : c 12 = 0 → c 35 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k128 : c 12 = 1 → c 35 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k129 : c 12 = 2 → c 35 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k130 : c 2 = 0 → c 48 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k131 : c 2 = 1 → c 48 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k132 : c 2 = 2 → c 48 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k133 : c 3 = 0 → c 5 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k134 : c 3 = 1 → c 5 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k135 : c 17 = 0 → c 30 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k136 : c 17 = 1 → c 30 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k137 : c 17 = 2 → c 30 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k138 : c 0 = 0 → c 25 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k139 : c 0 = 1 → c 25 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k140 : c 0 = 2 → c 25 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k141 : c 12 = 0 → c 29 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k142 : c 12 = 1 → c 29 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k143 : c 12 = 2 → c 29 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k144 : c 25 = 0 → c 41 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k145 : c 25 = 1 → c 41 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k146 : c 25 = 2 → c 41 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k147 : c 30 = 0 → c 47 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k148 : c 30 = 1 → c 47 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k149 : c 30 = 2 → c 47 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k150 : c 10 = 0 → c 41 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k151 : c 10 = 1 → c 41 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k152 : c 10 = 2 → c 41 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k153 : c 16 = 0 → c 18 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k154 : c 16 = 1 → c 18 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k155 : c 16 = 2 → c 18 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k156 : c 21 = 0 → c 26 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k157 : c 21 = 1 → c 26 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k158 : c 9 = 0 → c 20 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k159 : c 14 = 0 → c 21 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k160 : c 14 = 1 → c 21 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k161 : c 14 = 2 → c 21 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k162 : c 2 = 0 → c 35 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k163 : c 2 = 1 → c 35 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k164 : c 2 = 2 → c 35 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k165 : c 33 = 0 → c 36 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k166 : c 33 = 1 → c 36 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k167 : c 33 = 2 → c 36 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k168 : c 40 = 0 → c 48 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k169 : c 40 = 1 → c 48 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k170 : c 40 = 2 → c 48 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k171 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k172 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k173 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k174 : c 42 = 1 → c 44 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k175 : c 17 = 0 → c 38 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k176 : c 17 = 1 → c 38 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k177 : c 17 = 2 → c 38 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k178 : c 13 = 0 → c 30 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k179 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k180 : c 16 = 0 → c 40 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k181 : c 16 = 1 → c 40 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k182 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k183 : c 14 = 0 → c 45 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k184 : c 14 = 1 → c 45 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k185 : c 14 = 2 → c 45 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k186 : c 0 = 0 → c 39 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k187 : c 0 = 1 → c 39 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k188 : c 0 = 2 → c 39 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k189 : c 5 = 0 → c 24 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k190 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k191 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k192 : c 15 = 0 → c 21 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k193 : c 15 = 1 → c 21 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k194 : c 29 = 0 → c 46 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k195 : c 29 = 1 → c 46 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k196 : c 29 = 2 → c 46 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k197 : c 33 = 0 → c 38 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k198 : c 33 = 1 → c 38 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k199 : c 33 = 2 → c 38 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k200 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k201 : c 16 = 1 → c 36 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k202 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k203 : c 7 = 0 → c 17 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k204 : c 7 = 1 → c 17 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k205 : c 7 = 2 → c 17 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k206 : c 37 = 0 → c 46 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k207 : c 37 = 1 → c 46 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k208 : c 37 = 2 → c 46 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k209 : c 4 = 0 → c 46 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k210 : c 4 = 1 → c 46 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k211 : c 4 = 2 → c 46 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k212 : c 28 = 0 → c 45 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k213 : c 28 = 1 → c 45 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k214 : c 28 = 2 → c 45 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k215 : c 18 = 0 → c 22 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k216 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k217 : c 18 = 2 → c 22 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k218 : c 13 = 2 → c 44 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k219 : c 5 = 0 → c 31 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k220 : c 5 = 1 → c 31 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k221 : c 5 = 2 → c 31 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k222 : c 17 = 0 → c 37 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k223 : c 17 = 1 → c 37 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k224 : c 17 = 2 → c 37 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k225 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k226 : c 33 = 1 → c 37 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k227 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k228 : c 8 = 0 → c 19 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k229 : c 8 = 1 → c 19 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k230 : c 8 = 2 → c 19 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k231 : c 3 = 0 → c 10 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k232 : c 3 = 1 → c 10 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k233 : c 9 = 2 → c 11 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k234 : c 15 = 0 → c 38 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k235 : c 15 = 1 → c 38 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k236 : c 9 = 1 → c 42 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k237 : c 10 = 0 → c 50 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k238 : c 10 = 1 → c 50 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k239 : c 10 = 2 → c 50 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k240 : c 16 = 0 → c 29 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k241 : c 16 = 1 → c 29 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k242 : c 16 = 2 → c 29 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k243 : c 0 = 0 → c 8 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k244 : c 0 = 1 → c 8 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k245 : c 0 = 2 → c 8 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k246 : c 1 = 0 → c 14 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k247 : c 1 = 1 → c 14 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k248 : c 1 = 2 → c 14 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k249 : c 14 = 0 → c 38 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k250 : c 14 = 1 → c 38 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k251 : c 14 = 2 → c 38 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k252 : c 31 = 0 → c 43 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k253 : c 31 = 1 → c 43 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k254 : c 31 = 2 → c 43 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k255 : c 7 = 0 → c 23 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k256 : c 7 = 1 → c 23 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k257 : c 7 = 2 → c 23 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k258 : c 44 = 2 → c 49 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k259 : c 11 = 0 → c 49 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k260 : c 12 = 0 → c 28 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k261 : c 12 = 1 → c 28 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k262 : c 12 = 2 → c 28 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k263 : c 27 = 2 → c 32 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k264 : c 6 = 0 → c 8 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k265 : c 6 = 1 → c 8 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k266 : c 6 = 2 → c 8 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k267 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k268 : c 4 = 1 → c 12 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k269 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k270 : c 23 = 0 → c 43 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k271 : c 23 = 1 → c 43 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k272 : c 23 = 2 → c 43 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k273 : c 32 = 1 → c 42 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k274 : c 6 = 0 → c 35 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k275 : c 6 = 1 → c 35 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k276 : c 6 = 2 → c 35 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k277 : c 8 = 0 → c 31 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k278 : c 8 = 1 → c 31 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k279 : c 8 = 2 → c 31 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k280 : c 36 = 0 → c 46 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k281 : c 36 = 1 → c 46 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k282 : c 36 = 2 → c 46 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k283 : c 20 = 0 → c 32 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k284 : c 15 = 2 → c 44 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k285 : c 29 = 0 → c 45 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k286 : c 29 = 1 → c 45 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k287 : c 29 = 2 → c 45 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k288 : c 1 = 0 → c 28 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k289 : c 1 = 1 → c 28 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k290 : c 1 = 2 → c 28 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k291 : c 7 = 0 → c 47 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k292 : c 7 = 1 → c 47 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k293 : c 7 = 2 → c 47 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k294 : c 23 = 0 → c 37 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k295 : c 23 = 1 → c 37 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k296 : c 23 = 2 → c 37 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k297 : c 4 = 0 → c 6 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k298 : c 4 = 1 → c 6 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k299 : c 4 = 2 → c 6 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k300 : c 15 = 0 → c 30 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k301 : c 15 = 1 → c 30 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k302 : c 7 = 0 → c 24 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k303 : c 7 = 1 → c 24 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k304 : c 7 = 2 → c 24 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k305 : c 27 = 0 → c 34 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k306 : c 25 = 0 → c 50 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k307 : c 25 = 1 → c 50 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k308 : c 25 = 2 → c 50 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k309 : c 2 = 0 → c 28 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k310 : c 2 = 1 → c 28 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k311 : c 2 = 2 → c 28 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k312 : c 5 = 0 → c 47 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k313 : c 5 = 1 → c 47 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k314 : c 5 = 2 → c 47 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k315 : c 2 = 0 → c 39 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k316 : c 2 = 1 → c 39 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k317 : c 2 = 2 → c 39 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k318 : c 20 = 2 → c 26 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k319 : c 34 = 0 → c 44 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k320 : c 5 = 0 → c 19 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k321 : c 5 = 1 → c 19 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k322 : c 5 = 2 → c 19 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k323 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k324 : c 19 = 0 → c 25 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k325 : c 19 = 1 → c 25 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k326 : c 19 = 2 → c 25 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k327 : c 18 = 0 → c 21 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k328 : c 18 = 1 → c 21 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k329 : c 18 = 2 → c 21 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k330 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k331 : c 39 = 1 → c 40 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k332 : c 39 = 2 → c 40 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k333 : c 1 = 0 → c 33 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k334 : c 1 = 1 → c 33 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k335 : c 1 = 2 → c 33 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k336 : c 36 = 0 → c 48 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k337 : c 36 = 1 → c 48 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k338 : c 36 = 2 → c 48 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k339 : c 11 = 1 → c 27 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k340 : c 39 = 0 → c 41 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k341 : c 39 = 1 → c 41 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k342 : c 39 = 2 → c 41 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k343 : c 22 = 0 → c 26 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k344 : c 22 = 1 → c 26 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k345 : c 24 = 0 → c 43 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k346 : c 24 = 1 → c 43 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k347 : c 24 = 2 → c 43 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k348 : c 1 = 0 → c 48 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k349 : c 1 = 1 → c 48 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k350 : c 1 = 2 → c 48 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k351 : c 6 = 0 → c 43 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k352 : c 6 = 1 → c 43 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k353 : c 6 = 2 → c 43 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k354 : c 10 = 0 → c 26 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k355 : c 10 = 1 → c 26 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k356 : c 5 = 0 → c 50 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k357 : c 5 = 1 → c 50 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k358 : c 5 = 2 → c 50 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k359 : c 5 = 0 → c 13 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k360 : c 5 = 1 → c 13 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k361:c 49 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k113 p0 a0
  have k362:c 44 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k174 p0 a0
  have k363:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k236 a0 p0
  have k364:c 32 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k273 a0 p0
  have k365:c 27 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k305 a0 p0
  have k366:c 44 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k319 p0 a0
  have k367:c 44 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k362 hu
   k101 p0 p1 a0
  have k368:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k114 a0 hu
   k367 p0
  have k369:c 13 = 2 → False :=fun a0=>
   let p0:=fun hu=>k218 a0 hu
   k367 p0
  have k370:c 49 = 2 → False :=fun a0=>
   let p0:=fun hu=>k258 hu a0
   k367 p0
  have k371:c 15 = 2 → False :=fun a0=>
   let p0:=fun hu=>k284 a0 hu
   k367 p0
  have k372:c 49 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k361 hu
   let p1:=fun hu=>k370 hu
   k111 a0 p0 p1
  have k373:c 11 = 0 → False :=fun a0=>
   let p0:=fun hu=>k259 a0 hu
   k372 p0
  have k374:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k323 a0 p0
  have k375:c 41 = 0 → c 0 ≠ 0 → c 39 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k144 hu a0
   let p1:=nn (fun hu=>k59 p0 hu a3)
   let p2:=fun hu=>k139 hu p1
   let p3:=fun hu=>k340 hu a0
   let p4:=nn (fun hu=>k91 p3 a2 hu)
   let p5:=fun hu=>k188 hu p4
   k2 a1 p2 p5
  have k376:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k373 hu
   let p1:=fun hu=>k158 hu a0
   let p2:=fun hu=>k363 hu
   let p3:=nn (fun hu=>k29 p1 p2 hu)
   let p4:=fun hu=>k233 p3 hu
   let p5:=nn (fun hu=>k31 p0 hu p4)
   let p6:=fun hu=>k365 hu
   let p7:=fun hu=>k283 a0 hu
   let p8:=fun hu=>k364 hu
   let p9:=nn (fun hu=>k73 p7 p8 hu)
   let p10:=fun hu=>k263 hu p9
   let p11:=nn (fun hu=>k61 p6 hu p10)
   k339 p5 p11
  have k377:c 20 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k376 hu
   let p1:=fun hu=>k374 hu
   k49 p0 p1 a0
  have k378:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k318 hu a0
   k377 p0
  have k379:c 0 = 0 → c 31 ≠ 1 → c 35 ≠ 1 → c 12 ≠ 0 → c 43 ≠ 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k124 a0 hu
   let p1:=nn (fun hu=>k77 p0 a2 hu)
   let p2:=fun hu=>k129 hu p1
   let p3:=nn (fun hu=>k32 a3 hu p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=nn (fun hu=>k11 hu p4 a5)
   let p6:=fun hu=>k297 p5 hu
   let p7:=fun hu=>k276 hu p1
   let p8:=nn (fun hu=>k18 p6 hu p7)
   let p9:=fun hu=>k352 p8 hu
   let p10:=nn (fun hu=>k99 hu p9 a4)
   let p11:=fun hu=>k252 hu p10
   let p12:=fun hu=>k243 a0 hu
   let p13:=fun hu=>k265 p8 hu
   let p14:=nn (fun hu=>k25 p12 p13 hu)
   let p15:=fun hu=>k279 p14 hu
   k69 p11 a1 p15
  have k380:c 5 = 0 → c 31 ≠ 1 → c 8 ≠ 0 → c 39 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k219 a0 hu
   let p1:=nn (fun hu=>k69 p0 a1 hu)
   let p2:=fun hu=>k279 hu p1
   let p3:=nn (fun hu=>k25 a2 hu p2)
   let p4:=fun hu=>k244 hu p3
   let p5:=fun hu=>k188 hu a3
   let p6:=nn (fun hu=>k2 hu p4 p5)
   let p7:=fun hu=>k138 p6 hu
   let p8:=fun hu=>k133 hu a0
   let p9:=fun hu=>k368 hu
   let p10:=nn (fun hu=>k10 p8 hu p9)
   let p11:=fun hu=>k232 p10 hu
   let p12:=fun hu=>k239 hu a4
   let p13:=nn (fun hu=>k30 hu p11 p12)
   let p14:=fun hu=>k150 p13 hu
   let p15:=fun hu=>k342 a3 hu
   let p16:=nn (fun hu=>k98 p14 hu p15)
   let p17:=fun hu=>k145 hu p16
   let p18:=fun hu=>k308 hu a4
   k59 p7 p17 p18
  have k381:c 30 = 1 → c 33 ≠ 0 → c 38 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k136 hu a0
   let p1:=fun hu=>k301 hu a0
   let p2:=fun hu=>k371 hu
   let p3:=nn (fun hu=>k40 hu p1 p2)
   let p4:=fun hu=>k234 p3 hu
   let p5:=nn (fun hu=>k89 p4 a2 hu)
   let p6:=fun hu=>k177 hu p5
   let p7:=nn (fun hu=>k44 hu p0 p6)
   let p8:=fun hu=>k222 p7 hu
   let p9:=fun hu=>k199 hu p5
   let p10:=nn (fun hu=>k74 a1 hu p9)
   let p11:=fun hu=>k226 p10 hu
   k85 p8 p11 a3
  have k382:c 39 = 2 → c 5 = 0 → c 35 ≠ 0 → c 12 ≠ 1 → c 43 ≠ 2 → c 4 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k133 hu a1
   let p1:=fun hu=>k368 hu
   let p2:=nn (fun hu=>k10 p0 hu p1)
   let p3:=fun hu=>k232 p2 hu
   let p4:=fun hu=>k239 hu a6
   let p5:=nn (fun hu=>k30 hu p3 p4)
   let p6:=fun hu=>k150 p5 hu
   let p7:=fun hu=>k342 a0 hu
   let p8:=nn (fun hu=>k98 p6 hu p7)
   let p9:=fun hu=>k145 hu p8
   let p10:=fun hu=>k308 hu a6
   let p11:=nn (fun hu=>k59 hu p9 p10)
   let p12:=fun hu=>k138 hu p11
   let p13:=fun hu=>k188 hu a0
   let p14:=nn (fun hu=>k2 p12 hu p13)
   let p15:=fun hu=>k125 p14 hu
   let p16:=nn (fun hu=>k77 a2 p15 hu)
   let p17:=fun hu=>k129 hu p16
   let p18:=nn (fun hu=>k32 hu a3 p17)
   let p19:=fun hu=>k267 hu p18
   let p20:=nn (fun hu=>k11 p19 hu a5)
   let p21:=fun hu=>k298 p20 hu
   let p22:=fun hu=>k276 hu p16
   let p23:=nn (fun hu=>k18 hu p21 p22)
   let p24:=fun hu=>k264 p23 hu
   let p25:=nn (fun hu=>k380 a1 hu p24 a0 a6)
   let p26:=fun hu=>k351 p23 hu
   let p27:=nn (fun hu=>k99 p26 hu a4)
   k253 p25 p27
  have k383:c 10 = 0 → c 22 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k354 a0 hu
   let p1:=fun hu=>k378 hu
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k344 hu p2
   let p4:=fun hu=>k150 a0 hu
   let p5:=nn (fun hu=>k98 p4 a2 hu)
   let p6:=fun hu=>k117 hu p5
   k52 a1 p3 p6
  have k384:c 45 = 0 → c 18 ≠ 1 → c 16 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 hu a0
   let p1:=nn (fun hu=>k64 p0 hu a3)
   let p2:=fun hu=>k241 hu p1
   let p3:=fun hu=>k121 hu a0
   let p4:=nn (fun hu=>k46 p3 a1 hu)
   let p5:=fun hu=>k155 hu p4
   k41 a2 p2 p5
  have k385:c 45 = 1 → c 31 ≠ 1 → c 24 ≠ 1 → c 28 ≠ 0 → c 35 ≠ 0 → c 0 ≠ 1 → c 46 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k286 hu a0
   let p1:=fun hu=>k196 hu a6
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k141 hu p2
   let p4:=fun hu=>k213 hu a0
   let p5:=nn (fun hu=>k62 a3 p4 hu)
   let p6:=fun hu=>k262 hu p5
   let p7:=nn (fun hu=>k32 p3 hu p6)
   let p8:=fun hu=>k128 p7 hu
   let p9:=nn (fun hu=>k77 a4 p8 hu)
   let p10:=fun hu=>k126 hu p9
   let p11:=nn (fun hu=>k2 hu a5 p10)
   let p12:=fun hu=>k211 hu a6
   let p13:=nn (fun hu=>k379 p11 a1 p8 p3 hu p12)
   let p14:=fun hu=>k347 hu p13
   let p15:=nn (fun hu=>k57 hu a2 p14)
   let p16:=fun hu=>k302 hu p15
   let p17:=fun hu=>k268 hu p7
   let p18:=nn (fun hu=>k11 hu p17 p12)
   let p19:=fun hu=>k171 p18 hu
   let p20:=fun hu=>k272 hu p13
   let p21:=nn (fun hu=>k54 p19 hu p20)
   let p22:=fun hu=>k256 hu p21
   k22 p16 p22 a7
  have k386:c 14 = 1 → c 30 = 1 → c 37 ≠ 2 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a3)
   let p2:=fun hu=>k250 a0 hu
   let p3:=nn (fun hu=>k381 a1 hu p2 a2)
   k333 p1 p3
  have k387:c 43 = 2 → c 23 ≠ 1 → c 24 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k54 hu a1 p0)
   let p2:=fun hu=>k255 hu p1
   let p3:=fun hu=>k347 hu a0
   let p4:=nn (fun hu=>k57 a2 hu p3)
   let p5:=fun hu=>k303 hu p4
   k22 p2 p5 a3
  have k388:c 18 = 2 → c 22 ≠ 1 → c 16 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k217 a0 hu
   let p1:=nn (fun hu=>k52 hu a1 p0)
   let p2:=fun hu=>k118 p1 hu
   let p3:=fun hu=>k155 hu a0
   let p4:=nn (fun hu=>k41 a2 hu p3)
   let p5:=fun hu=>k181 p4 hu
   k95 p2 p5 a3
  have k389:c 41 = 2 → c 22 ≠ 0 → c 39 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k342 hu a0
   let p1:=nn (fun hu=>k91 hu a2 p0)
   let p2:=fun hu=>k330 p1 hu
   let p3:=fun hu=>k117 hu a0
   let p4:=nn (fun hu=>k52 a1 hu p3)
   let p5:=fun hu=>k119 p4 hu
   k95 p2 p5 a3
  have k390:c 46 = 1 → c 33 ≠ 1 → c 37 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu a0
   let p1:=nn (fun hu=>k81 hu p0 a3)
   let p2:=fun hu=>k165 hu p1
   let p3:=fun hu=>k207 hu a0
   let p4:=nn (fun hu=>k85 a2 p3 hu)
   let p5:=fun hu=>k227 hu p4
   k74 p2 a1 p5
  have k391:c 16 = 0 → c 18 ≠ 1 → c 22 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=nn (fun hu=>k95 p0 hu a3)
   let p2:=fun hu=>k119 hu p1
   let p3:=fun hu=>k153 a0 hu
   let p4:=nn (fun hu=>k46 p3 a1 hu)
   let p5:=fun hu=>k217 p4 hu
   k52 a2 p2 p5
  have k392:c 33 = 1 → c 14 ≠ 1 → c 38 ≠ 0 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a3)
   let p2:=fun hu=>k246 p1 hu
   let p3:=fun hu=>k198 a0 hu
   let p4:=nn (fun hu=>k89 a2 p3 hu)
   let p5:=fun hu=>k251 hu p4
   k37 p2 a1 p5
  have k393:c 46 = 0 → c 29 ≠ 1 → c 16 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k280 hu a0
   let p1:=nn (fun hu=>k81 p0 hu a3)
   let p2:=fun hu=>k201 hu p1
   let p3:=fun hu=>k194 hu a0
   let p4:=nn (fun hu=>k64 p3 a1 hu)
   let p5:=fun hu=>k242 hu p4
   k41 a2 p2 p5
  have k394:c 43 = 2 → c 23 ≠ 0 → c 24 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k347 hu a0
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k302 hu p1
   let p3:=fun hu=>k272 hu a0
   let p4:=nn (fun hu=>k54 a1 hu p3)
   let p5:=fun hu=>k256 hu p4
   k22 p2 p5 a3
  have k395:c 6 = 2 → c 12 ≠ 2 → c 4 ≠ 1 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu a0
   let p1:=nn (fun hu=>k11 hu a2 p0)
   let p2:=fun hu=>k267 p1 hu
   let p3:=fun hu=>k276 a0 hu
   let p4:=nn (fun hu=>k77 a3 hu p3)
   let p5:=fun hu=>k128 hu p4
   k32 p2 p5 a1
  have k396:c 43 = 0 → c 6 ≠ 2 → c 31 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k351 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a1)
   let p2:=fun hu=>k265 p1 hu
   let p3:=fun hu=>k252 hu a0
   let p4:=nn (fun hu=>k69 p3 a2 hu)
   let p5:=fun hu=>k279 hu p4
   k25 a3 p2 p5
  have k397:c 6 ≠ 2 → c 43 ≠ 2 → c 23 ≠ 0 → c 4 ≠ 1 → c 31 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k396 hu a0 a4 a5
   let p1:=nn (fun hu=>k99 p0 hu a1)
   let p2:=fun hu=>k352 hu p1
   let p3:=nn (fun hu=>k18 hu p2 a0)
   let p4:=fun hu=>k297 hu p3
   let p5:=fun hu=>k271 hu p1
   let p6:=nn (fun hu=>k54 a2 p5 hu)
   let p7:=fun hu=>k173 hu p6
   k11 p4 a3 p7
  have k398:c 12 = 2 → c 45 ≠ 1 → c 16 ≠ 0 → c 18 ≠ 1 → c 14 ≠ 1 → c 35 ≠ 0 → c 48 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=fun hu=>k384 hu a3 a2 p0
   let p2:=nn (fun hu=>k102 p1 a1 hu)
   let p3:=fun hu=>k185 hu p2
   let p4:=nn (fun hu=>k37 hu a4 p3)
   let p5:=fun hu=>k246 hu p4
   let p6:=fun hu=>k350 hu a6
   let p7:=nn (fun hu=>k6 p5 hu p6)
   let p8:=fun hu=>k129 a0 hu
   let p9:=nn (fun hu=>k77 a5 hu p8)
   let p10:=fun hu=>k163 hu p9
   let p11:=fun hu=>k132 hu a6
   let p12:=nn (fun hu=>k8 hu p10 p11)
   let p13:=fun hu=>k309 p12 hu
   let p14:=fun hu=>k262 a0 hu
   let p15:=nn (fun hu=>k62 p13 hu p14)
   k289 p7 p15
  have k399:c 46 = 1 → c 12 ≠ 2 → c 33 ≠ 1 → c 31 ≠ 1 → c 24 ≠ 1 → c 8 ≠ 0 → c 35 ≠ 0 → c 7 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k210 hu a0
   let p1:=fun hu=>k395 hu a1 p0 a6
   let p2:=nn (fun hu=>k390 a0 a2 hu a8)
   let p3:=fun hu=>k294 hu p2
   let p4:=fun hu=>k394 hu p3 a4 a7
   k397 p1 p4 p3 p0 a3 a5
  have k400:c 29 = 0 → c 12 ≠ 2 → c 28 ≠ 0 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k141 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a1)
   let p2:=fun hu=>k261 p1 hu
   let p3:=fun hu=>k285 a0 hu
   let p4:=nn (fun hu=>k102 p3 a3 hu)
   let p5:=fun hu=>k214 hu p4
   k62 a2 p2 p5
  have k401:c 0 = 0 → c 41 ≠ 0 → c 39 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=nn (fun hu=>k59 p0 hu a3)
   let p2:=fun hu=>k145 p1 hu
   let p3:=fun hu=>k186 a0 hu
   let p4:=nn (fun hu=>k91 p3 a2 hu)
   let p5:=fun hu=>k342 p4 hu
   k98 a1 p2 p5
  have k402:c 16 ≠ 0 → c 22 ≠ 1 → c 18 ≠ 0 → c 16 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k41 a0 hu a3)
   let p1:=fun hu=>k154 p0 hu
   let p2:=fun hu=>k388 hu a1 a0 a4
   k46 a2 p1 p2
  have k403:c 22 = 1 → c 41 ≠ 0 → c 39 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 a0 hu
   let p1:=fun hu=>k53 hu a0
   let p2:=fun hu=>k389 hu p1 a2 a3
   k98 a1 p0 p2
  have k404:c 35 = 2 → c 6 ≠ 1 → c 43 ≠ 2 → c 31 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k276 hu a0
   let p1:=nn (fun hu=>k18 hu a1 p0)
   let p2:=fun hu=>k351 p1 hu
   let p3:=nn (fun hu=>k99 p2 hu a2)
   let p4:=fun hu=>k253 hu p3
   let p5:=fun hu=>k264 p1 hu
   let p6:=fun hu=>k126 hu a0
   let p7:=nn (fun hu=>k2 a4 hu p6)
   let p8:=fun hu=>k244 p7 hu
   let p9:=nn (fun hu=>k25 p5 p8 hu)
   let p10:=fun hu=>k279 p9 hu
   k69 a3 p4 p10
  have k405:c 35 = 1 → c 0 ≠ 0 → c 39 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 hu a0
   let p1:=nn (fun hu=>k8 hu p0 a3)
   let p2:=fun hu=>k315 p1 hu
   let p3:=fun hu=>k125 hu a0
   let p4:=nn (fun hu=>k2 a1 p3 hu)
   let p5:=fun hu=>k188 p4 hu
   k91 p2 a2 p5
  have k406:c 10 = 1 → c 41 ≠ 0 → c 39 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=nn (fun hu=>k98 a1 p0 hu)
   let p2:=fun hu=>k355 a0 hu
   let p3:=fun hu=>k378 hu
   let p4:=nn (fun hu=>k60 hu p2 p3)
   let p5:=fun hu=>k343 hu p4
   k389 p1 p5 a2 a3
  have k407:c 12 = 2 → c 14 ≠ 1 → c 21 ≠ 0 → c 16 ≠ 0 → c 28 ≠ 0 → c 35 ≠ 0 → c 48 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=nn (fun hu=>k62 a4 hu p0)
   let p2:=fun hu=>k289 hu p1
   let p3:=fun hu=>k350 hu a6
   let p4:=nn (fun hu=>k6 hu p2 p3)
   let p5:=fun hu=>k246 p4 hu
   let p6:=nn (fun hu=>k37 p5 a1 hu)
   let p7:=fun hu=>k213 p1 hu
   let p8:=nn (fun hu=>k398 a0 p7 a3 hu a1 a5 a6)
   let p9:=fun hu=>k328 p8 hu
   let p10:=nn (fun hu=>k50 a2 p9 hu)
   k161 p6 p10
  have k408:c 14 = 2 → c 29 = 1 → c 21 ≠ 0 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k286 a1 hu
   let p1:=fun hu=>k185 a0 hu
   let p2:=nn (fun hu=>k102 hu p0 p1)
   let p3:=fun hu=>k161 a0 hu
   let p4:=nn (fun hu=>k50 a2 hu p3)
   let p5:=fun hu=>k328 hu p4
   let p6:=fun hu=>k67 a1 hu
   k384 p2 p5 a3 p6
  have k409:c 37 = 0 → c 23 ≠ 1 → c 17 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a2)
   let p2:=fun hu=>k204 hu p1
   let p3:=fun hu=>k294 hu a0
   let p4:=nn (fun hu=>k54 p3 a1 hu)
   let p5:=fun hu=>k257 hu p4
   k22 a3 p2 p5
  have k410:c 37 = 1 → c 17 ≠ 2 → c 33 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k223 hu a0
   let p1:=nn (fun hu=>k44 hu p0 a1)
   let p2:=fun hu=>k175 p1 hu
   let p3:=fun hu=>k226 hu a0
   let p4:=nn (fun hu=>k74 a2 p3 hu)
   let p5:=fun hu=>k199 p4 hu
   k89 p2 a3 p5
  have k411:c 45 = 0 → c 29 ≠ 1 → c 18 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k121 hu a0
   let p1:=nn (fun hu=>k46 p0 hu a2)
   let p2:=fun hu=>k154 hu p1
   let p3:=fun hu=>k285 hu a0
   let p4:=nn (fun hu=>k64 p3 a1 hu)
   let p5:=fun hu=>k242 hu p4
   k41 a3 p2 p5
  have k412:c 29 ≠ 1 → c 6 ≠ 2 → c 4 ≠ 1 → c 18 ≠ 2 → c 16 ≠ 0 → c 28 ≠ 0 → c 45 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k411 hu a0 a3 a4
   let p1:=nn (fun hu=>k102 p0 a6 hu)
   let p2:=fun hu=>k287 hu p1
   let p3:=nn (fun hu=>k64 hu a0 p2)
   let p4:=nn (fun hu=>k400 p3 hu a5 a6)
   let p5:=fun hu=>k269 hu p4
   let p6:=nn (fun hu=>k11 hu a2 p5)
   let p7:=fun hu=>k297 p6 hu
   let p8:=fun hu=>k214 hu p1
   let p9:=nn (fun hu=>k62 a5 hu p8)
   let p10:=fun hu=>k310 hu p9
   let p11:=nn (fun hu=>k8 hu p10 a7)
   let p12:=fun hu=>k162 p11 hu
   let p13:=fun hu=>k129 p4 hu
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k275 hu p14
   k18 p7 p15 a1
  have k413:c 37 ≠ 2 → c 23 ≠ 1 → c 7 ≠ 0 → c 30 ≠ 0 → c 14 = 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k386 a4 hu a0 a5
   let p1:=nn (fun hu=>k68 a3 p0 hu)
   let p2:=fun hu=>k137 hu p1
   let p3:=fun hu=>k409 hu a1 p2 a2
   let p4:=fun hu=>k247 hu a4
   let p5:=nn (fun hu=>k6 hu p4 a5)
   let p6:=fun hu=>k333 p5 hu
   let p7:=fun hu=>k250 a4 hu
   let p8:=fun hu=>k410 hu p2 p6 p7
   k85 p3 p8 a0
  have k414:c 39 = 1 → c 10 = 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k341 a0 hu
   let p1:=nn (fun hu=>k383 a1 hu p0)
   let p2:=fun hu=>k331 a0 hu
   let p3:=nn (fun hu=>k95 hu p2 a2)
   k118 p1 p3
  have k415:c 12 = 2 → c 35 ≠ 1 → c 28 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k77 hu a1 p0)
   let p2:=fun hu=>k162 hu p1
   let p3:=fun hu=>k262 a0 hu
   let p4:=nn (fun hu=>k62 a2 hu p3)
   let p5:=fun hu=>k310 hu p4
   k8 p2 p5 a3
  have k416:c 29 ≠ 1 → c 29 ≠ 0 → c 18 ≠ 2 → c 16 ≠ 0 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k411 hu a0 a2 a3
   let p1:=nn (fun hu=>k64 a1 a0 hu)
   let p2:=fun hu=>k287 p1 hu
   k102 p0 a4 p2
  have k417:c 37 = 1 → c 35 = 2 → c 4 ≠ 0 → c 7 ≠ 1 → c 31 ≠ 0 → c 24 ≠ 0 → c 0 ≠ 0 → c 33 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k295 hu a0
   let p1:=nn (fun hu=>k410 a0 hu a7 a8)
   let p2:=fun hu=>k205 hu p1
   let p3:=fun hu=>k387 hu p0 a5 p2
   let p4:=nn (fun hu=>k404 a1 hu p3 a4 a6)
   let p5:=fun hu=>k298 hu p4
   let p6:=nn (fun hu=>k11 a2 p5 hu)
   let p7:=nn (fun hu=>k22 hu a3 p2)
   let p8:=fun hu=>k255 p7 hu
   let p9:=nn (fun hu=>k54 p8 p0 hu)
   k173 p6 p9
  have k418:c 12 = 0 → c 7 ≠ 1 → c 31 ≠ 0 → c 24 ≠ 0 → c 35 ≠ 1 → c 0 ≠ 0 → c 37 ≠ 2 → c 46 ≠ 1 → c 33 ≠ 0 → c 38 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k127 a0 hu
   let p1:=nn (fun hu=>k77 p0 a4 hu)
   let p2:=fun hu=>k267 hu a0
   let p3:=fun hu=>k417 hu p1 p2 a1 a2 a3 a5 a8 a9
   let p4:=nn (fun hu=>k85 hu p3 a6)
   let p5:=fun hu=>k294 hu p4
   let p6:=fun hu=>k206 p4 hu
   let p7:=nn (fun hu=>k103 p6 a7 hu)
   let p8:=fun hu=>k211 hu p7
   let p9:=nn (fun hu=>k11 p2 hu p8)
   let p10:=fun hu=>k172 p9 hu
   let p11:=nn (fun hu=>k54 p5 p10 hu)
   let p12:=fun hu=>k298 p9 hu
   let p13:=nn (fun hu=>k404 p1 p12 hu a2 a5)
   k272 p11 p13
  have k419:c 29 ≠ 2 → c 18 ≠ 1 → c 16 ≠ 0 → c 29 ≠ 0 → c 21 ≠ 0 → c 28 ≠ 0 → c 14 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k64 a3 hu a0)
   let p1:=fun hu=>k408 hu p0 a4 a2
   let p2:=nn (fun hu=>k37 hu a6 p1)
   let p3:=fun hu=>k246 hu p2
   let p4:=nn (fun hu=>k6 p3 hu a7)
   let p5:=fun hu=>k384 hu a1 a2 a0
   let p6:=fun hu=>k286 p0 hu
   let p7:=nn (fun hu=>k102 p5 p6 hu)
   let p8:=fun hu=>k214 hu p7
   let p9:=nn (fun hu=>k62 a5 hu p8)
   k289 p4 p9
  have k420:c 38 = 0 → c 21 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 hu a0
   let p1:=fun hu=>k371 hu
   let p2:=nn (fun hu=>k40 p0 hu p1)
   let p3:=fun hu=>k193 p2 hu
   let p4:=fun hu=>k249 hu a0
   let p5:=nn (fun hu=>k37 p4 a2 hu)
   let p6:=fun hu=>k161 p5 hu
   k50 a1 p3 p6
  have k421:c 29 = 1 → c 16 ≠ 0 → c 21 ≠ 0 → c 28 ≠ 0 → c 14 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k408 hu a0 a2 a1
   let p1:=nn (fun hu=>k37 hu a4 p0)
   let p2:=fun hu=>k246 hu p1
   let p3:=nn (fun hu=>k6 p2 hu a5)
   let p4:=fun hu=>k289 p3 hu
   let p5:=fun hu=>k183 p1 hu
   let p6:=fun hu=>k286 a0 hu
   let p7:=nn (fun hu=>k102 p5 p6 hu)
   let p8:=fun hu=>k214 hu p7
   k62 a3 p4 p8
  have k422:c 18 = 1 → c 21 ≠ 0 → c 28 ≠ 0 → c 14 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k328 a0 hu
   let p1:=nn (fun hu=>k50 a1 p0 hu)
   let p2:=fun hu=>k161 hu p1
   let p3:=nn (fun hu=>k37 hu a3 p2)
   let p4:=fun hu=>k246 hu p3
   let p5:=nn (fun hu=>k6 p4 hu a4)
   let p6:=fun hu=>k289 p5 hu
   let p7:=fun hu=>k183 p3 hu
   let p8:=fun hu=>k122 a0 hu
   let p9:=nn (fun hu=>k102 p7 p8 hu)
   let p10:=fun hu=>k214 hu p9
   k62 a2 p6 p10
  have k423:c 21 ≠ 0 → c 16 = 0 → c 28 ≠ 0 → c 14 ≠ 1 → c 1 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k422 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k391 a1 p0 hu a5)
   let p2:=fun hu=>k343 p1 hu
   let p3:=fun hu=>k153 a1 hu
   let p4:=nn (fun hu=>k46 p3 p0 hu)
   let p5:=fun hu=>k329 p4 hu
   let p6:=nn (fun hu=>k50 a0 hu p5)
   let p7:=fun hu=>k157 p6 hu
   let p8:=fun hu=>k378 hu
   k60 p2 p7 p8
  have k424:c 46 = 1 → c 12 ≠ 2 → c 38 ≠ 0 → c 8 ≠ 0 → c 35 ≠ 0 → c 31 ≠ 1 → c 24 ≠ 1 → c 33 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k390 a0 a7 hu a8)
   let p1:=fun hu=>k222 hu p0
   let p2:=nn (fun hu=>k399 a0 a1 a7 a5 a6 a3 a4 hu a8)
   let p3:=fun hu=>k205 p2 hu
   let p4:=nn (fun hu=>k44 p1 hu p3)
   let p5:=fun hu=>k176 p4 hu
   let p6:=fun hu=>k281 hu a0
   let p7:=nn (fun hu=>k81 hu p6 a8)
   let p8:=fun hu=>k165 hu p7
   let p9:=nn (fun hu=>k74 p8 a7 hu)
   let p10:=fun hu=>k199 p9 hu
   k89 a2 p5 p10
  have k425:c 37 = 0 → c 17 ≠ 2 → c 38 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a1)
   let p2:=fun hu=>k176 p1 hu
   let p3:=fun hu=>k225 hu a0
   let p4:=nn (fun hu=>k74 p3 a3 hu)
   let p5:=fun hu=>k199 p4 hu
   k89 a2 p2 p5
  have k426:c 46 = 0 → c 29 ≠ 1 → c 22 ≠ 0 → c 45 ≠ 0 → c 36 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k393 a0 a1 hu a4)
   let p1:=nn (fun hu=>k391 p0 hu a2 a5)
   let p2:=fun hu=>k194 hu a0
   let p3:=nn (fun hu=>k64 p2 a1 hu)
   let p4:=fun hu=>k287 p3 hu
   let p5:=nn (fun hu=>k102 a3 hu p4)
   k122 p1 p5
  have k427:c 7 = 2 → c 23 ≠ 0 → c 37 ≠ 2 → c 38 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=nn (fun hu=>k54 a1 hu p0)
   let p2:=fun hu=>k205 a0 hu
   let p3:=fun hu=>k425 hu p2 a3 a4
   let p4:=nn (fun hu=>k85 p3 hu a2)
   k295 p1 p4
  have k428:c 17 = 2 → c 38 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=nn (fun hu=>k68 hu a2 p0)
   let p2:=fun hu=>k300 hu p1
   let p3:=fun hu=>k177 a0 hu
   let p4:=nn (fun hu=>k89 a1 hu p3)
   let p5:=fun hu=>k235 hu p4
   let p6:=fun hu=>k371 hu
   k40 p2 p5 p6
  have k429:c 38 ≠ 0 → c 46 = 2 → c 7 ≠ 1 → c 30 ≠ 1 → c 24 ≠ 0 → c 33 ≠ 1 → c 12 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k428 hu a0 a3
   let p1:=fun hu=>k425 hu p0 a0 a5
   let p2:=fun hu=>k208 hu a1
   let p3:=nn (fun hu=>k85 p1 hu p2)
   let p4:=fun hu=>k223 hu p3
   let p5:=nn (fun hu=>k44 hu p4 p0)
   let p6:=fun hu=>k203 hu p5
   let p7:=nn (fun hu=>k22 p6 a2 hu)
   let p8:=nn (fun hu=>k427 p7 hu p2 a0 a5)
   let p9:=fun hu=>k171 hu p8
   let p10:=fun hu=>k211 hu a1
   let p11:=nn (fun hu=>k11 p9 hu p10)
   let p12:=fun hu=>k298 p11 hu
   let p13:=fun hu=>k270 p8 hu
   let p14:=fun hu=>k304 p7 hu
   let p15:=nn (fun hu=>k57 a4 hu p14)
   let p16:=fun hu=>k346 p15 hu
   let p17:=nn (fun hu=>k99 p13 p16 hu)
   let p18:=fun hu=>k353 hu p17
   let p19:=nn (fun hu=>k18 hu p12 p18)
   let p20:=fun hu=>k274 p19 hu
   let p21:=fun hu=>k268 p11 hu
   let p22:=nn (fun hu=>k32 a6 p21 hu)
   let p23:=fun hu=>k129 p22 hu
   k77 p20 a7 p23
  have k430:c 46 = 2 → c 22 ≠ 1 → c 7 ≠ 1 → c 30 ≠ 1 → c 24 ≠ 0 → c 33 ≠ 1 → c 12 ≠ 0 → c 45 ≠ 0 → c 35 ≠ 1 → c 14 ≠ 1 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k429 hu a0 a2 a3 a4 a5 a6 a8)
   let p1:=nn (fun hu=>k420 p0 hu a9)
   let p2:=fun hu=>k327 hu p1
   let p3:=fun hu=>k249 hu p0
   let p4:=nn (fun hu=>k37 p3 a9 hu)
   let p5:=fun hu=>k185 p4 hu
   let p6:=nn (fun hu=>k102 a7 hu p5)
   let p7:=fun hu=>k122 hu p6
   let p8:=nn (fun hu=>k46 p2 p7 hu)
   let p9:=fun hu=>k286 hu p6
   let p10:=fun hu=>k196 hu a0
   let p11:=nn (fun hu=>k64 hu p9 p10)
   let p12:=fun hu=>k240 hu p11
   k388 p8 a1 p12 a10
  have k431:c 38 = 0 → c 46 ≠ 2 → c 22 ≠ 1 → c 7 ≠ 1 → c 33 ≠ 1 → c 12 ≠ 0 → c 45 ≠ 0 → c 14 ≠ 1 → c 36 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k420 a0 hu a7)
   let p1:=fun hu=>k327 hu p0
   let p2:=fun hu=>k249 hu a0
   let p3:=nn (fun hu=>k37 p2 a7 hu)
   let p4:=fun hu=>k185 p3 hu
   let p5:=nn (fun hu=>k102 a6 hu p4)
   let p6:=fun hu=>k122 hu p5
   let p7:=nn (fun hu=>k46 p1 p6 hu)
   let p8:=nn (fun hu=>k388 p7 a2 hu a9)
   let p9:=fun hu=>k200 p8 hu
   let p10:=nn (fun hu=>k81 p9 hu a8)
   let p11:=fun hu=>k281 p10 hu
   let p12:=nn (fun hu=>k103 hu p11 a1)
   let p13:=fun hu=>k206 hu p12
   let p14:=fun hu=>k197 hu a0
   let p15:=nn (fun hu=>k74 p14 a4 hu)
   let p16:=fun hu=>k227 p15 hu
   let p17:=nn (fun hu=>k85 p13 hu p16)
   let p18:=fun hu=>k295 hu p17
   let p19:=fun hu=>k209 hu p12
   let p20:=fun hu=>k240 p8 hu
   let p21:=fun hu=>k286 hu p5
   let p22:=nn (fun hu=>k64 p20 p21 hu)
   let p23:=fun hu=>k143 hu p22
   let p24:=nn (fun hu=>k32 a5 hu p23)
   let p25:=fun hu=>k268 hu p24
   let p26:=nn (fun hu=>k11 p19 p25 hu)
   let p27:=fun hu=>k173 p26 hu
   let p28:=nn (fun hu=>k54 hu p18 p27)
   let p29:=fun hu=>k255 hu p28
   let p30:=fun hu=>k90 a0 hu
   let p31:=nn (fun hu=>k410 p17 hu p14 p30)
   let p32:=fun hu=>k205 hu p31
   k22 p29 a3 p32
  have k432:c 21 = 0 → c 38 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k192 hu a0
   let p1:=fun hu=>k371 hu
   let p2:=nn (fun hu=>k40 p0 hu p1)
   let p3:=fun hu=>k235 p2 hu
   let p4:=fun hu=>k159 hu a0
   let p5:=nn (fun hu=>k37 p4 a2 hu)
   let p6:=fun hu=>k251 p5 hu
   k89 a1 p3 p6
  have k433:c 29 ≠ 1 → c 18 ≠ 2 → c 46 = 0 → c 45 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k393 a2 a0 hu a4)
   let p1:=fun hu=>k153 p0 hu
   let p2:=nn (fun hu=>k46 p1 hu a1)
   let p3:=fun hu=>k194 hu a2
   let p4:=nn (fun hu=>k64 p3 a0 hu)
   let p5:=fun hu=>k287 p4 hu
   let p6:=nn (fun hu=>k102 a3 hu p5)
   k122 p2 p6
  have k434:c 7 = 0 → c 23 ≠ 1 → c 37 ≠ 0 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a3)
   let p2:=fun hu=>k223 p1 hu
   let p3:=fun hu=>k255 a0 hu
   let p4:=nn (fun hu=>k54 p3 a1 hu)
   let p5:=fun hu=>k296 p4 hu
   k85 a2 p2 p5
  have k435:c 40 = 2 → c 22 ≠ 0 → c 18 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k41 hu a3 p0)
   let p2:=fun hu=>k153 p1 hu
   let p3:=fun hu=>k120 hu a0
   let p4:=nn (fun hu=>k52 a1 hu p3)
   let p5:=fun hu=>k216 hu p4
   k46 p2 p5 a2
  have k436:c 35 = 2 → c 28 ≠ 2 → c 2 ≠ 0 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 hu a0
   let p1:=nn (fun hu=>k32 hu a3 p0)
   let p2:=fun hu=>k260 p1 hu
   let p3:=fun hu=>k164 hu a0
   let p4:=nn (fun hu=>k8 a2 hu p3)
   let p5:=fun hu=>k310 p4 hu
   k62 p2 p5 a1
  have k437:c 7 = 1 → c 47 ≠ 0 → c 17 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k204 a0 hu
   let p1:=nn (fun hu=>k44 hu p0 a2)
   let p2:=fun hu=>k135 p1 hu
   let p3:=fun hu=>k292 a0 hu
   let p4:=nn (fun hu=>k106 a1 p3 hu)
   let p5:=fun hu=>k149 hu p4
   k68 p2 a3 p5
  have k438:c 40 ≠ 2 → c 40 ≠ 0 → c 1 ≠ 2 → c 28 ≠ 0 → c 14 ≠ 1 → c 21 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k423 a5 hu a3 a4 a2 a0
   let p1:=nn (fun hu=>k95 a1 hu a0)
   let p2:=fun hu=>k181 hu p1
   k41 p0 p2 a6
  have k439:c 22 = 1 → c 21 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k344 a0 hu
   let p1:=fun hu=>k378 hu
   let p2:=nn (fun hu=>k60 hu p0 p1)
   let p3:=fun hu=>k156 hu p2
   let p4:=fun hu=>k216 hu a0
   let p5:=nn (fun hu=>k46 a2 p4 hu)
   let p6:=fun hu=>k329 p5 hu
   k50 p3 a1 p6
  have k440:c 40 ≠ 2 → c 22 ≠ 1 → c 16 ≠ 2 → c 40 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k95 hu a3 a0)
   let p1:=fun hu=>k180 hu p0
   k402 p1 a1 a4 a2 a0
  have k441:c 4 = 1 → c 5 ≠ 0 → c 50 ≠ 1 → c 25 ≠ 2 → c 0 ≠ 0 → c 35 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k32 hu p0 a6)
   let p2:=fun hu=>k127 p1 hu
   let p3:=nn (fun hu=>k77 p2 a5 hu)
   let p4:=fun hu=>k126 hu p3
   let p5:=nn (fun hu=>k2 a4 hu p4)
   let p6:=fun hu=>k139 p5 hu
   let p7:=nn (fun hu=>k59 hu p6 a3)
   let p8:=fun hu=>k324 hu p7
   let p9:=fun hu=>k298 a0 hu
   let p10:=fun hu=>k276 hu p3
   let p11:=nn (fun hu=>k18 hu p9 p10)
   let p12:=fun hu=>k264 p11 hu
   let p13:=fun hu=>k244 p5 hu
   let p14:=nn (fun hu=>k25 p12 p13 hu)
   let p15:=fun hu=>k230 p14 hu
   let p16:=nn (fun hu=>k48 p8 hu p15)
   let p17:=fun hu=>k321 hu p16
   let p18:=fun hu=>k306 p7 hu
   let p19:=nn (fun hu=>k112 p18 a2 hu)
   let p20:=fun hu=>k358 hu p19
   k14 a1 p17 p20
  have k442:c 6 = 2 → c 43 ≠ 2 → c 24 ≠ 1 → c 4 ≠ 1 → c 12 ≠ 2 → c 36 ≠ 0 → c 17 ≠ 1 → c 33 ≠ 1 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k299 hu a0
   let p1:=nn (fun hu=>k11 hu a3 p0)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k209 p1 hu
   let p4:=nn (fun hu=>k395 a0 a4 a3 hu)
   let p5:=fun hu=>k127 hu p4
   let p6:=nn (fun hu=>k32 p5 hu a4)
   let p7:=fun hu=>k142 p6 hu
   let p8:=nn (fun hu=>k64 a8 p7 hu)
   let p9:=fun hu=>k196 p8 hu
   let p10:=nn (fun hu=>k103 p3 hu p9)
   let p11:=fun hu=>k281 hu p10
   let p12:=nn (fun hu=>k81 a5 p11 hu)
   let p13:=fun hu=>k167 hu p12
   let p14:=nn (fun hu=>k74 hu a7 p13)
   let p15:=fun hu=>k225 p14 hu
   let p16:=fun hu=>k207 hu p10
   let p17:=nn (fun hu=>k85 p15 p16 hu)
   let p18:=fun hu=>k296 hu p17
   let p19:=nn (fun hu=>k54 p2 hu p18)
   let p20:=fun hu=>k271 p19 hu
   let p21:=nn (fun hu=>k99 hu p20 a1)
   let p22:=fun hu=>k345 hu p21
   let p23:=fun hu=>k224 hu p17
   let p24:=nn (fun hu=>k44 hu a6 p23)
   let p25:=fun hu=>k203 hu p24
   let p26:=fun hu=>k256 hu p19
   let p27:=nn (fun hu=>k22 p25 p26 hu)
   let p28:=fun hu=>k304 p27 hu
   k57 p22 a2 p28
  have k443:c 17 ≠ 2 → c 46 ≠ 2 → c 7 ≠ 2 → c 23 ≠ 0 → c 4 ≠ 1 → c 17 ≠ 1 → c 33 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k44 hu a5 a0)
   let p1:=fun hu=>k203 hu p0
   let p2:=nn (fun hu=>k22 p1 hu a2)
   let p3:=fun hu=>k256 p2 hu
   let p4:=nn (fun hu=>k54 a3 p3 hu)
   let p5:=fun hu=>k173 hu p4
   let p6:=nn (fun hu=>k11 hu a4 p5)
   let p7:=fun hu=>k209 p6 hu
   let p8:=fun hu=>k222 p0 hu
   let p9:=fun hu=>k296 p4 hu
   let p10:=nn (fun hu=>k85 p8 hu p9)
   let p11:=fun hu=>k207 p10 hu
   k103 p7 p11 a1
  have k444:c 46 = 1 → c 37 ≠ 2 → c 36 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 hu a0
   let p1:=nn (fun hu=>k85 hu p0 a1)
   let p2:=fun hu=>k225 hu p1
   let p3:=fun hu=>k281 hu a0
   let p4:=nn (fun hu=>k81 a2 p3 hu)
   let p5:=fun hu=>k167 hu p4
   k74 p2 a3 p5
  have k445:c 46 ≠ 2 → c 7 ≠ 2 → c 23 ≠ 0 → c 4 ≠ 1 → c 36 ≠ 0 → c 17 ≠ 1 → c 33 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k443 hu a0 a1 a2 a3 a5 a6 a7)
   let p1:=fun hu=>k224 p0 hu
   let p2:=fun hu=>k444 hu p1 a4 a6
   let p3:=nn (fun hu=>k103 hu p2 a0)
   let p4:=fun hu=>k206 hu p3
   let p5:=nn (fun hu=>k85 p4 hu p1)
   let p6:=fun hu=>k295 hu p5
   let p7:=fun hu=>k209 hu p3
   let p8:=nn (fun hu=>k11 p7 a3 hu)
   let p9:=fun hu=>k173 p8 hu
   k54 a2 p6 p9
  have k446:c 46 = 2 → c 4 ≠ 1 → c 12 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 hu a0
   let p1:=nn (fun hu=>k11 hu a1 p0)
   let p2:=fun hu=>k267 p1 hu
   let p3:=fun hu=>k196 hu a0
   let p4:=nn (fun hu=>k64 a3 hu p3)
   let p5:=fun hu=>k142 hu p4
   k32 p2 p5 a2
  have k447:c 0 = 1 → c 8 ≠ 0 → c 19 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a3)
   let p2:=fun hu=>k324 hu p1
   let p3:=fun hu=>k244 a0 hu
   let p4:=nn (fun hu=>k25 a1 p3 hu)
   let p5:=fun hu=>k230 p4 hu
   k48 p2 a2 p5
  have k448:c 43 = 2 → c 5 = 1 → c 25 ≠ 2 → c 0 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k220 a1 hu
   let p1:=fun hu=>k254 hu a0
   let p2:=nn (fun hu=>k69 hu p0 p1)
   let p3:=fun hu=>k277 hu p2
   let p4:=fun hu=>k321 a1 hu
   let p5:=fun hu=>k447 hu p3 p4 a2
   let p6:=nn (fun hu=>k2 a3 p5 hu)
   let p7:=fun hu=>k126 p6 hu
   let p8:=nn (fun hu=>k77 hu a4 p7)
   let p9:=fun hu=>k274 hu p8
   let p10:=fun hu=>k245 p6 hu
   let p11:=nn (fun hu=>k25 p3 hu p10)
   let p12:=fun hu=>k265 hu p11
   let p13:=fun hu=>k353 hu a0
   k18 p9 p12 p13
  have k449:c 43 = 0 → c 24 ≠ 1 → c 46 ≠ 2 → c 4 ≠ 1 → c 36 ≠ 0 → c 17 ≠ 1 → c 33 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k445 a2 hu p0 a3 a4 a5 a6 a7)
   let p2:=fun hu=>k345 hu a0
   let p3:=nn (fun hu=>k57 p2 a1 hu)
   k304 p1 p3
  have k450:c 5 = 1 → c 4 ≠ 1 → c 25 ≠ 2 → c 0 ≠ 0 → c 35 ≠ 1 → c 12 ≠ 2 → c 36 ≠ 0 → c 17 ≠ 1 → c 33 ≠ 1 → c 38 ≠ 0 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=fun hu=>k446 hu a1 a5 a10
   let p2:=fun hu=>k449 hu p0 p1 a1 a6 a7 a8 a9
   let p3:=fun hu=>k448 hu a0 a2 a3 a4
   let p4:=nn (fun hu=>k99 p2 hu p3)
   let p5:=fun hu=>k352 hu p4
   let p6:=fun hu=>k442 hu p3 p0 a1 a5 a6 a7 a8 a10
   let p7:=nn (fun hu=>k18 hu p5 p6)
   let p8:=fun hu=>k264 p7 hu
   let p9:=fun hu=>k321 a0 hu
   let p10:=fun hu=>k447 hu p8 p9 a2
   let p11:=nn (fun hu=>k2 a3 p10 hu)
   let p12:=fun hu=>k274 p7 hu
   let p13:=nn (fun hu=>k77 p12 a4 hu)
   k126 p11 p13
  have k451:c 48 = 0 → c 17 ≠ 1 → c 41 ≠ 1 → c 33 ≠ 1 → c 1 ≠ 2 → c 10 ≠ 0 → c 38 ≠ 0 → c 45 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k130 hu a0
   let p1:=fun hu=>k212 hu a7
   let p2:=fun hu=>k348 hu a0
   let p3:=nn (fun hu=>k6 p2 hu a4)
   let p4:=fun hu=>k289 p3 hu
   let p5:=nn (fun hu=>k62 p1 p4 hu)
   let p6:=fun hu=>k311 hu p5
   let p7:=nn (fun hu=>k8 p0 hu p6)
   let p8:=fun hu=>k163 p7 hu
   let p9:=fun hu=>k316 p7 hu
   let p10:=nn (fun hu=>k91 hu p9 a8)
   let p11:=fun hu=>k186 hu p10
   let p12:=fun hu=>k340 p10 hu
   let p13:=nn (fun hu=>k98 p12 a2 hu)
   let p14:=fun hu=>k152 hu p13
   let p15:=nn (fun hu=>k30 a5 hu p14)
   let p16:=fun hu=>k238 p15 hu
   let p17:=fun hu=>k232 hu p15
   let p18:=fun hu=>k368 hu
   let p19:=nn (fun hu=>k10 hu p17 p18)
   let p20:=fun hu=>k133 p19 hu
   let p21:=fun hu=>k146 hu p13
   let p22:=fun hu=>k262 hu p5
   let p23:=fun hu=>k441 hu p20 p16 p21 p11 p8 p22
   let p24:=fun hu=>k336 hu a0
   let p25:=fun hu=>k285 hu a7
   let p26:=fun hu=>k450 hu p23 p21 p11 p8 p22 p24 a1 a3 a6 p25
   let p27:=nn (fun hu=>k14 p20 p26 hu)
   let p28:=fun hu=>k358 p27 hu
   let p29:=nn (fun hu=>k112 hu p16 p28)
   let p30:=fun hu=>k306 hu p29
   let p31:=nn (fun hu=>k59 p30 hu p21)
   let p32:=fun hu=>k139 hu p31
   let p33:=nn (fun hu=>k2 p11 p32 hu)
   let p34:=fun hu=>k126 p33 hu
   let p35:=nn (fun hu=>k77 hu p8 p34)
   let p36:=fun hu=>k274 hu p35
   let p37:=fun hu=>k325 hu p31
   let p38:=fun hu=>k322 p27 hu
   let p39:=nn (fun hu=>k48 hu p37 p38)
   let p40:=fun hu=>k228 hu p39
   let p41:=fun hu=>k245 p33 hu
   let p42:=nn (fun hu=>k25 p40 hu p41)
   let p43:=fun hu=>k265 hu p42
   let p44:=nn (fun hu=>k18 p36 p43 hu)
   let p45:=fun hu=>k353 p44 hu
   let p46:=nn (fun hu=>k442 p44 p45 hu p23 p22 p24 a1 a3 p25)
   let p47:=fun hu=>k278 p42 hu
   let p48:=fun hu=>k221 p27 hu
   let p49:=nn (fun hu=>k69 hu p47 p48)
   let p50:=fun hu=>k252 p49 hu
   let p51:=nn (fun hu=>k99 p50 hu p45)
   k346 p46 p51
  have k452:c 5 = 2 → c 47 ≠ 1 → c 7 ≠ 2 → c 23 ≠ 0 → c 4 ≠ 1 → c 12 ≠ 2 → c 2 ≠ 1 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=nn (fun hu=>k106 hu a1 p0)
   let p2:=fun hu=>k291 hu p1
   let p3:=nn (fun hu=>k22 p2 hu a2)
   let p4:=fun hu=>k256 p3 hu
   let p5:=nn (fun hu=>k54 a3 p4 hu)
   let p6:=fun hu=>k173 hu p5
   let p7:=nn (fun hu=>k11 hu a4 p6)
   let p8:=fun hu=>k297 p7 hu
   let p9:=fun hu=>k303 p3 hu
   let p10:=fun hu=>k191 a0 hu
   let p11:=nn (fun hu=>k57 hu p9 p10)
   let p12:=fun hu=>k345 p11 hu
   let p13:=fun hu=>k394 hu a3 p9 a2
   let p14:=nn (fun hu=>k99 p12 hu p13)
   let p15:=fun hu=>k352 hu p14
   let p16:=nn (fun hu=>k18 p8 p15 hu)
   let p17:=nn (fun hu=>k395 p16 a5 a4 hu)
   let p18:=fun hu=>k162 hu p17
   let p19:=fun hu=>k267 p7 hu
   let p20:=nn (fun hu=>k32 p19 hu a5)
   let p21:=fun hu=>k261 p20 hu
   let p22:=nn (fun hu=>k62 a7 p21 hu)
   let p23:=fun hu=>k311 hu p22
   k8 p18 a6 p23
  have k453:c 43 = 1 → c 23 ≠ 0 → c 4 ≠ 1 → c 12 ≠ 2 → c 2 ≠ 1 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k271 hu a0
   let p1:=nn (fun hu=>k54 a1 p0 hu)
   let p2:=fun hu=>k173 hu p1
   let p3:=nn (fun hu=>k11 hu a2 p2)
   let p4:=fun hu=>k297 p3 hu
   let p5:=fun hu=>k352 hu a0
   let p6:=nn (fun hu=>k18 p4 p5 hu)
   let p7:=nn (fun hu=>k395 p6 a3 a2 hu)
   let p8:=fun hu=>k162 hu p7
   let p9:=fun hu=>k267 p3 hu
   let p10:=nn (fun hu=>k32 p9 hu a3)
   let p11:=fun hu=>k261 p10 hu
   let p12:=nn (fun hu=>k62 a5 p11 hu)
   let p13:=fun hu=>k311 hu p12
   k8 p8 a4 p13
  have k454:c 35 = 0 → c 12 ≠ 2 → c 2 ≠ 1 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k32 p0 hu a1)
   let p2:=fun hu=>k261 p1 hu
   let p3:=fun hu=>k162 hu a0
   let p4:=nn (fun hu=>k8 p3 a2 hu)
   let p5:=fun hu=>k311 p4 hu
   k62 a3 p2 p5
  have k455:c 21 = 1 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k51 hu a0
   let p1:=fun hu=>k160 hu a0
   let p2:=fun hu=>k420 hu p0 p1
   let p3:=fun hu=>k183 hu a1
   let p4:=nn (fun hu=>k37 p3 p1 hu)
   let p5:=fun hu=>k251 p4 hu
   let p6:=nn (fun hu=>k89 p2 hu p5)
   let p7:=fun hu=>k176 hu p6
   let p8:=fun hu=>k157 a0 hu
   let p9:=fun hu=>k378 hu
   let p10:=nn (fun hu=>k60 hu p8 p9)
   let p11:=fun hu=>k343 hu p10
   let p12:=fun hu=>k120 hu a2
   let p13:=nn (fun hu=>k52 p11 hu p12)
   let p14:=fun hu=>k116 p13 hu
   let p15:=fun hu=>k248 hu p4
   let p16:=fun hu=>k392 hu p1 p2 p15
   let p17:=fun hu=>k354 hu p10
   let p18:=fun hu=>k332 hu a2
   let p19:=fun hu=>k451 hu p7 p14 p16 p15 p17 p2 a1 p18
   let p20:=fun hu=>k170 a2 hu
   let p21:=nn (fun hu=>k108 p19 hu p20)
   let p22:=fun hu=>k131 hu p21
   let p23:=fun hu=>k328 hu a0
   let p24:=fun hu=>k337 hu p21
   let p25:=fun hu=>k349 hu p21
   let p26:=nn (fun hu=>k6 hu p25 p15)
   let p27:=fun hu=>k333 p26 hu
   let p28:=nn (fun hu=>k74 p27 p16 hu)
   let p29:=fun hu=>k167 p28 hu
   let p30:=nn (fun hu=>k81 hu p24 p29)
   let p31:=fun hu=>k200 hu p30
   let p32:=nn (fun hu=>k384 a1 p23 p31 hu)
   let p33:=fun hu=>k143 hu p32
   let p34:=fun hu=>k212 hu a1
   let p35:=fun hu=>k454 hu p33 p22 p34
   let p36:=fun hu=>k280 p30 hu
   let p37:=fun hu=>k196 p32 hu
   let p38:=nn (fun hu=>k103 p36 hu p37)
   let p39:=fun hu=>k210 hu p38
   let p40:=fun hu=>k395 hu p33 p39 p35
   let p41:=nn (fun hu=>k390 p38 p16 hu p29)
   let p42:=fun hu=>k294 hu p41
   let p43:=nn (fun hu=>k425 p41 hu p2 p16)
   let p44:=nn (fun hu=>k428 p43 p2 hu)
   let p45:=fun hu=>k179 hu p44
   let p46:=fun hu=>k369 hu
   let p47:=nn (fun hu=>k36 hu p45 p46)
   let p48:=fun hu=>k359 hu p47
   let p49:=fun hu=>k148 p44 hu
   let p50:=fun hu=>k205 hu p43
   let p51:=fun hu=>k452 hu p49 p50 p42 p39 p33 p22 p34
   let p52:=nn (fun hu=>k14 p48 hu p51)
   let p53:=fun hu=>k190 p52 hu
   let p54:=fun hu=>k394 hu p42 p53 p50
   let p55:=fun hu=>k220 p52 hu
   let p56:=nn (fun hu=>k397 p40 p54 p42 p39 p55 hu)
   let p57:=fun hu=>k264 hu p56
   let p58:=nn (fun hu=>k18 p57 hu p40)
   let p59:=fun hu=>k275 p58 hu
   let p60:=nn (fun hu=>k77 p35 p59 hu)
   let p61:=fun hu=>k164 hu p60
   let p62:=nn (fun hu=>k8 hu p22 p61)
   let p63:=fun hu=>k315 p62 hu
   let p64:=fun hu=>k243 hu p56
   let p65:=fun hu=>k126 hu p60
   let p66:=nn (fun hu=>k2 p64 hu p65)
   let p67:=fun hu=>k187 p66 hu
   k91 p63 p67 p18
  have k456:c 6 = 1 → c 5 ≠ 1 → c 50 ≠ 0 → c 25 ≠ 2 → c 0 ≠ 1 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=nn (fun hu=>k77 a5 p0 hu)
   let p2:=fun hu=>k126 hu p1
   let p3:=nn (fun hu=>k2 hu a4 p2)
   let p4:=fun hu=>k138 p3 hu
   let p5:=nn (fun hu=>k59 p4 hu a3)
   let p6:=fun hu=>k325 hu p5
   let p7:=fun hu=>k243 p3 hu
   let p8:=fun hu=>k265 a0 hu
   let p9:=nn (fun hu=>k25 p7 p8 hu)
   let p10:=fun hu=>k230 p9 hu
   let p11:=nn (fun hu=>k48 hu p6 p10)
   let p12:=fun hu=>k320 hu p11
   let p13:=fun hu=>k307 p5 hu
   let p14:=nn (fun hu=>k112 a2 p13 hu)
   let p15:=fun hu=>k358 hu p14
   k14 p12 a1 p15
  have k457:c 5 = 2 → c 8 ≠ 0 → c 50 ≠ 0 → c 25 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k358 a0 hu
   let p1:=nn (fun hu=>k112 a2 hu p0)
   let p2:=fun hu=>k307 hu p1
   let p3:=nn (fun hu=>k59 hu p2 a3)
   let p4:=fun hu=>k324 hu p3
   let p5:=fun hu=>k322 a0 hu
   let p6:=nn (fun hu=>k48 p4 hu p5)
   let p7:=fun hu=>k229 hu p6
   let p8:=fun hu=>k138 hu p3
   let p9:=nn (fun hu=>k2 p8 a4 hu)
   let p10:=fun hu=>k245 p9 hu
   k25 a1 p7 p10
  have k458:c 31 ≠ 1 → c 30 ≠ 1 → c 47 ≠ 0 → c 31 ≠ 0 → c 24 ≠ 0 → c 43 ≠ 0 → c 8 ≠ 0 → c 36 ≠ 1 → c 6 ≠ 2 → c 46 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k69 a3 a0 hu)
   let p1:=fun hu=>k254 p0 hu
   let p2:=nn (fun hu=>k397 a8 p1 hu a10 a0 a6)
   let p3:=fun hu=>k294 p2 hu
   let p4:=fun hu=>k255 hu p2
   let p5:=nn (fun hu=>k99 a5 hu p1)
   let p6:=fun hu=>k346 hu p5
   let p7:=nn (fun hu=>k57 a4 p6 hu)
   let p8:=fun hu=>k304 hu p7
   let p9:=nn (fun hu=>k22 p4 hu p8)
   let p10:=nn (fun hu=>k437 p9 a2 hu a1)
   let p11:=fun hu=>k224 p10 hu
   let p12:=nn (fun hu=>k85 p3 hu p11)
   let p13:=fun hu=>k207 p12 hu
   let p14:=nn (fun hu=>k103 hu p13 a9)
   let p15:=fun hu=>k280 hu p14
   let p16:=nn (fun hu=>k428 p10 hu a1)
   let p17:=fun hu=>k197 hu p16
   let p18:=fun hu=>k226 hu p12
   let p19:=nn (fun hu=>k74 p17 p18 hu)
   let p20:=fun hu=>k167 p19 hu
   k81 p15 a7 p20
  have k459:c 39 = 1 → c 36 ≠ 1 → c 35 ≠ 0 → c 6 ≠ 2 → c 46 ≠ 2 → c 4 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k187 hu a0
   let p1:=fun hu=>k343 a6 hu
   let p2:=fun hu=>k378 hu
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k355 hu p3
   let p5:=fun hu=>k115 a6 hu
   let p6:=fun hu=>k341 a0 hu
   let p7:=nn (fun hu=>k98 p5 p6 hu)
   let p8:=fun hu=>k152 hu p7
   let p9:=nn (fun hu=>k30 hu p4 p8)
   let p10:=fun hu=>k231 hu p9
   let p11:=fun hu=>k368 hu
   let p12:=nn (fun hu=>k10 p10 hu p11)
   let p13:=fun hu=>k134 p12 hu
   let p14:=fun hu=>k237 p9 hu
   let p15:=fun hu=>k146 hu p7
   let p16:=fun hu=>k456 hu p13 p14 p15 p0 a2
   let p17:=nn (fun hu=>k18 hu p16 a3)
   let p18:=fun hu=>k264 p17 hu
   let p19:=fun hu=>k457 hu p18 p14 p15 p0
   let p20:=nn (fun hu=>k14 hu p13 p19)
   let p21:=fun hu=>k359 p20 hu
   let p22:=fun hu=>k369 hu
   let p23:=nn (fun hu=>k36 p21 hu p22)
   let p24:=fun hu=>k179 p23 hu
   let p25:=fun hu=>k312 p20 hu
   let p26:=fun hu=>k219 p20 hu
   let p27:=fun hu=>k189 p20 hu
   let p28:=fun hu=>k351 p17 hu
   let p29:=nn (fun hu=>k458 hu p24 p25 p26 p27 p28 p18 a1 a3 a4 a5)
   let p30:=fun hu=>k278 hu p29
   let p31:=nn (fun hu=>k25 p18 p30 hu)
   let p32:=fun hu=>k245 hu p31
   let p33:=nn (fun hu=>k2 hu p0 p32)
   let p34:=fun hu=>k138 p33 hu
   let p35:=fun hu=>k320 p20 hu
   let p36:=fun hu=>k230 p31 hu
   let p37:=nn (fun hu=>k48 p35 hu p36)
   let p38:=fun hu=>k325 p37 hu
   k59 p34 p38 p15
  have k460:c 5 = 0 → c 31 ≠ 1 → c 43 ≠ 0 → c 8 ≠ 0 → c 36 ≠ 1 → c 6 ≠ 2 → c 46 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k359 a0 hu
   let p1:=fun hu=>k369 hu
   let p2:=nn (fun hu=>k36 p0 hu p1)
   let p3:=fun hu=>k312 a0 hu
   let p4:=fun hu=>k219 a0 hu
   let p5:=fun hu=>k189 a0 hu
   let p6:=nn (fun hu=>k458 a1 hu p3 p4 p5 a2 a3 a4 a5 a6 a7)
   k179 p2 p6
  have k461:c 5 = 1 → c 25 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 a0 hu
   let p1:=fun hu=>k134 hu a0
   let p2:=fun hu=>k368 hu
   let p3:=nn (fun hu=>k10 hu p1 p2)
   let p4:=fun hu=>k231 p3 hu
   let p5:=fun hu=>k343 a2 hu
   let p6:=fun hu=>k378 hu
   let p7:=nn (fun hu=>k60 p5 hu p6)
   let p8:=fun hu=>k355 hu p7
   let p9:=nn (fun hu=>k30 p4 p8 hu)
   let p10:=fun hu=>k239 p9 hu
   let p11:=nn (fun hu=>k112 hu p0 p10)
   let p12:=fun hu=>k306 hu p11
   let p13:=fun hu=>k115 a2 hu
   let p14:=fun hu=>k152 p9 hu
   let p15:=nn (fun hu=>k98 p13 hu p14)
   let p16:=fun hu=>k145 hu p15
   k59 p12 p16 a1
  have k462:c 36 ≠ 1 → c 2 ≠ 1 → c 35 ≠ 0 → c 6 ≠ 2 → c 46 ≠ 2 → c 4 ≠ 1 → c 22 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k115 a6 hu
   let p1:=fun hu=>k459 hu a0 a2 a3 a4 a5 a6
   let p2:=nn (fun hu=>k91 hu p1 a7)
   let p3:=fun hu=>k315 hu p2
   let p4:=nn (fun hu=>k8 p3 a1 hu)
   let p5:=fun hu=>k164 p4 hu
   let p6:=nn (fun hu=>k77 a2 hu p5)
   let p7:=fun hu=>k275 hu p6
   let p8:=nn (fun hu=>k18 hu p7 a3)
   let p9:=fun hu=>k264 p8 hu
   let p10:=fun hu=>k186 hu p2
   let p11:=fun hu=>k125 hu p6
   let p12:=nn (fun hu=>k2 p10 p11 hu)
   let p13:=fun hu=>k245 p12 hu
   let p14:=nn (fun hu=>k25 p9 hu p13)
   let p15:=fun hu=>k278 p14 hu
   let p16:=fun hu=>k351 p8 hu
   let p17:=fun hu=>k460 hu p15 p16 p9 a0 a3 a4 a5
   let p18:=fun hu=>k140 p12 hu
   let p19:=fun hu=>k461 hu p18 a6
   let p20:=nn (fun hu=>k14 p17 p19 hu)
   let p21:=nn (fun hu=>k457 p20 p9 hu p18 p11)
   let p22:=fun hu=>k306 hu p21
   let p23:=nn (fun hu=>k59 p22 hu p18)
   let p24:=fun hu=>k145 p23 hu
   let p25:=fun hu=>k237 hu p21
   let p26:=fun hu=>k343 a6 hu
   let p27:=fun hu=>k378 hu
   let p28:=nn (fun hu=>k60 p26 hu p27)
   let p29:=fun hu=>k355 hu p28
   let p30:=nn (fun hu=>k30 p25 p29 hu)
   let p31:=fun hu=>k152 p30 hu
   k98 p0 p24 p31
  have k463:c 25 ≠ 2 → c 5 = 2 → c 8 ≠ 0 → c 0 ≠ 1 → c 22 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k115 a4 hu
   let p1:=nn (fun hu=>k457 a1 a2 hu a0 a3)
   let p2:=fun hu=>k306 hu p1
   let p3:=nn (fun hu=>k59 p2 hu a0)
   let p4:=fun hu=>k145 p3 hu
   let p5:=fun hu=>k237 hu p1
   let p6:=fun hu=>k343 a4 hu
   let p7:=fun hu=>k378 hu
   let p8:=nn (fun hu=>k60 p6 hu p7)
   let p9:=fun hu=>k355 hu p8
   let p10:=nn (fun hu=>k30 p5 p9 hu)
   let p11:=fun hu=>k152 p10 hu
   k98 p0 p4 p11
  have k464:c 25 = 2 → c 0 ≠ 1 → c 41 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 hu a0
   let p1:=nn (fun hu=>k2 hu a1 p0)
   let p2:=fun hu=>k186 p1 hu
   let p3:=fun hu=>k146 a0 hu
   let p4:=nn (fun hu=>k98 a2 hu p3)
   let p5:=fun hu=>k341 hu p4
   k91 p2 p5 a3
  have k465:c 31 ≠ 1 → c 7 ≠ 1 → c 31 ≠ 0 → c 24 ≠ 0 → c 43 ≠ 0 → c 8 ≠ 0 → c 6 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k69 a2 a0 hu)
   let p1:=fun hu=>k254 p0 hu
   let p2:=nn (fun hu=>k397 a6 p1 hu a7 a0 a5)
   let p3:=fun hu=>k255 hu p2
   let p4:=nn (fun hu=>k22 p3 a1 hu)
   let p5:=nn (fun hu=>k99 a4 hu p1)
   let p6:=fun hu=>k346 hu p5
   let p7:=nn (fun hu=>k57 a3 p6 hu)
   k304 p4 p7
  have k466:c 2 ≠ 1 → c 35 ≠ 0 → c 6 ≠ 2 → c 46 ≠ 2 → c 4 ≠ 1 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k455 hu a5 a6
   let p1:=fun hu=>k121 hu a5
   let p2:=fun hu=>k439 hu p0 p1
   let p3:=fun hu=>k120 hu a6
   let p4:=nn (fun hu=>k52 hu p2 p3)
   let p5:=fun hu=>k332 hu a6
   let p6:=nn (fun hu=>k462 hu a0 a1 a2 a3 a4 p4 p5)
   let p7:=fun hu=>k337 p6 hu
   let p8:=fun hu=>k170 a6 hu
   let p9:=nn (fun hu=>k108 hu p7 p8)
   let p10:=fun hu=>k130 hu p9
   let p11:=nn (fun hu=>k8 p10 a0 hu)
   let p12:=fun hu=>k164 p11 hu
   let p13:=nn (fun hu=>k77 a1 hu p12)
   let p14:=fun hu=>k125 hu p13
   let p15:=fun hu=>k275 hu p13
   let p16:=nn (fun hu=>k18 hu p15 a2)
   let p17:=fun hu=>k264 p16 hu
   let p18:=fun hu=>k115 p4 hu
   let p19:=fun hu=>k464 hu p14 p18 p5
   let p20:=fun hu=>k461 hu p19 p4
   let p21:=fun hu=>k463 p19 hu p17 p14 p4
   let p22:=nn (fun hu=>k14 hu p20 p21)
   let p23:=fun hu=>k312 p22 hu
   let p24:=fun hu=>k166 hu p6
   let p25:=fun hu=>k348 hu p9
   let p26:=fun hu=>k212 hu a5
   let p27:=fun hu=>k311 p11 hu
   let p28:=nn (fun hu=>k62 p26 hu p27)
   let p29:=fun hu=>k289 hu p28
   let p30:=nn (fun hu=>k6 p25 p29 hu)
   let p31:=fun hu=>k335 p30 hu
   let p32:=nn (fun hu=>k74 hu p24 p31)
   let p33:=fun hu=>k197 p32 hu
   let p34:=fun hu=>k183 hu a5
   let p35:=fun hu=>k248 p30 hu
   let p36:=nn (fun hu=>k37 p34 hu p35)
   let p37:=fun hu=>k250 p36 hu
   let p38:=nn (fun hu=>k89 p33 p37 hu)
   let p39:=fun hu=>k177 hu p38
   let p40:=fun hu=>k359 p22 hu
   let p41:=fun hu=>k369 hu
   let p42:=nn (fun hu=>k36 p40 hu p41)
   let p43:=fun hu=>k179 p42 hu
   let p44:=fun hu=>k437 hu p23 p39 p43
   let p45:=fun hu=>k219 p22 hu
   let p46:=fun hu=>k189 p22 hu
   let p47:=fun hu=>k351 p16 hu
   let p48:=nn (fun hu=>k465 hu p44 p45 p46 p47 p17 a2 a4)
   let p49:=fun hu=>k278 hu p48
   let p50:=nn (fun hu=>k25 p17 p49 hu)
   let p51:=fun hu=>k245 hu p50
   let p52:=nn (fun hu=>k2 hu p14 p51)
   let p53:=fun hu=>k138 p52 hu
   let p54:=fun hu=>k320 p22 hu
   let p55:=fun hu=>k230 p50 hu
   let p56:=nn (fun hu=>k48 p54 hu p55)
   let p57:=fun hu=>k325 p56 hu
   k59 p53 p57 p19
  have k467:c 35 ≠ 0 → c 6 ≠ 2 → c 46 ≠ 2 → c 4 ≠ 1 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k466 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k163 p0 hu
   let p2:=nn (fun hu=>k77 a0 p1 hu)
   let p3:=fun hu=>k455 hu a4 a5
   let p4:=fun hu=>k183 hu a4
   let p5:=fun hu=>k131 p0 hu
   let p6:=fun hu=>k170 a5 hu
   let p7:=nn (fun hu=>k108 hu p5 p6)
   let p8:=fun hu=>k348 hu p7
   let p9:=fun hu=>k212 hu a4
   let p10:=fun hu=>k310 p0 hu
   let p11:=nn (fun hu=>k62 p9 p10 hu)
   let p12:=fun hu=>k290 hu p11
   let p13:=nn (fun hu=>k6 p8 hu p12)
   let p14:=fun hu=>k247 p13 hu
   let p15:=nn (fun hu=>k37 p4 p14 hu)
   let p16:=fun hu=>k161 p15 hu
   let p17:=nn (fun hu=>k50 hu p3 p16)
   let p18:=nn (fun hu=>k432 p17 hu p14)
   let p19:=fun hu=>k197 hu p18
   let p20:=fun hu=>k334 p13 hu
   let p21:=nn (fun hu=>k74 p19 p20 hu)
   let p22:=fun hu=>k227 p21 hu
   let p23:=fun hu=>k336 hu p7
   let p24:=fun hu=>k444 hu p22 p23 p20
   let p25:=nn (fun hu=>k103 hu p24 a2)
   let p26:=fun hu=>k206 hu p25
   let p27:=nn (fun hu=>k85 p26 hu p22)
   let p28:=fun hu=>k295 hu p27
   let p29:=fun hu=>k192 hu p17
   let p30:=fun hu=>k371 hu
   let p31:=nn (fun hu=>k40 p29 hu p30)
   let p32:=fun hu=>k301 p31 hu
   let p33:=fun hu=>k90 p18 hu
   let p34:=nn (fun hu=>k410 p27 hu p19 p33)
   let p35:=fun hu=>k137 p34 hu
   let p36:=nn (fun hu=>k68 hu p32 p35)
   let p37:=fun hu=>k178 hu p36
   let p38:=fun hu=>k369 hu
   let p39:=nn (fun hu=>k36 p37 hu p38)
   let p40:=fun hu=>k360 hu p39
   let p41:=fun hu=>k147 p36 hu
   let p42:=fun hu=>k209 hu p25
   let p43:=nn (fun hu=>k11 p42 a3 hu)
   let p44:=fun hu=>k173 p43 hu
   let p45:=nn (fun hu=>k54 hu p28 p44)
   let p46:=fun hu=>k255 hu p45
   let p47:=fun hu=>k205 hu p34
   let p48:=nn (fun hu=>k22 p46 hu p47)
   let p49:=fun hu=>k292 p48 hu
   let p50:=nn (fun hu=>k106 p41 p49 hu)
   let p51:=fun hu=>k314 hu p50
   let p52:=nn (fun hu=>k14 hu p40 p51)
   let p53:=fun hu=>k189 p52 hu
   let p54:=fun hu=>k387 hu p28 p53 p47
   let p55:=fun hu=>k219 p52 hu
   let p56:=fun hu=>k316 p0 hu
   let p57:=fun hu=>k332 hu a5
   let p58:=nn (fun hu=>k91 hu p56 p57)
   let p59:=fun hu=>k186 hu p58
   let p60:=nn (fun hu=>k404 p2 hu p54 p55 p59)
   let p61:=fun hu=>k270 p45 hu
   let p62:=nn (fun hu=>k99 p61 hu p54)
   k352 p60 p62
  have k468:c 6 ≠ 2 → c 12 ≠ 2 → c 4 ≠ 1 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k455 hu a3 a4
   let p1:=fun hu=>k183 hu a3
   let p2:=fun hu=>k285 hu a3
   let p3:=fun hu=>k446 hu a2 a1 p2
   let p4:=nn (fun hu=>k467 hu a0 p3 a2 a3 a4)
   let p5:=fun hu=>k212 hu a3
   let p6:=nn (fun hu=>k454 p4 a1 hu p5)
   let p7:=fun hu=>k131 p6 hu
   let p8:=fun hu=>k170 a4 hu
   let p9:=nn (fun hu=>k108 hu p7 p8)
   let p10:=fun hu=>k348 hu p9
   let p11:=fun hu=>k127 hu p4
   let p12:=nn (fun hu=>k32 p11 hu a1)
   let p13:=fun hu=>k261 p12 hu
   let p14:=nn (fun hu=>k62 p5 p13 hu)
   let p15:=fun hu=>k290 hu p14
   let p16:=nn (fun hu=>k6 p10 hu p15)
   let p17:=fun hu=>k247 p16 hu
   let p18:=nn (fun hu=>k37 p1 p17 hu)
   let p19:=fun hu=>k161 p18 hu
   let p20:=nn (fun hu=>k50 hu p0 p19)
   let p21:=nn (fun hu=>k432 p20 hu p17)
   let p22:=fun hu=>k197 hu p21
   let p23:=fun hu=>k334 p16 hu
   let p24:=nn (fun hu=>k74 p22 p23 hu)
   let p25:=fun hu=>k227 p24 hu
   let p26:=fun hu=>k336 hu p9
   let p27:=fun hu=>k444 hu p25 p26 p23
   let p28:=nn (fun hu=>k103 hu p27 p3)
   let p29:=fun hu=>k206 hu p28
   let p30:=nn (fun hu=>k85 p29 hu p25)
   let p31:=fun hu=>k295 hu p30
   let p32:=fun hu=>k209 hu p28
   let p33:=nn (fun hu=>k11 p32 a2 hu)
   let p34:=fun hu=>k173 p33 hu
   let p35:=nn (fun hu=>k54 hu p31 p34)
   let p36:=fun hu=>k270 p35 hu
   let p37:=fun hu=>k274 hu p4
   let p38:=nn (fun hu=>k18 p37 hu a0)
   let p39:=fun hu=>k352 p38 hu
   let p40:=nn (fun hu=>k99 p36 p39 hu)
   let p41:=fun hu=>k90 p21 hu
   let p42:=nn (fun hu=>k410 p30 hu p22 p41)
   let p43:=fun hu=>k205 hu p42
   let p44:=nn (fun hu=>k387 p40 p31 hu p43)
   let p45:=fun hu=>k189 hu p44
   let p46:=fun hu=>k192 hu p20
   let p47:=fun hu=>k371 hu
   let p48:=nn (fun hu=>k40 p46 hu p47)
   let p49:=fun hu=>k301 p48 hu
   let p50:=fun hu=>k137 p42 hu
   let p51:=nn (fun hu=>k68 hu p49 p50)
   let p52:=fun hu=>k178 hu p51
   let p53:=fun hu=>k369 hu
   let p54:=nn (fun hu=>k36 p52 hu p53)
   let p55:=fun hu=>k360 hu p54
   let p56:=fun hu=>k147 p51 hu
   let p57:=fun hu=>k255 hu p35
   let p58:=nn (fun hu=>k22 p57 hu p43)
   let p59:=fun hu=>k292 p58 hu
   let p60:=nn (fun hu=>k106 p56 p59 hu)
   let p61:=fun hu=>k314 hu p60
   k14 p45 p55 p61
  have k469:c 12 ≠ 2 → c 4 ≠ 1 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k468 hu a0 a1 a2 a3)
   let p1:=nn (fun hu=>k395 p0 a0 a1 hu)
   let p2:=fun hu=>k212 hu a2
   let p3:=nn (fun hu=>k454 p1 a0 hu p2)
   let p4:=fun hu=>k131 p3 hu
   let p5:=fun hu=>k170 a3 hu
   let p6:=nn (fun hu=>k108 hu p4 p5)
   let p7:=fun hu=>k348 hu p6
   let p8:=fun hu=>k310 p3 hu
   let p9:=nn (fun hu=>k62 p2 p8 hu)
   let p10:=fun hu=>k290 hu p9
   let p11:=nn (fun hu=>k6 p7 hu p10)
   let p12:=fun hu=>k334 p11 hu
   let p13:=fun hu=>k336 hu p6
   let p14:=fun hu=>k299 hu p0
   let p15:=nn (fun hu=>k11 hu a1 p14)
   let p16:=fun hu=>k209 p15 hu
   let p17:=fun hu=>k285 hu a2
   let p18:=fun hu=>k446 hu a1 a0 p17
   let p19:=nn (fun hu=>k103 p16 hu p18)
   let p20:=fun hu=>k281 hu p19
   let p21:=nn (fun hu=>k81 p13 p20 hu)
   let p22:=fun hu=>k167 hu p21
   let p23:=nn (fun hu=>k74 hu p12 p22)
   let p24:=fun hu=>k197 p23 hu
   let p25:=fun hu=>k247 p11 hu
   let p26:=fun hu=>k432 hu p24 p25
   let p27:=fun hu=>k455 hu a2 a3
   let p28:=fun hu=>k183 hu a2
   let p29:=nn (fun hu=>k37 p28 p25 hu)
   let p30:=fun hu=>k161 p29 hu
   k50 p26 p27 p30
  have k470:c 5 = 1 → c 8 ≠ 2 → c 22 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k461 a0 hu a2)
   let p1:=fun hu=>k115 a2 hu
   let p2:=nn (fun hu=>k464 p0 hu p1 a3)
   let p3:=fun hu=>k244 p2 hu
   let p4:=nn (fun hu=>k25 hu p3 a1)
   let p5:=fun hu=>k321 a0 hu
   let p6:=fun hu=>k326 hu p0
   let p7:=nn (fun hu=>k48 hu p5 p6)
   k228 p4 p7
  have k471:c 5 = 2 → c 8 ≠ 2 → c 24 ≠ 1 → c 43 ≠ 2 → c 22 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=nn (fun hu=>k57 hu a2 p0)
   let p2:=fun hu=>k345 p1 hu
   let p3:=nn (fun hu=>k99 p2 hu a3)
   let p4:=fun hu=>k253 hu p3
   let p5:=fun hu=>k221 a0 hu
   let p6:=nn (fun hu=>k69 hu p4 p5)
   let p7:=fun hu=>k277 hu p6
   let p8:=nn (fun hu=>k25 p7 hu a1)
   let p9:=fun hu=>k244 hu p8
   let p10:=nn (fun hu=>k463 hu a0 p7 p9 a4)
   let p11:=fun hu=>k115 a4 hu
   k464 p10 p9 p11 a5
  have k472:c 5 = 0 → c 7 = 1 → c 17 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k359 a0 hu
   let p1:=fun hu=>k369 hu
   let p2:=nn (fun hu=>k36 p0 hu p1)
   let p3:=fun hu=>k312 a0 hu
   let p4:=nn (fun hu=>k437 a1 p3 a2 hu)
   k179 p2 p4
  have k473:c 5 = 1 → c 43 ≠ 2 → c 23 ≠ 0 → c 4 ≠ 1 → c 22 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k470 a0 hu a4 a5)
   let p1:=fun hu=>k266 hu p0
   let p2:=fun hu=>k220 a0 hu
   let p3:=fun hu=>k27 hu p0
   k397 p1 a1 a2 a3 p2 p3
  have k474:c 4 ≠ 1 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 hu a1
   let p1:=nn (fun hu=>k469 hu a0 a1 a2)
   let p2:=fun hu=>k143 p1 hu
   let p3:=nn (fun hu=>k64 p0 hu p2)
   let p4:=fun hu=>k241 hu p3
   let p5:=fun hu=>k182 hu a2
   let p6:=nn (fun hu=>k41 hu p4 p5)
   let p7:=fun hu=>k200 p6 hu
   let p8:=fun hu=>k269 hu p1
   let p9:=nn (fun hu=>k11 hu a0 p8)
   let p10:=fun hu=>k209 p9 hu
   let p11:=fun hu=>k195 p3 hu
   let p12:=nn (fun hu=>k103 p10 p11 hu)
   let p13:=fun hu=>k282 hu p12
   let p14:=nn (fun hu=>k81 p7 hu p13)
   let p15:=fun hu=>k166 hu p14
   let p16:=fun hu=>k337 p14 hu
   let p17:=fun hu=>k170 a2 hu
   let p18:=nn (fun hu=>k108 hu p16 p17)
   let p19:=fun hu=>k348 hu p18
   let p20:=fun hu=>k212 hu a1
   let p21:=fun hu=>k262 p1 hu
   let p22:=nn (fun hu=>k62 p20 hu p21)
   let p23:=fun hu=>k289 hu p22
   let p24:=nn (fun hu=>k6 p19 p23 hu)
   let p25:=fun hu=>k335 p24 hu
   let p26:=nn (fun hu=>k74 hu p15 p25)
   let p27:=fun hu=>k225 p26 hu
   let p28:=fun hu=>k208 hu p12
   let p29:=nn (fun hu=>k85 p27 hu p28)
   let p30:=fun hu=>k295 hu p29
   let p31:=fun hu=>k197 p26 hu
   let p32:=fun hu=>k183 hu a1
   let p33:=fun hu=>k248 p24 hu
   let p34:=nn (fun hu=>k37 p32 hu p33)
   let p35:=fun hu=>k250 p34 hu
   let p36:=nn (fun hu=>k89 p31 p35 hu)
   let p37:=fun hu=>k177 hu p36
   let p38:=fun hu=>k434 hu p30 p27 p37
   let p39:=fun hu=>k171 p9 hu
   let p40:=fun hu=>k427 hu p39 p28 p31 p15
   let p41:=nn (fun hu=>k22 p38 hu p40)
   let p42:=fun hu=>k472 hu p41 p37
   let p43:=nn (fun hu=>k54 p39 p30 hu)
   let p44:=fun hu=>k272 p43 hu
   let p45:=fun hu=>k455 hu a1 a2
   let p46:=fun hu=>k121 hu a1
   let p47:=fun hu=>k439 hu p45 p46
   let p48:=fun hu=>k120 hu a2
   let p49:=nn (fun hu=>k52 hu p47 p48)
   let p50:=fun hu=>k332 hu a2
   let p51:=fun hu=>k473 hu p44 p39 a0 p49 p50
   let p52:=nn (fun hu=>k14 p42 p51 hu)
   let p53:=fun hu=>k303 p41 hu
   let p54:=nn (fun hu=>k471 p52 hu p53 p44 p49 p50)
   let p55:=fun hu=>k266 hu p54
   let p56:=fun hu=>k27 hu p54
   let p57:=nn (fun hu=>k397 p55 p44 p39 a0 hu p56)
   let p58:=fun hu=>k191 p52 hu
   let p59:=nn (fun hu=>k57 hu p53 p58)
   let p60:=fun hu=>k345 p59 hu
   let p61:=nn (fun hu=>k99 p60 hu p44)
   k253 p57 p61
  have k475:c 0 ≠ 1 → c 8 ≠ 0 → c 5 = 2 → c 22 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k463 hu a2 a1 a0 a3)
   let p1:=fun hu=>k115 a3 hu
   k464 p0 a0 p1 a4
  have k476:c 23 = 2 → c 7 ≠ 0 → c 1 ≠ 2 → c 47 ≠ 2 → c 23 ≠ 1 → c 21 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k296 a0 hu
   let p1:=fun hu=>k257 hu a0
   let p2:=nn (fun hu=>k22 a1 hu p1)
   let p3:=fun hu=>k292 p2 hu
   let p4:=nn (fun hu=>k106 hu p3 a3)
   let p5:=fun hu=>k147 hu p4
   let p6:=fun hu=>k413 p0 a4 a1 p5 hu a2
   let p7:=nn (fun hu=>k37 a6 p6 hu)
   let p8:=fun hu=>k161 p7 hu
   let p9:=nn (fun hu=>k50 hu a5 p8)
   let p10:=nn (fun hu=>k432 p9 hu p6)
   let p11:=fun hu=>k175 hu p10
   let p12:=fun hu=>k204 p2 hu
   let p13:=nn (fun hu=>k44 p11 p12 hu)
   let p14:=fun hu=>k192 hu p9
   let p15:=fun hu=>k371 hu
   let p16:=nn (fun hu=>k40 p14 hu p15)
   let p17:=fun hu=>k301 p16 hu
   let p18:=nn (fun hu=>k68 p5 p17 hu)
   k137 p13 p18
  have k477:c 7 ≠ 0 → c 37 ≠ 2 → c 30 ≠ 1 → c 33 ≠ 0 → c 38 ≠ 1 → c 1 ≠ 2 → c 47 ≠ 2 → c 23 ≠ 1 → c 21 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k476 hu a0 a5 a6 a7 a8 a9
   let p1:=nn (fun hu=>k54 hu a7 p0)
   let p2:=fun hu=>k294 p1 hu
   let p3:=nn (fun hu=>k85 p2 hu a1)
   let p4:=nn (fun hu=>k410 p3 hu a3 a4)
   let p5:=fun hu=>k137 p4 hu
   let p6:=nn (fun hu=>k68 hu a2 p5)
   let p7:=fun hu=>k147 p6 hu
   let p8:=fun hu=>k205 hu p4
   let p9:=nn (fun hu=>k22 a0 hu p8)
   let p10:=fun hu=>k292 p9 hu
   k106 p7 p10 a6
  have k478:c 6 = 0 → c 5 = 2 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k455 hu a2 a3
   let p1:=fun hu=>k183 hu a2
   let p2:=fun hu=>k264 a0 hu
   let p3:=fun hu=>k121 hu a2
   let p4:=fun hu=>k439 hu p0 p3
   let p5:=fun hu=>k120 hu a3
   let p6:=nn (fun hu=>k52 hu p4 p5)
   let p7:=fun hu=>k332 hu a3
   let p8:=nn (fun hu=>k475 hu p2 a1 p6 p7)
   let p9:=fun hu=>k187 p8 hu
   let p10:=nn (fun hu=>k91 hu p9 p7)
   let p11:=fun hu=>k315 hu p10
   let p12:=fun hu=>k274 a0 hu
   let p13:=fun hu=>k125 p8 hu
   let p14:=nn (fun hu=>k77 p12 p13 hu)
   let p15:=fun hu=>k164 hu p14
   let p16:=nn (fun hu=>k8 p11 hu p15)
   let p17:=fun hu=>k131 p16 hu
   let p18:=fun hu=>k170 a3 hu
   let p19:=nn (fun hu=>k108 hu p17 p18)
   let p20:=fun hu=>k348 hu p19
   let p21:=nn (fun hu=>k474 hu a2 a3)
   let p22:=fun hu=>k268 p21 hu
   let p23:=nn (fun hu=>k436 p14 hu p11 p22)
   let p24:=fun hu=>k290 hu p23
   let p25:=nn (fun hu=>k6 p20 hu p24)
   let p26:=fun hu=>k247 p25 hu
   let p27:=nn (fun hu=>k37 p1 p26 hu)
   let p28:=fun hu=>k161 p27 hu
   let p29:=nn (fun hu=>k50 hu p0 p28)
   let p30:=nn (fun hu=>k432 p29 hu p26)
   let p31:=fun hu=>k197 hu p30
   let p32:=fun hu=>k334 p25 hu
   let p33:=nn (fun hu=>k74 p31 p32 hu)
   let p34:=fun hu=>k227 p33 hu
   let p35:=fun hu=>k192 hu p29
   let p36:=fun hu=>k371 hu
   let p37:=nn (fun hu=>k40 p35 hu p36)
   let p38:=fun hu=>k301 p37 hu
   let p39:=fun hu=>k90 p30 hu
   let p40:=fun hu=>k314 a1 hu
   let p41:=fun hu=>k172 p21 hu
   let p42:=nn (fun hu=>k477 hu p34 p38 p31 p39 p24 p40 p41 p0 p1)
   let p43:=fun hu=>k302 p42 hu
   let p44:=fun hu=>k191 a1 hu
   let p45:=nn (fun hu=>k57 p43 hu p44)
   let p46:=fun hu=>k351 a0 hu
   let p47:=fun hu=>k23 p42 hu
   let p48:=fun hu=>k387 hu p41 p43 p47
   let p49:=nn (fun hu=>k99 p46 hu p48)
   k346 p45 p49
  have k479:c 36 = 0 → c 46 ≠ 1 → c 45 = 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k41 p0 hu a3)
   let p2:=fun hu=>k154 p1 hu
   let p3:=fun hu=>k280 a0 hu
   let p4:=nn (fun hu=>k103 p3 a1 hu)
   let p5:=fun hu=>k196 hu p4
   k384 a2 p2 p0 p5
  have k480:c 36 = 2 → c 33 ≠ 0 → c 37 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k282 a0 hu
   let p1:=nn (fun hu=>k103 hu a3 p0)
   let p2:=fun hu=>k206 hu p1
   let p3:=fun hu=>k167 hu a0
   let p4:=nn (fun hu=>k74 a1 hu p3)
   let p5:=fun hu=>k226 p4 hu
   k85 p2 p5 a2
  have k481:c 28 = 2 → c 2 ≠ 0 → c 33 ≠ 0 → c 38 ≠ 1 → c 0 ≠ 0 → c 37 ≠ 2 → c 31 ≠ 0 → c 7 ≠ 1 → c 24 ≠ 0 → c 4 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k268 a9 hu
   let p1:=fun hu=>k262 hu a0
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k311 hu a0
   let p4:=nn (fun hu=>k8 a1 hu p3)
   let p5:=fun hu=>k163 p4 hu
   let p6:=fun hu=>k210 a9 hu
   k418 p2 a7 a6 a8 p5 a4 a5 p6 a2 a3
  have k482:c 38 = 0 → c 0 ≠ 0 → c 37 ≠ 2 → c 31 ≠ 0 → c 7 ≠ 1 → c 24 ≠ 0 → c 36 ≠ 0 → c 4 = 1 → c 28 ≠ 0 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k197 hu a0
   let p1:=fun hu=>k210 a7 hu
   let p2:=fun hu=>k480 hu p0 a2 p1
   let p3:=nn (fun hu=>k81 a6 hu p2)
   let p4:=fun hu=>k337 p3 hu
   let p5:=nn (fun hu=>k108 hu p4 a9)
   let p6:=fun hu=>k348 hu p5
   let p7:=fun hu=>k166 hu p3
   let p8:=nn (fun hu=>k74 p0 p7 hu)
   let p9:=fun hu=>k335 hu p8
   let p10:=nn (fun hu=>k6 p6 hu p9)
   let p11:=fun hu=>k130 hu p5
   let p12:=fun hu=>k90 a0 hu
   let p13:=fun hu=>k481 hu p11 p0 p12 a1 a2 a3 a4 a5 a7
   let p14:=nn (fun hu=>k62 a8 hu p13)
   k289 p10 p14
  have k483:c 5 = 2 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k478 hu a0 a1 a2
   let p1:=nn (fun hu=>k474 hu a1 a2)
   let p2:=fun hu=>k298 p1 hu
   let p3:=nn (fun hu=>k18 p0 p2 hu)
   let p4:=fun hu=>k266 p3 hu
   let p5:=fun hu=>k353 p3 hu
   let p6:=fun hu=>k455 hu a1 a2
   let p7:=fun hu=>k121 hu a1
   let p8:=fun hu=>k439 hu p6 p7
   let p9:=fun hu=>k120 hu a2
   let p10:=nn (fun hu=>k52 hu p8 p9)
   let p11:=fun hu=>k332 hu a2
   let p12:=nn (fun hu=>k471 a0 p4 hu p5 p10 p11)
   let p13:=fun hu=>k303 hu p12
   let p14:=fun hu=>k346 p12 hu
   let p15:=nn (fun hu=>k99 hu p14 p5)
   let p16:=fun hu=>k270 hu p15
   let p17:=fun hu=>k172 p1 hu
   let p18:=nn (fun hu=>k54 p16 p17 hu)
   let p19:=fun hu=>k257 hu p18
   let p20:=nn (fun hu=>k22 hu p13 p19)
   let p21:=fun hu=>k252 hu p15
   let p22:=fun hu=>k221 a0 hu
   let p23:=nn (fun hu=>k69 p21 hu p22)
   let p24:=fun hu=>k278 hu p23
   let p25:=nn (fun hu=>k25 hu p24 p4)
   let p26:=fun hu=>k243 hu p25
   let p27:=fun hu=>k296 p18 hu
   let p28:=fun hu=>k58 hu p12
   let p29:=fun hu=>k210 p1 hu
   let p30:=fun hu=>k182 hu a2
   let p31:=fun hu=>k479 hu p29 a1 p30
   let p32:=fun hu=>k212 hu a1
   let p33:=fun hu=>k170 a2 hu
   let p34:=fun hu=>k482 hu p26 p27 p21 p13 p28 p31 p1 p32 p33
   let p35:=fun hu=>k291 p20 hu
   let p36:=fun hu=>k314 a0 hu
   let p37:=nn (fun hu=>k106 p35 hu p36)
   let p38:=fun hu=>k148 hu p37
   let p39:=fun hu=>k428 hu p34 p38
   let p40:=nn (fun hu=>k434 p20 p17 hu p39)
   let p41:=nn (fun hu=>k425 p40 p39 p34 hu)
   let p42:=fun hu=>k225 hu p40
   let p43:=fun hu=>k480 hu p42 p27 p29
   let p44:=nn (fun hu=>k81 p31 hu p43)
   k166 p41 p44
  have k484:c 5 = 1 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k455 hu a1 a2
   let p1:=fun hu=>k183 hu a1
   let p2:=fun hu=>k121 hu a1
   let p3:=fun hu=>k439 hu p0 p2
   let p4:=fun hu=>k120 hu a2
   let p5:=nn (fun hu=>k52 hu p3 p4)
   let p6:=nn (fun hu=>k461 a0 hu p5)
   let p7:=fun hu=>k115 p5 hu
   let p8:=fun hu=>k332 hu a2
   let p9:=nn (fun hu=>k464 p6 hu p7 p8)
   let p10:=fun hu=>k187 p9 hu
   let p11:=nn (fun hu=>k91 hu p10 p8)
   let p12:=fun hu=>k315 hu p11
   let p13:=nn (fun hu=>k474 hu a1 a2)
   let p14:=fun hu=>k298 p13 hu
   let p15:=nn (fun hu=>k470 a0 hu p5 p8)
   let p16:=fun hu=>k266 hu p15
   let p17:=nn (fun hu=>k18 hu p14 p16)
   let p18:=fun hu=>k274 p17 hu
   let p19:=fun hu=>k125 p9 hu
   let p20:=nn (fun hu=>k77 p18 p19 hu)
   let p21:=fun hu=>k164 hu p20
   let p22:=nn (fun hu=>k8 p12 hu p21)
   let p23:=fun hu=>k131 p22 hu
   let p24:=fun hu=>k170 a2 hu
   let p25:=nn (fun hu=>k108 hu p23 p24)
   let p26:=fun hu=>k348 hu p25
   let p27:=fun hu=>k268 p13 hu
   let p28:=nn (fun hu=>k436 p20 hu p12 p27)
   let p29:=fun hu=>k290 hu p28
   let p30:=nn (fun hu=>k6 p26 hu p29)
   let p31:=fun hu=>k247 p30 hu
   let p32:=nn (fun hu=>k37 p1 p31 hu)
   let p33:=fun hu=>k161 p32 hu
   let p34:=nn (fun hu=>k50 hu p0 p33)
   let p35:=nn (fun hu=>k432 p34 hu p31)
   let p36:=fun hu=>k197 hu p35
   let p37:=fun hu=>k334 p30 hu
   let p38:=nn (fun hu=>k74 p36 p37 hu)
   let p39:=fun hu=>k227 p38 hu
   let p40:=fun hu=>k192 hu p34
   let p41:=fun hu=>k371 hu
   let p42:=nn (fun hu=>k40 p40 hu p41)
   let p43:=fun hu=>k301 p42 hu
   let p44:=fun hu=>k90 p35 hu
   let p45:=fun hu=>k360 a0 hu
   let p46:=fun hu=>k369 hu
   let p47:=nn (fun hu=>k36 hu p45 p46)
   let p48:=fun hu=>k178 p47 hu
   let p49:=nn (fun hu=>k68 p48 p43 hu)
   let p50:=fun hu=>k149 p49 hu
   let p51:=fun hu=>k172 p13 hu
   let p52:=nn (fun hu=>k477 hu p39 p43 p36 p44 p29 p50 p51 p0 p1)
   let p53:=fun hu=>k313 a0 hu
   let p54:=nn (fun hu=>k106 hu p53 p50)
   k291 p52 p54
  have k485:c 37 ≠ 2 → c 38 = 0 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k474 hu a2 a3)
   let p1:=fun hu=>k268 p0 hu
   let p2:=fun hu=>k212 hu a2
   let p3:=fun hu=>k210 p0 hu
   let p4:=fun hu=>k182 hu a3
   let p5:=fun hu=>k479 hu p3 a2 p4
   let p6:=fun hu=>k197 hu a1
   let p7:=fun hu=>k480 hu p6 a0 p3
   let p8:=nn (fun hu=>k81 p5 hu p7)
   let p9:=fun hu=>k337 p8 hu
   let p10:=fun hu=>k170 a3 hu
   let p11:=nn (fun hu=>k108 hu p9 p10)
   let p12:=fun hu=>k348 hu p11
   let p13:=fun hu=>k166 hu p8
   let p14:=nn (fun hu=>k74 p6 p13 hu)
   let p15:=fun hu=>k335 hu p14
   let p16:=nn (fun hu=>k6 p12 hu p15)
   let p17:=fun hu=>k289 p16 hu
   let p18:=nn (fun hu=>k62 p2 p17 hu)
   let p19:=fun hu=>k262 hu p18
   let p20:=nn (fun hu=>k32 hu p1 p19)
   let p21:=fun hu=>k127 p20 hu
   let p22:=fun hu=>k130 hu p11
   let p23:=fun hu=>k311 hu p18
   let p24:=nn (fun hu=>k8 p22 hu p23)
   let p25:=fun hu=>k163 p24 hu
   let p26:=nn (fun hu=>k77 p21 p25 hu)
   let p27:=fun hu=>k298 p0 hu
   let p28:=fun hu=>k484 hu a2 a3
   let p29:=fun hu=>k483 hu a2 a3
   let p30:=nn (fun hu=>k14 hu p28 p29)
   let p31:=fun hu=>k219 p30 hu
   let p32:=fun hu=>k316 p24 hu
   let p33:=fun hu=>k332 hu a3
   let p34:=nn (fun hu=>k91 hu p32 p33)
   let p35:=fun hu=>k186 hu p34
   let p36:=nn (fun hu=>k404 p26 p27 hu p31 p35)
   let p37:=fun hu=>k172 p0 hu
   let p38:=fun hu=>k189 p30 hu
   let p39:=fun hu=>k90 a1 hu
   let p40:=nn (fun hu=>k418 p20 hu p31 p38 p25 p35 a0 p3 p6 p39)
   let p41:=fun hu=>k24 p40 hu
   k387 p36 p37 p38 p41
  have k486:c 0 ≠ 1 → c 25 ≠ 1 → c 0 ≠ 2 → c 41 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k2 hu a0 a2)
   let p1:=fun hu=>k138 p0 hu
   let p2:=fun hu=>k464 hu a0 a3 a4
   k59 p1 a1 p2
  have k487:c 38 = 0 → c 45 = 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k197 hu a0
   let p1:=nn (fun hu=>k485 hu a0 a1 a2)
   let p2:=fun hu=>k227 hu p1
   let p3:=nn (fun hu=>k74 p0 hu p2)
   let p4:=fun hu=>k334 hu p3
   let p5:=nn (fun hu=>k474 hu a1 a2)
   let p6:=fun hu=>k298 p5 hu
   let p7:=fun hu=>k172 p5 hu
   let p8:=fun hu=>k296 hu p1
   let p9:=nn (fun hu=>k54 hu p7 p8)
   let p10:=fun hu=>k270 p9 hu
   let p11:=fun hu=>k484 hu a1 a2
   let p12:=fun hu=>k483 hu a1 a2
   let p13:=nn (fun hu=>k14 hu p11 p12)
   let p14:=fun hu=>k189 p13 hu
   let p15:=fun hu=>k87 hu p1
   let p16:=fun hu=>k224 hu p1
   let p17:=fun hu=>k434 hu p7 p15 p16
   let p18:=fun hu=>k312 p13 hu
   let p19:=fun hu=>k234 hu a0
   let p20:=fun hu=>k371 hu
   let p21:=nn (fun hu=>k40 p19 hu p20)
   let p22:=fun hu=>k301 p21 hu
   let p23:=fun hu=>k437 hu p18 p16 p22
   let p24:=nn (fun hu=>k22 p17 p23 hu)
   let p25:=fun hu=>k304 p24 hu
   let p26:=nn (fun hu=>k57 p14 hu p25)
   let p27:=fun hu=>k346 p26 hu
   let p28:=nn (fun hu=>k99 p10 p27 hu)
   let p29:=fun hu=>k353 hu p28
   let p30:=nn (fun hu=>k18 hu p6 p29)
   let p31:=fun hu=>k274 p30 hu
   let p32:=fun hu=>k320 p13 hu
   let p33:=fun hu=>k264 p30 hu
   let p34:=fun hu=>k219 p13 hu
   let p35:=fun hu=>k254 hu p28
   let p36:=nn (fun hu=>k69 p34 hu p35)
   let p37:=fun hu=>k278 hu p36
   let p38:=nn (fun hu=>k25 p33 p37 hu)
   let p39:=fun hu=>k230 p38 hu
   let p40:=nn (fun hu=>k48 p32 hu p39)
   let p41:=fun hu=>k325 p40 hu
   let p42:=fun hu=>k245 hu p38
   let p43:=fun hu=>k455 hu a1 a2
   let p44:=fun hu=>k121 hu a1
   let p45:=fun hu=>k439 hu p43 p44
   let p46:=fun hu=>k120 hu a2
   let p47:=nn (fun hu=>k52 hu p45 p46)
   let p48:=fun hu=>k115 p47 hu
   let p49:=fun hu=>k332 hu a2
   let p50:=nn (fun hu=>k486 hu p41 p42 p48 p49)
   let p51:=fun hu=>k125 p50 hu
   let p52:=nn (fun hu=>k77 p31 p51 hu)
   let p53:=fun hu=>k187 p50 hu
   let p54:=nn (fun hu=>k91 hu p53 p49)
   let p55:=fun hu=>k315 hu p54
   let p56:=fun hu=>k268 p5 hu
   let p57:=nn (fun hu=>k436 p52 hu p55 p56)
   let p58:=fun hu=>k290 hu p57
   let p59:=nn (fun hu=>k6 hu p4 p58)
   let p60:=fun hu=>k164 hu p52
   let p61:=nn (fun hu=>k8 p55 hu p60)
   let p62:=fun hu=>k131 p61 hu
   let p63:=fun hu=>k170 a2 hu
   let p64:=nn (fun hu=>k108 hu p62 p63)
   k348 p59 p64
  have k488:c 14 ≠ 1 → c 38 ≠ 0 → c 21 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k432 hu a1 a0
   let p1:=nn (fun hu=>k37 a3 a0 hu)
   let p2:=fun hu=>k161 p1 hu
   k50 p0 a2 p2
  have k489:c 35 = 2 → c 2 ≠ 0 → c 1 ≠ 1 → c 12 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k436 a0 hu a1 a3)
   let p1:=fun hu=>k290 hu p0
   let p2:=nn (fun hu=>k6 hu a2 p1)
   let p3:=fun hu=>k164 hu a0
   let p4:=nn (fun hu=>k8 a1 hu p3)
   let p5:=fun hu=>k131 p4 hu
   let p6:=nn (fun hu=>k108 hu p5 a4)
   k348 p2 p6
  have k490:c 28 = 2 → c 35 ≠ 2 → c 0 ≠ 0 → c 39 ≠ 1 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k262 hu a0
   let p1:=nn (fun hu=>k32 hu a4 p0)
   let p2:=fun hu=>k311 hu a0
   let p3:=fun hu=>k405 hu a2 a3 p2
   let p4:=nn (fun hu=>k77 hu p3 a1)
   k127 p1 p4
  have k491:c 7 = 2 → c 43 ≠ 2 → c 24 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 a0 hu
   let p1:=nn (fun hu=>k54 hu a3 p0)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k304 a0 hu
   let p4:=nn (fun hu=>k57 a2 hu p3)
   let p5:=fun hu=>k346 p4 hu
   k99 p2 p5 a1
  have k492:c 37 = 0 → c 17 ≠ 2 → c 38 ≠ 0 → c 36 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k425 a0 a1 a2 hu)
   let p1:=fun hu=>k225 hu a0
   let p2:=fun hu=>k87 a0 hu
   let p3:=fun hu=>k480 hu p1 p2 a4
   let p4:=nn (fun hu=>k81 a3 hu p3)
   k166 p0 p4
  have k493:c 39 = 0 → c 0 ≠ 2 → c 35 ≠ 0 → c 1 ≠ 1 → c 12 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k186 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a1)
   let p2:=fun hu=>k315 hu a0
   let p3:=fun hu=>k489 hu p2 a3 a4 a5
   let p4:=nn (fun hu=>k77 a2 hu p3)
   k125 p1 p4
  have k494:c 45 = 0 → c 40 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k474 hu a0 a1)
   let p1:=fun hu=>k298 p0 hu
   let p2:=fun hu=>k172 p0 hu
   let p3:=fun hu=>k487 hu a0 a1
   let p4:=fun hu=>k455 hu a0 a1
   let p5:=fun hu=>k183 hu a0
   let p6:=nn (fun hu=>k488 hu p3 p4 p5)
   let p7:=fun hu=>k250 p6 hu
   let p8:=nn (fun hu=>k89 p3 p7 hu)
   let p9:=fun hu=>k177 hu p8
   let p10:=fun hu=>k210 p0 hu
   let p11:=fun hu=>k182 hu a1
   let p12:=fun hu=>k479 hu p10 a0 p11
   let p13:=fun hu=>k492 hu p9 p3 p12 p10
   let p14:=fun hu=>k434 hu p2 p13 p9
   let p15:=fun hu=>k484 hu a0 a1
   let p16:=fun hu=>k483 hu a0 a1
   let p17:=nn (fun hu=>k14 hu p15 p16)
   let p18:=fun hu=>k312 p17 hu
   let p19:=fun hu=>k359 p17 hu
   let p20:=fun hu=>k369 hu
   let p21:=nn (fun hu=>k36 p19 hu p20)
   let p22:=fun hu=>k179 p21 hu
   let p23:=fun hu=>k437 hu p18 p9 p22
   let p24:=nn (fun hu=>k22 p14 p23 hu)
   let p25:=fun hu=>k189 p17 hu
   let p26:=nn (fun hu=>k491 p24 hu p25 p2)
   let p27:=fun hu=>k353 hu p26
   let p28:=nn (fun hu=>k18 hu p1 p27)
   let p29:=fun hu=>k264 p28 hu
   let p30:=fun hu=>k219 p17 hu
   let p31:=fun hu=>k254 hu p26
   let p32:=nn (fun hu=>k69 p30 hu p31)
   let p33:=fun hu=>k278 hu p32
   let p34:=nn (fun hu=>k25 p29 p33 hu)
   let p35:=fun hu=>k245 hu p34
   let p36:=fun hu=>k274 p28 hu
   let p37:=fun hu=>k247 hu p6
   let p38:=fun hu=>k268 p0 hu
   let p39:=fun hu=>k170 a1 hu
   let p40:=fun hu=>k493 hu p35 p36 p37 p38 p39
   let p41:=fun hu=>k332 hu a1
   let p42:=nn (fun hu=>k91 p40 hu p41)
   let p43:=fun hu=>k187 hu p42
   let p44:=fun hu=>k320 p17 hu
   let p45:=fun hu=>k230 p34 hu
   let p46:=nn (fun hu=>k48 p44 hu p45)
   let p47:=fun hu=>k325 p46 hu
   let p48:=fun hu=>k121 hu a0
   let p49:=fun hu=>k439 hu p4 p48
   let p50:=fun hu=>k120 hu a1
   let p51:=nn (fun hu=>k52 hu p49 p50)
   let p52:=fun hu=>k115 p51 hu
   k486 p43 p47 p35 p52 p41
  have k495:c 16 = 1 → c 36 ≠ 0 → c 29 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=nn (fun hu=>k64 hu p0 a2)
   let p2:=fun hu=>k194 p1 hu
   let p3:=fun hu=>k201 a0 hu
   let p4:=nn (fun hu=>k81 a1 p3 hu)
   let p5:=fun hu=>k282 p4 hu
   k103 p2 a3 p5
  have k496:c 22 = 0 → c 8 = 2 → c 0 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k115 a0 hu
   let p1:=fun hu=>k464 hu a2 p0 a3
   let p2:=fun hu=>k461 hu p1 a0
   let p3:=fun hu=>k27 hu a1
   let p4:=fun hu=>k475 a2 p3 hu a0 a3
   let p5:=nn (fun hu=>k14 hu p2 p4)
   let p6:=fun hu=>k245 hu a1
   let p7:=nn (fun hu=>k486 a2 hu p6 p0 a3)
   let p8:=fun hu=>k325 hu p7
   let p9:=fun hu=>k230 a1 hu
   let p10:=nn (fun hu=>k48 hu p8 p9)
   k320 p5 p10
  have k497:c 17 ≠ 2 → c 7 ≠ 0 → c 37 ≠ 2 → c 33 ≠ 0 → c 38 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k409 hu a5 a0 a1
   let p1:=fun hu=>k410 hu a0 a3 a4
   k85 p0 p1 a2
  have k498:c 7 ≠ 0 → c 37 ≠ 2 → c 33 ≠ 0 → c 43 ≠ 0 → c 31 ≠ 2 → c 38 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k381 hu a2 a5 a1
   let p1:=nn (fun hu=>k497 hu a0 a1 a2 a5 a6)
   let p2:=fun hu=>k137 p1 hu
   let p3:=nn (fun hu=>k68 hu p0 p2)
   let p4:=fun hu=>k178 hu p3
   let p5:=fun hu=>k369 hu
   let p6:=nn (fun hu=>k36 p4 hu p5)
   let p7:=fun hu=>k360 hu p6
   let p8:=fun hu=>k147 p3 hu
   let p9:=fun hu=>k205 hu p1
   let p10:=nn (fun hu=>k22 a0 hu p9)
   let p11:=fun hu=>k292 p10 hu
   let p12:=nn (fun hu=>k106 p8 p11 hu)
   let p13:=fun hu=>k314 hu p12
   let p14:=nn (fun hu=>k14 hu p7 p13)
   let p15:=fun hu=>k219 p14 hu
   let p16:=nn (fun hu=>k69 p15 hu a4)
   let p17:=fun hu=>k189 p14 hu
   let p18:=fun hu=>k387 hu a6 p17 p9
   let p19:=nn (fun hu=>k99 a3 hu p18)
   k253 p16 p19
  have k499:c 8 = 2 → c 14 = 1 → c 0 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k298 a3 hu
   let p1:=fun hu=>k266 hu a0
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k351 p2 hu
   let p4:=fun hu=>k172 a3 hu
   let p5:=fun hu=>k332 hu a4
   let p6:=fun hu=>k496 hu a0 a2 p5
   let p7:=fun hu=>k494 hu a4
   let p8:=fun hu=>k184 a1 hu
   let p9:=nn (fun hu=>k102 p7 p8 hu)
   let p10:=fun hu=>k123 hu p9
   let p11:=nn (fun hu=>k435 a4 p6 p10 hu)
   let p12:=fun hu=>k287 hu p9
   let p13:=fun hu=>k210 a3 hu
   let p14:=nn (fun hu=>k495 p11 hu p12 p13)
   let p15:=fun hu=>k280 p14 hu
   let p16:=nn (fun hu=>k103 p15 p13 hu)
   let p17:=fun hu=>k208 hu p16
   let p18:=fun hu=>k165 hu p14
   let p19:=fun hu=>k279 a0 hu
   let p20:=fun hu=>k250 a1 hu
   let p21:=nn (fun hu=>k498 hu p17 p18 p3 p19 p20 p4)
   let p22:=fun hu=>k302 p21 hu
   let p23:=fun hu=>k23 p21 hu
   let p24:=fun hu=>k387 hu p4 p22 p23
   let p25:=nn (fun hu=>k99 p3 hu p24)
   let p26:=fun hu=>k253 hu p25
   let p27:=nn (fun hu=>k69 hu p26 p19)
   let p28:=fun hu=>k219 hu p27
   let p29:=fun hu=>k346 hu p25
   let p30:=nn (fun hu=>k57 p22 p29 hu)
   let p31:=fun hu=>k191 hu p30
   let p32:=nn (fun hu=>k14 p28 hu p31)
   let p33:=fun hu=>k360 p32 hu
   let p34:=fun hu=>k369 hu
   let p35:=nn (fun hu=>k36 hu p33 p34)
   let p36:=fun hu=>k178 p35 hu
   let p37:=fun hu=>k381 hu p18 p20 p17
   let p38:=fun hu=>k291 p21 hu
   let p39:=fun hu=>k313 p32 hu
   let p40:=nn (fun hu=>k106 p38 p39 hu)
   let p41:=fun hu=>k149 hu p40
   k68 p36 p37 p41
  have k500:c 5 = 2 → c 43 ≠ 2 → c 24 ≠ 0 → c 10 ≠ 0 → c 8 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=nn (fun hu=>k57 a2 hu p0)
   let p2:=fun hu=>k346 p1 hu
   let p3:=nn (fun hu=>k99 hu p2 a1)
   let p4:=fun hu=>k252 hu p3
   let p5:=fun hu=>k221 a0 hu
   let p6:=nn (fun hu=>k69 p4 hu p5)
   let p7:=fun hu=>k278 hu p6
   let p8:=nn (fun hu=>k25 hu p7 a4)
   let p9:=fun hu=>k228 p8 hu
   let p10:=fun hu=>k322 a0 hu
   let p11:=nn (fun hu=>k48 p9 hu p10)
   let p12:=fun hu=>k325 p11 hu
   let p13:=fun hu=>k243 hu p8
   let p14:=fun hu=>k187 hu a5
   let p15:=nn (fun hu=>k2 p13 p14 hu)
   let p16:=fun hu=>k140 p15 hu
   let p17:=nn (fun hu=>k59 hu p12 p16)
   let p18:=fun hu=>k306 p17 hu
   let p19:=fun hu=>k358 a0 hu
   let p20:=nn (fun hu=>k112 p18 hu p19)
   let p21:=fun hu=>k238 hu p20
   let p22:=fun hu=>k144 p17 hu
   let p23:=fun hu=>k341 a5 hu
   let p24:=nn (fun hu=>k98 p22 p23 hu)
   let p25:=fun hu=>k152 hu p24
   k30 a3 p21 p25
  have k501:c 5 = 0 → c 10 ≠ 0 → c 8 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 hu a3
   let p1:=fun hu=>k341 a3 hu
   let p2:=fun hu=>k133 hu a0
   let p3:=fun hu=>k368 hu
   let p4:=nn (fun hu=>k10 p2 hu p3)
   let p5:=fun hu=>k232 p4 hu
   let p6:=nn (fun hu=>k30 a1 p5 hu)
   let p7:=fun hu=>k152 p6 hu
   let p8:=nn (fun hu=>k98 hu p1 p7)
   let p9:=fun hu=>k144 hu p8
   let p10:=fun hu=>k356 a0 hu
   let p11:=fun hu=>k239 p6 hu
   let p12:=nn (fun hu=>k112 p10 hu p11)
   let p13:=fun hu=>k307 hu p12
   let p14:=nn (fun hu=>k59 p9 p13 hu)
   let p15:=fun hu=>k140 hu p14
   let p16:=nn (fun hu=>k2 hu p0 p15)
   let p17:=fun hu=>k243 p16 hu
   let p18:=fun hu=>k320 a0 hu
   let p19:=fun hu=>k326 hu p14
   let p20:=nn (fun hu=>k48 p18 hu p19)
   let p21:=fun hu=>k229 hu p20
   k25 p17 p21 a2
  have k502:c 7 = 0 → c 10 ≠ 0 → c 30 ≠ 1 → c 8 ≠ 2 → c 39 = 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k501 hu a1 a3 a4
   let p1:=fun hu=>k302 a0 hu
   let p2:=fun hu=>k23 a0 hu
   let p3:=fun hu=>k387 hu a5 p1 p2
   let p4:=fun hu=>k500 hu p3 p1 a1 a3 a4
   let p5:=nn (fun hu=>k14 p0 hu p4)
   let p6:=fun hu=>k360 p5 hu
   let p7:=fun hu=>k369 hu
   let p8:=nn (fun hu=>k36 hu p6 p7)
   let p9:=fun hu=>k178 p8 hu
   let p10:=fun hu=>k291 a0 hu
   let p11:=fun hu=>k313 p5 hu
   let p12:=nn (fun hu=>k106 p10 p11 hu)
   let p13:=fun hu=>k149 hu p12
   k68 p9 a2 p13
  have k503:c 36 = 0 → c 8 ≠ 2 → c 18 ≠ 2 → c 38 ≠ 1 → c 39 = 1 → c 4 = 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k200 hu a0
   let p1:=nn (fun hu=>k41 p0 hu a6)
   let p2:=fun hu=>k154 p1 hu
   let p3:=nn (fun hu=>k46 hu p2 a2)
   let p4:=fun hu=>k215 p3 hu
   let p5:=fun hu=>k341 a4 hu
   let p6:=fun hu=>k383 hu p4 p5
   let p7:=fun hu=>k501 hu p6 a1 a4
   let p8:=fun hu=>k165 hu a0
   let p9:=fun hu=>k280 a0 hu
   let p10:=fun hu=>k210 a5 hu
   let p11:=nn (fun hu=>k103 p9 p10 hu)
   let p12:=fun hu=>k208 hu p11
   let p13:=fun hu=>k381 hu p8 a3 p12
   let p14:=fun hu=>k172 a5 hu
   let p15:=fun hu=>k502 hu p6 p13 a1 a4 p14
   let p16:=nn (fun hu=>k497 hu p15 p12 p8 a3 p14)
   let p17:=fun hu=>k137 p16 hu
   let p18:=nn (fun hu=>k68 hu p13 p17)
   let p19:=fun hu=>k178 hu p18
   let p20:=fun hu=>k369 hu
   let p21:=nn (fun hu=>k36 p19 hu p20)
   let p22:=fun hu=>k360 hu p21
   let p23:=fun hu=>k147 p18 hu
   let p24:=fun hu=>k205 hu p16
   let p25:=nn (fun hu=>k22 p15 hu p24)
   let p26:=fun hu=>k292 p25 hu
   let p27:=nn (fun hu=>k106 p23 p26 hu)
   let p28:=fun hu=>k314 hu p27
   k14 p7 p22 p28
  have k504:c 33 ≠ 0 → c 37 ≠ 2 → c 36 ≠ 0 → c 1 ≠ 1 → c 46 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k480 hu a0 a1 a4
   let p1:=nn (fun hu=>k81 a2 hu p0)
   let p2:=fun hu=>k337 p1 hu
   let p3:=nn (fun hu=>k108 hu p2 a5)
   let p4:=fun hu=>k348 hu p3
   let p5:=fun hu=>k166 hu p1
   let p6:=nn (fun hu=>k74 a0 p5 hu)
   let p7:=fun hu=>k335 hu p6
   k6 p4 a3 p7
  have k505:c 5 = 2 → c 22 = 0 → c 36 ≠ 0 → c 8 ≠ 2 → c 0 ≠ 1 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k332 hu a7
   let p1:=nn (fun hu=>k475 a4 hu a0 a1 p0)
   let p2:=fun hu=>k264 hu p1
   let p3:=fun hu=>k298 a6 hu
   let p4:=nn (fun hu=>k18 p2 p3 hu)
   let p5:=fun hu=>k353 p4 hu
   let p6:=nn (fun hu=>k471 a0 a3 hu p5 a1 p0)
   let p7:=fun hu=>k303 hu p6
   let p8:=fun hu=>k58 hu p6
   let p9:=fun hu=>k172 a6 hu
   let p10:=fun hu=>k491 hu p5 p8 p9
   let p11:=nn (fun hu=>k22 hu p7 p10)
   let p12:=fun hu=>k277 p1 hu
   let p13:=fun hu=>k221 a0 hu
   let p14:=nn (fun hu=>k69 p12 hu p13)
   let p15:=fun hu=>k253 p14 hu
   let p16:=nn (fun hu=>k99 hu p15 p5)
   let p17:=fun hu=>k270 hu p16
   let p18:=nn (fun hu=>k54 p17 p9 hu)
   let p19:=fun hu=>k296 p18 hu
   let p20:=fun hu=>k210 a6 hu
   let p21:=fun hu=>k170 a7 hu
   let p22:=nn (fun hu=>k504 hu p19 a2 a5 p20 p21)
   let p23:=fun hu=>k225 p22 hu
   let p24:=fun hu=>k197 p22 hu
   let p25:=fun hu=>k291 p11 hu
   let p26:=fun hu=>k314 a0 hu
   let p27:=nn (fun hu=>k106 p25 hu p26)
   let p28:=fun hu=>k148 hu p27
   let p29:=fun hu=>k428 hu p24 p28
   k434 p11 p9 p23 p29
  have k506:c 43 = 2 → c 31 ≠ 0 → c 8 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k353 hu a0
   let p1:=nn (fun hu=>k18 hu a3 p0)
   let p2:=fun hu=>k264 p1 hu
   let p3:=fun hu=>k254 hu a0
   let p4:=nn (fun hu=>k69 a1 hu p3)
   let p5:=fun hu=>k278 hu p4
   k25 p2 p5 a2
  have k507:c 33 = 0 → c 7 ≠ 2 → c 5 = 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k225 a0 hu
   let p1:=fun hu=>k197 a0 hu
   let p2:=fun hu=>k359 a2 hu
   let p3:=fun hu=>k369 hu
   let p4:=nn (fun hu=>k36 p2 hu p3)
   let p5:=fun hu=>k179 p4 hu
   let p6:=fun hu=>k428 hu p1 p5
   let p7:=fun hu=>k434 hu a3 p0 p6
   let p8:=fun hu=>k312 a2 hu
   let p9:=fun hu=>k437 hu p8 p6 p5
   k22 p7 p9 a1
  have k508:c 14 = 1 → c 39 = 1 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k172 a3 hu
   let p1:=fun hu=>k187 hu a1
   let p2:=fun hu=>k499 hu a0 p1 a3 a4
   let p3:=fun hu=>k494 hu a4
   let p4:=fun hu=>k184 a0 hu
   let p5:=nn (fun hu=>k102 p3 p4 hu)
   let p6:=fun hu=>k123 hu p5
   let p7:=fun hu=>k250 a0 hu
   let p8:=fun hu=>k182 hu a4
   let p9:=fun hu=>k503 hu p2 p6 p7 a1 a3 p8
   let p10:=fun hu=>k287 hu p5
   let p11:=fun hu=>k210 a3 hu
   let p12:=fun hu=>k495 hu p9 p10 p11
   let p13:=nn (fun hu=>k435 a4 hu p6 p12)
   let p14:=fun hu=>k94 a1 hu
   let p15:=fun hu=>k470 hu p2 p13 p14
   let p16:=fun hu=>k505 hu p13 p9 p2 p1 a2 a3 a4
   let p17:=nn (fun hu=>k14 hu p15 p16)
   let p18:=fun hu=>k219 p17 hu
   let p19:=fun hu=>k298 a3 hu
   let p20:=fun hu=>k506 hu p18 p2 p19
   let p21:=fun hu=>k189 p17 hu
   let p22:=fun hu=>k491 hu p20 p21 p0
   let p23:=fun hu=>k507 hu p22 p17 p0
   let p24:=fun hu=>k170 a4 hu
   let p25:=nn (fun hu=>k504 p23 hu p9 a2 p11 p24)
   let p26:=fun hu=>k87 hu p25
   let p27:=fun hu=>k224 hu p25
   let p28:=fun hu=>k434 hu p0 p26 p27
   let p29:=fun hu=>k312 p17 hu
   let p30:=fun hu=>k359 p17 hu
   let p31:=fun hu=>k369 hu
   let p32:=nn (fun hu=>k36 p30 hu p31)
   let p33:=fun hu=>k179 p32 hu
   let p34:=fun hu=>k437 hu p29 p27 p33
   k22 p28 p34 p22
  have k509:c 37 = 2 → c 7 ≠ 2 → c 5 = 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k87 hu a0
   let p1:=fun hu=>k224 hu a0
   let p2:=fun hu=>k434 hu a3 p0 p1
   let p3:=fun hu=>k472 a2 hu p1
   k22 p2 p3 a1
  have k510:c 14 = 2 → c 28 ≠ 2 → c 1 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 hu a0
   let p1:=nn (fun hu=>k6 hu a2 p0)
   let p2:=fun hu=>k288 p1 hu
   let p3:=fun hu=>k185 a0 hu
   let p4:=nn (fun hu=>k102 a3 hu p3)
   let p5:=fun hu=>k213 hu p4
   k62 p2 p5 a1
  have k511:c 8 ≠ 2 → c 38 ≠ 1 → c 21 ≠ 0 → c 36 = 0 → c 5 = 0 → c 39 = 1 → c 4 = 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k503 a3 a0 hu a1 a5 a6 a7)
   let p1:=fun hu=>k329 p0 hu
   let p2:=nn (fun hu=>k50 a2 hu p1)
   let p3:=nn (fun hu=>k501 a4 hu a0 a5)
   let p4:=fun hu=>k354 p3 hu
   let p5:=fun hu=>k378 hu
   let p6:=nn (fun hu=>k60 p4 hu p5)
   k157 p2 p6
  have k512:c 7 ≠ 2 → c 5 = 0 → c 39 = 1 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k298 a4 hu
   let p1:=fun hu=>k312 a1 hu
   let p2:=fun hu=>k508 hu a2 a3 a4 a5
   let p3:=fun hu=>k172 a4 hu
   let p4:=fun hu=>k507 hu a0 a1 p3
   let p5:=fun hu=>k509 hu a0 a1 p3
   let p6:=fun hu=>k210 a4 hu
   let p7:=fun hu=>k170 a5 hu
   let p8:=nn (fun hu=>k504 p4 p5 hu a3 p6 p7)
   let p9:=fun hu=>k200 hu p8
   let p10:=fun hu=>k182 hu a5
   let p11:=nn (fun hu=>k41 p9 hu p10)
   let p12:=fun hu=>k241 p11 hu
   let p13:=fun hu=>k280 p8 hu
   let p14:=nn (fun hu=>k103 p13 p6 hu)
   let p15:=fun hu=>k196 hu p14
   let p16:=nn (fun hu=>k64 hu p12 p15)
   let p17:=fun hu=>k141 hu p16
   let p18:=fun hu=>k268 a4 hu
   let p19:=nn (fun hu=>k32 p17 p18 hu)
   let p20:=fun hu=>k262 p19 hu
   let p21:=fun hu=>k494 hu a5
   let p22:=fun hu=>k510 hu p20 a3 p21
   let p23:=nn (fun hu=>k37 hu p2 p22)
   let p24:=fun hu=>k249 p23 hu
   let p25:=fun hu=>k359 a1 hu
   let p26:=fun hu=>k369 hu
   let p27:=nn (fun hu=>k36 p25 hu p26)
   let p28:=fun hu=>k179 p27 hu
   let p29:=fun hu=>k428 hu p24 p28
   let p30:=fun hu=>k437 hu p1 p29 p28
   let p31:=nn (fun hu=>k22 hu p30 a0)
   let p32:=fun hu=>k203 p31 hu
   let p33:=nn (fun hu=>k44 p32 hu p29)
   let p34:=fun hu=>k176 p33 hu
   let p35:=fun hu=>k159 p23 hu
   let p36:=nn (fun hu=>k511 hu p34 p35 p8 a1 a2 a4 p10)
   let p37:=fun hu=>k266 hu p36
   let p38:=nn (fun hu=>k18 hu p0 p37)
   let p39:=fun hu=>k351 p38 hu
   let p40:=fun hu=>k219 a1 hu
   let p41:=fun hu=>k279 p36 hu
   let p42:=nn (fun hu=>k69 p40 hu p41)
   let p43:=fun hu=>k253 p42 hu
   let p44:=fun hu=>k189 a1 hu
   let p45:=fun hu=>k387 hu p3 p44 a0
   k99 p39 p43 p45
  have k513:c 29 ≠ 2 → c 36 ≠ 0 → c 22 ≠ 0 → c 46 ≠ 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k494 hu a4
   let p1:=fun hu=>k495 hu a1 a0 a3
   let p2:=fun hu=>k182 hu a4
   let p3:=nn (fun hu=>k41 hu p1 p2)
   let p4:=fun hu=>k240 p3 hu
   let p5:=nn (fun hu=>k64 p4 hu a0)
   let p6:=fun hu=>k286 p5 hu
   let p7:=nn (fun hu=>k435 a4 a2 hu p1)
   let p8:=fun hu=>k123 p7 hu
   k102 p0 p6 p8
  have k514:c 29 = 2 → c 28 ≠ 2 → c 12 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k143 hu a0
   let p1:=nn (fun hu=>k32 hu a2 p0)
   let p2:=fun hu=>k260 p1 hu
   let p3:=fun hu=>k287 a0 hu
   let p4:=nn (fun hu=>k102 a3 hu p3)
   let p5:=fun hu=>k213 hu p4
   k62 p2 p5 a1
  have k515:c 1 = 2 → c 22 ≠ 0 → c 17 ≠ 2 → c 7 ≠ 0 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=fun hu=>k268 a4 hu
   let p2:=fun hu=>k494 hu a5
   let p3:=fun hu=>k514 hu p0 p1 p2
   let p4:=fun hu=>k210 a4 hu
   let p5:=nn (fun hu=>k513 p3 hu a1 p4 a5)
   let p6:=fun hu=>k280 p5 hu
   let p7:=nn (fun hu=>k103 p6 p4 hu)
   let p8:=fun hu=>k208 hu p7
   let p9:=fun hu=>k165 hu p5
   let p10:=fun hu=>k335 a0 hu
   let p11:=nn (fun hu=>k74 p9 hu p10)
   let p12:=fun hu=>k198 p11 hu
   let p13:=fun hu=>k172 a4 hu
   k497 a2 a3 p8 p9 p12 p13
  have k516:c 5 = 0 → c 39 = 1 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k512 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k189 a0 hu
   let p2:=fun hu=>k172 a3 hu
   let p3:=nn (fun hu=>k491 p0 hu p1 p2)
   let p4:=fun hu=>k219 a0 hu
   let p5:=fun hu=>k298 a3 hu
   let p6:=nn (fun hu=>k506 p3 p4 hu p5)
   let p7:=fun hu=>k187 hu a1
   let p8:=fun hu=>k94 a1 hu
   let p9:=fun hu=>k496 hu p6 p7 p8
   let p10:=fun hu=>k205 p0 hu
   let p11:=fun hu=>k23 hu p0
   let p12:=fun hu=>k515 hu p9 p10 p11 a3 a4
   let p13:=nn (fun hu=>k6 hu a2 p12)
   let p14:=fun hu=>k333 p13 hu
   let p15:=fun hu=>k120 hu a4
   let p16:=nn (fun hu=>k52 p9 hu p15)
   let p17:=fun hu=>k344 p16 hu
   let p18:=fun hu=>k378 hu
   let p19:=nn (fun hu=>k60 hu p17 p18)
   let p20:=fun hu=>k156 hu p19
   let p21:=fun hu=>k508 hu a1 a2 a3 a4
   let p22:=fun hu=>k420 hu p20 p21
   let p23:=fun hu=>k246 p13 hu
   let p24:=nn (fun hu=>k37 p23 p21 hu)
   let p25:=fun hu=>k251 p24 hu
   let p26:=nn (fun hu=>k89 p22 hu p25)
   let p27:=fun hu=>k198 hu p26
   let p28:=nn (fun hu=>k74 p14 p27 hu)
   let p29:=fun hu=>k227 p28 hu
   let p30:=fun hu=>k210 a3 hu
   let p31:=fun hu=>k170 a4 hu
   let p32:=nn (fun hu=>k504 p14 p29 hu a2 p30 p31)
   let p33:=fun hu=>k280 p32 hu
   let p34:=fun hu=>k268 a3 hu
   let p35:=fun hu=>k494 hu a4
   let p36:=nn (fun hu=>k510 p24 hu a2 p35)
   let p37:=fun hu=>k262 hu p36
   let p38:=nn (fun hu=>k32 hu p34 p37)
   let p39:=fun hu=>k141 p38 hu
   let p40:=fun hu=>k185 p24 hu
   let p41:=nn (fun hu=>k102 p35 hu p40)
   let p42:=fun hu=>k286 hu p41
   let p43:=nn (fun hu=>k64 p39 p42 hu)
   let p44:=fun hu=>k196 p43 hu
   k103 p33 p30 p44
  have k517:c 5 = 1 → c 47 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 a0 hu
   let p1:=fun hu=>k369 hu
   let p2:=nn (fun hu=>k36 hu p0 p1)
   let p3:=fun hu=>k178 p2 hu
   let p4:=fun hu=>k313 a0 hu
   let p5:=nn (fun hu=>k106 a1 p4 hu)
   let p6:=fun hu=>k149 hu p5
   k68 p3 a2 p6
  have k518:c 36 = 0 → c 39 = 1 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k508 hu a1 a2 a3 a4
   let p1:=fun hu=>k200 hu a0
   let p2:=fun hu=>k182 hu a4
   let p3:=nn (fun hu=>k41 p1 hu p2)
   let p4:=fun hu=>k241 p3 hu
   let p5:=fun hu=>k280 a0 hu
   let p6:=fun hu=>k210 a3 hu
   let p7:=nn (fun hu=>k103 p5 p6 hu)
   let p8:=fun hu=>k196 hu p7
   let p9:=nn (fun hu=>k64 hu p4 p8)
   let p10:=fun hu=>k141 hu p9
   let p11:=fun hu=>k268 a3 hu
   let p12:=nn (fun hu=>k32 p10 p11 hu)
   let p13:=fun hu=>k262 p12 hu
   let p14:=fun hu=>k479 a0 p6 hu p2
   let p15:=fun hu=>k510 hu p13 a2 p14
   let p16:=nn (fun hu=>k37 hu p0 p15)
   let p17:=fun hu=>k159 p16 hu
   let p18:=fun hu=>k249 p16 hu
   let p19:=fun hu=>k165 hu a0
   let p20:=fun hu=>k246 hu p16
   let p21:=nn (fun hu=>k6 p20 a2 hu)
   let p22:=fun hu=>k335 p21 hu
   let p23:=nn (fun hu=>k74 p19 hu p22)
   let p24:=fun hu=>k198 p23 hu
   let p25:=fun hu=>k208 hu p7
   let p26:=fun hu=>k381 hu p19 p24 p25
   let p27:=fun hu=>k428 hu p18 p26
   let p28:=fun hu=>k172 a3 hu
   let p29:=nn (fun hu=>k497 p27 hu p25 p19 p24 p28)
   let p30:=fun hu=>k302 p29 hu
   let p31:=fun hu=>k516 hu a1 a2 a3 a4
   let p32:=fun hu=>k291 p29 hu
   let p33:=fun hu=>k517 hu p32 p26
   let p34:=nn (fun hu=>k14 p31 p33 hu)
   let p35:=fun hu=>k191 p34 hu
   let p36:=nn (fun hu=>k57 p30 hu p35)
   let p37:=fun hu=>k346 p36 hu
   let p38:=fun hu=>k23 p29 hu
   let p39:=fun hu=>k387 hu p28 p30 p38
   let p40:=nn (fun hu=>k99 hu p37 p39)
   let p41:=fun hu=>k351 hu p40
   let p42:=fun hu=>k298 a3 hu
   let p43:=nn (fun hu=>k18 p41 p42 hu)
   let p44:=fun hu=>k266 p43 hu
   let p45:=nn (fun hu=>k503 a0 p44 hu p24 a1 a3 p2)
   let p46:=fun hu=>k329 p45 hu
   let p47:=nn (fun hu=>k50 p17 hu p46)
   let p48:=nn (fun hu=>k500 p34 p39 p30 hu p44 a1)
   let p49:=fun hu=>k354 p48 hu
   let p50:=fun hu=>k378 hu
   let p51:=nn (fun hu=>k60 p49 hu p50)
   k157 p47 p51
  have k519:c 22 = 0 → c 5 = 2 → c 39 = 1 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k187 hu a2
   let p1:=fun hu=>k94 a2 hu
   let p2:=fun hu=>k496 a0 hu p0 p1
   let p3:=nn (fun hu=>k505 a1 a0 hu p2 p0 a3 a4 a5)
   k518 p3 a2 a3 a4 a5
  have k520:c 22 = 0 → c 39 = 1 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k516 hu a1 a2 a3 a4
   let p1:=fun hu=>k519 a0 hu a1 a2 a3 a4
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k187 hu a1
   let p4:=fun hu=>k115 a0 hu
   let p5:=fun hu=>k94 a1 hu
   let p6:=fun hu=>k464 hu p3 p4 p5
   k461 p2 p6 a0
  have k521:c 39 = 1 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k518 hu a0 a1 a2 a3
   let p1:=fun hu=>k520 hu a0 a1 a2 a3
   let p2:=fun hu=>k210 a2 hu
   let p3:=nn (fun hu=>k513 hu p0 p1 p2 a3)
   let p4:=fun hu=>k268 a2 hu
   let p5:=fun hu=>k494 hu a3
   let p6:=nn (fun hu=>k514 p3 hu p4 p5)
   let p7:=fun hu=>k290 hu p6
   let p8:=nn (fun hu=>k6 hu a1 p7)
   let p9:=fun hu=>k333 p8 hu
   let p10:=fun hu=>k508 hu a0 a1 a2 a3
   let p11:=fun hu=>k120 hu a3
   let p12:=nn (fun hu=>k52 p1 hu p11)
   let p13:=fun hu=>k344 p12 hu
   let p14:=fun hu=>k378 hu
   let p15:=nn (fun hu=>k60 hu p13 p14)
   let p16:=fun hu=>k156 hu p15
   let p17:=fun hu=>k420 hu p16 p10
   let p18:=fun hu=>k392 hu p10 p17 p7
   let p19:=nn (fun hu=>k74 p9 p18 hu)
   let p20:=fun hu=>k170 a3 hu
   let p21:=nn (fun hu=>k504 p9 hu p0 a1 p2 p20)
   k227 p19 p21
  have k522:c 47 = 0 → c 30 ≠ 1 → c 38 ≠ 1 → c 21 ≠ 1 → c 14 ≠ 0 → c 1 ≠ 2 → c 37 ≠ 2 → c 33 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k291 hu a0
   let p1:=fun hu=>k107 a0 hu
   k477 p0 a6 a1 a7 a2 a5 p1 a8 a3 a4
  have k523:c 1 ≠ 2 → c 5 ≠ 0 → c 50 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 0 → c 0 = 2 → c 14 ≠ 2 → c 1 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k6 hu a7 a0)
   let p1:=fun hu=>k246 p0 hu
   let p2:=nn (fun hu=>k37 p1 hu a6)
   let p3:=fun hu=>k250 p2 hu
   let p4:=fun hu=>k381 hu a4 p3 a3
   let p5:=fun hu=>k160 p2 hu
   let p6:=fun hu=>k522 hu p4 p3 p5 p1 a0 a3 a4 a8
   let p7:=fun hu=>k517 hu p6 p4
   let p8:=nn (fun hu=>k14 a1 p7 hu)
   let p9:=fun hu=>k358 p8 hu
   let p10:=nn (fun hu=>k112 hu a2 p9)
   let p11:=fun hu=>k306 hu p10
   let p12:=fun hu=>k140 a5 hu
   let p13:=nn (fun hu=>k59 p11 hu p12)
   let p14:=fun hu=>k325 hu p13
   let p15:=fun hu=>k322 p8 hu
   let p16:=nn (fun hu=>k48 hu p14 p15)
   let p17:=fun hu=>k228 hu p16
   let p18:=fun hu=>k245 a5 hu
   let p19:=nn (fun hu=>k25 p17 hu p18)
   let p20:=fun hu=>k314 p8 hu
   let p21:=nn (fun hu=>k477 hu a3 p4 a4 p3 a0 p20 a8 p5 p1)
   let p22:=fun hu=>k302 p21 hu
   let p23:=fun hu=>k191 p8 hu
   let p24:=nn (fun hu=>k57 p22 hu p23)
   let p25:=fun hu=>k346 p24 hu
   let p26:=fun hu=>k23 p21 hu
   let p27:=fun hu=>k387 hu a8 p22 p26
   let p28:=nn (fun hu=>k99 hu p25 p27)
   let p29:=fun hu=>k252 hu p28
   let p30:=fun hu=>k221 p8 hu
   let p31:=nn (fun hu=>k69 p29 hu p30)
   k278 p19 p31
  have k524:c 7 = 0 → c 43 ≠ 2 → c 30 ≠ 1 → c 5 ≠ 0 → c 50 ≠ 1 → c 0 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=fun hu=>k517 hu p0 a2
   let p2:=nn (fun hu=>k14 a3 p1 hu)
   let p3:=fun hu=>k358 p2 hu
   let p4:=nn (fun hu=>k112 hu a4 p3)
   let p5:=fun hu=>k306 hu p4
   let p6:=fun hu=>k140 a5 hu
   let p7:=nn (fun hu=>k59 p5 hu p6)
   let p8:=fun hu=>k325 hu p7
   let p9:=fun hu=>k322 p2 hu
   let p10:=nn (fun hu=>k48 hu p8 p9)
   let p11:=fun hu=>k228 hu p10
   let p12:=fun hu=>k302 a0 hu
   let p13:=fun hu=>k191 p2 hu
   let p14:=nn (fun hu=>k57 p12 hu p13)
   let p15:=fun hu=>k346 p14 hu
   let p16:=nn (fun hu=>k99 hu p15 a1)
   let p17:=fun hu=>k252 hu p16
   let p18:=fun hu=>k221 p2 hu
   let p19:=nn (fun hu=>k69 p17 hu p18)
   let p20:=fun hu=>k278 hu p19
   let p21:=fun hu=>k245 a5 hu
   k25 p11 p20 p21
  have k525:c 5 ≠ 0 → c 50 ≠ 1 → c 23 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 0 → c 0 = 2 → c 14 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k523 hu a0 a1 a3 a4 a5 a6 a7 a2)
   let p1:=fun hu=>k335 p0 hu
   let p2:=nn (fun hu=>k74 a4 hu p1)
   let p3:=fun hu=>k198 p2 hu
   let p4:=fun hu=>k381 hu a4 p3 a3
   let p5:=fun hu=>k226 p2 hu
   let p6:=nn (fun hu=>k85 hu p5 a3)
   let p7:=fun hu=>k294 hu p6
   let p8:=nn (fun hu=>k54 p7 a2 hu)
   let p9:=fun hu=>k272 p8 hu
   let p10:=fun hu=>k524 hu p9 p4 a0 a1 a5
   let p11:=nn (fun hu=>k409 p6 a2 hu p10)
   let p12:=fun hu=>k137 p11 hu
   let p13:=nn (fun hu=>k68 hu p4 p12)
   let p14:=fun hu=>k147 p13 hu
   let p15:=fun hu=>k517 hu p14 p4
   let p16:=nn (fun hu=>k14 a0 p15 hu)
   let p17:=fun hu=>k257 hu p8
   let p18:=nn (fun hu=>k22 p10 hu p17)
   let p19:=fun hu=>k292 p18 hu
   let p20:=nn (fun hu=>k106 p14 p19 hu)
   k314 p16 p20
  have k526:c 22 ≠ 0 → c 0 = 2 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k120 hu a4
   let p1:=nn (fun hu=>k52 a0 hu p0)
   let p2:=fun hu=>k116 p1 hu
   let p3:=fun hu=>k383 hu a0 p2
   let p4:=fun hu=>k521 hu a2 a3 a4
   let p5:=fun hu=>k188 a1 hu
   let p6:=nn (fun hu=>k91 hu p4 p5)
   let p7:=fun hu=>k340 p6 hu
   let p8:=nn (fun hu=>k98 p7 p2 hu)
   let p9:=fun hu=>k152 hu p8
   let p10:=nn (fun hu=>k30 p3 hu p9)
   let p11:=fun hu=>k232 hu p10
   let p12:=fun hu=>k368 hu
   let p13:=nn (fun hu=>k10 hu p11 p12)
   let p14:=fun hu=>k133 p13 hu
   let p15:=fun hu=>k238 p10 hu
   let p16:=fun hu=>k172 a3 hu
   let p17:=fun hu=>k126 a1 hu
   let p18:=fun hu=>k4 hu a1
   let p19:=fun hu=>k268 a3 hu
   let p20:=fun hu=>k490 hu p17 p18 p4 p19
   let p21:=fun hu=>k494 hu a4
   let p22:=fun hu=>k514 hu p20 p19 p21
   let p23:=fun hu=>k210 a3 hu
   let p24:=nn (fun hu=>k513 p22 hu a0 p23 a4)
   let p25:=fun hu=>k280 p24 hu
   let p26:=nn (fun hu=>k103 p25 p23 hu)
   let p27:=fun hu=>k208 hu p26
   let p28:=fun hu=>k165 hu p24
   let p29:=fun hu=>k510 hu p20 a2 p21
   k525 p14 p15 p16 p27 p28 a1 p29 a2
  have k527:c 18 = 2 → c 21 ≠ 1 → c 14 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 a0 hu
   let p1:=nn (fun hu=>k50 hu a1 p0)
   let p2:=fun hu=>k159 hu p1
   let p3:=fun hu=>k123 a0 hu
   let p4:=nn (fun hu=>k102 a3 hu p3)
   let p5:=fun hu=>k184 hu p4
   k37 p2 p5 a2
  have k528:c 0 = 2 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=nn (fun hu=>k526 hu a0 a1 a2 a3)
   let p2:=fun hu=>k461 hu p0 p1
   let p3:=fun hu=>k215 hu p1
   let p4:=fun hu=>k343 p1 hu
   let p5:=fun hu=>k378 hu
   let p6:=nn (fun hu=>k60 p4 hu p5)
   let p7:=fun hu=>k157 hu p6
   let p8:=fun hu=>k126 a0 hu
   let p9:=fun hu=>k4 hu a0
   let p10:=fun hu=>k521 hu a1 a2 a3
   let p11:=fun hu=>k268 a2 hu
   let p12:=fun hu=>k490 hu p8 p9 p10 p11
   let p13:=fun hu=>k494 hu a3
   let p14:=fun hu=>k510 hu p12 a1 p13
   let p15:=fun hu=>k527 hu p7 p14 p13
   let p16:=nn (fun hu=>k46 p3 hu p15)
   let p17:=fun hu=>k154 hu p16
   let p18:=fun hu=>k182 hu a3
   let p19:=nn (fun hu=>k41 hu p17 p18)
   let p20:=fun hu=>k200 p19 hu
   let p21:=fun hu=>k245 a0 hu
   let p22:=fun hu=>k5 hu a0
   let p23:=fun hu=>k505 hu p1 p20 p21 p22 a1 a2 a3
   let p24:=nn (fun hu=>k14 hu p2 p23)
   let p25:=fun hu=>k219 p24 hu
   let p26:=fun hu=>k298 a2 hu
   let p27:=fun hu=>k506 hu p25 p21 p26
   let p28:=fun hu=>k189 p24 hu
   let p29:=fun hu=>k172 a2 hu
   let p30:=fun hu=>k491 hu p27 p28 p29
   let p31:=fun hu=>k507 hu p30 p24 p29
   let p32:=fun hu=>k509 hu p30 p24 p29
   let p33:=fun hu=>k210 a2 hu
   let p34:=fun hu=>k170 a3 hu
   k504 p31 p32 p20 a1 p33 p34
  have k529:c 37 = 2 → c 22 = 0 → c 6 = 2 → c 23 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k353 a2 hu
   let p1:=fun hu=>k266 a2 hu
   let p2:=fun hu=>k470 hu p1 a1 a4
   let p3:=fun hu=>k296 hu a0
   let p4:=nn (fun hu=>k54 hu a3 p3)
   let p5:=fun hu=>k270 p4 hu
   let p6:=nn (fun hu=>k99 p5 hu p0)
   let p7:=fun hu=>k346 hu p6
   let p8:=fun hu=>k471 hu p1 p7 p0 a1 a4
   let p9:=nn (fun hu=>k14 hu p2 p8)
   let p10:=fun hu=>k189 p9 hu
   let p11:=fun hu=>k491 hu p0 p10 a3
   k509 a0 p11 p9 a3
  have k530:c 5 = 0 → c 33 = 0 → c 43 ≠ 2 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=fun hu=>k491 hu a2 p0 a3
   k507 a1 p1 a0 a3
  have k531:c 22 = 0 → c 18 ≠ 2 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k521 hu a2 a3 a4
   let p1:=fun hu=>k332 hu a4
   let p2:=nn (fun hu=>k91 hu p0 p1)
   let p3:=fun hu=>k528 hu a2 a3 a4
   let p4:=fun hu=>k268 a3 hu
   let p5:=fun hu=>k170 a4 hu
   let p6:=nn (fun hu=>k493 p2 p3 hu a2 p4 p5)
   let p7:=fun hu=>k274 hu p6
   let p8:=fun hu=>k298 a3 hu
   let p9:=nn (fun hu=>k18 p7 p8 hu)
   let p10:=fun hu=>k172 a3 hu
   let p11:=fun hu=>k529 hu a0 p9 p10 p1
   let p12:=fun hu=>k215 hu a0
   let p13:=nn (fun hu=>k46 p12 hu a1)
   let p14:=fun hu=>k154 hu p13
   let p15:=fun hu=>k182 hu a4
   let p16:=nn (fun hu=>k41 hu p14 p15)
   let p17:=fun hu=>k200 p16 hu
   let p18:=fun hu=>k210 a3 hu
   let p19:=nn (fun hu=>k504 hu p11 p17 a2 p18 p5)
   let p20:=fun hu=>k353 p9 hu
   let p21:=fun hu=>k530 hu p19 p20 p10
   let p22:=fun hu=>k266 p9 hu
   let p23:=fun hu=>k470 hu p22 a0 p1
   let p24:=nn (fun hu=>k14 p21 p23 hu)
   let p25:=nn (fun hu=>k471 p24 p22 hu p20 a0 p1)
   let p26:=fun hu=>k303 hu p25
   let p27:=fun hu=>k58 hu p25
   let p28:=fun hu=>k491 hu p20 p27 p10
   let p29:=nn (fun hu=>k22 hu p26 p28)
   let p30:=fun hu=>k225 p19 hu
   let p31:=nn (fun hu=>k434 p29 p10 p30 hu)
   let p32:=fun hu=>k197 p19 hu
   let p33:=fun hu=>k291 p29 hu
   let p34:=fun hu=>k314 p24 hu
   let p35:=nn (fun hu=>k106 p33 hu p34)
   let p36:=fun hu=>k148 hu p35
   k428 p31 p32 p36
  have k532:c 38 = 1 → c 33 ≠ 0 → c 14 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k250 hu a0
   let p1:=nn (fun hu=>k37 hu p0 a2)
   let p2:=fun hu=>k246 hu p1
   let p3:=fun hu=>k198 hu a0
   let p4:=nn (fun hu=>k74 a1 p3 hu)
   let p5:=fun hu=>k335 hu p4
   k6 p2 a3 p5
  have k533:c 22 ≠ 0 → c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 hu a3
   let p1:=nn (fun hu=>k52 a0 hu p0)
   let p2:=fun hu=>k116 p1 hu
   let p3:=fun hu=>k383 hu a0 p2
   let p4:=fun hu=>k521 hu a1 a2 a3
   let p5:=fun hu=>k332 hu a3
   let p6:=nn (fun hu=>k91 hu p4 p5)
   let p7:=fun hu=>k340 p6 hu
   let p8:=nn (fun hu=>k98 p7 p2 hu)
   let p9:=fun hu=>k152 hu p8
   let p10:=nn (fun hu=>k30 p3 hu p9)
   let p11:=fun hu=>k232 hu p10
   let p12:=fun hu=>k368 hu
   let p13:=nn (fun hu=>k10 hu p11 p12)
   let p14:=fun hu=>k133 p13 hu
   let p15:=fun hu=>k186 hu p6
   let p16:=fun hu=>k528 hu a1 a2 a3
   let p17:=nn (fun hu=>k2 p15 hu p16)
   let p18:=fun hu=>k139 p17 hu
   let p19:=fun hu=>k146 hu p8
   let p20:=nn (fun hu=>k59 hu p18 p19)
   let p21:=fun hu=>k306 p20 hu
   let p22:=fun hu=>k238 p10 hu
   let p23:=nn (fun hu=>k112 p21 p22 hu)
   let p24:=fun hu=>k358 hu p23
   let p25:=nn (fun hu=>k14 p14 hu p24)
   let p26:=fun hu=>k315 hu p6
   let p27:=fun hu=>k268 a2 hu
   let p28:=fun hu=>k170 a3 hu
   let p29:=fun hu=>k489 hu p26 a1 p27 p28
   let p30:=fun hu=>k490 hu p29 p15 p4 p27
   let p31:=fun hu=>k494 hu a3
   let p32:=fun hu=>k514 hu p30 p27 p31
   let p33:=fun hu=>k210 a2 hu
   let p34:=nn (fun hu=>k513 p32 hu a0 p33 a3)
   let p35:=fun hu=>k165 hu p34
   let p36:=fun hu=>k510 hu p30 a1 p31
   let p37:=fun hu=>k532 hu p35 p36 a1
   let p38:=fun hu=>k280 p34 hu
   let p39:=nn (fun hu=>k103 p38 p33 hu)
   let p40:=fun hu=>k208 hu p39
   let p41:=fun hu=>k381 hu p35 p37 p40
   let p42:=nn (fun hu=>k517 p25 hu p41)
   let p43:=fun hu=>k291 hu p42
   let p44:=fun hu=>k172 a2 hu
   let p45:=nn (fun hu=>k497 hu p43 p40 p35 p37 p44)
   let p46:=fun hu=>k147 hu p42
   let p47:=nn (fun hu=>k68 p46 p41 hu)
   k137 p45 p47
  have k534:c 1 ≠ 1 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k533 hu a0 a1 a2)
   let p1:=nn (fun hu=>k531 p0 hu a0 a1 a2)
   let p2:=fun hu=>k343 p0 hu
   let p3:=fun hu=>k378 hu
   let p4:=nn (fun hu=>k60 p2 hu p3)
   let p5:=fun hu=>k157 hu p4
   let p6:=fun hu=>k521 hu a0 a1 a2
   let p7:=fun hu=>k332 hu a2
   let p8:=nn (fun hu=>k91 hu p6 p7)
   let p9:=fun hu=>k315 hu p8
   let p10:=fun hu=>k268 a1 hu
   let p11:=fun hu=>k170 a2 hu
   let p12:=fun hu=>k489 hu p9 a0 p10 p11
   let p13:=fun hu=>k186 hu p8
   let p14:=fun hu=>k490 hu p12 p13 p6 p10
   let p15:=fun hu=>k494 hu a2
   let p16:=fun hu=>k510 hu p14 a0 p15
   k527 p1 p5 p16 p15
  have k535:c 6 = 2 → c 5 = 2 → c 7 ≠ 0 → c 22 = 0 → c 23 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=fun hu=>k353 a0 hu
   let p2:=nn (fun hu=>k471 a1 p0 hu p1 a3 a5)
   let p3:=fun hu=>k303 hu p2
   let p4:=fun hu=>k58 hu p2
   let p5:=fun hu=>k491 hu p1 p4 a4
   k22 a2 p3 p5
  have k536:c 5 = 2 → c 7 ≠ 0 → c 35 ≠ 2 → c 22 = 0 → c 4 = 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k298 a4 hu
   let p1:=fun hu=>k172 a4 hu
   let p2:=fun hu=>k535 hu a0 a1 a3 p1 a5
   let p3:=nn (fun hu=>k18 hu p0 p2)
   let p4:=fun hu=>k264 p3 hu
   let p5:=nn (fun hu=>k475 hu p4 a0 a3 a5)
   let p6:=fun hu=>k274 p3 hu
   let p7:=nn (fun hu=>k77 p6 hu a2)
   k125 p5 p7
  have k537:c 5 = 1 → c 35 ≠ 2 → c 22 = 0 → c 6 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k470 a0 hu a2 a4)
   let p1:=fun hu=>k266 hu p0
   let p2:=nn (fun hu=>k18 hu a3 p1)
   let p3:=nn (fun hu=>k461 a0 hu a2)
   let p4:=fun hu=>k115 a2 hu
   let p5:=nn (fun hu=>k464 p3 hu p4 a4)
   let p6:=fun hu=>k125 p5 hu
   let p7:=nn (fun hu=>k77 hu p6 a1)
   k274 p2 p7
  have k538:c 17 ≠ 2 → c 35 ≠ 2 → c 22 = 0 → c 38 ≠ 0 → c 36 ≠ 0 → c 4 = 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k298 a5 hu
   let p1:=fun hu=>k172 a5 hu
   let p2:=fun hu=>k210 a5 hu
   let p3:=fun hu=>k492 hu a0 a3 a4 p2
   let p4:=fun hu=>k434 hu p1 p3 a0
   let p5:=fun hu=>k537 hu a1 a2 p0 a6
   let p6:=fun hu=>k536 hu p4 a1 a2 a5 a6
   let p7:=nn (fun hu=>k14 hu p5 p6)
   let p8:=fun hu=>k472 p7 hu a0
   let p9:=nn (fun hu=>k22 p4 p8 hu)
   let p10:=fun hu=>k189 p7 hu
   let p11:=nn (fun hu=>k491 p9 hu p10 p1)
   let p12:=fun hu=>k219 p7 hu
   let p13:=nn (fun hu=>k506 p11 p12 hu p0)
   let p14:=fun hu=>k266 hu p13
   let p15:=nn (fun hu=>k18 hu p0 p14)
   let p16:=fun hu=>k274 p15 hu
   let p17:=nn (fun hu=>k496 a2 p13 hu a6)
   let p18:=fun hu=>k125 p17 hu
   k77 p16 p18 a1
  have k539:c 22 = 0 → c 14 ≠ 2 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k215 hu a0
   let p1:=fun hu=>k343 a0 hu
   let p2:=fun hu=>k378 hu
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=fun hu=>k494 hu a3
   let p6:=fun hu=>k527 hu p4 a1 p5
   let p7:=nn (fun hu=>k46 p0 hu p6)
   let p8:=nn (fun hu=>k534 hu a2 a3)
   let p9:=fun hu=>k247 p8 hu
   let p10:=nn (fun hu=>k37 hu p9 a1)
   let p11:=fun hu=>k159 p10 hu
   let p12:=fun hu=>k7 p8 hu
   let p13:=nn (fun hu=>k422 p7 p11 hu p9 p12)
   let p14:=fun hu=>k63 p13 hu
   let p15:=fun hu=>k349 p8 hu
   let p16:=fun hu=>k170 a3 hu
   let p17:=nn (fun hu=>k108 hu p15 p16)
   let p18:=fun hu=>k130 hu p17
   let p19:=fun hu=>k268 a2 hu
   let p20:=fun hu=>k436 hu p14 p18 p19
   let p21:=fun hu=>k249 p10 hu
   let p22:=fun hu=>k336 hu p17
   let p23:=fun hu=>k332 hu a3
   let p24:=nn (fun hu=>k538 hu p20 a0 p21 p22 a2 p23)
   let p25:=nn (fun hu=>k428 p24 p21 hu)
   let p26:=fun hu=>k179 hu p25
   let p27:=fun hu=>k369 hu
   let p28:=nn (fun hu=>k36 hu p26 p27)
   let p29:=fun hu=>k359 hu p28
   let p30:=fun hu=>k298 a2 hu
   let p31:=fun hu=>k537 hu p20 a0 p30 p23
   let p32:=nn (fun hu=>k14 p29 p31 hu)
   let p33:=nn (fun hu=>k536 p32 hu p20 a0 a2 p23)
   let p34:=fun hu=>k148 p25 hu
   let p35:=fun hu=>k314 p32 hu
   let p36:=nn (fun hu=>k106 hu p34 p35)
   k291 p33 p36
  have k540:c 22 ≠ 0 → c 4 = 1 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k120 hu a2
   let p1:=nn (fun hu=>k52 a0 hu p0)
   let p2:=fun hu=>k116 p1 hu
   let p3:=fun hu=>k383 hu a0 p2
   let p4:=nn (fun hu=>k534 hu a1 a2)
   let p5:=fun hu=>k349 p4 hu
   let p6:=fun hu=>k170 a2 hu
   let p7:=nn (fun hu=>k108 hu p5 p6)
   let p8:=fun hu=>k130 hu p7
   let p9:=fun hu=>k336 hu p7
   let p10:=fun hu=>k210 a1 hu
   let p11:=nn (fun hu=>k513 hu p9 a0 p10 a2)
   let p12:=fun hu=>k268 a1 hu
   let p13:=fun hu=>k494 hu a2
   let p14:=nn (fun hu=>k514 p11 hu p12 p13)
   let p15:=fun hu=>k311 hu p14
   let p16:=nn (fun hu=>k8 p8 hu p15)
   let p17:=fun hu=>k316 p16 hu
   let p18:=fun hu=>k332 hu a2
   let p19:=nn (fun hu=>k91 hu p17 p18)
   let p20:=fun hu=>k340 p19 hu
   let p21:=nn (fun hu=>k98 p20 p2 hu)
   let p22:=fun hu=>k152 hu p21
   let p23:=nn (fun hu=>k30 p3 hu p22)
   let p24:=fun hu=>k232 hu p23
   let p25:=fun hu=>k368 hu
   let p26:=nn (fun hu=>k10 hu p24 p25)
   let p27:=fun hu=>k238 p23 hu
   let p28:=fun hu=>k146 hu p21
   let p29:=fun hu=>k186 hu p19
   let p30:=fun hu=>k163 p16 hu
   let p31:=fun hu=>k143 hu p11
   let p32:=nn (fun hu=>k441 a1 hu p27 p28 p29 p30 p31)
   k133 p26 p32
  have k541:c 4 = 1 → c 40 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k534 hu a0 a1)
   let p2:=fun hu=>k349 p1 hu
   let p3:=fun hu=>k170 a1 hu
   let p4:=nn (fun hu=>k108 hu p2 p3)
   let p5:=fun hu=>k336 hu p4
   let p6:=fun hu=>k247 p1 hu
   let p7:=nn (fun hu=>k540 hu a0 a1)
   let p8:=fun hu=>k343 p7 hu
   let p9:=fun hu=>k378 hu
   let p10:=nn (fun hu=>k60 p8 hu p9)
   let p11:=fun hu=>k157 hu p10
   let p12:=nn (fun hu=>k539 p7 hu a0 a1)
   let p13:=fun hu=>k38 hu p12
   let p14:=nn (fun hu=>k488 p6 hu p11 p13)
   let p15:=fun hu=>k197 hu p14
   let p16:=fun hu=>k334 p1 hu
   let p17:=nn (fun hu=>k74 p15 p16 hu)
   let p18:=fun hu=>k167 p17 hu
   let p19:=nn (fun hu=>k81 p5 hu p18)
   let p20:=fun hu=>k201 hu p19
   let p21:=fun hu=>k182 hu a1
   let p22:=nn (fun hu=>k41 hu p20 p21)
   let p23:=fun hu=>k240 p22 hu
   let p24:=fun hu=>k494 hu a1
   let p25:=fun hu=>k185 p12 hu
   let p26:=nn (fun hu=>k102 p24 hu p25)
   let p27:=fun hu=>k286 hu p26
   let p28:=nn (fun hu=>k64 p23 p27 hu)
   let p29:=fun hu=>k143 hu p28
   let p30:=nn (fun hu=>k32 hu p0 p29)
   let p31:=fun hu=>k127 p30 hu
   let p32:=fun hu=>k130 hu p4
   let p33:=nn (fun hu=>k514 p28 hu p0 p24)
   let p34:=fun hu=>k311 hu p33
   let p35:=nn (fun hu=>k8 p32 hu p34)
   let p36:=fun hu=>k163 p35 hu
   let p37:=nn (fun hu=>k77 p31 p36 hu)
   let p38:=fun hu=>k298 a0 hu
   let p39:=fun hu=>k172 a0 hu
   let p40:=fun hu=>k227 p17 hu
   let p41:=fun hu=>k276 hu p37
   let p42:=nn (fun hu=>k18 hu p38 p41)
   let p43:=fun hu=>k351 p42 hu
   let p44:=fun hu=>k264 p42 hu
   let p45:=fun hu=>k316 p35 hu
   let p46:=fun hu=>k332 hu a1
   let p47:=nn (fun hu=>k91 hu p45 p46)
   let p48:=fun hu=>k186 hu p47
   let p49:=fun hu=>k126 hu p37
   let p50:=nn (fun hu=>k2 p48 hu p49)
   let p51:=fun hu=>k244 p50 hu
   let p52:=nn (fun hu=>k25 p44 p51 hu)
   let p53:=fun hu=>k279 p52 hu
   let p54:=fun hu=>k90 p14 hu
   let p55:=nn (fun hu=>k498 hu p40 p15 p43 p53 p54 p39)
   let p56:=fun hu=>k302 p55 hu
   let p57:=fun hu=>k210 a0 hu
   let p58:=fun hu=>k196 p28 hu
   let p59:=nn (fun hu=>k103 hu p57 p58)
   let p60:=fun hu=>k206 hu p59
   let p61:=nn (fun hu=>k85 p60 hu p40)
   let p62:=nn (fun hu=>k410 p61 hu p15 p54)
   let p63:=fun hu=>k205 hu p62
   let p64:=fun hu=>k387 hu p39 p56 p63
   let p65:=nn (fun hu=>k404 p37 p38 p64 hu p48)
   let p66:=fun hu=>k219 hu p65
   let p67:=fun hu=>k161 p12 hu
   let p68:=nn (fun hu=>k50 hu p11 p67)
   let p69:=fun hu=>k192 hu p68
   let p70:=fun hu=>k371 hu
   let p71:=nn (fun hu=>k40 p69 hu p70)
   let p72:=fun hu=>k301 p71 hu
   let p73:=fun hu=>k7 p1 hu
   let p74:=fun hu=>k522 hu p72 p54 p11 p13 p73 p40 p15 p39
   let p75:=fun hu=>k517 hu p74 p72
   let p76:=nn (fun hu=>k14 p66 p75 hu)
   let p77:=nn (fun hu=>k99 p43 hu p64)
   let p78:=fun hu=>k346 hu p77
   let p79:=nn (fun hu=>k57 p56 p78 hu)
   k191 p76 p79
  have k542:c 2 ≠ 0 → c 23 ≠ 2 → c 46 ≠ 2 → c 35 ≠ 0 → c 12 ≠ 1 → c 30 ≠ 1 → c 33 ≠ 0 → c 38 ≠ 1 → c 14 ≠ 0 → c 2 ≠ 2 → c 1 ≠ 2 → c 5 ≠ 0 → c 21 ≠ 1 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=nn (fun hu=>k8 a0 hu a9)
   let p1:=fun hu=>k163 p0 hu
   let p2:=nn (fun hu=>k77 a3 p1 hu)
   let p3:=nn (fun hu=>k489 p2 a0 hu a4 a13)
   let p4:=fun hu=>k334 p3 hu
   let p5:=nn (fun hu=>k74 a6 p4 hu)
   let p6:=fun hu=>k227 p5 hu
   let p7:=fun hu=>k131 p0 hu
   let p8:=nn (fun hu=>k108 hu p7 a13)
   let p9:=fun hu=>k336 hu p8
   let p10:=fun hu=>k444 hu p6 p9 p4
   let p11:=nn (fun hu=>k103 hu p10 a2)
   let p12:=fun hu=>k206 hu p11
   let p13:=nn (fun hu=>k85 p12 hu p6)
   let p14:=fun hu=>k295 hu p13
   let p15:=fun hu=>k522 hu a5 a7 a12 a8 a10 p6 a6 p14
   let p16:=fun hu=>k517 hu p15 a5
   let p17:=nn (fun hu=>k14 a11 p16 hu)
   let p18:=nn (fun hu=>k54 hu p14 a1)
   let p19:=fun hu=>k255 hu p18
   let p20:=fun hu=>k270 p18 hu
   let p21:=nn (fun hu=>k498 p19 p6 a6 p20 hu a7 p14)
   k221 p17 p21
  have k543:c 12 ≠ 1 → c 28 = 2 → c 5 ≠ 0 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k262 hu a1
   let p1:=nn (fun hu=>k32 hu a0 p0)
   let p2:=fun hu=>k267 hu p1
   let p3:=fun hu=>k541 hu a4
   let p4:=nn (fun hu=>k11 p2 p3 hu)
   let p5:=fun hu=>k173 p4 hu
   let p6:=fun hu=>k141 p1 hu
   let p7:=fun hu=>k446 hu p3 p0 p6
   let p8:=fun hu=>k127 p1 hu
   let p9:=fun hu=>k343 a3 hu
   let p10:=fun hu=>k378 hu
   let p11:=nn (fun hu=>k60 p9 hu p10)
   let p12:=fun hu=>k157 hu p11
   let p13:=fun hu=>k215 hu a3
   let p14:=fun hu=>k494 hu a4
   let p15:=fun hu=>k214 a1 hu
   let p16:=nn (fun hu=>k102 p14 hu p15)
   let p17:=fun hu=>k122 hu p16
   let p18:=nn (fun hu=>k46 p13 p17 hu)
   let p19:=fun hu=>k329 p18 hu
   let p20:=nn (fun hu=>k50 hu p12 p19)
   let p21:=fun hu=>k192 hu p20
   let p22:=fun hu=>k371 hu
   let p23:=nn (fun hu=>k40 p21 hu p22)
   let p24:=fun hu=>k301 p23 hu
   let p25:=fun hu=>k184 hu p16
   let p26:=nn (fun hu=>k432 p20 hu p25)
   let p27:=fun hu=>k197 hu p26
   let p28:=fun hu=>k90 p26 hu
   let p29:=nn (fun hu=>k527 p18 p12 hu p14)
   let p30:=fun hu=>k38 hu p29
   let p31:=fun hu=>k311 hu a1
   let p32:=fun hu=>k290 hu a1
   let p33:=fun hu=>k170 a4 hu
   let p34:=nn (fun hu=>k542 hu p5 p7 p8 a0 p24 p27 p28 p30 p31 p32 a2 p12 p33)
   let p35:=fun hu=>k9 p34 hu
   let p36:=fun hu=>k395 hu p0 p3 p8
   let p37:=fun hu=>k332 hu a4
   let p38:=nn (fun hu=>k462 hu p35 p8 p36 p7 p3 a3 p37)
   let p39:=fun hu=>k130 p34 hu
   let p40:=nn (fun hu=>k108 p39 hu p33)
   k337 p38 p40
  have k544:c 2 = 0 → c 35 ≠ 1 → c 5 ≠ 0 → c 22 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k315 a0 hu
   let p1:=nn (fun hu=>k91 p0 hu a4)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k115 a3 hu
   let p4:=fun hu=>k464 hu p2 p3 a4
   let p5:=fun hu=>k461 hu p4 a3
   let p6:=fun hu=>k162 a0 hu
   let p7:=nn (fun hu=>k77 p6 a1 hu)
   let p8:=fun hu=>k126 hu p7
   let p9:=nn (fun hu=>k2 hu p2 p8)
   let p10:=fun hu=>k243 p9 hu
   let p11:=fun hu=>k463 p4 hu p10 p2 a3
   k14 a2 p5 p11
  have k545:c 28 = 2 → c 5 ≠ 0 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 a2 hu
   let p1:=fun hu=>k378 hu
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k215 hu a2
   let p5:=fun hu=>k494 hu a3
   let p6:=fun hu=>k214 a0 hu
   let p7:=nn (fun hu=>k102 p5 hu p6)
   let p8:=fun hu=>k122 hu p7
   let p9:=nn (fun hu=>k46 p4 p8 hu)
   let p10:=fun hu=>k329 p9 hu
   let p11:=nn (fun hu=>k50 hu p3 p10)
   let p12:=fun hu=>k192 hu p11
   let p13:=fun hu=>k371 hu
   let p14:=nn (fun hu=>k40 p12 hu p13)
   let p15:=fun hu=>k301 p14 hu
   let p16:=fun hu=>k184 hu p7
   let p17:=nn (fun hu=>k432 p11 hu p16)
   let p18:=fun hu=>k90 p17 hu
   let p19:=nn (fun hu=>k527 p9 p3 hu p5)
   let p20:=fun hu=>k38 hu p19
   let p21:=fun hu=>k290 hu a0
   let p22:=fun hu=>k197 hu p17
   let p23:=nn (fun hu=>k543 hu a0 a1 a2 a3)
   let p24:=fun hu=>k128 p23 hu
   let p25:=fun hu=>k332 hu a3
   let p26:=fun hu=>k544 hu p24 a1 a2 p25
   let p27:=fun hu=>k311 hu a0
   let p28:=nn (fun hu=>k8 p26 hu p27)
   let p29:=fun hu=>k131 p28 hu
   let p30:=fun hu=>k170 a3 hu
   let p31:=nn (fun hu=>k108 hu p29 p30)
   let p32:=fun hu=>k348 hu p31
   let p33:=nn (fun hu=>k6 p32 hu p21)
   let p34:=fun hu=>k334 p33 hu
   let p35:=nn (fun hu=>k74 p22 p34 hu)
   let p36:=fun hu=>k227 p35 hu
   let p37:=fun hu=>k336 hu p31
   let p38:=fun hu=>k444 hu p36 p37 p34
   let p39:=fun hu=>k541 hu a3
   let p40:=fun hu=>k262 hu a0
   let p41:=fun hu=>k167 p35 hu
   let p42:=nn (fun hu=>k81 p37 hu p41)
   let p43:=fun hu=>k201 hu p42
   let p44:=fun hu=>k182 hu a3
   let p45:=nn (fun hu=>k41 hu p43 p44)
   let p46:=fun hu=>k240 p45 hu
   let p47:=fun hu=>k446 hu p39 p40 p46
   let p48:=nn (fun hu=>k103 hu p38 p47)
   let p49:=fun hu=>k206 hu p48
   let p50:=nn (fun hu=>k85 p49 hu p36)
   let p51:=fun hu=>k295 hu p50
   let p52:=fun hu=>k522 hu p15 p18 p3 p20 p21 p36 p22 p51
   let p53:=fun hu=>k517 hu p52 p15
   let p54:=nn (fun hu=>k14 a1 p53 hu)
   let p55:=fun hu=>k209 hu p48
   let p56:=nn (fun hu=>k11 p55 p39 hu)
   let p57:=fun hu=>k173 p56 hu
   let p58:=nn (fun hu=>k54 hu p51 p57)
   let p59:=fun hu=>k255 hu p58
   let p60:=fun hu=>k270 p58 hu
   let p61:=nn (fun hu=>k498 p59 p36 p22 p60 hu p18 p51)
   k221 p54 p61
  have k546:c 14 ≠ 0 → c 33 ≠ 1 → c 14 ≠ 1 → c 1 ≠ 2 → c 30 ≠ 1 → c 36 ≠ 0 → c 47 ≠ 2 → c 12 ≠ 2 → c 21 ≠ 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k488 a2 hu a8 a0)
   let p1:=fun hu=>k197 hu p0
   let p2:=nn (fun hu=>k74 p1 a1 hu)
   let p3:=fun hu=>k227 p2 hu
   let p4:=fun hu=>k90 p0 hu
   let p5:=fun hu=>k444 hu p3 a5 a1
   let p6:=fun hu=>k541 hu a9
   let p7:=fun hu=>k167 p2 hu
   let p8:=nn (fun hu=>k81 a5 hu p7)
   let p9:=fun hu=>k201 hu p8
   let p10:=fun hu=>k182 hu a9
   let p11:=nn (fun hu=>k41 hu p9 p10)
   let p12:=fun hu=>k240 p11 hu
   let p13:=fun hu=>k446 hu p6 a7 p12
   let p14:=nn (fun hu=>k103 hu p5 p13)
   let p15:=fun hu=>k206 hu p14
   let p16:=nn (fun hu=>k85 p15 hu p3)
   let p17:=fun hu=>k295 hu p16
   let p18:=nn (fun hu=>k477 hu p3 a4 p1 p4 a3 a6 p17 a8 a0)
   let p19:=fun hu=>k209 hu p14
   let p20:=nn (fun hu=>k11 p19 p6 hu)
   let p21:=fun hu=>k173 p20 hu
   let p22:=nn (fun hu=>k54 hu p17 p21)
   k255 p18 p22
  have k547:c 18 = 1 → c 29 ≠ 1 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a0
   let p1:=fun hu=>k182 hu a2
   let p2:=nn (fun hu=>k41 hu p0 p1)
   let p3:=fun hu=>k240 p2 hu
   let p4:=fun hu=>k494 hu a2
   let p5:=fun hu=>k122 a0 hu
   let p6:=nn (fun hu=>k102 p4 p5 hu)
   let p7:=fun hu=>k287 hu p6
   k64 p3 a1 p7
  have k548:c 12 = 1 → c 5 ≠ 0 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k215 hu a2
   let p1:=fun hu=>k142 a0 hu
   let p2:=fun hu=>k547 hu p1 a3
   let p3:=nn (fun hu=>k46 p0 p2 hu)
   let p4:=fun hu=>k343 a2 hu
   let p5:=fun hu=>k378 hu
   let p6:=nn (fun hu=>k60 p4 hu p5)
   let p7:=fun hu=>k157 hu p6
   let p8:=fun hu=>k494 hu a3
   let p9:=nn (fun hu=>k527 p3 p7 hu p8)
   let p10:=fun hu=>k38 hu p9
   let p11:=fun hu=>k545 hu a1 a2 a3
   let p12:=nn (fun hu=>k510 p9 p11 hu p8)
   let p13:=fun hu=>k334 p12 hu
   let p14:=fun hu=>k39 hu p9
   let p15:=fun hu=>k248 hu p9
   let p16:=fun hu=>k329 p3 hu
   let p17:=nn (fun hu=>k50 hu p7 p16)
   let p18:=fun hu=>k192 hu p17
   let p19:=fun hu=>k371 hu
   let p20:=nn (fun hu=>k40 p18 hu p19)
   let p21:=fun hu=>k301 p20 hu
   let p22:=fun hu=>k349 p12 hu
   let p23:=fun hu=>k170 a3 hu
   let p24:=nn (fun hu=>k108 hu p22 p23)
   let p25:=fun hu=>k336 hu p24
   let p26:=fun hu=>k35 a0 hu
   let p27:=nn (fun hu=>k546 p10 p13 p14 p15 p21 p25 hu p26 p7 a3)
   let p28:=fun hu=>k107 hu p27
   let p29:=fun hu=>k517 hu p28 p21
   let p30:=fun hu=>k314 hu p27
   k14 a1 p29 p30
  have k549:c 18 = 2 → c 29 ≠ 2 → c 28 ≠ 2 → c 21 ≠ 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k494 hu a4
   let p1:=fun hu=>k123 a0 hu
   let p2:=nn (fun hu=>k102 p0 hu p1)
   let p3:=fun hu=>k286 hu p2
   let p4:=nn (fun hu=>k64 hu p3 a1)
   let p5:=fun hu=>k240 hu p4
   let p6:=fun hu=>k155 hu a0
   let p7:=nn (fun hu=>k41 p5 hu p6)
   let p8:=nn (fun hu=>k527 a0 a3 hu p0)
   let p9:=nn (fun hu=>k510 p8 a2 hu p0)
   let p10:=fun hu=>k349 p9 hu
   let p11:=fun hu=>k170 a4 hu
   let p12:=nn (fun hu=>k108 hu p10 p11)
   let p13:=fun hu=>k336 hu p12
   let p14:=fun hu=>k329 a0 hu
   let p15:=nn (fun hu=>k50 hu a3 p14)
   let p16:=fun hu=>k39 hu p8
   let p17:=nn (fun hu=>k432 p15 hu p16)
   let p18:=fun hu=>k197 hu p17
   let p19:=fun hu=>k334 p9 hu
   let p20:=nn (fun hu=>k74 p18 p19 hu)
   let p21:=fun hu=>k227 p20 hu
   let p22:=fun hu=>k444 hu p21 p13 p19
   k495 p7 p13 a1 p22
  have k550:c 5 = 1 → c 7 ≠ 2 → c 23 ≠ 0 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=fun hu=>k394 hu a2 p0 a1
   let p2:=fun hu=>k332 hu a4
   let p3:=nn (fun hu=>k473 a0 p1 a2 hu a3 p2)
   k541 p3 a4
  have k551:c 43 = 2 → c 47 ≠ 2 → c 46 = 2 → c 6 ≠ 0 → c 23 ≠ 0 → c 12 ≠ 0 → c 38 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k54 a4 hu p0)
   let p2:=fun hu=>k295 p1 hu
   let p3:=fun hu=>k208 hu a2
   let p4:=nn (fun hu=>k85 hu p2 p3)
   let p5:=nn (fun hu=>k425 p4 hu a6 a7)
   let p6:=nn (fun hu=>k428 p5 a6 hu)
   let p7:=fun hu=>k256 hu p1
   let p8:=fun hu=>k427 hu a4 p3 a6 a7
   let p9:=nn (fun hu=>k22 hu p7 p8)
   let p10:=fun hu=>k291 p9 hu
   let p11:=nn (fun hu=>k106 p10 hu a1)
   k148 p6 p11
  have k552:c 7 = 0 → c 17 ≠ 1 → c 47 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k44 p0 a1 hu)
   let p2:=fun hu=>k291 a0 hu
   let p3:=nn (fun hu=>k106 p2 hu a2)
   let p4:=fun hu=>k148 hu p3
   k428 p1 a3 p4
  have k553:c 7 ≠ 0 → c 43 ≠ 2 → c 5 = 2 → c 7 ≠ 2 → c 6 ≠ 0 → c 22 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k22 a0 hu a3)
   let p1:=fun hu=>k303 p0 hu
   let p2:=fun hu=>k191 a2 hu
   let p3:=nn (fun hu=>k57 hu p1 p2)
   let p4:=fun hu=>k345 p3 hu
   let p5:=fun hu=>k256 p0 hu
   let p6:=fun hu=>k535 hu a2 a0 a5 p5 a6
   let p7:=nn (fun hu=>k18 a4 hu p6)
   let p8:=fun hu=>k352 p7 hu
   k99 p4 p8 a1
  have k554:c 1 = 1 → c 5 ≠ 0 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k541 hu a3
   let p1:=fun hu=>k289 a0 hu
   let p2:=fun hu=>k545 hu a1 a2 a3
   let p3:=nn (fun hu=>k62 hu p1 p2)
   let p4:=fun hu=>k260 hu p3
   let p5:=fun hu=>k548 hu a1 a2 a3
   let p6:=nn (fun hu=>k32 p4 p5 hu)
   let p7:=fun hu=>k269 hu p6
   let p8:=nn (fun hu=>k11 hu p0 p7)
   let p9:=fun hu=>k171 p8 hu
   let p10:=fun hu=>k209 p8 hu
   let p11:=fun hu=>k215 hu a2
   let p12:=fun hu=>k494 hu a3
   let p13:=fun hu=>k514 hu p2 p5 p12
   let p14:=fun hu=>k343 a2 hu
   let p15:=fun hu=>k378 hu
   let p16:=nn (fun hu=>k60 p14 hu p15)
   let p17:=fun hu=>k157 hu p16
   let p18:=fun hu=>k549 hu p13 p2 p17 a3
   let p19:=nn (fun hu=>k46 p11 hu p18)
   let p20:=nn (fun hu=>k547 p19 hu a3)
   let p21:=fun hu=>k195 p20 hu
   let p22:=nn (fun hu=>k103 p10 p21 hu)
   let p23:=fun hu=>k208 hu p22
   let p24:=fun hu=>k247 a0 hu
   let p25:=fun hu=>k122 p19 hu
   let p26:=nn (fun hu=>k102 p12 p25 hu)
   let p27:=fun hu=>k185 hu p26
   let p28:=nn (fun hu=>k37 hu p24 p27)
   let p29:=fun hu=>k249 p28 hu
   let p30:=fun hu=>k334 a0 hu
   let p31:=fun hu=>k427 hu p9 p23 p29 p30
   let p32:=fun hu=>k550 hu p31 p9 a2 a3
   let p33:=nn (fun hu=>k14 a1 p32 hu)
   let p34:=fun hu=>k314 p33 hu
   let p35:=fun hu=>k297 p8 hu
   let p36:=fun hu=>k551 hu p34 p22 p35 p9 p4 p29 p30
   let p37:=fun hu=>k332 hu a3
   let p38:=nn (fun hu=>k553 hu p36 p33 p31 p35 a2 p37)
   let p39:=nn (fun hu=>k552 p38 hu p34 p29)
   let p40:=fun hu=>k45 p39 hu
   let p41:=fun hu=>k425 hu p40 p29 p30
   let p42:=fun hu=>k223 p39 hu
   k85 p41 p42 p23
  have k555:c 4 = 2 → c 5 = 2 → c 35 ≠ 2 → c 12 ≠ 1 → c 22 = 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=nn (fun hu=>k32 hu a3 p0)
   let p2:=fun hu=>k127 p1 hu
   let p3:=nn (fun hu=>k77 p2 hu a2)
   let p4:=fun hu=>k275 hu p3
   let p5:=fun hu=>k299 a0 hu
   let p6:=nn (fun hu=>k18 hu p4 p5)
   let p7:=fun hu=>k125 hu p3
   let p8:=nn (fun hu=>k475 p7 hu a1 a4 a5)
   k264 p6 p8
  have k556:c 5 = 2 → c 38 ≠ 0 → c 35 ≠ 2 → c 5 ≠ 0 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=fun hu=>k541 hu a5
   let p2:=fun hu=>k548 hu a3 a4 a5
   let p3:=fun hu=>k332 hu a5
   let p4:=fun hu=>k555 hu a0 a2 p2 a4 p3
   let p5:=nn (fun hu=>k11 hu p1 p4)
   let p6:=fun hu=>k209 p5 hu
   let p7:=fun hu=>k215 hu a4
   let p8:=fun hu=>k343 a4 hu
   let p9:=fun hu=>k378 hu
   let p10:=nn (fun hu=>k60 p8 hu p9)
   let p11:=fun hu=>k157 hu p10
   let p12:=fun hu=>k545 hu a3 a4 a5
   let p13:=fun hu=>k554 hu a3 a4 a5
   let p14:=fun hu=>k494 hu a5
   let p15:=fun hu=>k510 hu p12 p13 p14
   let p16:=fun hu=>k527 hu p11 p15 p14
   let p17:=nn (fun hu=>k46 p7 hu p16)
   let p18:=nn (fun hu=>k547 p17 hu a5)
   let p19:=fun hu=>k195 p18 hu
   let p20:=nn (fun hu=>k103 p6 p19 hu)
   let p21:=fun hu=>k297 p5 hu
   let p22:=fun hu=>k171 p5 hu
   let p23:=fun hu=>k267 p5 hu
   let p24:=fun hu=>k208 hu p20
   let p25:=fun hu=>k154 hu p17
   let p26:=fun hu=>k182 hu a5
   let p27:=nn (fun hu=>k41 hu p25 p26)
   let p28:=fun hu=>k200 p27 hu
   let p29:=fun hu=>k170 a5 hu
   let p30:=nn (fun hu=>k504 hu p24 p28 p13 p19 p29)
   let p31:=fun hu=>k75 p30 hu
   let p32:=fun hu=>k551 hu p0 p20 p21 p22 p23 a1 p31
   let p33:=fun hu=>k427 hu p22 p24 a1 p31
   let p34:=nn (fun hu=>k553 hu p32 a0 p33 p21 a4 p3)
   let p35:=fun hu=>k225 p30 hu
   let p36:=nn (fun hu=>k85 p35 hu p24)
   let p37:=fun hu=>k223 hu p36
   k552 p34 p37 p0 a1
  have k557:c 38 ≠ 0 → c 35 ≠ 2 → c 5 ≠ 0 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k541 hu a4
   let p1:=fun hu=>k556 hu a0 a1 a2 a3 a4
   let p2:=nn (fun hu=>k14 a2 hu p1)
   let p3:=nn (fun hu=>k461 p2 hu a3)
   let p4:=fun hu=>k115 a3 hu
   let p5:=fun hu=>k332 hu a4
   let p6:=nn (fun hu=>k464 p3 hu p4 p5)
   let p7:=fun hu=>k125 p6 hu
   let p8:=nn (fun hu=>k77 hu p7 a1)
   let p9:=fun hu=>k127 hu p8
   let p10:=fun hu=>k548 hu a2 a3 a4
   let p11:=nn (fun hu=>k32 p9 p10 hu)
   let p12:=fun hu=>k269 hu p11
   let p13:=nn (fun hu=>k11 hu p0 p12)
   let p14:=fun hu=>k209 p13 hu
   let p15:=fun hu=>k215 hu a3
   let p16:=fun hu=>k343 a3 hu
   let p17:=fun hu=>k378 hu
   let p18:=nn (fun hu=>k60 p16 hu p17)
   let p19:=fun hu=>k157 hu p18
   let p20:=fun hu=>k545 hu a2 a3 a4
   let p21:=fun hu=>k554 hu a2 a3 a4
   let p22:=fun hu=>k494 hu a4
   let p23:=fun hu=>k510 hu p20 p21 p22
   let p24:=fun hu=>k527 hu p19 p23 p22
   let p25:=nn (fun hu=>k46 p15 hu p24)
   let p26:=nn (fun hu=>k547 p25 hu a4)
   let p27:=fun hu=>k195 p26 hu
   let p28:=nn (fun hu=>k103 p14 p27 hu)
   let p29:=fun hu=>k208 hu p28
   let p30:=fun hu=>k154 hu p25
   let p31:=fun hu=>k182 hu a4
   let p32:=nn (fun hu=>k41 hu p30 p31)
   let p33:=fun hu=>k200 p32 hu
   let p34:=fun hu=>k170 a4 hu
   let p35:=nn (fun hu=>k504 hu p29 p33 p21 p27 p34)
   let p36:=nn (fun hu=>k537 p2 a1 a3 hu p5)
   let p37:=fun hu=>k21 p36 hu
   let p38:=fun hu=>k220 p2 hu
   let p39:=nn (fun hu=>k470 p2 hu a3 p5)
   let p40:=fun hu=>k27 hu p39
   let p41:=fun hu=>k396 hu p37 p38 p40
   let p42:=fun hu=>k352 p36 hu
   let p43:=nn (fun hu=>k99 p41 p42 hu)
   let p44:=fun hu=>k171 p13 hu
   let p45:=fun hu=>k190 p2 hu
   let p46:=nn (fun hu=>k394 p43 p44 p45 hu)
   let p47:=nn (fun hu=>k427 p46 p44 p29 a0 hu)
   k75 p35 p47
  have k558:c 35 ≠ 2 → c 5 ≠ 0 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k215 hu a2
   let p1:=fun hu=>k343 a2 hu
   let p2:=fun hu=>k378 hu
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=fun hu=>k545 hu a1 a2 a3
   let p6:=fun hu=>k554 hu a1 a2 a3
   let p7:=fun hu=>k494 hu a3
   let p8:=fun hu=>k510 hu p5 p6 p7
   let p9:=fun hu=>k527 hu p4 p8 p7
   let p10:=nn (fun hu=>k46 p0 hu p9)
   let p11:=nn (fun hu=>k547 p10 hu a3)
   let p12:=fun hu=>k195 p11 hu
   let p13:=nn (fun hu=>k557 hu a0 a1 a2 a3)
   let p14:=fun hu=>k197 hu p13
   let p15:=fun hu=>k154 hu p10
   let p16:=fun hu=>k182 hu a3
   let p17:=nn (fun hu=>k41 hu p15 p16)
   let p18:=fun hu=>k200 p17 hu
   let p19:=fun hu=>k170 a3 hu
   let p20:=nn (fun hu=>k504 p14 hu p18 p6 p12 p19)
   let p21:=fun hu=>k208 p20 hu
   let p22:=nn (fun hu=>k103 hu p12 p21)
   let p23:=fun hu=>k209 hu p22
   let p24:=fun hu=>k541 hu a3
   let p25:=nn (fun hu=>k11 p23 p24 hu)
   let p26:=fun hu=>k548 hu a1 a2 a3
   let p27:=fun hu=>k332 hu a3
   let p28:=fun hu=>k555 p25 hu a0 p26 a2 p27
   let p29:=nn (fun hu=>k14 a1 hu p28)
   let p30:=nn (fun hu=>k461 p29 hu a2)
   let p31:=fun hu=>k115 a2 hu
   let p32:=nn (fun hu=>k464 p30 hu p31 p27)
   let p33:=fun hu=>k269 p25 hu
   let p34:=nn (fun hu=>k32 hu p26 p33)
   let p35:=fun hu=>k127 p34 hu
   let p36:=nn (fun hu=>k77 p35 hu a0)
   k125 p32 p36
  have k559:c 5 ≠ 0 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k558 hu a0 a1 a2)
   let p1:=fun hu=>k545 hu a0 a1 a2
   let p2:=fun hu=>k548 hu a0 a1 a2
   let p3:=nn (fun hu=>k436 p0 p1 hu p2)
   let p4:=fun hu=>k80 hu p0
   let p5:=fun hu=>k332 hu a2
   k544 p3 p4 a0 a1 p5
  have k560:c 2 = 0 → c 18 = 1 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k547 a1 hu a3)
   let p1:=fun hu=>k195 p0 hu
   let p2:=fun hu=>k154 hu a1
   let p3:=fun hu=>k182 hu a3
   let p4:=nn (fun hu=>k41 hu p2 p3)
   let p5:=fun hu=>k200 p4 hu
   let p6:=fun hu=>k130 a0 hu
   let p7:=fun hu=>k170 a3 hu
   let p8:=nn (fun hu=>k108 p6 hu p7)
   let p9:=fun hu=>k337 hu p8
   let p10:=nn (fun hu=>k81 p5 p9 hu)
   let p11:=fun hu=>k282 p10 hu
   let p12:=nn (fun hu=>k103 hu p1 p11)
   let p13:=fun hu=>k209 hu p12
   let p14:=fun hu=>k541 hu a3
   let p15:=fun hu=>k315 a0 hu
   let p16:=fun hu=>k332 hu a3
   let p17:=nn (fun hu=>k91 p15 hu p16)
   let p18:=fun hu=>k162 a0 hu
   let p19:=nn (fun hu=>k459 p17 p9 p18 hu p11 p14 a2)
   let p20:=fun hu=>k299 hu p19
   k11 p13 p14 p20
  have k561:c 4 = 2 → c 28 ≠ 2 → c 12 ≠ 1 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=nn (fun hu=>k32 hu a2 p0)
   let p2:=fun hu=>k127 p1 hu
   let p3:=fun hu=>k215 hu a3
   let p4:=fun hu=>k494 hu a4
   let p5:=fun hu=>k514 hu a1 a2 p4
   let p6:=fun hu=>k343 a3 hu
   let p7:=fun hu=>k378 hu
   let p8:=nn (fun hu=>k60 p6 hu p7)
   let p9:=fun hu=>k157 hu p8
   let p10:=fun hu=>k549 hu p5 a1 p9 a4
   let p11:=nn (fun hu=>k46 p3 hu p10)
   let p12:=fun hu=>k560 hu p11 a3 a4
   let p13:=fun hu=>k260 p1 hu
   let p14:=nn (fun hu=>k62 p13 hu a1)
   let p15:=fun hu=>k310 hu p14
   let p16:=nn (fun hu=>k8 p12 p15 hu)
   let p17:=fun hu=>k164 p16 hu
   let p18:=nn (fun hu=>k77 p2 hu p17)
   let p19:=fun hu=>k275 hu p18
   let p20:=fun hu=>k299 a0 hu
   let p21:=nn (fun hu=>k18 hu p19 p20)
   let p22:=fun hu=>k351 p21 hu
   let p23:=nn (fun hu=>k559 hu a3 a4)
   let p24:=fun hu=>k219 p23 hu
   let p25:=fun hu=>k125 hu p18
   let p26:=fun hu=>k332 hu a4
   let p27:=fun hu=>k496 a3 hu p25 p26
   let p28:=fun hu=>k506 hu p24 p27 p19
   let p29:=nn (fun hu=>k99 p22 hu p28)
   let p30:=fun hu=>k253 hu p29
   let p31:=fun hu=>k312 p23 hu
   let p32:=fun hu=>k211 a0 hu
   let p33:=fun hu=>k13 hu a0
   let p34:=nn (fun hu=>k462 hu p15 p2 p20 p32 p33 a3 p26)
   let p35:=fun hu=>k166 hu p34
   let p36:=fun hu=>k337 p34 hu
   let p37:=fun hu=>k170 a4 hu
   let p38:=nn (fun hu=>k108 hu p36 p37)
   let p39:=fun hu=>k348 hu p38
   let p40:=fun hu=>k289 hu p14
   let p41:=nn (fun hu=>k6 p39 p40 hu)
   let p42:=fun hu=>k335 p41 hu
   let p43:=nn (fun hu=>k74 hu p35 p42)
   let p44:=fun hu=>k197 p43 hu
   let p45:=fun hu=>k359 p23 hu
   let p46:=fun hu=>k369 hu
   let p47:=nn (fun hu=>k36 p45 hu p46)
   let p48:=fun hu=>k179 p47 hu
   let p49:=fun hu=>k428 hu p44 p48
   let p50:=fun hu=>k437 hu p31 p49 p48
   let p51:=fun hu=>k189 p23 hu
   let p52:=fun hu=>k264 p21 hu
   k465 p30 p50 p24 p51 p22 p52 p20 p33
  have k562:c 33 = 0 → c 43 ≠ 2 → c 37 ≠ 2 → c 5 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k530 a3 a0 a1 hu)
   let p1:=fun hu=>k225 a0 hu
   let p2:=nn (fun hu=>k85 p1 hu a2)
   k295 p0 p2
  have k563:c 33 ≠ 0 → c 33 ≠ 1 → c 37 ≠ 2 → c 23 ≠ 0 → c 36 ≠ 0 → c 14 ≠ 2 → c 46 ≠ 1 → c 5 = 0 → c 48 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k312 a7 hu
   let p1:=nn (fun hu=>k504 a0 a2 a4 hu a6 a8)
   let p2:=fun hu=>k247 p1 hu
   let p3:=nn (fun hu=>k37 hu p2 a5)
   let p4:=fun hu=>k249 p3 hu
   let p5:=fun hu=>k359 a7 hu
   let p6:=fun hu=>k369 hu
   let p7:=nn (fun hu=>k36 p5 hu p6)
   let p8:=fun hu=>k179 p7 hu
   let p9:=fun hu=>k428 hu p4 p8
   let p10:=fun hu=>k437 hu p0 p9 p8
   let p11:=fun hu=>k427 hu a3 a2 p4 a1
   let p12:=nn (fun hu=>k22 hu p10 p11)
   let p13:=fun hu=>k492 hu p9 p4 a4 a6
   let p14:=nn (fun hu=>k85 p13 hu a2)
   let p15:=fun hu=>k295 hu p14
   k434 p12 p15 p13 p9
  have k564:c 28 ≠ 2 → c 12 ≠ 1 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k215 hu a2
   let p1:=fun hu=>k494 hu a3
   let p2:=fun hu=>k514 hu a0 a1 p1
   let p3:=fun hu=>k343 a2 hu
   let p4:=fun hu=>k378 hu
   let p5:=nn (fun hu=>k60 p3 hu p4)
   let p6:=fun hu=>k157 hu p5
   let p7:=fun hu=>k549 hu p2 a0 p6 a3
   let p8:=nn (fun hu=>k46 p0 hu p7)
   let p9:=fun hu=>k154 hu p8
   let p10:=fun hu=>k182 hu a3
   let p11:=nn (fun hu=>k41 hu p9 p10)
   let p12:=fun hu=>k200 p11 hu
   let p13:=fun hu=>k541 hu a3
   let p14:=fun hu=>k561 hu a0 a1 a2 a3
   let p15:=nn (fun hu=>k11 hu p13 p14)
   let p16:=fun hu=>k209 p15 hu
   let p17:=nn (fun hu=>k547 p8 hu a3)
   let p18:=fun hu=>k195 p17 hu
   let p19:=nn (fun hu=>k103 p16 p18 hu)
   let p20:=fun hu=>k282 hu p19
   let p21:=nn (fun hu=>k81 p12 hu p20)
   let p22:=fun hu=>k166 hu p21
   let p23:=fun hu=>k208 hu p19
   let p24:=fun hu=>k171 p15 hu
   let p25:=fun hu=>k122 p8 hu
   let p26:=nn (fun hu=>k102 p1 p25 hu)
   let p27:=fun hu=>k185 hu p26
   let p28:=nn (fun hu=>k559 hu a2 a3)
   let p29:=fun hu=>k170 a3 hu
   let p30:=nn (fun hu=>k563 hu p22 p23 p24 p12 p27 p18 p28 p29)
   let p31:=fun hu=>k197 p30 hu
   let p32:=fun hu=>k427 hu p24 p23 p31 p22
   let p33:=nn (fun hu=>k507 p30 p32 p28 hu)
   let p34:=fun hu=>k225 p30 hu
   let p35:=nn (fun hu=>k85 p34 hu p23)
   k295 p33 p35
  have k565:c 37 = 1 → c 43 = 2 → c 38 = 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k88 a0 hu
   let p1:=fun hu=>k197 hu a2
   let p2:=fun hu=>k100 hu a1
   let p3:=fun hu=>k254 hu a1
   let p4:=fun hu=>k90 a2 hu
   let p5:=fun hu=>k295 hu a0
   let p6:=nn (fun hu=>k498 hu p0 p1 p2 p3 p4 p5)
   let p7:=nn (fun hu=>k387 a1 p5 a3 hu)
   k23 p6 p7
  have k566:c 33 = 1 → c 12 ≠ 1 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=nn (fun hu=>k564 hu a1 a2 a3)
   let p2:=fun hu=>k262 hu p1
   let p3:=nn (fun hu=>k32 hu a1 p2)
   let p4:=fun hu=>k127 p3 hu
   let p5:=fun hu=>k541 hu a3
   let p6:=fun hu=>k395 hu p2 p5 p4
   let p7:=fun hu=>k141 p3 hu
   let p8:=fun hu=>k446 hu p5 p2 p7
   let p9:=fun hu=>k332 hu a3
   let p10:=nn (fun hu=>k462 p0 hu p4 p6 p8 p5 a2 p9)
   let p11:=fun hu=>k334 hu a0
   let p12:=fun hu=>k290 hu p1
   let p13:=nn (fun hu=>k6 hu p11 p12)
   let p14:=fun hu=>k348 p13 hu
   let p15:=fun hu=>k170 a3 hu
   let p16:=nn (fun hu=>k108 p14 hu p15)
   k131 p10 p16
  have k567:c 46 = 1 → c 12 ≠ 1 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 a2 hu
   let p1:=fun hu=>k378 hu
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k215 hu a2
   let p5:=fun hu=>k195 hu a0
   let p6:=fun hu=>k547 hu p5 a3
   let p7:=nn (fun hu=>k46 p4 p6 hu)
   let p8:=fun hu=>k329 p7 hu
   let p9:=nn (fun hu=>k50 hu p3 p8)
   let p10:=fun hu=>k494 hu a3
   let p11:=nn (fun hu=>k527 p7 p3 hu p10)
   let p12:=fun hu=>k39 hu p11
   let p13:=nn (fun hu=>k432 p9 hu p12)
   let p14:=fun hu=>k197 hu p13
   let p15:=fun hu=>k566 hu a1 a2 a3
   let p16:=nn (fun hu=>k74 p14 p15 hu)
   let p17:=fun hu=>k227 p16 hu
   let p18:=fun hu=>k281 hu a0
   let p19:=nn (fun hu=>k564 hu a1 a2 a3)
   let p20:=fun hu=>k262 hu p19
   let p21:=nn (fun hu=>k32 hu a1 p20)
   let p22:=fun hu=>k127 p21 hu
   let p23:=fun hu=>k210 hu a0
   let p24:=fun hu=>k395 hu p20 p23 p22
   let p25:=fun hu=>k105 a0 hu
   let p26:=fun hu=>k332 hu a3
   let p27:=nn (fun hu=>k462 p18 hu p22 p24 p25 p23 a2 p26)
   let p28:=fun hu=>k131 p27 hu
   let p29:=fun hu=>k170 a3 hu
   let p30:=nn (fun hu=>k108 hu p28 p29)
   let p31:=fun hu=>k336 hu p30
   k444 a0 p17 p31 p15
  have k568:c 12 ≠ 1 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k564 hu a0 a1 a2)
   let p1:=fun hu=>k262 hu p0
   let p2:=nn (fun hu=>k32 hu a0 p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=fun hu=>k567 hu a0 a1 a2
   let p5:=fun hu=>k541 hu a2
   let p6:=fun hu=>k141 p2 hu
   let p7:=fun hu=>k446 hu p5 p1 p6
   let p8:=nn (fun hu=>k103 hu p4 p7)
   let p9:=fun hu=>k280 hu p8
   let p10:=fun hu=>k343 a1 hu
   let p11:=fun hu=>k378 hu
   let p12:=nn (fun hu=>k60 p10 hu p11)
   let p13:=fun hu=>k157 hu p12
   let p14:=fun hu=>k215 hu a1
   let p15:=fun hu=>k494 hu a2
   let p16:=fun hu=>k214 p0 hu
   let p17:=nn (fun hu=>k102 p15 hu p16)
   let p18:=fun hu=>k122 hu p17
   let p19:=nn (fun hu=>k46 p14 p18 hu)
   let p20:=fun hu=>k329 p19 hu
   let p21:=nn (fun hu=>k50 hu p13 p20)
   let p22:=fun hu=>k184 hu p17
   let p23:=nn (fun hu=>k432 p21 hu p22)
   let p24:=fun hu=>k197 hu p23
   let p25:=fun hu=>k566 hu a0 a1 a2
   let p26:=nn (fun hu=>k74 p24 p25 hu)
   let p27:=fun hu=>k167 p26 hu
   let p28:=nn (fun hu=>k81 p9 hu p27)
   let p29:=fun hu=>k337 p28 hu
   let p30:=fun hu=>k170 a2 hu
   let p31:=nn (fun hu=>k108 hu p29 p30)
   let p32:=fun hu=>k130 hu p31
   let p33:=fun hu=>k311 hu p0
   let p34:=nn (fun hu=>k8 p32 hu p33)
   let p35:=fun hu=>k163 p34 hu
   let p36:=nn (fun hu=>k77 p3 p35 hu)
   let p37:=fun hu=>k206 hu p8
   let p38:=fun hu=>k227 p26 hu
   let p39:=nn (fun hu=>k85 p37 hu p38)
   let p40:=fun hu=>k295 hu p39
   let p41:=fun hu=>k267 hu p2
   let p42:=nn (fun hu=>k11 p41 p5 hu)
   let p43:=fun hu=>k173 p42 hu
   let p44:=nn (fun hu=>k54 hu p40 p43)
   let p45:=fun hu=>k270 p44 hu
   let p46:=nn (fun hu=>k559 hu a1 a2)
   let p47:=fun hu=>k189 p46 hu
   let p48:=nn (fun hu=>k527 p19 p13 hu p15)
   let p49:=fun hu=>k38 hu p48
   let p50:=fun hu=>k290 hu p0
   let p51:=fun hu=>k359 p46 hu
   let p52:=fun hu=>k369 hu
   let p53:=nn (fun hu=>k36 p51 hu p52)
   let p54:=fun hu=>k179 p53 hu
   let p55:=nn (fun hu=>k546 p49 p25 p22 p50 p54 p9 hu p1 p13 a2)
   let p56:=fun hu=>k293 hu p55
   let p57:=fun hu=>k387 hu p40 p47 p56
   let p58:=nn (fun hu=>k99 p45 hu p57)
   let p59:=fun hu=>k352 hu p58
   let p60:=fun hu=>k219 p46 hu
   let p61:=fun hu=>k316 p34 hu
   let p62:=fun hu=>k332 hu a2
   let p63:=nn (fun hu=>k91 hu p61 p62)
   let p64:=fun hu=>k186 hu p63
   k404 p36 p59 p57 p60 p64
  have k569:c 3 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k10 a0 a1 hu)
   let p1:=fun hu=>k114 p0 hu
   k367 p1
  have k570:c 13 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k36 a0 a1 hu)
   let p1:=fun hu=>k218 p0 hu
   k367 p1
  have k571:c 15 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k40 a0 a1 hu)
   let p1:=fun hu=>k284 p0 hu
   k367 p1
  have k572:c 26 ≠ 0 → c 26 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k60 a0 a1 hu)
   let p1:=fun hu=>k318 hu p0
   k377 p1
  have k573:c 36 = 1 → c 46 ≠ 2 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 a0 hu
   let p1:=nn (fun hu=>k103 hu p0 a1)
   let p2:=fun hu=>k206 hu p1
   let p3:=nn (fun hu=>k568 hu a2 a3)
   let p4:=fun hu=>k142 p3 hu
   let p5:=fun hu=>k494 hu a3
   let p6:=fun hu=>k84 a0 hu
   let p7:=nn (fun hu=>k433 p4 hu p1 p5 p6)
   let p8:=fun hu=>k343 a2 hu
   let p9:=nn (fun hu=>k572 p8 hu)
   let p10:=fun hu=>k157 hu p9
   let p11:=nn (fun hu=>k527 p7 p10 hu p5)
   let p12:=fun hu=>k39 hu p11
   let p13:=fun hu=>k38 hu p11
   let p14:=nn (fun hu=>k488 p12 hu p10 p13)
   let p15:=fun hu=>k197 hu p14
   let p16:=fun hu=>k166 hu a0
   let p17:=nn (fun hu=>k74 p15 p16 hu)
   let p18:=fun hu=>k227 p17 hu
   let p19:=nn (fun hu=>k85 p2 hu p18)
   let p20:=fun hu=>k295 hu p19
   let p21:=fun hu=>k209 hu p1
   let p22:=fun hu=>k541 hu a3
   let p23:=nn (fun hu=>k11 p21 p22 hu)
   let p24:=fun hu=>k173 p23 hu
   let p25:=nn (fun hu=>k54 hu p20 p24)
   let p26:=fun hu=>k270 p25 hu
   let p27:=nn (fun hu=>k559 hu a2 a3)
   let p28:=fun hu=>k189 p27 hu
   let p29:=fun hu=>k248 hu p11
   let p30:=fun hu=>k359 p27 hu
   let p31:=nn (fun hu=>k570 p30 hu)
   let p32:=fun hu=>k179 p31 hu
   let p33:=fun hu=>k82 hu a0
   let p34:=fun hu=>k35 p3 hu
   let p35:=nn (fun hu=>k546 p13 p16 p12 p29 p32 p33 hu p34 p10 a3)
   let p36:=fun hu=>k293 hu p35
   let p37:=fun hu=>k387 hu p20 p28 p36
   let p38:=nn (fun hu=>k99 p26 hu p37)
   let p39:=fun hu=>k352 hu p38
   let p40:=fun hu=>k299 p23 hu
   let p41:=nn (fun hu=>k18 hu p39 p40)
   let p42:=fun hu=>k274 p41 hu
   let p43:=fun hu=>k128 p3 hu
   let p44:=nn (fun hu=>k77 p42 p43 hu)
   let p45:=fun hu=>k219 p27 hu
   let p46:=nn (fun hu=>k404 p44 p39 p37 p45 hu)
   let p47:=fun hu=>k115 a2 hu
   let p48:=fun hu=>k337 a0 hu
   let p49:=fun hu=>k170 a3 hu
   let p50:=nn (fun hu=>k108 hu p48 p49)
   let p51:=fun hu=>k130 hu p50
   let p52:=fun hu=>k164 hu p44
   let p53:=nn (fun hu=>k8 p51 hu p52)
   let p54:=fun hu=>k316 p53 hu
   let p55:=fun hu=>k264 p41 hu
   let p56:=fun hu=>k255 hu p25
   let p57:=fun hu=>k90 p14 hu
   let p58:=nn (fun hu=>k498 p56 p18 p15 p26 hu p57 p20)
   let p59:=fun hu=>k279 hu p58
   let p60:=nn (fun hu=>k25 p55 hu p59)
   let p61:=fun hu=>k244 hu p60
   let p62:=fun hu=>k332 hu a3
   let p63:=fun hu=>k464 hu p61 p47 p62
   k401 p46 p47 p54 p63
  have k574:c 48 = 1 → c 46 ≠ 2 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k337 hu a0
   let p1:=fun hu=>k131 hu a0
   let p2:=nn (fun hu=>k568 hu a2 a3)
   let p3:=fun hu=>k35 p2 hu
   let p4:=fun hu=>k215 hu a2
   let p5:=fun hu=>k142 p2 hu
   let p6:=fun hu=>k547 hu p5 a3
   let p7:=nn (fun hu=>k46 p4 p6 hu)
   let p8:=fun hu=>k343 a2 hu
   let p9:=nn (fun hu=>k572 p8 hu)
   let p10:=fun hu=>k157 hu p9
   let p11:=fun hu=>k494 hu a3
   let p12:=nn (fun hu=>k527 p7 p10 hu p11)
   let p13:=fun hu=>k349 hu a0
   let p14:=nn (fun hu=>k510 p12 hu p13 p11)
   let p15:=fun hu=>k63 hu p14
   let p16:=fun hu=>k454 hu p3 p1 p15
   let p17:=fun hu=>k541 hu a3
   let p18:=fun hu=>k332 hu a3
   let p19:=nn (fun hu=>k462 p0 p1 p16 hu a1 p17 a2 p18)
   let p20:=fun hu=>k128 p2 hu
   let p21:=nn (fun hu=>k77 p16 p20 hu)
   k276 p19 p21
  have k575:c 46 ≠ 2 → c 22 = 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k343 a1 hu
   let p1:=nn (fun hu=>k572 p0 hu)
   let p2:=fun hu=>k157 hu p1
   let p3:=fun hu=>k215 hu a1
   let p4:=nn (fun hu=>k568 hu a1 a2)
   let p5:=fun hu=>k142 p4 hu
   let p6:=fun hu=>k547 hu p5 a2
   let p7:=nn (fun hu=>k46 p3 p6 hu)
   let p8:=fun hu=>k329 p7 hu
   let p9:=nn (fun hu=>k50 hu p2 p8)
   let p10:=fun hu=>k494 hu a2
   let p11:=nn (fun hu=>k527 p7 p2 hu p10)
   let p12:=fun hu=>k39 hu p11
   let p13:=nn (fun hu=>k432 p9 hu p12)
   let p14:=fun hu=>k197 hu p13
   let p15:=fun hu=>k574 hu a0 a1 a2
   let p16:=fun hu=>k170 a2 hu
   let p17:=nn (fun hu=>k108 hu p15 p16)
   let p18:=fun hu=>k348 hu p17
   let p19:=fun hu=>k248 hu p11
   let p20:=nn (fun hu=>k6 p18 hu p19)
   let p21:=fun hu=>k334 p20 hu
   let p22:=fun hu=>k336 hu p17
   let p23:=fun hu=>k573 hu a0 a1 a2
   let p24:=nn (fun hu=>k81 p22 p23 hu)
   let p25:=fun hu=>k167 hu p24
   k74 p14 p21 p25
  have k576:c 22 = 0 → c 40 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k541 hu a1
   let p1:=nn (fun hu=>k575 hu a0 a1)
   let p2:=fun hu=>k211 hu p1
   let p3:=nn (fun hu=>k11 hu p0 p2)
   let p4:=fun hu=>k297 p3 hu
   let p5:=nn (fun hu=>k568 hu a0 a1)
   let p6:=fun hu=>k35 p5 hu
   let p7:=nn (fun hu=>k446 p1 p0 p6 hu)
   let p8:=fun hu=>k240 hu p7
   let p9:=fun hu=>k182 hu a1
   let p10:=nn (fun hu=>k41 p8 hu p9)
   let p11:=fun hu=>k196 hu p1
   let p12:=fun hu=>k105 hu p1
   let p13:=nn (fun hu=>k495 p10 hu p11 p12)
   let p14:=fun hu=>k336 p13 hu
   let p15:=fun hu=>k170 a1 hu
   let p16:=nn (fun hu=>k108 p14 hu p15)
   let p17:=fun hu=>k131 hu p16
   let p18:=fun hu=>k215 hu a0
   let p19:=fun hu=>k142 p5 hu
   let p20:=fun hu=>k547 hu p19 a1
   let p21:=nn (fun hu=>k46 p18 p20 hu)
   let p22:=fun hu=>k343 a0 hu
   let p23:=nn (fun hu=>k572 p22 hu)
   let p24:=fun hu=>k157 hu p23
   let p25:=nn (fun hu=>k549 p21 p11 hu p24 a1)
   let p26:=fun hu=>k63 hu p25
   let p27:=fun hu=>k454 hu p6 p17 p26
   let p28:=fun hu=>k128 p5 hu
   let p29:=nn (fun hu=>k77 p27 p28 hu)
   let p30:=fun hu=>k276 hu p29
   let p31:=nn (fun hu=>k18 p4 hu p30)
   let p32:=nn (fun hu=>k559 hu a0 a1)
   let p33:=fun hu=>k15 p32 hu
   let p34:=fun hu=>k356 p32 hu
   let p35:=fun hu=>k311 hu p25
   let p36:=nn (fun hu=>k8 hu p17 p35)
   let p37:=fun hu=>k315 p36 hu
   let p38:=fun hu=>k332 hu a1
   let p39:=nn (fun hu=>k91 p37 hu p38)
   let p40:=fun hu=>k187 hu p39
   let p41:=nn (fun hu=>k456 p31 p33 p34 hu p40 p27)
   let p42:=fun hu=>k115 a0 hu
   k464 p41 p40 p42 p38
  have k577:c 5 = 2 → c 17 ≠ 1 → c 7 ≠ 2 → c 38 ≠ 0 → c 28 ≠ 0 → c 12 ≠ 2 → c 2 ≠ 1 → c 23 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k314 a0 hu
   let p1:=fun hu=>k552 hu a1 p0 a3
   let p2:=nn (fun hu=>k22 p1 hu a2)
   let p3:=nn (fun hu=>k452 a0 hu a2 a7 a8 a5 a6 a4)
   k292 p2 p3
  have k578:c 5 = 1 → c 7 ≠ 2 → c 0 ≠ 1 → c 45 = 1 → c 28 ≠ 0 → c 35 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k220 a0 hu
   let p1:=fun hu=>k190 a0 hu
   k385 a3 p0 p1 a4 a5 a2 a6 a1
  have k579:c 35 ≠ 1 → c 35 ≠ 0 → c 46 = 2 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k576 hu a3
   let p1:=fun hu=>k120 hu a3
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k344 p2 hu
   let p4:=nn (fun hu=>k572 hu p3)
   let p5:=fun hu=>k156 hu p4
   let p6:=fun hu=>k541 hu a3
   let p7:=nn (fun hu=>k77 a1 a0 hu)
   let p8:=fun hu=>k129 hu p7
   let p9:=nn (fun hu=>k446 a2 p6 p8 hu)
   let p10:=fun hu=>k196 hu a2
   let p11:=fun hu=>k105 hu a2
   let p12:=nn (fun hu=>k513 p10 hu p0 p11 a3)
   let p13:=fun hu=>k336 p12 hu
   let p14:=fun hu=>k170 a3 hu
   let p15:=nn (fun hu=>k108 p13 hu p14)
   let p16:=fun hu=>k131 hu p15
   let p17:=fun hu=>k164 hu p7
   let p18:=nn (fun hu=>k8 hu p16 p17)
   let p19:=fun hu=>k309 p18 hu
   let p20:=nn (fun hu=>k400 p9 p8 p19 hu)
   let p21:=fun hu=>k184 hu p20
   let p22:=fun hu=>k420 hu p5 p21
   let p23:=fun hu=>k211 hu a2
   let p24:=nn (fun hu=>k11 hu p6 p23)
   let p25:=fun hu=>k171 p24 hu
   let p26:=fun hu=>k208 hu a2
   let p27:=fun hu=>k267 p24 hu
   let p28:=nn (fun hu=>k32 p27 hu p8)
   let p29:=fun hu=>k261 p28 hu
   let p30:=nn (fun hu=>k62 p19 p29 hu)
   let p31:=fun hu=>k290 hu p30
   let p32:=fun hu=>k392 hu p21 p22 p31
   let p33:=fun hu=>k427 hu p25 p26 p22 p32
   let p34:=fun hu=>k315 p18 hu
   let p35:=fun hu=>k332 hu a3
   let p36:=nn (fun hu=>k91 p34 hu p35)
   let p37:=fun hu=>k187 hu p36
   let p38:=fun hu=>k578 hu p33 p37 p20 p19 a1 a2
   let p39:=fun hu=>k165 hu p12
   let p40:=nn (fun hu=>k74 p39 p32 hu)
   let p41:=fun hu=>k199 p40 hu
   let p42:=nn (fun hu=>k89 p22 hu p41)
   let p43:=fun hu=>k176 hu p42
   let p44:=fun hu=>k577 hu p43 p33 p22 p19 p8 p16 p25 p6
   let p45:=nn (fun hu=>k14 hu p38 p44)
   let p46:=fun hu=>k359 p45 hu
   let p47:=nn (fun hu=>k570 p46 hu)
   let p48:=fun hu=>k179 p47 hu
   let p49:=fun hu=>k189 p45 hu
   let p50:=nn (fun hu=>k429 p22 a2 hu p48 p49 p32 p27 a0)
   let p51:=fun hu=>k312 p45 hu
   let p52:=fun hu=>k428 hu p22 p48
   k437 p50 p51 p52 p48
  have k580:c 5 = 2 → c 39 = 1 → c 38 ≠ 1 → c 43 ≠ 2 → c 8 ≠ 2 → c 33 ≠ 0 → c 37 ≠ 2 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k500 a0 a3 hu a7 a4 a1)
   let p1:=fun hu=>k302 hu p0
   let p2:=fun hu=>k345 p0 hu
   let p3:=fun hu=>k221 a0 hu
   let p4:=nn (fun hu=>k498 p1 a6 a5 p2 p3 a2 hu)
   let p5:=nn (fun hu=>k99 p2 hu a3)
   k271 p4 p5
  have k581:c 5 = 1 → c 38 ≠ 1 → c 43 ≠ 2 → c 33 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k381 hu a3 a1 a4
   let p1:=nn (fun hu=>k517 a0 hu p0)
   let p2:=fun hu=>k147 hu p1
   let p3:=nn (fun hu=>k68 p2 p0 hu)
   let p4:=fun hu=>k137 hu p3
   let p5:=fun hu=>k291 hu p1
   let p6:=nn (fun hu=>k497 p4 p5 a4 a3 a1 hu)
   let p7:=fun hu=>k271 p6 hu
   let p8:=nn (fun hu=>k99 hu p7 a2)
   let p9:=fun hu=>k345 hu p8
   let p10:=fun hu=>k190 a0 hu
   let p11:=fun hu=>k256 hu p6
   let p12:=nn (fun hu=>k22 p5 p11 hu)
   let p13:=fun hu=>k304 p12 hu
   k57 p9 p10 p13
  have k582:c 5 ≠ 0 → c 35 ≠ 0 → c 46 = 2 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k576 hu a3
   let p1:=fun hu=>k120 hu a3
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k116 p2 hu
   let p4:=fun hu=>k383 hu p0 p3
   let p5:=fun hu=>k196 hu a2
   let p6:=fun hu=>k105 hu a2
   let p7:=nn (fun hu=>k513 p5 hu p0 p6 a3)
   let p8:=fun hu=>k165 hu p7
   let p9:=fun hu=>k541 hu a3
   let p10:=fun hu=>k211 hu a2
   let p11:=nn (fun hu=>k11 hu p9 p10)
   let p12:=fun hu=>k267 p11 hu
   let p13:=nn (fun hu=>k579 hu a1 a2 a3)
   let p14:=fun hu=>k128 hu p13
   let p15:=nn (fun hu=>k32 p12 p14 hu)
   let p16:=fun hu=>k262 p15 hu
   let p17:=fun hu=>k336 p7 hu
   let p18:=fun hu=>k170 a3 hu
   let p19:=nn (fun hu=>k108 p17 hu p18)
   let p20:=fun hu=>k349 hu p19
   let p21:=fun hu=>k494 hu a3
   let p22:=fun hu=>k510 hu p16 p20 p21
   let p23:=fun hu=>k532 hu p8 p22 p20
   let p24:=fun hu=>k297 p11 hu
   let p25:=fun hu=>k275 hu p13
   let p26:=nn (fun hu=>k18 p24 p25 hu)
   let p27:=fun hu=>k353 p26 hu
   let p28:=fun hu=>k208 hu a2
   let p29:=fun hu=>k581 hu p23 p27 p8 p28
   let p30:=nn (fun hu=>k14 a0 p29 hu)
   let p31:=fun hu=>k266 p26 hu
   let p32:=fun hu=>k580 p30 hu p23 p27 p31 p8 p28 p4
   let p33:=fun hu=>k332 hu a3
   let p34:=nn (fun hu=>k91 hu p32 p33)
   let p35:=fun hu=>k340 p34 hu
   let p36:=nn (fun hu=>k98 p35 p3 hu)
   let p37:=fun hu=>k152 hu p36
   let p38:=nn (fun hu=>k30 p4 hu p37)
   let p39:=fun hu=>k238 p38 hu
   let p40:=fun hu=>k358 p30 hu
   let p41:=nn (fun hu=>k112 hu p39 p40)
   let p42:=fun hu=>k306 hu p41
   let p43:=fun hu=>k125 hu p13
   let p44:=fun hu=>k464 hu p43 p35 p33
   let p45:=nn (fun hu=>k59 p42 hu p44)
   let p46:=fun hu=>k325 hu p45
   let p47:=fun hu=>k322 p30 hu
   let p48:=nn (fun hu=>k48 hu p46 p47)
   let p49:=fun hu=>k228 hu p48
   let p50:=nn (fun hu=>k493 p34 hu a1 p20 p14 p18)
   let p51:=nn (fun hu=>k525 a0 p39 hu p28 p8 p50 p22 p20)
   let p52:=fun hu=>k271 p51 hu
   let p53:=nn (fun hu=>k99 hu p52 p27)
   let p54:=fun hu=>k252 hu p53
   let p55:=fun hu=>k221 p30 hu
   let p56:=nn (fun hu=>k69 p54 hu p55)
   let p57:=fun hu=>k278 hu p56
   k25 p49 p57 p31
  have k583:c 35 ≠ 0 → c 46 = 2 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k582 hu a0 a1 a2)
   let p1:=fun hu=>k576 hu a2
   let p2:=fun hu=>k120 hu a2
   let p3:=nn (fun hu=>k52 p1 hu p2)
   let p4:=fun hu=>k116 p3 hu
   let p5:=fun hu=>k383 hu p1 p4
   let p6:=fun hu=>k541 hu a2
   let p7:=fun hu=>k211 hu a1
   let p8:=nn (fun hu=>k11 hu p6 p7)
   let p9:=fun hu=>k297 p8 hu
   let p10:=nn (fun hu=>k579 hu a0 a1 a2)
   let p11:=fun hu=>k275 hu p10
   let p12:=nn (fun hu=>k18 p9 p11 hu)
   let p13:=fun hu=>k266 p12 hu
   let p14:=fun hu=>k501 p0 p5 p13 hu
   let p15:=fun hu=>k332 hu a2
   let p16:=nn (fun hu=>k91 hu p14 p15)
   let p17:=fun hu=>k340 p16 hu
   let p18:=fun hu=>k133 hu p0
   let p19:=nn (fun hu=>k569 p18 hu)
   let p20:=fun hu=>k232 p19 hu
   let p21:=nn (fun hu=>k30 p5 p20 hu)
   let p22:=fun hu=>k152 p21 hu
   k98 p17 p4 p22
  have k584:c 5 = 0 → c 0 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k576 hu a2
   let p1:=fun hu=>k120 hu a2
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k116 p2 hu
   let p4:=fun hu=>k383 hu p0 p3
   let p5:=fun hu=>k133 hu a0
   let p6:=nn (fun hu=>k569 p5 hu)
   let p7:=fun hu=>k232 p6 hu
   let p8:=nn (fun hu=>k30 p4 p7 hu)
   let p9:=fun hu=>k152 p8 hu
   let p10:=nn (fun hu=>k98 hu p3 p9)
   let p11:=fun hu=>k340 hu p10
   let p12:=fun hu=>k332 hu a2
   let p13:=nn (fun hu=>k91 p11 hu p12)
   let p14:=fun hu=>k187 hu p13
   let p15:=fun hu=>k144 hu p10
   let p16:=fun hu=>k356 a0 hu
   let p17:=fun hu=>k239 p8 hu
   let p18:=nn (fun hu=>k112 p16 hu p17)
   let p19:=fun hu=>k307 hu p18
   let p20:=nn (fun hu=>k59 p15 p19 hu)
   let p21:=fun hu=>k140 hu p20
   k2 a1 p14 p21
  have k585:c 5 = 2 → c 19 ≠ 1 → c 8 ≠ 2 → c 39 = 1 → c 38 ≠ 1 → c 6 ≠ 0 → c 33 ≠ 0 → c 37 ≠ 2 → c 10 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k580 a0 a3 a4 hu a2 a6 a7 a8)
   let p1:=fun hu=>k353 hu p0
   let p2:=nn (fun hu=>k18 a5 hu p1)
   let p3:=fun hu=>k322 a0 hu
   let p4:=nn (fun hu=>k48 hu a1 p3)
   let p5:=fun hu=>k228 hu p4
   let p6:=nn (fun hu=>k25 p5 hu a2)
   k265 p2 p6
  have k586:c 5 = 1 → c 25 ≠ 2 → c 38 ≠ 1 → c 0 ≠ 0 → c 35 ≠ 1 → c 33 ≠ 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k448 hu a0 a1 a3 a4
   k581 a0 a2 p0 a5 a6
  have k587:c 39 = 1 → c 46 = 2 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k576 hu a2
   let p1:=fun hu=>k341 a0 hu
   let p2:=fun hu=>k383 hu p0 p1
   let p3:=nn (fun hu=>k583 hu a1 a2)
   let p4:=fun hu=>k124 hu p3
   let p5:=fun hu=>k584 hu p4 a2
   let p6:=fun hu=>k187 hu a0
   let p7:=nn (fun hu=>k2 p4 p6 hu)
   let p8:=fun hu=>k140 p7 hu
   let p9:=fun hu=>k196 hu a1
   let p10:=fun hu=>k105 hu a1
   let p11:=nn (fun hu=>k513 p9 hu p0 p10 a2)
   let p12:=fun hu=>k165 hu p11
   let p13:=fun hu=>k162 hu p3
   let p14:=fun hu=>k316 hu a0
   let p15:=nn (fun hu=>k8 p13 p14 hu)
   let p16:=fun hu=>k311 p15 hu
   let p17:=fun hu=>k336 p11 hu
   let p18:=fun hu=>k170 a2 hu
   let p19:=nn (fun hu=>k108 p17 hu p18)
   let p20:=fun hu=>k349 hu p19
   let p21:=fun hu=>k494 hu a2
   let p22:=fun hu=>k510 hu p16 p20 p21
   let p23:=fun hu=>k532 hu p12 p22 p20
   let p24:=fun hu=>k78 p3 hu
   let p25:=fun hu=>k208 hu a1
   let p26:=fun hu=>k586 hu p8 p23 p4 p24 p12 p25
   let p27:=nn (fun hu=>k14 p5 p26 hu)
   let p28:=fun hu=>k245 p7 hu
   let p29:=fun hu=>k274 hu p3
   let p30:=nn (fun hu=>k585 p27 hu p28 a0 p23 p29 p12 p25 p2)
   let p31:=fun hu=>k325 p30 hu
   let p32:=nn (fun hu=>k59 hu p31 p8)
   let p33:=fun hu=>k306 p32 hu
   let p34:=fun hu=>k358 p27 hu
   let p35:=nn (fun hu=>k112 p33 hu p34)
   let p36:=fun hu=>k238 hu p35
   let p37:=fun hu=>k144 p32 hu
   let p38:=nn (fun hu=>k98 p37 p1 hu)
   let p39:=fun hu=>k152 hu p38
   k30 p2 p36 p39
  have k588:c 46 = 2 → c 40 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k576 hu a1
   let p1:=fun hu=>k120 hu a1
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k116 p2 hu
   let p4:=fun hu=>k383 hu p0 p3
   let p5:=fun hu=>k587 hu a0 a1
   let p6:=fun hu=>k332 hu a1
   let p7:=nn (fun hu=>k91 hu p5 p6)
   let p8:=fun hu=>k340 p7 hu
   let p9:=nn (fun hu=>k98 p8 p3 hu)
   let p10:=fun hu=>k152 hu p9
   let p11:=nn (fun hu=>k30 p4 hu p10)
   let p12:=fun hu=>k238 p11 hu
   let p13:=nn (fun hu=>k583 hu a0 a1)
   let p14:=fun hu=>k124 hu p13
   let p15:=fun hu=>k584 hu p14 a1
   let p16:=fun hu=>k146 hu p9
   let p17:=fun hu=>k196 hu a0
   let p18:=fun hu=>k105 hu a0
   let p19:=nn (fun hu=>k513 p17 hu p0 p18 a1)
   let p20:=fun hu=>k165 hu p19
   let p21:=fun hu=>k162 hu p13
   let p22:=fun hu=>k336 p19 hu
   let p23:=fun hu=>k170 a1 hu
   let p24:=nn (fun hu=>k108 p22 hu p23)
   let p25:=fun hu=>k131 hu p24
   let p26:=nn (fun hu=>k8 p21 p25 hu)
   let p27:=fun hu=>k311 p26 hu
   let p28:=fun hu=>k349 hu p24
   let p29:=fun hu=>k494 hu a1
   let p30:=fun hu=>k510 hu p27 p28 p29
   let p31:=fun hu=>k532 hu p20 p30 p28
   let p32:=fun hu=>k78 p13 hu
   let p33:=fun hu=>k208 hu a0
   let p34:=fun hu=>k586 hu p16 p31 p14 p32 p20 p33
   let p35:=nn (fun hu=>k14 p15 p34 hu)
   let p36:=fun hu=>k358 p35 hu
   let p37:=nn (fun hu=>k112 hu p12 p36)
   let p38:=fun hu=>k306 hu p37
   let p39:=nn (fun hu=>k59 p38 hu p16)
   let p40:=fun hu=>k325 hu p39
   let p41:=fun hu=>k322 p35 hu
   let p42:=nn (fun hu=>k48 hu p40 p41)
   let p43:=fun hu=>k228 hu p42
   let p44:=fun hu=>k139 hu p39
   let p45:=nn (fun hu=>k2 p14 p44 hu)
   let p46:=fun hu=>k245 p45 hu
   let p47:=nn (fun hu=>k25 p43 hu p46)
   let p48:=fun hu=>k278 p47 hu
   let p49:=fun hu=>k221 p35 hu
   let p50:=nn (fun hu=>k69 hu p48 p49)
   let p51:=fun hu=>k252 p50 hu
   let p52:=nn (fun hu=>k525 p15 p12 hu p33 p20 p45 p30 p28)
   let p53:=fun hu=>k271 p52 hu
   let p54:=fun hu=>k274 hu p13
   let p55:=fun hu=>k265 hu p47
   let p56:=nn (fun hu=>k18 p54 p55 hu)
   let p57:=fun hu=>k353 p56 hu
   k99 p51 p53 p57
  have k589:c 50 ≠ 1 → c 6 ≠ 0 → c 33 ≠ 0 → c 38 ≠ 1 → c 37 ≠ 2 → c 5 = 2 → c 0 = 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k358 a5 hu
   let p1:=nn (fun hu=>k112 hu a0 p0)
   let p2:=fun hu=>k306 hu p1
   let p3:=fun hu=>k140 a6 hu
   let p4:=nn (fun hu=>k59 p2 hu p3)
   let p5:=fun hu=>k325 hu p4
   let p6:=fun hu=>k322 a5 hu
   let p7:=nn (fun hu=>k48 hu p5 p6)
   let p8:=fun hu=>k228 hu p7
   let p9:=fun hu=>k245 a6 hu
   let p10:=nn (fun hu=>k25 p8 hu p9)
   let p11:=fun hu=>k265 hu p10
   let p12:=nn (fun hu=>k18 a1 p11 hu)
   let p13:=fun hu=>k353 p12 hu
   let p14:=fun hu=>k381 hu a2 a3 a4
   let p15:=fun hu=>k524 hu p13 p14 a7 a0 a6
   let p16:=fun hu=>k278 p10 hu
   let p17:=fun hu=>k221 a5 hu
   let p18:=nn (fun hu=>k69 hu p16 p17)
   let p19:=fun hu=>k252 p18 hu
   let p20:=nn (fun hu=>k99 p19 hu p13)
   let p21:=fun hu=>k271 hu p20
   k498 p15 a4 a2 p19 p17 a3 p21
  have k590:c 50 = 1 → c 25 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k576 hu a2
   let p1:=fun hu=>k120 hu a2
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k116 p2 hu
   let p4:=fun hu=>k383 hu p0 p3
   let p5:=fun hu=>k238 hu a0
   let p6:=nn (fun hu=>k30 p4 p5 hu)
   let p7:=fun hu=>k307 hu a0
   let p8:=nn (fun hu=>k59 hu p7 a1)
   let p9:=fun hu=>k144 p8 hu
   let p10:=nn (fun hu=>k98 p9 p3 hu)
   k152 p6 p10
  have k591:c 37 = 0 → c 29 ≠ 0 → c 12 ≠ 1 → c 30 ≠ 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k576 hu a4
   let p1:=fun hu=>k120 hu a4
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k344 p2 hu
   let p4:=nn (fun hu=>k572 hu p3)
   let p5:=fun hu=>k156 hu p4
   let p6:=fun hu=>k494 hu a4
   let p7:=fun hu=>k206 a0 hu
   let p8:=fun hu=>k588 hu a4
   let p9:=nn (fun hu=>k103 p7 hu p8)
   let p10:=fun hu=>k195 hu p9
   let p11:=nn (fun hu=>k64 a1 p10 hu)
   let p12:=fun hu=>k287 p11 hu
   let p13:=nn (fun hu=>k102 p6 hu p12)
   let p14:=fun hu=>k184 hu p13
   let p15:=fun hu=>k420 hu p5 p14
   let p16:=fun hu=>k428 hu p15 a3
   let p17:=nn (fun hu=>k514 p11 hu a2 p6)
   let p18:=fun hu=>k290 hu p17
   let p19:=fun hu=>k392 hu p14 p15 p18
   k425 a0 p16 p15 p19
  have k592:c 33 ≠ 0 → c 38 ≠ 1 → c 37 ≠ 2 → c 5 = 2 → c 0 = 2 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k140 a4 hu
   let p1:=fun hu=>k590 hu p0 a6
   let p2:=nn (fun hu=>k589 p1 hu a0 a1 a2 a3 a4 a5)
   let p3:=fun hu=>k351 p2 hu
   let p4:=fun hu=>k221 a3 hu
   let p5:=fun hu=>k274 p2 hu
   let p6:=fun hu=>k126 a4 hu
   let p7:=nn (fun hu=>k77 p5 hu p6)
   let p8:=fun hu=>k128 hu p7
   let p9:=fun hu=>k297 hu p2
   let p10:=fun hu=>k541 hu a6
   let p11:=nn (fun hu=>k11 p9 p10 hu)
   let p12:=fun hu=>k269 p11 hu
   let p13:=nn (fun hu=>k32 hu p8 p12)
   let p14:=fun hu=>k141 p13 hu
   let p15:=fun hu=>k381 hu a0 a1 a2
   let p16:=fun hu=>k591 hu p14 p8 p15 a6
   let p17:=nn (fun hu=>k85 p16 hu a2)
   let p18:=fun hu=>k295 hu p17
   let p19:=nn (fun hu=>k498 hu a2 a0 p3 p4 a1 p18)
   let p20:=fun hu=>k173 p11 hu
   let p21:=nn (fun hu=>k54 hu p18 p20)
   k255 p19 p21
  have k593:c 33 = 0 → c 37 ≠ 2 → c 6 ≠ 1 → c 35 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=fun hu=>k75 a0 hu
   let p2:=fun hu=>k444 hu a1 p0 p1
   let p3:=fun hu=>k588 hu a4
   let p4:=nn (fun hu=>k103 hu p2 p3)
   let p5:=fun hu=>k209 hu p4
   let p6:=fun hu=>k541 hu a4
   let p7:=nn (fun hu=>k11 p5 p6 hu)
   let p8:=fun hu=>k299 p7 hu
   let p9:=nn (fun hu=>k18 hu a2 p8)
   let p10:=fun hu=>k274 p9 hu
   let p11:=nn (fun hu=>k77 p10 hu a3)
   let p12:=fun hu=>k163 hu p11
   let p13:=fun hu=>k576 hu a4
   let p14:=nn (fun hu=>k513 hu p0 p13 p2 a4)
   let p15:=fun hu=>k128 hu p11
   let p16:=fun hu=>k494 hu a4
   let p17:=nn (fun hu=>k514 p14 hu p15 p16)
   let p18:=fun hu=>k311 hu p17
   let p19:=nn (fun hu=>k8 hu p12 p18)
   let p20:=fun hu=>k130 p19 hu
   let p21:=fun hu=>k333 hu a0
   let p22:=fun hu=>k290 hu p17
   let p23:=nn (fun hu=>k6 p21 hu p22)
   let p24:=fun hu=>k349 p23 hu
   let p25:=fun hu=>k170 a4 hu
   k108 p20 p24 p25
  have k594:c 23 ≠ 0 → c 28 ≠ 0 → c 12 ≠ 2 → c 2 ≠ 1 → c 33 ≠ 1 → c 17 ≠ 1 → c 38 ≠ 0 → c 37 ≠ 2 → c 5 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k427 hu a0 a7 a6 a4
   k577 a8 a5 p0 a6 a1 a2 a3 a0 a9
  have k595:c 46 ≠ 1 → c 35 = 1 → c 36 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 hu a1
   let p1:=fun hu=>k588 hu a3
   let p2:=nn (fun hu=>k103 hu a0 p1)
   let p3:=fun hu=>k280 hu p2
   let p4:=fun hu=>k576 hu a3
   let p5:=nn (fun hu=>k513 hu p3 p4 a0 a3)
   let p6:=fun hu=>k128 hu a1
   let p7:=fun hu=>k494 hu a3
   let p8:=nn (fun hu=>k514 p5 hu p6 p7)
   let p9:=fun hu=>k311 hu p8
   let p10:=nn (fun hu=>k8 hu p0 p9)
   let p11:=nn (fun hu=>k81 p3 hu a2)
   let p12:=fun hu=>k337 p11 hu
   let p13:=fun hu=>k170 a3 hu
   let p14:=nn (fun hu=>k108 hu p12 p13)
   k130 p10 p14
  have k596:c 35 = 1 → c 7 ≠ 0 → c 38 = 1 → c 33 ≠ 0 → c 37 ≠ 2 → c 31 ≠ 1 → c 8 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k198 hu a2
   let p1:=nn (fun hu=>k74 a3 p0 hu)
   let p2:=fun hu=>k167 p1 hu
   let p3:=nn (fun hu=>k595 hu a0 p2 a7)
   let p4:=nn (fun hu=>k444 p3 a4 hu p0)
   let p5:=fun hu=>k336 p4 hu
   let p6:=fun hu=>k170 a7 hu
   let p7:=nn (fun hu=>k108 p5 hu p6)
   let p8:=fun hu=>k349 hu p7
   let p9:=nn (fun hu=>k532 a2 a3 hu p8)
   let p10:=nn (fun hu=>k390 p3 p0 hu p2)
   let p11:=fun hu=>k90 hu a2
   let p12:=nn (fun hu=>k425 p10 hu p11 p0)
   let p13:=fun hu=>k205 hu p12
   let p14:=nn (fun hu=>k22 a1 hu p13)
   let p15:=fun hu=>k303 p14 hu
   let p16:=fun hu=>k78 hu a0
   let p17:=nn (fun hu=>k399 p3 hu p0 a5 p15 a6 p16 p13 p2)
   let p18:=fun hu=>k262 p17 hu
   let p19:=fun hu=>k494 hu a7
   k510 p9 p18 p8 p19
  have k597:c 37 ≠ 2 → c 5 = 2 → c 0 = 2 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k140 a2 hu
   let p1:=fun hu=>k590 hu p0 a4
   let p2:=fun hu=>k358 a1 hu
   let p3:=nn (fun hu=>k112 hu p1 p2)
   let p4:=fun hu=>k306 hu p3
   let p5:=nn (fun hu=>k59 p4 hu p0)
   let p6:=fun hu=>k325 hu p5
   let p7:=fun hu=>k322 a1 hu
   let p8:=nn (fun hu=>k48 hu p6 p7)
   let p9:=fun hu=>k228 hu p8
   let p10:=fun hu=>k245 a2 hu
   let p11:=nn (fun hu=>k25 p9 hu p10)
   let p12:=fun hu=>k278 p11 hu
   let p13:=fun hu=>k221 a1 hu
   let p14:=nn (fun hu=>k69 hu p12 p13)
   let p15:=fun hu=>k252 p14 hu
   let p16:=fun hu=>k265 hu p11
   let p17:=fun hu=>k126 a2 hu
   let p18:=fun hu=>k593 hu a0 p16 p17 a4
   let p19:=nn (fun hu=>k592 p18 hu a0 a1 a2 a3 a4)
   let p20:=fun hu=>k176 hu p19
   let p21:=fun hu=>k314 a1 hu
   let p22:=fun hu=>k90 hu p19
   let p23:=fun hu=>k552 hu p20 p21 p22
   let p24:=fun hu=>k596 hu p23 p19 p18 a0 p12 p9 a4
   let p25:=nn (fun hu=>k77 hu p24 p17)
   let p26:=fun hu=>k274 hu p25
   let p27:=nn (fun hu=>k18 p26 p16 hu)
   let p28:=fun hu=>k353 p27 hu
   let p29:=nn (fun hu=>k99 p15 hu p28)
   let p30:=fun hu=>k271 hu p29
   let p31:=fun hu=>k588 hu a4
   let p32:=fun hu=>k541 hu a4
   let p33:=fun hu=>k299 hu p27
   let p34:=nn (fun hu=>k11 hu p32 p33)
   let p35:=fun hu=>k171 p34 hu
   let p36:=fun hu=>k198 hu p19
   let p37:=fun hu=>k427 hu p35 a0 p22 p36
   let p38:=nn (fun hu=>k445 p31 p37 p35 p32 hu p20 p36 p22)
   let p39:=fun hu=>k336 p38 hu
   let p40:=fun hu=>k170 a4 hu
   let p41:=nn (fun hu=>k108 p39 hu p40)
   let p42:=fun hu=>k349 hu p41
   let p43:=nn (fun hu=>k525 a3 p1 p30 a0 p18 a2 hu p42)
   let p44:=fun hu=>k162 hu p25
   let p45:=fun hu=>k131 hu p41
   let p46:=nn (fun hu=>k8 p44 p45 hu)
   let p47:=fun hu=>k311 p46 hu
   let p48:=fun hu=>k494 hu a4
   k510 p43 p47 p42 p48
  have k598:c 6 = 2 → c 23 ≠ 2 → c 43 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu a0
   let p1:=nn (fun hu=>k11 hu a3 p0)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k353 a0 hu
   let p4:=nn (fun hu=>k99 a2 hu p3)
   let p5:=fun hu=>k271 hu p4
   k54 p2 p5 a1
  have k599:c 29 ≠ 2 → c 36 ≠ 0 → c 29 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k64 a2 hu a0)
   let p1:=fun hu=>k195 p0 hu
   let p2:=nn (fun hu=>k513 a0 a1 hu p1 a3)
   k576 p2 a3
  have k600:c 33 = 0 → c 29 ≠ 0 → c 2 ≠ 1 → c 12 ≠ 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k599 hu p0 a1 a4)
   let p2:=fun hu=>k494 hu a4
   let p3:=nn (fun hu=>k514 p1 hu a3 p2)
   let p4:=fun hu=>k311 hu p3
   let p5:=nn (fun hu=>k8 hu a2 p4)
   let p6:=fun hu=>k130 p5 hu
   let p7:=fun hu=>k333 hu a0
   let p8:=fun hu=>k290 hu p3
   let p9:=nn (fun hu=>k6 p7 hu p8)
   let p10:=fun hu=>k349 p9 hu
   let p11:=fun hu=>k170 a4 hu
   k108 p6 p10 p11
  have k601:c 28 = 2 → c 33 = 1 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k494 hu a2
   let p1:=fun hu=>k214 a0 hu
   let p2:=nn (fun hu=>k102 p0 hu p1)
   let p3:=fun hu=>k184 hu p2
   let p4:=fun hu=>k290 hu a0
   let p5:=nn (fun hu=>k392 a1 p3 hu p4)
   let p6:=nn (fun hu=>k420 p5 hu p3)
   let p7:=fun hu=>k576 hu a2
   let p8:=fun hu=>k120 hu a2
   let p9:=nn (fun hu=>k52 p7 hu p8)
   let p10:=fun hu=>k344 p9 hu
   let p11:=nn (fun hu=>k572 hu p10)
   k156 p6 p11
  have k602:c 5 = 2 → c 0 = 2 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k576 hu a3
   let p1:=fun hu=>k494 hu a3
   let p2:=fun hu=>k140 a1 hu
   let p3:=fun hu=>k590 hu p2 a3
   let p4:=fun hu=>k358 a0 hu
   let p5:=nn (fun hu=>k112 hu p3 p4)
   let p6:=fun hu=>k306 hu p5
   let p7:=nn (fun hu=>k59 p6 hu p2)
   let p8:=fun hu=>k325 hu p7
   let p9:=fun hu=>k322 a0 hu
   let p10:=nn (fun hu=>k48 hu p8 p9)
   let p11:=fun hu=>k228 hu p10
   let p12:=fun hu=>k245 a1 hu
   let p13:=nn (fun hu=>k25 p11 hu p12)
   let p14:=fun hu=>k265 hu p13
   let p15:=nn (fun hu=>k597 hu a0 a1 a2 a3)
   let p16:=fun hu=>k296 hu p15
   let p17:=fun hu=>k278 p13 hu
   let p18:=fun hu=>k221 a0 hu
   let p19:=nn (fun hu=>k69 hu p17 p18)
   let p20:=fun hu=>k252 p19 hu
   let p21:=fun hu=>k541 hu a3
   let p22:=fun hu=>k598 hu p16 p20 p21
   let p23:=nn (fun hu=>k18 hu p14 p22)
   let p24:=fun hu=>k274 p23 hu
   let p25:=fun hu=>k126 a1 hu
   let p26:=nn (fun hu=>k77 p24 hu p25)
   let p27:=fun hu=>k128 hu p26
   let p28:=fun hu=>k297 hu p23
   let p29:=nn (fun hu=>k11 p28 p21 hu)
   let p30:=fun hu=>k269 p29 hu
   let p31:=nn (fun hu=>k32 hu p27 p30)
   let p32:=fun hu=>k260 p31 hu
   let p33:=fun hu=>k141 p31 hu
   let p34:=fun hu=>k163 hu p26
   let p35:=fun hu=>k600 hu p33 p34 p27 a3
   let p36:=fun hu=>k227 hu p15
   let p37:=nn (fun hu=>k74 p35 hu p36)
   let p38:=fun hu=>k601 hu p37 a3
   let p39:=nn (fun hu=>k62 p32 hu p38)
   let p40:=fun hu=>k213 p39 hu
   let p41:=nn (fun hu=>k102 p1 p40 hu)
   let p42:=fun hu=>k123 hu p41
   let p43:=fun hu=>k514 hu p38 p27 p1
   let p44:=nn (fun hu=>k64 p33 hu p43)
   let p45:=fun hu=>k241 hu p44
   k435 a3 p0 p42 p45
  have k603:c 6 = 2 → c 23 ≠ 0 → c 38 ≠ 1 → c 33 ≠ 0 → c 5 = 1 → c 50 ≠ 1 → c 0 = 2 → c 5 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k353 a0 hu
   let p1:=nn (fun hu=>k581 a4 a2 p0 a3 hu)
   let p2:=fun hu=>k296 hu p1
   let p3:=nn (fun hu=>k54 a1 hu p2)
   let p4:=fun hu=>k256 hu p3
   let p5:=nn (fun hu=>k598 a0 p2 hu a8)
   let p6:=fun hu=>k345 hu p5
   let p7:=fun hu=>k190 a4 hu
   let p8:=nn (fun hu=>k57 p6 p7 hu)
   let p9:=fun hu=>k304 hu p8
   let p10:=nn (fun hu=>k22 hu p4 p9)
   let p11:=fun hu=>k203 p10 hu
   let p12:=fun hu=>k224 hu p1
   let p13:=nn (fun hu=>k44 p11 hu p12)
   let p14:=fun hu=>k291 p10 hu
   let p15:=nn (fun hu=>k517 a4 p14 hu)
   k136 p13 p15
  have k604:c 4 = 0 → c 38 ≠ 1 → c 33 ≠ 0 → c 5 = 1 → c 50 ≠ 1 → c 0 = 2 → c 5 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=fun hu=>k140 a5 hu
   let p2:=fun hu=>k4 hu a5
   let p3:=fun hu=>k297 a0 hu
   let p4:=fun hu=>k603 hu p0 a1 a2 a3 a4 a5 a6 a7
   let p5:=nn (fun hu=>k18 p3 hu p4)
   let p6:=fun hu=>k275 p5 hu
   let p7:=fun hu=>k448 hu a3 p1 p2 p6
   let p8:=nn (fun hu=>k581 a3 a1 p7 a2 hu)
   let p9:=fun hu=>k296 hu p8
   let p10:=nn (fun hu=>k54 p0 hu p9)
   let p11:=fun hu=>k256 hu p10
   let p12:=fun hu=>k352 p5 hu
   let p13:=nn (fun hu=>k99 hu p12 p7)
   let p14:=fun hu=>k345 hu p13
   let p15:=fun hu=>k190 a3 hu
   let p16:=nn (fun hu=>k57 p14 p15 hu)
   let p17:=fun hu=>k304 hu p16
   let p18:=nn (fun hu=>k22 hu p11 p17)
   let p19:=fun hu=>k203 p18 hu
   let p20:=fun hu=>k224 hu p8
   let p21:=nn (fun hu=>k44 p19 hu p20)
   let p22:=fun hu=>k291 p18 hu
   let p23:=nn (fun hu=>k517 a3 p22 hu)
   k136 p21 p23
  have k605:c 6 = 1 → c 17 ≠ 2 → c 23 ≠ 2 → c 5 = 1 → c 50 ≠ 1 → c 0 = 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k352 a0 hu
   let p1:=fun hu=>k140 a5 hu
   let p2:=fun hu=>k4 hu a5
   let p3:=fun hu=>k275 a0 hu
   let p4:=fun hu=>k448 hu a3 p1 p2 p3
   let p5:=nn (fun hu=>k99 hu p0 p4)
   let p6:=fun hu=>k270 hu p5
   let p7:=nn (fun hu=>k54 p6 hu a2)
   let p8:=fun hu=>k256 hu p7
   let p9:=fun hu=>k345 hu p5
   let p10:=fun hu=>k190 a3 hu
   let p11:=nn (fun hu=>k57 p9 p10 hu)
   let p12:=fun hu=>k304 hu p11
   let p13:=nn (fun hu=>k22 hu p8 p12)
   let p14:=fun hu=>k203 p13 hu
   let p15:=nn (fun hu=>k44 p14 hu a1)
   let p16:=fun hu=>k291 p13 hu
   let p17:=nn (fun hu=>k517 a3 p16 hu)
   k136 p15 p17
  have k606:c 12 ≠ 1 → c 29 ≠ 1 → c 12 ≠ 2 → c 28 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k32 hu a0 a2)
   let p1:=fun hu=>k141 p0 hu
   let p2:=fun hu=>k514 hu a3 a0 a4
   k64 p1 a1 p2
  have k607:c 35 ≠ 1 → c 6 ≠ 2 → c 23 ≠ 2 → c 38 ≠ 1 → c 33 ≠ 0 → c 5 = 1 → c 50 ≠ 1 → c 0 = 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k126 a7 hu
   let p1:=nn (fun hu=>k77 hu a0 p0)
   let p2:=fun hu=>k274 hu p1
   let p3:=fun hu=>k140 a7 hu
   let p4:=fun hu=>k4 hu a7
   let p5:=fun hu=>k448 hu a5 p3 p4 a0
   let p6:=nn (fun hu=>k581 a5 a3 p5 a4 hu)
   let p7:=fun hu=>k224 hu p6
   let p8:=fun hu=>k605 hu p7 a2 a5 a6 a7 a8
   k18 p2 p8 a1
  have k608:c 38 ≠ 1 → c 33 ≠ 0 → c 28 ≠ 2 → c 0 = 2 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k602 hu a3 a4 a5
   let p1:=nn (fun hu=>k14 a4 hu p0)
   let p2:=fun hu=>k140 a3 hu
   let p3:=fun hu=>k590 hu p2 a5
   let p4:=fun hu=>k541 hu a5
   let p5:=fun hu=>k604 hu a0 a1 p1 p3 a3 a4 p4
   let p6:=nn (fun hu=>k11 p5 p4 hu)
   let p7:=fun hu=>k299 p6 hu
   let p8:=fun hu=>k173 p6 hu
   let p9:=nn (fun hu=>k607 hu p7 p8 a0 a1 p1 p3 a3 a4)
   let p10:=fun hu=>k128 hu p9
   let p11:=fun hu=>k494 hu a5
   let p12:=fun hu=>k514 hu a2 p10 p11
   let p13:=fun hu=>k576 hu a5
   let p14:=fun hu=>k269 p6 hu
   let p15:=nn (fun hu=>k606 p10 hu p14 a2 p11)
   let p16:=fun hu=>k195 p15 hu
   let p17:=nn (fun hu=>k513 p12 hu p13 p16 a5)
   let p18:=nn (fun hu=>k595 p16 p9 hu a5)
   k83 p17 p18
  have k609:c 1 ≠ 1 → c 38 = 1 → c 33 ≠ 0 → c 28 ≠ 2 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k510 hu a3 a0 a4
   k532 a1 a2 p0 a0
  have k610:c 33 ≠ 0 → c 28 ≠ 2 → c 0 = 2 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k602 hu a2 a3 a4
   let p1:=nn (fun hu=>k14 a3 hu p0)
   let p2:=fun hu=>k541 hu a4
   let p3:=fun hu=>k140 a2 hu
   let p4:=fun hu=>k4 hu a2
   let p5:=nn (fun hu=>k608 hu a0 a1 a2 a3 a4)
   let p6:=fun hu=>k198 hu p5
   let p7:=nn (fun hu=>k74 a0 p6 hu)
   let p8:=fun hu=>k227 p7 hu
   let p9:=fun hu=>k494 hu a4
   let p10:=nn (fun hu=>k609 hu p5 a0 a1 p9)
   let p11:=fun hu=>k349 p10 hu
   let p12:=fun hu=>k170 a4 hu
   let p13:=nn (fun hu=>k108 hu p11 p12)
   let p14:=fun hu=>k336 hu p13
   let p15:=fun hu=>k444 hu p8 p14 p6
   let p16:=fun hu=>k167 p7 hu
   let p17:=fun hu=>k595 p15 hu p16 a4
   let p18:=fun hu=>k576 hu a4
   let p19:=nn (fun hu=>k513 hu p14 p18 p15 a4)
   let p20:=nn (fun hu=>k514 p19 a1 hu p9)
   let p21:=fun hu=>k35 p20 hu
   let p22:=fun hu=>k176 hu p5
   let p23:=fun hu=>k90 hu p5
   let p24:=fun hu=>k66 hu p19
   k450 p1 p2 p3 p4 p17 p21 p14 p22 p6 p23 p24
  have k611:c 35 ≠ 1 → c 43 ≠ 0 → c 33 = 0 → c 5 = 1 → c 25 ≠ 2 → c 35 ≠ 2 → c 0 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k77 hu a0 a5)
   let p1:=fun hu=>k274 hu p0
   let p2:=fun hu=>k448 hu a3 a4 a6 a0
   let p3:=nn (fun hu=>k99 a1 hu p2)
   let p4:=fun hu=>k352 hu p3
   let p5:=nn (fun hu=>k18 p1 p4 hu)
   let p6:=nn (fun hu=>k593 a2 hu p4 a5 a7)
   let p7:=fun hu=>k296 hu p6
   let p8:=fun hu=>k541 hu a7
   k598 p5 p7 a1 p8
  have k612:c 43 ≠ 0 → c 33 = 0 → c 28 ≠ 2 → c 5 = 1 → c 25 ≠ 2 → c 35 ≠ 2 → c 0 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k611 hu a0 a1 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k275 hu p0
   let p2:=nn (fun hu=>k593 a1 hu p1 a5 a7)
   let p3:=fun hu=>k296 hu p2
   let p4:=fun hu=>k541 hu a7
   let p5:=fun hu=>k598 hu p3 a0 p4
   let p6:=nn (fun hu=>k18 hu p1 p5)
   let p7:=fun hu=>k297 hu p6
   let p8:=fun hu=>k128 hu p0
   let p9:=fun hu=>k494 hu a7
   let p10:=fun hu=>k514 hu a2 p8 p9
   let p11:=fun hu=>k165 a1 hu
   let p12:=nn (fun hu=>k599 p10 p11 hu a7)
   let p13:=fun hu=>k65 p12 hu
   let p14:=nn (fun hu=>k606 p8 p13 hu a2 p9)
   let p15:=fun hu=>k269 hu p14
   k11 p7 p4 p15
  have k613:c 28 ≠ 2 → c 0 = 2 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k610 hu a0 a1 a2 a3)
   let p1:=fun hu=>k602 hu a1 a2 a3
   let p2:=nn (fun hu=>k14 a2 hu p1)
   let p3:=fun hu=>k140 a1 hu
   let p4:=fun hu=>k126 a1 hu
   let p5:=fun hu=>k4 hu a1
   let p6:=nn (fun hu=>k612 hu p0 a0 p2 p3 p4 p5 a3)
   let p7:=fun hu=>k100 p6 hu
   let p8:=fun hu=>k190 p2 hu
   let p9:=fun hu=>k588 hu a3
   let p10:=fun hu=>k541 hu a3
   let p11:=fun hu=>k165 p0 hu
   let p12:=fun hu=>k75 p0 hu
   let p13:=fun hu=>k197 p0 hu
   let p14:=nn (fun hu=>k449 p6 p8 p9 p10 p11 hu p12 p13)
   let p15:=fun hu=>k136 p14 hu
   let p16:=fun hu=>k590 hu p3 a3
   let p17:=fun hu=>k524 hu p7 p15 a2 p16 a1
   let p18:=fun hu=>k204 hu p14
   let p19:=fun hu=>k345 hu p6
   let p20:=nn (fun hu=>k57 p19 p8 hu)
   let p21:=fun hu=>k304 hu p20
   k22 p17 p18 p21
  have k614:c 33 = 0 → c 0 = 2 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k602 hu a1 a2 a3
   let p1:=nn (fun hu=>k14 a2 hu p0)
   let p2:=fun hu=>k140 a1 hu
   let p3:=fun hu=>k4 hu a1
   let p4:=fun hu=>k333 hu a0
   let p5:=nn (fun hu=>k613 hu a1 a2 a3)
   let p6:=fun hu=>k290 hu p5
   let p7:=nn (fun hu=>k6 p4 hu p6)
   let p8:=fun hu=>k349 p7 hu
   let p9:=fun hu=>k170 a3 hu
   let p10:=nn (fun hu=>k108 hu p8 p9)
   let p11:=fun hu=>k130 hu p10
   let p12:=fun hu=>k311 hu p5
   let p13:=nn (fun hu=>k8 p11 hu p12)
   let p14:=fun hu=>k163 p13 hu
   let p15:=fun hu=>k448 hu p1 p2 p3 p14
   let p16:=fun hu=>k126 a1 hu
   let p17:=nn (fun hu=>k611 p14 hu a0 p1 p2 p16 p3 a3)
   let p18:=fun hu=>k190 p1 hu
   let p19:=fun hu=>k588 hu a3
   let p20:=fun hu=>k541 hu a3
   let p21:=fun hu=>k165 a0 hu
   let p22:=fun hu=>k75 a0 hu
   let p23:=fun hu=>k197 a0 hu
   let p24:=nn (fun hu=>k449 p17 p18 p19 p20 p21 hu p22 p23)
   let p25:=fun hu=>k136 p24 hu
   let p26:=fun hu=>k590 hu p2 a3
   let p27:=fun hu=>k524 hu p15 p25 a2 p26 a1
   let p28:=fun hu=>k204 hu p24
   let p29:=fun hu=>k345 hu p17
   let p30:=nn (fun hu=>k57 p29 p18 hu)
   let p31:=fun hu=>k304 hu p30
   k22 p27 p28 p31
  have k615:c 36 ≠ 0 → c 17 ≠ 1 → c 37 ≠ 2 → c 36 ≠ 2 → c 38 ≠ 0 → c 33 ≠ 1 → c 12 ≠ 2 → c 5 = 1 → c 25 ≠ 2 → c 0 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k541 hu a10
   let p1:=nn (fun hu=>k81 a0 hu a3)
   let p2:=fun hu=>k281 p1 hu
   let p3:=fun hu=>k595 p2 hu a3 a10
   let p4:=fun hu=>k461 a7 a8 hu
   let p5:=nn (fun hu=>k513 hu a0 p4 p2 a10)
   let p6:=fun hu=>k66 hu p5
   k450 a7 p0 a8 a9 p3 a6 a0 a1 a5 a4 p6
  have k616:c 0 = 2 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k613 hu a0 a1 a2)
   let p1:=fun hu=>k262 hu p0
   let p2:=fun hu=>k576 hu a2
   let p3:=fun hu=>k120 hu a2
   let p4:=nn (fun hu=>k52 p2 hu p3)
   let p5:=fun hu=>k344 p4 hu
   let p6:=nn (fun hu=>k572 hu p5)
   let p7:=fun hu=>k156 hu p6
   let p8:=fun hu=>k494 hu a2
   let p9:=fun hu=>k214 p0 hu
   let p10:=nn (fun hu=>k102 p8 hu p9)
   let p11:=fun hu=>k184 hu p10
   let p12:=fun hu=>k420 hu p7 p11
   let p13:=fun hu=>k614 hu a0 a1 a2
   let p14:=fun hu=>k601 p0 hu a2
   let p15:=nn (fun hu=>k74 p13 p14 hu)
   let p16:=fun hu=>k199 p15 hu
   let p17:=nn (fun hu=>k89 p12 hu p16)
   let p18:=fun hu=>k176 hu p17
   let p19:=fun hu=>k227 p15 hu
   let p20:=fun hu=>k167 p15 hu
   let p21:=fun hu=>k602 hu a0 a1 a2
   let p22:=nn (fun hu=>k14 a1 hu p21)
   let p23:=fun hu=>k140 a0 hu
   let p24:=fun hu=>k4 hu a0
   let p25:=nn (fun hu=>k615 hu p18 p19 p20 p12 p14 p1 p22 p23 p24 a2)
   let p26:=fun hu=>k336 p25 hu
   let p27:=fun hu=>k170 a2 hu
   let p28:=nn (fun hu=>k108 p26 hu p27)
   let p29:=fun hu=>k131 hu p28
   let p30:=fun hu=>k63 hu p0
   let p31:=fun hu=>k454 hu p1 p29 p30
   let p32:=fun hu=>k126 a0 hu
   let p33:=nn (fun hu=>k77 p31 hu p32)
   let p34:=fun hu=>k275 hu p33
   let p35:=fun hu=>k541 hu a2
   let p36:=fun hu=>k395 hu p1 p35 p31
   let p37:=nn (fun hu=>k18 hu p34 p36)
   let p38:=fun hu=>k280 p25 hu
   let p39:=fun hu=>k588 hu a2
   let p40:=nn (fun hu=>k103 p38 hu p39)
   let p41:=nn (fun hu=>k390 p40 p14 hu p20)
   let p42:=fun hu=>k294 hu p41
   let p43:=fun hu=>k190 p22 hu
   let p44:=nn (fun hu=>k425 p41 hu p12 p14)
   let p45:=fun hu=>k205 hu p44
   let p46:=fun hu=>k394 hu p42 p43 p45
   let p47:=fun hu=>k220 p22 hu
   let p48:=nn (fun hu=>k397 p36 p46 p42 p35 p47 hu)
   k264 p37 p48
  have k617:c 0 ≠ 0 → c 25 ≠ 2 → c 1 ≠ 1 → c 2 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 0 → c 5 = 1 → c 0 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k2 a0 hu a7)
   let p1:=fun hu=>k187 p0 hu
   let p2:=fun hu=>k332 hu a8
   let p3:=nn (fun hu=>k91 hu p1 p2)
   let p4:=fun hu=>k315 hu p3
   let p5:=fun hu=>k125 p0 hu
   let p6:=fun hu=>k448 hu a6 a1 a0 p5
   let p7:=nn (fun hu=>k581 a6 hu p6 a5 a4)
   let p8:=fun hu=>k494 hu a8
   let p9:=nn (fun hu=>k609 a2 p7 a5 hu p8)
   let p10:=fun hu=>k311 hu p9
   k8 p4 a3 p10
  have k618:c 12 ≠ 2 → c 0 = 0 → c 36 = 0 → c 33 ≠ 1 → c 5 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k280 a2 hu
   let p1:=fun hu=>k588 hu a5
   let p2:=nn (fun hu=>k103 p0 hu p1)
   let p3:=fun hu=>k195 hu p2
   let p4:=fun hu=>k336 a2 hu
   let p5:=fun hu=>k170 a5 hu
   let p6:=nn (fun hu=>k108 p4 hu p5)
   let p7:=fun hu=>k349 hu p6
   let p8:=fun hu=>k165 hu a2
   let p9:=nn (fun hu=>k74 p8 a3 hu)
   let p10:=fun hu=>k335 hu p9
   let p11:=nn (fun hu=>k6 hu p7 p10)
   let p12:=fun hu=>k288 p11 hu
   let p13:=fun hu=>k243 a1 hu
   let p14:=fun hu=>k124 a1 hu
   let p15:=fun hu=>k220 a4 hu
   let p16:=fun hu=>k190 a4 hu
   let p17:=fun hu=>k83 a2 hu
   let p18:=nn (fun hu=>k424 p2 a0 hu p13 p14 p15 p16 a3 p17)
   let p19:=fun hu=>k576 hu a5
   let p20:=fun hu=>k120 hu a5
   let p21:=nn (fun hu=>k52 p19 hu p20)
   let p22:=fun hu=>k344 p21 hu
   let p23:=nn (fun hu=>k572 hu p22)
   let p24:=fun hu=>k156 hu p23
   let p25:=nn (fun hu=>k420 p18 p24 hu)
   let p26:=fun hu=>k184 p25 hu
   let p27:=fun hu=>k400 hu a0 p12 p26
   let p28:=fun hu=>k200 hu a2
   let p29:=nn (fun hu=>k416 p3 p27 hu p28 p26)
   let p30:=fun hu=>k160 p25 hu
   let p31:=fun hu=>k39 p25 hu
   let p32:=fun hu=>k494 hu a5
   k527 p29 p30 p31 p32
  have k619:c 0 = 0 → c 36 = 0 → c 33 ≠ 1 → c 5 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k541 hu a4
   let p1:=nn (fun hu=>k618 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k269 hu p1
   let p3:=nn (fun hu=>k11 hu p0 p2)
   let p4:=fun hu=>k297 p3 hu
   let p5:=fun hu=>k124 a0 hu
   let p6:=fun hu=>k129 p1 hu
   let p7:=nn (fun hu=>k77 p5 hu p6)
   let p8:=fun hu=>k275 hu p7
   let p9:=fun hu=>k165 hu a1
   let p10:=fun hu=>k262 p1 hu
   let p11:=fun hu=>k336 a1 hu
   let p12:=fun hu=>k170 a4 hu
   let p13:=nn (fun hu=>k108 p11 hu p12)
   let p14:=fun hu=>k349 hu p13
   let p15:=fun hu=>k494 hu a4
   let p16:=fun hu=>k510 hu p10 p14 p15
   let p17:=fun hu=>k532 hu p9 p16 p14
   let p18:=nn (fun hu=>k74 p9 a2 hu)
   let p19:=fun hu=>k227 p18 hu
   let p20:=nn (fun hu=>k581 a3 p17 hu p9 p19)
   let p21:=fun hu=>k353 hu p20
   k18 p4 p8 p21
  have k620:c 36 = 0 → c 33 ≠ 1 → c 5 = 1 → c 0 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k619 hu a0 a1 a2 a4
   let p1:=nn (fun hu=>k2 p0 hu a3)
   let p2:=fun hu=>k187 p1 hu
   let p3:=fun hu=>k332 hu a4
   let p4:=nn (fun hu=>k91 hu p2 p3)
   let p5:=fun hu=>k340 p4 hu
   let p6:=fun hu=>k576 hu a4
   let p7:=fun hu=>k120 hu a4
   let p8:=nn (fun hu=>k52 p6 hu p7)
   let p9:=fun hu=>k116 p8 hu
   let p10:=fun hu=>k336 a0 hu
   let p11:=fun hu=>k170 a4 hu
   let p12:=nn (fun hu=>k108 p10 hu p11)
   let p13:=fun hu=>k349 hu p12
   let p14:=fun hu=>k131 hu p12
   let p15:=fun hu=>k165 hu a0
   let p16:=nn (fun hu=>k74 p15 a1 hu)
   let p17:=fun hu=>k227 p16 hu
   let p18:=nn (fun hu=>k617 p0 hu p13 p14 p17 p15 a2 a3 a4)
   let p19:=fun hu=>k146 p18 hu
   k98 p5 p9 p19
  have k621:c 33 ≠ 0 → c 46 ≠ 1 → c 37 ≠ 2 → c 35 ≠ 0 → c 2 ≠ 1 → c 36 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k480 hu a0 a2 a1
   let p1:=fun hu=>k595 a1 hu p0 a6
   let p2:=nn (fun hu=>k77 a3 p1 hu)
   let p3:=fun hu=>k164 hu p2
   let p4:=nn (fun hu=>k8 hu a4 p3)
   let p5:=nn (fun hu=>k81 a5 hu p0)
   let p6:=fun hu=>k337 p5 hu
   let p7:=fun hu=>k170 a6 hu
   let p8:=nn (fun hu=>k108 hu p6 p7)
   k130 p4 p8
  have k622:c 37 ≠ 2 → c 35 ≠ 0 → c 2 ≠ 1 → c 36 ≠ 0 → c 33 ≠ 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k444 hu a0 a3 a4
   let p1:=nn (fun hu=>k621 hu p0 a0 a1 a2 a3 a5)
   let p2:=fun hu=>k333 hu p1
   let p3:=fun hu=>k588 hu a5
   let p4:=nn (fun hu=>k103 hu p0 p3)
   let p5:=fun hu=>k194 hu p4
   let p6:=nn (fun hu=>k600 p1 p5 a2 hu a5)
   let p7:=fun hu=>k128 p6 hu
   let p8:=nn (fun hu=>k77 a1 p7 hu)
   let p9:=fun hu=>k164 hu p8
   let p10:=nn (fun hu=>k8 hu a2 p9)
   let p11:=fun hu=>k130 p10 hu
   let p12:=fun hu=>k170 a5 hu
   let p13:=nn (fun hu=>k108 p11 hu p12)
   let p14:=fun hu=>k349 hu p13
   let p15:=fun hu=>k309 p10 hu
   let p16:=fun hu=>k261 p6 hu
   let p17:=nn (fun hu=>k62 p15 p16 hu)
   let p18:=fun hu=>k290 hu p17
   k6 p2 p14 p18
  have k623:c 35 = 2 → c 28 ≠ 2 → c 33 = 0 → c 2 ≠ 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k164 hu a0
   let p1:=nn (fun hu=>k8 hu a3 p0)
   let p2:=fun hu=>k309 p1 hu
   let p3:=nn (fun hu=>k62 p2 hu a1)
   let p4:=fun hu=>k261 hu p3
   let p5:=fun hu=>k494 hu a4
   let p6:=fun hu=>k514 hu a1 p4 p5
   let p7:=fun hu=>k165 a2 hu
   let p8:=fun hu=>k129 hu a0
   let p9:=fun hu=>k213 p3 hu
   let p10:=fun hu=>k400 hu p8 p2 p9
   k599 p6 p7 p10 a4
  have k624:c 28 ≠ 2 → c 35 ≠ 0 → c 2 ≠ 1 → c 36 ≠ 0 → c 33 ≠ 1 → c 5 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k541 hu a6
   let p1:=nn (fun hu=>k622 hu a1 a2 a3 a4 a6)
   let p2:=fun hu=>k227 hu p1
   let p3:=nn (fun hu=>k74 hu a4 p2)
   let p4:=fun hu=>k623 hu a0 p3 a2 a6
   let p5:=nn (fun hu=>k77 a1 hu p4)
   let p6:=fun hu=>k128 hu p5
   let p7:=fun hu=>k494 hu a6
   let p8:=fun hu=>k514 hu a0 p6 p7
   let p9:=nn (fun hu=>k599 p8 a3 hu a6)
   let p10:=fun hu=>k65 p9 hu
   let p11:=nn (fun hu=>k606 p6 p10 hu a0 p7)
   let p12:=fun hu=>k269 hu p11
   let p13:=nn (fun hu=>k11 hu p0 p12)
   let p14:=fun hu=>k171 p13 hu
   let p15:=fun hu=>k296 hu p1
   let p16:=nn (fun hu=>k54 p14 hu p15)
   let p17:=fun hu=>k256 hu p16
   let p18:=fun hu=>k297 p13 hu
   let p19:=fun hu=>k275 hu p5
   let p20:=nn (fun hu=>k18 p18 p19 hu)
   let p21:=nn (fun hu=>k598 p20 p15 hu p0)
   let p22:=fun hu=>k345 hu p21
   let p23:=fun hu=>k190 a5 hu
   let p24:=nn (fun hu=>k57 p22 p23 hu)
   let p25:=fun hu=>k304 hu p24
   let p26:=nn (fun hu=>k22 hu p17 p25)
   let p27:=fun hu=>k588 hu a6
   let p28:=fun hu=>k197 p3 hu
   let p29:=nn (fun hu=>k449 p21 p23 p27 p0 a3 hu a4 p28)
   let p30:=fun hu=>k136 p29 hu
   let p31:=nn (fun hu=>k517 a5 hu p30)
   k291 p26 p31
  have k625:c 39 = 1 → c 33 ≠ 1 → c 5 = 1 → c 0 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k187 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a3)
   let p2:=fun hu=>k124 p1 hu
   let p3:=fun hu=>k316 hu a0
   let p4:=fun hu=>k620 hu a1 a2 a3 a4
   let p5:=nn (fun hu=>k622 hu p2 p3 p4 a1 a4)
   let p6:=fun hu=>k227 hu p5
   let p7:=nn (fun hu=>k74 hu a1 p6)
   let p8:=fun hu=>k333 hu p7
   let p9:=nn (fun hu=>k624 hu p2 p3 p4 a1 a2 a4)
   let p10:=fun hu=>k290 hu p9
   let p11:=nn (fun hu=>k6 p8 hu p10)
   let p12:=fun hu=>k311 hu p9
   let p13:=nn (fun hu=>k8 hu p3 p12)
   let p14:=fun hu=>k130 p13 hu
   let p15:=fun hu=>k170 a4 hu
   let p16:=nn (fun hu=>k108 p14 hu p15)
   k349 p11 p16
  have k626:c 43 = 0 → c 38 ≠ 0 → c 36 ≠ 0 → c 33 ≠ 1 → c 5 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k588 hu a5
   let p1:=fun hu=>k345 hu a0
   let p2:=fun hu=>k190 a4 hu
   let p3:=nn (fun hu=>k57 p1 p2 hu)
   let p4:=fun hu=>k304 hu p3
   let p5:=fun hu=>k270 hu a0
   let p6:=fun hu=>k541 hu a5
   let p7:=nn (fun hu=>k445 p0 p4 p5 p6 a2 hu a3 a1)
   let p8:=fun hu=>k204 hu p7
   let p9:=nn (fun hu=>k22 hu p8 p4)
   let p10:=fun hu=>k136 p7 hu
   let p11:=nn (fun hu=>k517 a4 hu p10)
   k291 p9 p11
  have k627:c 33 = 0 → c 31 ≠ 0 → c 25 ≠ 2 → c 35 ≠ 1 → c 0 ≠ 0 → c 36 ≠ 0 → c 33 ≠ 1 → c 5 = 1 → c 40 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k197 a0 hu
   let p1:=fun hu=>k626 hu p0 a5 a6 a7 a8
   let p2:=fun hu=>k448 hu a7 a2 a4 a3
   let p3:=nn (fun hu=>k99 p1 hu p2)
   let p4:=fun hu=>k352 hu p3
   let p5:=fun hu=>k404 hu p4 p2 a1 a4
   k611 a3 p1 a0 a7 a2 p5 a4 a8
  have k628:c 33 ≠ 1 → c 5 = 1 → c 0 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k541 hu a3
   let p1:=fun hu=>k625 hu a0 a1 a2 a3
   let p2:=fun hu=>k332 hu a3
   let p3:=nn (fun hu=>k91 hu p1 p2)
   let p4:=fun hu=>k340 p3 hu
   let p5:=fun hu=>k576 hu a3
   let p6:=fun hu=>k120 hu a3
   let p7:=nn (fun hu=>k52 p5 hu p6)
   let p8:=fun hu=>k116 p7 hu
   let p9:=nn (fun hu=>k98 p4 p8 hu)
   let p10:=fun hu=>k146 hu p9
   let p11:=fun hu=>k186 hu p3
   let p12:=nn (fun hu=>k2 p11 hu a2)
   let p13:=fun hu=>k125 p12 hu
   let p14:=fun hu=>k620 hu a0 a1 a2 a3
   let p15:=fun hu=>k321 a1 hu
   let p16:=nn (fun hu=>k447 p12 hu p15 p10)
   let p17:=fun hu=>k277 p16 hu
   let p18:=fun hu=>k627 hu p17 p10 p13 p11 p14 a0 a1 a3
   let p19:=nn (fun hu=>k74 p18 a0 hu)
   let p20:=fun hu=>k227 p19 hu
   let p21:=fun hu=>k444 hu p20 p14 a0
   let p22:=nn (fun hu=>k513 hu p14 p5 p21 a3)
   let p23:=fun hu=>k143 hu p22
   let p24:=fun hu=>k448 hu a1 p10 p11 p13
   let p25:=nn (fun hu=>k581 a1 hu p24 p18 p20)
   let p26:=fun hu=>k176 hu p25
   let p27:=fun hu=>k90 hu p25
   let p28:=fun hu=>k66 hu p22
   k450 a1 p0 p10 p11 p13 p23 p14 p26 a0 p27 p28
  have k629:c 43 = 0 → c 7 ≠ 0 → c 23 ≠ 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k54 p0 hu a2)
   let p2:=fun hu=>k256 hu p1
   let p3:=fun hu=>k345 hu a0
   let p4:=nn (fun hu=>k57 p3 a3 hu)
   let p5:=fun hu=>k304 hu p4
   k22 a1 p2 p5
  have k630:c 43 ≠ 0 → c 23 ≠ 2 → c 6 ≠ 0 → c 43 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k99 a0 hu a3)
   let p1:=fun hu=>k352 hu p0
   let p2:=fun hu=>k598 hu a1 a0 a4
   k18 a2 p1 p2
  have k631:c 0 ≠ 0 → c 5 = 1 → c 0 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k628 hu a1 a2 a3)
   let p1:=fun hu=>k198 p0 hu
   let p2:=nn (fun hu=>k2 a0 hu a2)
   let p3:=fun hu=>k187 p2 hu
   let p4:=fun hu=>k332 hu a3
   let p5:=nn (fun hu=>k91 hu p3 p4)
   let p6:=fun hu=>k340 p5 hu
   let p7:=fun hu=>k576 hu a3
   let p8:=fun hu=>k120 hu a3
   let p9:=nn (fun hu=>k52 p7 hu p8)
   let p10:=fun hu=>k116 p9 hu
   let p11:=nn (fun hu=>k98 p6 p10 hu)
   let p12:=fun hu=>k146 hu p11
   let p13:=fun hu=>k125 p2 hu
   let p14:=fun hu=>k448 hu a1 p12 a0 p13
   let p15:=fun hu=>k75 hu p0
   let p16:=nn (fun hu=>k581 a1 p1 p14 p15 hu)
   let p17:=fun hu=>k296 hu p16
   let p18:=fun hu=>k321 a1 hu
   let p19:=nn (fun hu=>k447 p2 hu p18 p12)
   let p20:=fun hu=>k264 hu p19
   let p21:=fun hu=>k541 hu a3
   let p22:=nn (fun hu=>k630 hu p17 p20 p14 p21)
   let p23:=fun hu=>k190 a1 hu
   let p24:=nn (fun hu=>k629 p22 hu p17 p23)
   let p25:=fun hu=>k203 p24 hu
   let p26:=fun hu=>k224 hu p16
   let p27:=nn (fun hu=>k44 p25 hu p26)
   let p28:=fun hu=>k291 p24 hu
   let p29:=nn (fun hu=>k517 a1 p28 hu)
   k136 p27 p29
  have k632:c 7 = 0 → c 17 ≠ 2 → c 5 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k44 p0 hu a1)
   let p2:=fun hu=>k291 a0 hu
   let p3:=nn (fun hu=>k517 a2 p2 hu)
   k136 p1 p3
  have k633:c 12 = 1 → c 2 ≠ 1 → c 35 ≠ 0 → c 28 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a3)
   let p2:=fun hu=>k309 hu p1
   let p3:=fun hu=>k128 a0 hu
   let p4:=nn (fun hu=>k77 a2 p3 hu)
   let p5:=fun hu=>k164 hu p4
   k8 p2 a1 p5
  have k634:c 12 = 2 → c 35 ≠ 0 → c 38 ≠ 1 → c 33 ≠ 0 → c 5 = 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k269 hu a0
   let p1:=nn (fun hu=>k11 hu a5 p0)
   let p2:=fun hu=>k297 p1 hu
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k77 a1 hu p3)
   let p5:=fun hu=>k275 hu p4
   let p6:=nn (fun hu=>k18 p2 p5 hu)
   let p7:=fun hu=>k353 p6 hu
   let p8:=nn (fun hu=>k581 a4 a2 p7 a3 hu)
   let p9:=fun hu=>k296 hu p8
   let p10:=nn (fun hu=>k598 p6 p9 hu a5)
   let p11:=fun hu=>k190 a4 hu
   let p12:=nn (fun hu=>k629 p10 hu p9 p11)
   let p13:=fun hu=>k224 hu p8
   k632 p12 p13 a4
  have k635:c 5 = 1 → c 0 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k628 hu a0 a1 a2)
   let p1:=fun hu=>k601 hu p0 a2
   let p2:=nn (fun hu=>k631 hu a0 a1 a2)
   let p3:=fun hu=>k186 p2 hu
   let p4:=fun hu=>k332 hu a2
   let p5:=nn (fun hu=>k91 p3 hu p4)
   let p6:=fun hu=>k316 hu p5
   let p7:=fun hu=>k124 p2 hu
   let p8:=fun hu=>k633 hu p6 p7 p1
   let p9:=fun hu=>k494 hu a2
   let p10:=fun hu=>k514 hu p1 p8 p9
   let p11:=fun hu=>k198 p0 hu
   let p12:=fun hu=>k75 hu p0
   let p13:=fun hu=>k541 hu a2
   let p14:=fun hu=>k634 hu p7 p11 p12 a0 p13
   let p15:=nn (fun hu=>k32 hu p8 p14)
   let p16:=fun hu=>k141 p15 hu
   let p17:=nn (fun hu=>k599 p10 hu p16 a2)
   let p18:=fun hu=>k200 hu p17
   let p19:=nn (fun hu=>k606 p8 hu p14 p1 p9)
   let p20:=fun hu=>k241 hu p19
   let p21:=fun hu=>k182 hu a2
   k41 p18 p20 p21
  have k636:c 0 = 1 → c 50 ≠ 2 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=fun hu=>k187 a0 hu
   let p2:=fun hu=>k332 hu a2
   let p3:=nn (fun hu=>k91 hu p1 p2)
   let p4:=fun hu=>k340 p3 hu
   let p5:=fun hu=>k576 hu a2
   let p6:=fun hu=>k120 hu a2
   let p7:=nn (fun hu=>k52 p5 hu p6)
   let p8:=fun hu=>k116 p7 hu
   let p9:=nn (fun hu=>k98 p4 p8 hu)
   let p10:=fun hu=>k146 hu p9
   let p11:=nn (fun hu=>k59 hu p0 p10)
   let p12:=fun hu=>k590 hu p10 a2
   let p13:=nn (fun hu=>k112 hu p12 a1)
   k306 p11 p13
  have k637:c 12 = 2 → c 33 = 1 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k541 hu a3
   let p1:=fun hu=>k269 hu a0
   let p2:=nn (fun hu=>k11 hu p0 p1)
   let p3:=fun hu=>k297 p2 hu
   let p4:=fun hu=>k616 hu a2 a3
   let p5:=fun hu=>k635 hu p4 a3
   let p6:=nn (fun hu=>k14 a2 p5 hu)
   let p7:=fun hu=>k358 p6 hu
   let p8:=fun hu=>k636 hu p7 a3
   let p9:=nn (fun hu=>k2 hu p8 p4)
   let p10:=fun hu=>k124 p9 hu
   let p11:=fun hu=>k129 a0 hu
   let p12:=nn (fun hu=>k77 p10 hu p11)
   let p13:=fun hu=>k275 hu p12
   let p14:=nn (fun hu=>k18 p3 p13 hu)
   let p15:=fun hu=>k186 p9 hu
   let p16:=fun hu=>k332 hu a3
   let p17:=nn (fun hu=>k91 p15 hu p16)
   let p18:=fun hu=>k198 a1 hu
   let p19:=fun hu=>k353 p14 hu
   let p20:=fun hu=>k266 p14 hu
   let p21:=fun hu=>k75 hu a1
   let p22:=fun hu=>k576 hu a3
   let p23:=fun hu=>k120 hu a3
   let p24:=nn (fun hu=>k52 p22 hu p23)
   let p25:=fun hu=>k116 p24 hu
   let p26:=fun hu=>k383 hu p22 p25
   let p27:=nn (fun hu=>k580 p6 p17 p18 p19 p20 p21 hu p26)
   let p28:=fun hu=>k296 hu p27
   let p29:=nn (fun hu=>k500 p6 p19 hu p26 p20 p17)
   let p30:=fun hu=>k345 p29 hu
   k598 p14 p28 p30 p0
  have k638:c 33 = 1 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k601 hu a0 a2
   let p1:=fun hu=>k616 hu a1 a2
   let p2:=fun hu=>k635 hu p1 a2
   let p3:=nn (fun hu=>k14 a1 p2 hu)
   let p4:=fun hu=>k358 p3 hu
   let p5:=fun hu=>k636 hu p4 a2
   let p6:=nn (fun hu=>k2 hu p5 p1)
   let p7:=fun hu=>k186 p6 hu
   let p8:=fun hu=>k332 hu a2
   let p9:=nn (fun hu=>k91 p7 hu p8)
   let p10:=fun hu=>k316 hu p9
   let p11:=fun hu=>k124 p6 hu
   let p12:=fun hu=>k633 hu p10 p11 p0
   let p13:=fun hu=>k494 hu a2
   let p14:=fun hu=>k514 hu p0 p12 p13
   let p15:=fun hu=>k637 hu a0 a1 a2
   let p16:=nn (fun hu=>k32 hu p12 p15)
   let p17:=fun hu=>k141 p16 hu
   let p18:=nn (fun hu=>k599 p14 hu p17 a2)
   let p19:=fun hu=>k200 hu p18
   let p20:=nn (fun hu=>k606 p12 hu p15 p0 p13)
   let p21:=fun hu=>k241 hu p20
   let p22:=fun hu=>k182 hu a2
   k41 p19 p21 p22
  have k639:c 28 ≠ 2 → c 12 ≠ 2 → c 0 = 0 → c 40 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 a2 hu
   let p1:=fun hu=>k332 hu a3
   let p2:=nn (fun hu=>k91 p0 hu p1)
   let p3:=fun hu=>k316 hu p2
   let p4:=fun hu=>k124 a2 hu
   let p5:=fun hu=>k633 hu p3 p4 a0
   let p6:=fun hu=>k494 hu a3
   let p7:=fun hu=>k514 hu a0 p5 p6
   let p8:=nn (fun hu=>k32 hu p5 a1)
   let p9:=fun hu=>k141 p8 hu
   let p10:=nn (fun hu=>k599 p7 hu p9 a3)
   let p11:=fun hu=>k200 hu p10
   let p12:=nn (fun hu=>k606 p5 hu a1 a0 p6)
   let p13:=fun hu=>k241 hu p12
   let p14:=fun hu=>k182 hu a3
   k41 p11 p13 p14
  have k640:c 12 ≠ 2 → c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k616 hu a1 a2
   let p1:=fun hu=>k635 hu p0 a2
   let p2:=nn (fun hu=>k14 a1 p1 hu)
   let p3:=fun hu=>k358 p2 hu
   let p4:=fun hu=>k636 hu p3 a2
   let p5:=nn (fun hu=>k2 hu p4 p0)
   let p6:=fun hu=>k186 p5 hu
   let p7:=fun hu=>k332 hu a2
   let p8:=nn (fun hu=>k91 p6 hu p7)
   let p9:=fun hu=>k316 hu p8
   let p10:=nn (fun hu=>k639 hu a0 p5 a2)
   let p11:=fun hu=>k311 hu p10
   let p12:=nn (fun hu=>k8 hu p9 p11)
   let p13:=fun hu=>k130 p12 hu
   let p14:=fun hu=>k170 a2 hu
   let p15:=nn (fun hu=>k108 p13 hu p14)
   let p16:=fun hu=>k349 hu p15
   let p17:=fun hu=>k290 hu p10
   let p18:=nn (fun hu=>k6 hu p16 p17)
   let p19:=fun hu=>k333 p18 hu
   let p20:=fun hu=>k638 hu a1 a2
   let p21:=nn (fun hu=>k74 p19 p20 hu)
   let p22:=fun hu=>k227 p21 hu
   let p23:=fun hu=>k124 p5 hu
   let p24:=nn (fun hu=>k622 p22 p23 p9 hu p20 a2)
   let p25:=fun hu=>k280 p24 hu
   let p26:=fun hu=>k588 hu a2
   let p27:=nn (fun hu=>k103 p25 hu p26)
   let p28:=fun hu=>k63 hu p10
   let p29:=fun hu=>k576 hu a2
   let p30:=fun hu=>k120 hu a2
   let p31:=nn (fun hu=>k52 p29 hu p30)
   let p32:=fun hu=>k344 p31 hu
   let p33:=nn (fun hu=>k572 hu p32)
   let p34:=fun hu=>k156 hu p33
   let p35:=fun hu=>k494 hu a2
   let p36:=fun hu=>k214 p10 hu
   let p37:=nn (fun hu=>k102 p35 hu p36)
   let p38:=fun hu=>k184 hu p37
   let p39:=fun hu=>k420 hu p34 p38
   let p40:=fun hu=>k199 p21 hu
   let p41:=nn (fun hu=>k89 p39 hu p40)
   let p42:=fun hu=>k176 hu p41
   let p43:=fun hu=>k541 hu a2
   let p44:=nn (fun hu=>k594 hu p28 a0 p9 p20 p42 p39 p22 p2 p43)
   let p45:=fun hu=>k294 p44 hu
   let p46:=fun hu=>k167 p21 hu
   k390 p27 p20 p45 p46
  have k641:c 5 ≠ 0 → c 40 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k616 hu a0 a1
   let p1:=fun hu=>k635 hu p0 a1
   let p2:=nn (fun hu=>k14 a0 p1 hu)
   let p3:=fun hu=>k541 hu a1
   let p4:=nn (fun hu=>k640 hu a0 a1)
   let p5:=fun hu=>k269 hu p4
   let p6:=nn (fun hu=>k11 hu p3 p5)
   let p7:=fun hu=>k297 p6 hu
   let p8:=fun hu=>k358 p2 hu
   let p9:=fun hu=>k636 hu p8 a1
   let p10:=nn (fun hu=>k2 hu p9 p0)
   let p11:=fun hu=>k124 p10 hu
   let p12:=fun hu=>k129 p4 hu
   let p13:=nn (fun hu=>k77 p11 hu p12)
   let p14:=fun hu=>k275 hu p13
   let p15:=nn (fun hu=>k18 p7 p14 hu)
   let p16:=fun hu=>k353 p15 hu
   let p17:=fun hu=>k576 hu a1
   let p18:=fun hu=>k120 hu a1
   let p19:=nn (fun hu=>k52 p17 hu p18)
   let p20:=fun hu=>k116 p19 hu
   let p21:=fun hu=>k383 hu p17 p20
   let p22:=fun hu=>k266 p15 hu
   let p23:=fun hu=>k186 p10 hu
   let p24:=fun hu=>k332 hu a1
   let p25:=nn (fun hu=>k91 p23 hu p24)
   let p26:=nn (fun hu=>k500 p2 p16 hu p21 p22 p25)
   let p27:=fun hu=>k302 hu p26
   let p28:=fun hu=>k345 p26 hu
   let p29:=nn (fun hu=>k598 p15 hu p28 p3)
   let p30:=fun hu=>k296 p29 hu
   let p31:=fun hu=>k593 hu p30 p14 p12 a1
   let p32:=fun hu=>k221 p2 hu
   let p33:=fun hu=>k243 p10 hu
   let p34:=nn (fun hu=>k25 p33 hu p22)
   let p35:=fun hu=>k278 p34 hu
   let p36:=fun hu=>k596 p13 p27 hu p31 p30 p35 p33 a1
   let p37:=fun hu=>k56 hu p29
   k498 p27 p30 p31 p28 p32 p36 p37
  have k642:c 12 = 2 → c 40 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k541 hu a1
   let p1:=fun hu=>k269 hu a0
   let p2:=nn (fun hu=>k11 hu p0 p1)
   let p3:=fun hu=>k297 p2 hu
   let p4:=nn (fun hu=>k641 hu a1)
   let p5:=nn (fun hu=>k584 p4 hu a1)
   let p6:=fun hu=>k124 p5 hu
   let p7:=fun hu=>k129 a0 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k275 hu p8
   let p10:=nn (fun hu=>k18 p3 p9 hu)
   let p11:=fun hu=>k576 hu a1
   let p12:=fun hu=>k120 hu a1
   let p13:=nn (fun hu=>k52 p11 hu p12)
   let p14:=fun hu=>k116 p13 hu
   let p15:=fun hu=>k383 hu p11 p14
   let p16:=fun hu=>k186 p5 hu
   let p17:=fun hu=>k332 hu a1
   let p18:=nn (fun hu=>k91 p16 hu p17)
   let p19:=nn (fun hu=>k501 p4 p15 hu p18)
   k266 p10 p19
  have k643:c 40 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k641 hu a0)
   let p1:=nn (fun hu=>k584 p0 hu a0)
   let p2:=fun hu=>k186 p1 hu
   let p3:=fun hu=>k332 hu a0
   let p4:=nn (fun hu=>k91 p2 hu p3)
   let p5:=fun hu=>k316 hu p4
   let p6:=fun hu=>k642 hu a0
   let p7:=nn (fun hu=>k639 hu p6 p1 a0)
   let p8:=fun hu=>k311 hu p7
   let p9:=nn (fun hu=>k8 hu p5 p8)
   let p10:=fun hu=>k130 p9 hu
   let p11:=fun hu=>k170 a0 hu
   let p12:=nn (fun hu=>k108 p10 hu p11)
   let p13:=fun hu=>k349 hu p12
   let p14:=fun hu=>k290 hu p7
   let p15:=nn (fun hu=>k6 hu p13 p14)
   let p16:=fun hu=>k333 p15 hu
   let p17:=fun hu=>k601 p7 hu a0
   let p18:=nn (fun hu=>k74 p16 p17 hu)
   let p19:=fun hu=>k227 p18 hu
   let p20:=fun hu=>k576 hu a0
   let p21:=fun hu=>k120 hu a0
   let p22:=nn (fun hu=>k52 p20 hu p21)
   let p23:=fun hu=>k344 p22 hu
   let p24:=nn (fun hu=>k572 hu p23)
   let p25:=fun hu=>k156 hu p24
   let p26:=fun hu=>k494 hu a0
   let p27:=fun hu=>k214 p7 hu
   let p28:=nn (fun hu=>k102 p26 hu p27)
   let p29:=fun hu=>k184 hu p28
   let p30:=fun hu=>k420 hu p25 p29
   let p31:=fun hu=>k359 p0 hu
   let p32:=nn (fun hu=>k570 p31 hu)
   let p33:=fun hu=>k179 p32 hu
   let p34:=fun hu=>k428 hu p30 p33
   let p35:=fun hu=>k425 hu p34 p30 p17
   let p36:=fun hu=>k167 p18 hu
   let p37:=fun hu=>k390 hu p17 p35 p36
   let p38:=nn (fun hu=>k504 p16 p19 hu p13 p37 p11)
   let p39:=fun hu=>k588 hu a0
   let p40:=nn (fun hu=>k103 hu p37 p39)
   k280 p38 p40
  have k644:c 38 = 1 → c 33 ≠ 0 → c 30 ≠ 1 → c 46 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k198 hu a0
   let p1:=fun hu=>k176 hu a0
   let p2:=fun hu=>k90 hu a0
   let p3:=fun hu=>k428 hu p2 a2
   let p4:=nn (fun hu=>k44 hu p1 p3)
   let p5:=fun hu=>k222 p4 hu
   let p6:=nn (fun hu=>k74 a1 p0 hu)
   let p7:=fun hu=>k167 p6 hu
   let p8:=fun hu=>k390 hu p0 p5 p7
   let p9:=nn (fun hu=>k103 hu p8 a3)
   let p10:=fun hu=>k250 hu a0
   let p11:=fun hu=>k432 hu p2 p10
   let p12:=fun hu=>k335 hu p6
   let p13:=fun hu=>k643 hu
   let p14:=fun hu=>k423 p11 hu a4 p10 p12 p13
   let p15:=nn (fun hu=>k393 p9 hu p14 p7)
   k421 p15 p14 p11 a4 p10 p12
  have k645:c 33 = 2 → c 37 ≠ 0 → c 38 ≠ 1 → c 33 ≠ 0 → c 5 = 0 → c 0 = 0 → c 23 ≠ 2 → c 43 ≠ 0 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k186 a5 hu
   let p1:=fun hu=>k227 a0 hu
   let p2:=nn (fun hu=>k85 a1 hu p1)
   let p3:=fun hu=>k199 a0 hu
   let p4:=nn (fun hu=>k89 hu a2 p3)
   let p5:=fun hu=>k189 a4 hu
   let p6:=fun hu=>k565 p2 hu p4 p5
   let p7:=nn (fun hu=>k99 a7 hu p6)
   let p8:=fun hu=>k253 hu p7
   let p9:=fun hu=>k356 a4 hu
   let p10:=fun hu=>k138 a5 hu
   let p11:=fun hu=>k320 a4 hu
   let p12:=fun hu=>k295 hu p2
   let p13:=nn (fun hu=>k54 hu p12 a6)
   let p14:=fun hu=>k255 hu p13
   let p15:=nn (fun hu=>k498 p14 p1 a3 a7 hu a2 p12)
   let p16:=fun hu=>k279 hu p15
   let p17:=nn (fun hu=>k25 a8 hu p16)
   let p18:=fun hu=>k229 p17 hu
   let p19:=nn (fun hu=>k48 p11 p18 hu)
   let p20:=fun hu=>k326 p19 hu
   let p21:=nn (fun hu=>k59 p10 hu p20)
   let p22:=fun hu=>k307 p21 hu
   let p23:=nn (fun hu=>k112 p9 p22 hu)
   let p24:=fun hu=>k380 a4 p8 a8 hu p23
   let p25:=nn (fun hu=>k91 p0 hu p24)
   let p26:=fun hu=>k133 hu a4
   let p27:=nn (fun hu=>k569 p26 hu)
   let p28:=fun hu=>k232 p27 hu
   let p29:=fun hu=>k239 hu p23
   let p30:=nn (fun hu=>k30 hu p28 p29)
   let p31:=fun hu=>k643 hu
   k414 p25 p30 p31
  have k646:c 18 ≠ 0 → c 16 ≠ 0 → c 21 ≠ 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k439 hu a2 a0
   let p1:=nn (fun hu=>k41 a1 hu a3)
   let p2:=fun hu=>k181 p1 hu
   let p3:=nn (fun hu=>k440 hu p0 a3 p2 a0)
   k643 p3
  have k647:c 16 ≠ 0 → c 38 = 0 → c 16 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k234 hu a1
   let p1:=nn (fun hu=>k571 p0 hu)
   let p2:=fun hu=>k193 p1 hu
   let p3:=nn (fun hu=>k646 hu a0 p2 a2)
   let p4:=fun hu=>k327 p3 hu
   let p5:=nn (fun hu=>k420 a1 p4 hu)
   let p6:=nn (fun hu=>k41 a0 hu a2)
   let p7:=fun hu=>k241 p6 hu
   let p8:=fun hu=>k47 p3 hu
   let p9:=nn (fun hu=>k416 p7 a3 p8 a0 hu)
   k184 p5 p9
  have k648:c 40 = 1 → c 48 ≠ 2 → c 39 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=nn (fun hu=>k108 hu p0 a1)
   let p2:=fun hu=>k130 hu p1
   let p3:=fun hu=>k331 hu a0
   let p4:=nn (fun hu=>k91 a2 p3 hu)
   let p5:=fun hu=>k317 hu p4
   k8 p2 a3 p5
  have k649:c 18 = 0 → c 29 ≠ 1 → c 38 ≠ 0 → c 16 ≠ 0 → c 33 = 1 → c 12 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k32 hu a5 a6)
   let p1:=fun hu=>k141 p0 hu
   let p2:=fun hu=>k47 a0 hu
   let p3:=nn (fun hu=>k416 a1 p1 p2 a3 hu)
   let p4:=fun hu=>k184 hu p3
   let p5:=fun hu=>k121 a0 hu
   let p6:=nn (fun hu=>k606 a5 a1 a6 hu p5)
   let p7:=fun hu=>k290 hu p6
   k392 a4 p4 a2 p7
  have k650:c 46 ≠ 1 → c 33 ≠ 0 → c 5 = 0 → c 0 = 0 → c 23 ≠ 2 → c 46 ≠ 2 → c 43 ≠ 0 → c 8 ≠ 0 → c 2 ≠ 1 → c 12 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k103 hu a0 a5)
   let p1:=fun hu=>k280 hu p0
   let p2:=fun hu=>k206 hu p0
   let p3:=fun hu=>k359 a2 hu
   let p4:=nn (fun hu=>k570 p3 hu)
   let p5:=fun hu=>k179 p4 hu
   let p6:=nn (fun hu=>k32 hu a9 a10)
   let p7:=fun hu=>k260 p6 hu
   let p8:=fun hu=>k644 hu a1 p5 a5 p7
   let p9:=fun hu=>k645 hu p2 p8 a1 a2 a3 a4 a6 a7
   let p10:=nn (fun hu=>k74 a1 hu p9)
   let p11:=fun hu=>k166 p10 hu
   let p12:=nn (fun hu=>k81 p1 p11 hu)
   let p13:=fun hu=>k338 p12 hu
   let p14:=fun hu=>k186 a3 hu
   let p15:=fun hu=>k648 hu p13 p14 a8
   let p16:=fun hu=>k643 hu
   let p17:=nn (fun hu=>k95 hu p15 p16)
   let p18:=fun hu=>k180 hu p17
   let p19:=fun hu=>k202 hu p12
   let p20:=nn (fun hu=>k41 p18 hu p19)
   let p21:=nn (fun hu=>k495 p20 p1 hu a0)
   let p22:=fun hu=>k241 p20 hu
   let p23:=fun hu=>k141 p6 hu
   let p24:=fun hu=>k647 p18 hu p19 p23
   let p25:=fun hu=>k649 hu p22 p24 p18 p10 a9 a10
   let p26:=fun hu=>k154 p20 hu
   let p27:=nn (fun hu=>k46 p25 p26 hu)
   let p28:=nn (fun hu=>k388 p27 hu p18 p16)
   let p29:=nn (fun hu=>k439 p28 hu p25)
   let p30:=fun hu=>k160 hu p29
   let p31:=nn (fun hu=>k392 p10 p30 p24 hu)
   let p32:=fun hu=>k290 p31 hu
   let p33:=nn (fun hu=>k89 p24 p8 hu)
   let p34:=fun hu=>k251 hu p33
   let p35:=nn (fun hu=>k37 hu p30 p34)
   let p36:=fun hu=>k183 p35 hu
   k514 p21 p32 a9 p36
  have k651:c 16 ≠ 0 → c 29 ≠ 1 → c 38 ≠ 1 → c 33 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k32 hu a4 a5)
   let p1:=fun hu=>k141 p0 hu
   let p2:=nn (fun hu=>k64 p1 a1 hu)
   let p3:=fun hu=>k242 hu p2
   let p4:=fun hu=>k647 a0 hu p3 p1
   let p5:=nn (fun hu=>k89 p4 a2 hu)
   let p6:=fun hu=>k199 hu p5
   let p7:=nn (fun hu=>k74 a3 hu p6)
   let p8:=fun hu=>k649 hu a1 p4 a0 p7 a4 a5
   let p9:=nn (fun hu=>k41 a0 hu p3)
   let p10:=fun hu=>k154 p9 hu
   let p11:=nn (fun hu=>k46 p8 p10 hu)
   let p12:=fun hu=>k643 hu
   let p13:=nn (fun hu=>k388 p11 hu a0 p12)
   let p14:=nn (fun hu=>k439 p13 hu p8)
   let p15:=fun hu=>k160 hu p14
   let p16:=nn (fun hu=>k392 p7 p15 p4 hu)
   let p17:=fun hu=>k290 p16 hu
   let p18:=fun hu=>k251 hu p5
   let p19:=nn (fun hu=>k37 hu p15 p18)
   let p20:=fun hu=>k183 p19 hu
   k514 p2 p17 a4 p20
  have k652:c 33 ≠ 0 → c 5 = 0 → c 0 = 0 → c 23 ≠ 2 → c 46 ≠ 2 → c 43 ≠ 0 → c 8 ≠ 0 → c 2 ≠ 1 → c 12 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k650 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
   let p1:=fun hu=>k195 hu p0
   let p2:=fun hu=>k359 a1 hu
   let p3:=nn (fun hu=>k570 p2 hu)
   let p4:=fun hu=>k179 p3 hu
   let p5:=nn (fun hu=>k32 hu a8 a9)
   let p6:=fun hu=>k260 p5 hu
   let p7:=fun hu=>k644 hu a0 p4 a4 p6
   let p8:=nn (fun hu=>k651 hu p1 p7 a0 a8 a9)
   let p9:=fun hu=>k180 p8 hu
   let p10:=fun hu=>k643 hu
   let p11:=nn (fun hu=>k95 p9 hu p10)
   let p12:=fun hu=>k200 p8 hu
   let p13:=fun hu=>k281 hu p0
   let p14:=nn (fun hu=>k81 p12 p13 hu)
   let p15:=fun hu=>k338 p14 hu
   let p16:=fun hu=>k186 a2 hu
   k648 p11 p15 p16 a7
  have k653:c 48 = 2 → c 33 = 0 → c 46 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 a1 hu
   let p1:=fun hu=>k333 hu a1
   let p2:=fun hu=>k350 hu a0
   let p3:=nn (fun hu=>k6 p1 hu p2)
   let p4:=fun hu=>k247 p3 hu
   let p5:=fun hu=>k432 hu p0 p4
   let p6:=fun hu=>k170 hu a0
   let p7:=fun hu=>k423 p5 hu a3 p4 p2 p6
   let p8:=fun hu=>k165 a1 hu
   let p9:=fun hu=>k338 hu a0
   let p10:=nn (fun hu=>k81 p8 hu p9)
   let p11:=fun hu=>k201 hu p10
   let p12:=nn (fun hu=>k41 p7 p11 hu)
   let p13:=fun hu=>k242 p12 hu
   let p14:=fun hu=>k422 hu p5 a3 p4 p2
   let p15:=fun hu=>k75 a1 hu
   let p16:=fun hu=>k225 a1 hu
   let p17:=fun hu=>k390 hu p15 p16 p9
   let p18:=nn (fun hu=>k103 hu p17 a2)
   let p19:=fun hu=>k194 hu p18
   k419 p13 p14 p7 p19 p5 a3 p4 p2
  have k654:c 33 = 0 → c 39 ≠ 0 → c 46 ≠ 2 → c 2 ≠ 1 → c 12 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k32 hu a4 a5)
   let p1:=fun hu=>k260 p0 hu
   let p2:=fun hu=>k653 hu a0 a2 p1
   let p3:=fun hu=>k648 hu p2 a1 a3
   let p4:=fun hu=>k141 p0 hu
   let p5:=fun hu=>k600 a0 p4 a3 a4 hu
   let p6:=nn (fun hu=>k95 hu p3 p5)
   let p7:=fun hu=>k180 hu p6
   let p8:=fun hu=>k165 a0 hu
   let p9:=fun hu=>k168 p6 hu
   let p10:=nn (fun hu=>k108 p9 hu p2)
   let p11:=fun hu=>k337 hu p10
   let p12:=nn (fun hu=>k81 p8 p11 hu)
   let p13:=fun hu=>k202 hu p12
   let p14:=nn (fun hu=>k41 p7 hu p13)
   let p15:=fun hu=>k241 p14 hu
   let p16:=fun hu=>k333 hu a0
   let p17:=fun hu=>k349 hu p10
   let p18:=nn (fun hu=>k6 p16 p17 hu)
   let p19:=fun hu=>k290 p18 hu
   let p20:=nn (fun hu=>k606 a4 p15 a5 p19 hu)
   let p21:=fun hu=>k183 hu p20
   let p22:=fun hu=>k248 p18 hu
   let p23:=nn (fun hu=>k37 p21 hu p22)
   let p24:=nn (fun hu=>k62 p1 hu p19)
   let p25:=fun hu=>k213 p24 hu
   let p26:=nn (fun hu=>k416 p15 p4 hu p7 p25)
   let p27:=nn (fun hu=>k388 p26 hu p7 p5)
   let p28:=fun hu=>k47 hu p26
   let p29:=nn (fun hu=>k439 p27 hu p28)
   k160 p23 p29
  have k655:c 29 ≠ 1 → c 16 ≠ 0 → c 5 ≠ 0 → c 33 ≠ 0 → c 43 ≠ 0 → c 2 ≠ 1 → c 12 ≠ 1 → c 4 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k651 a1 a0 hu a3 a6 a8)
   let p1:=fun hu=>k198 hu p0
   let p2:=nn (fun hu=>k74 a3 p1 hu)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k393 hu a0 a1 p3
   let p5:=nn (fun hu=>k32 hu a6 a8)
   let p6:=fun hu=>k141 p5 hu
   let p7:=fun hu=>k446 hu a7 a8 p6
   let p8:=nn (fun hu=>k103 p4 hu p7)
   let p9:=nn (fun hu=>k390 p8 p1 hu p3)
   let p10:=fun hu=>k294 hu p9
   let p11:=fun hu=>k260 p5 hu
   let p12:=fun hu=>k453 hu p10 a7 a8 a5 p11
   let p13:=nn (fun hu=>k99 a4 p12 hu)
   let p14:=nn (fun hu=>k644 p0 a3 hu p7 p11)
   let p15:=fun hu=>k148 p14 hu
   let p16:=fun hu=>k90 hu p0
   let p17:=nn (fun hu=>k425 p9 hu p16 p1)
   let p18:=fun hu=>k205 hu p17
   let p19:=fun hu=>k452 hu p15 p18 p10 a7 a8 a5 p11
   let p20:=nn (fun hu=>k14 a2 hu p19)
   let p21:=fun hu=>k190 p20 hu
   k394 p13 p10 p21 p18
  have k656:c 38 ≠ 0 → c 1 ≠ 2 → c 38 ≠ 2 → c 29 = 1 → c 16 ≠ 0 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k89 a0 hu a2)
   let p1:=fun hu=>k250 hu p0
   let p2:=nn (fun hu=>k421 a3 a4 hu a5 p1 a1)
   k432 p2 a0 p1
  have k657:c 16 ≠ 0 → c 5 ≠ 0 → c 33 ≠ 0 → c 43 ≠ 0 → c 2 ≠ 1 → c 12 ≠ 1 → c 4 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k655 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k195 p0 hu
   let p2:=nn (fun hu=>k32 hu a5 a7)
   let p3:=fun hu=>k141 p2 hu
   let p4:=fun hu=>k446 hu a6 a7 p3
   let p5:=nn (fun hu=>k103 hu p1 p4)
   let p6:=fun hu=>k280 hu p5
   let p7:=fun hu=>k241 hu p0
   let p8:=nn (fun hu=>k41 a0 p7 hu)
   let p9:=fun hu=>k202 p8 hu
   let p10:=nn (fun hu=>k81 p6 hu p9)
   let p11:=fun hu=>k166 hu p10
   let p12:=nn (fun hu=>k74 a2 p11 hu)
   let p13:=fun hu=>k335 hu p12
   let p14:=fun hu=>k199 p12 hu
   let p15:=fun hu=>k260 p2 hu
   let p16:=nn (fun hu=>k656 hu p13 p14 p0 a0 p15)
   let p17:=fun hu=>k90 p16 hu
   let p18:=fun hu=>k227 p12 hu
   let p19:=fun hu=>k381 hu a2 p17 p18
   let p20:=fun hu=>k234 hu p16
   let p21:=nn (fun hu=>k571 p20 hu)
   let p22:=fun hu=>k193 p21 hu
   let p23:=fun hu=>k249 hu p16
   let p24:=fun hu=>k206 hu p5
   let p25:=nn (fun hu=>k85 p24 hu p18)
   let p26:=fun hu=>k295 hu p25
   let p27:=fun hu=>k522 hu p19 p17 p22 p23 p13 p18 a2 p26
   let p28:=fun hu=>k517 hu p27 p19
   let p29:=fun hu=>k267 hu p2
   let p30:=nn (fun hu=>k11 p29 a6 hu)
   let p31:=fun hu=>k173 p30 hu
   let p32:=nn (fun hu=>k54 hu p26 p31)
   let p33:=fun hu=>k255 hu p32
   let p34:=nn (fun hu=>k498 p33 p18 a2 a3 hu p17 p26)
   let p35:=fun hu=>k221 hu p34
   k14 a1 p28 p35
  have k658:c 38 ≠ 1 → c 7 ≠ 0 → c 23 ≠ 1 → c 37 ≠ 2 → c 5 ≠ 0 → c 33 ≠ 0 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k498 a1 a3 a5 a6 hu a0 a2)
   let p1:=fun hu=>k254 p0 hu
   let p2:=fun hu=>k581 hu a0 p1 a5 a3
   let p3:=fun hu=>k221 hu p0
   k14 a4 p2 p3
  have k659:c 0 = 0 → c 43 ≠ 0 → c 8 ≠ 0 → c 2 ≠ 1 → c 12 ≠ 1 → c 4 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k32 hu a4 a6)
   let p2:=fun hu=>k141 p1 hu
   let p3:=fun hu=>k446 hu a5 a6 p2
   let p4:=fun hu=>k654 hu p0 p3 a3 a4 a6
   let p5:=fun hu=>k267 hu p1
   let p6:=nn (fun hu=>k11 p5 a5 hu)
   let p7:=fun hu=>k173 p6 hu
   let p8:=fun hu=>k652 p4 hu a0 p7 p3 a1 a2 a3 a4 a6
   let p9:=nn (fun hu=>k657 hu p8 p4 a1 a3 a4 a5 a6)
   let p10:=fun hu=>k260 p1 hu
   let p11:=fun hu=>k200 p9 hu
   let p12:=fun hu=>k180 p9 hu
   let p13:=fun hu=>k643 hu
   let p14:=nn (fun hu=>k95 p12 hu p13)
   let p15:=nn (fun hu=>k648 p14 hu p0 a3)
   let p16:=fun hu=>k338 hu p15
   let p17:=nn (fun hu=>k81 p11 hu p16)
   let p18:=fun hu=>k281 p17 hu
   let p19:=nn (fun hu=>k103 hu p18 p3)
   let p20:=fun hu=>k206 hu p19
   let p21:=fun hu=>k166 hu p17
   let p22:=nn (fun hu=>k74 p4 p21 hu)
   let p23:=fun hu=>k227 p22 hu
   let p24:=nn (fun hu=>k85 p20 hu p23)
   let p25:=fun hu=>k295 hu p24
   let p26:=nn (fun hu=>k54 hu p25 p7)
   let p27:=fun hu=>k255 hu p26
   let p28:=nn (fun hu=>k658 hu p27 p25 p23 p8 p4 a1)
   let p29:=fun hu=>k250 hu p28
   let p30:=fun hu=>k350 hu p15
   let p31:=nn (fun hu=>k423 hu p9 p10 p29 p30 p13)
   let p32:=fun hu=>k90 hu p28
   k432 p31 p32 p29
  have k660:c 5 ≠ 0 → c 33 ≠ 0 → c 35 = 1 → c 35 ≠ 0 → c 4 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k275 hu a2
   let p1:=fun hu=>k395 hu a5 a4 a3
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k264 p2 hu
   let p4:=fun hu=>k351 p2 hu
   let p5:=fun hu=>k163 hu a2
   let p6:=fun hu=>k128 hu a2
   let p7:=fun hu=>k659 hu p4 p3 p5 p6 a4 a5
   let p8:=nn (fun hu=>k657 hu a0 a1 p4 p5 p6 a4 a5)
   let p9:=fun hu=>k180 p8 hu
   let p10:=fun hu=>k641 a0 hu
   let p11:=nn (fun hu=>k95 p9 hu p10)
   let p12:=fun hu=>k331 hu p11
   let p13:=fun hu=>k125 hu a2
   let p14:=nn (fun hu=>k2 p7 p13 hu)
   let p15:=fun hu=>k140 p14 hu
   let p16:=fun hu=>k375 hu p7 p12 p15
   let p17:=fun hu=>k169 p11 hu
   let p18:=nn (fun hu=>k405 a2 p7 p12 hu)
   let p19:=fun hu=>k132 p18 hu
   let p20:=nn (fun hu=>k108 hu p17 p19)
   let p21:=fun hu=>k348 hu p20
   let p22:=nn (fun hu=>k32 hu p6 a5)
   let p23:=fun hu=>k260 p22 hu
   let p24:=fun hu=>k80 a2 hu
   let p25:=fun hu=>k490 hu p24 p7 p12 p6
   let p26:=nn (fun hu=>k62 p23 hu p25)
   let p27:=fun hu=>k289 hu p26
   let p28:=nn (fun hu=>k6 p21 p27 hu)
   let p29:=fun hu=>k335 p28 hu
   let p30:=nn (fun hu=>k74 a1 hu p29)
   let p31:=fun hu=>k166 p30 hu
   let p32:=fun hu=>k141 p22 hu
   let p33:=fun hu=>k446 hu a4 a5 p32
   let p34:=fun hu=>k188 p14 hu
   let p35:=fun hu=>k462 p31 p5 a3 p1 p33 a4 hu p34
   let p36:=fun hu=>k119 hu p11
   let p37:=nn (fun hu=>k52 p35 p36 hu)
   let p38:=fun hu=>k117 p37 hu
   let p39:=nn (fun hu=>k98 p16 hu p38)
   let p40:=fun hu=>k145 hu p39
   let p41:=nn (fun hu=>k59 hu p40 p15)
   let p42:=fun hu=>k306 p41 hu
   let p43:=fun hu=>k457 hu p3 p42 p15 p13
   let p44:=nn (fun hu=>k14 a0 hu p43)
   let p45:=fun hu=>k134 hu p44
   let p46:=nn (fun hu=>k569 hu p45)
   let p47:=fun hu=>k231 p46 hu
   let p48:=fun hu=>k406 hu p16 p12 p10
   let p49:=fun hu=>k357 p44 hu
   let p50:=nn (fun hu=>k112 p42 p49 hu)
   let p51:=fun hu=>k239 hu p50
   k30 p47 p48 p51
  have k661:c 48 ≠ 2 → c 37 ≠ 2 → c 48 ≠ 1 → c 46 ≠ 1 → c 36 ≠ 0 → c 33 ≠ 0 → c 28 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k504 a5 a1 a4 hu a3 a0)
   let p1:=fun hu=>k289 p0 hu
   let p2:=nn (fun hu=>k108 hu a2 a0)
   let p3:=fun hu=>k130 hu p2
   let p4:=nn (fun hu=>k8 p3 a7 hu)
   let p5:=fun hu=>k311 p4 hu
   k62 a6 p1 p5
  have k662:c 33 ≠ 0 → c 35 = 1 → c 35 ≠ 0 → c 4 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k660 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k275 hu a1
   let p2:=fun hu=>k395 hu a4 a3 a2
   let p3:=nn (fun hu=>k18 hu p1 p2)
   let p4:=fun hu=>k351 p3 hu
   let p5:=fun hu=>k264 p3 hu
   let p6:=fun hu=>k163 hu a1
   let p7:=fun hu=>k128 hu a1
   let p8:=fun hu=>k659 hu p4 p5 p6 p7 a3 a4
   let p9:=fun hu=>k219 p0 hu
   let p10:=fun hu=>k125 hu a1
   let p11:=nn (fun hu=>k2 p8 p10 hu)
   let p12:=fun hu=>k245 p11 hu
   let p13:=fun hu=>k506 hu p9 p12 p1
   let p14:=fun hu=>k189 p0 hu
   let p15:=nn (fun hu=>k99 p4 hu p13)
   let p16:=fun hu=>k271 hu p15
   let p17:=fun hu=>k491 hu p13 p14 p16
   let p18:=fun hu=>k509 hu p17 p0 p16
   let p19:=fun hu=>k253 hu p15
   let p20:=fun hu=>k359 p0 hu
   let p21:=nn (fun hu=>k570 p20 hu)
   let p22:=fun hu=>k179 p21 hu
   let p23:=fun hu=>k312 p0 hu
   let p24:=nn (fun hu=>k32 hu p7 a4)
   let p25:=fun hu=>k141 p24 hu
   let p26:=fun hu=>k446 hu a3 a4 p25
   let p27:=nn (fun hu=>k458 p19 p22 p23 p9 p14 p4 p5 hu p2 p26 a3)
   let p28:=fun hu=>k337 p27 hu
   let p29:=fun hu=>k281 p27 hu
   let p30:=fun hu=>k82 hu p27
   let p31:=fun hu=>k260 p24 hu
   let p32:=nn (fun hu=>k661 hu p18 p28 p29 p30 a0 p31 p6)
   let p33:=fun hu=>k132 hu p32
   let p34:=nn (fun hu=>k405 a1 p8 hu p33)
   let p35:=fun hu=>k643 hu
   let p36:=fun hu=>k414 p34 hu p35
   k501 p0 p36 p12 p34
  have k663:c 5 = 0 → c 33 = 0 → c 8 ≠ 2 → c 6 ≠ 1 → c 6 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k219 a0 hu
   let p1:=fun hu=>k506 hu p0 a2 a3
   let p2:=nn (fun hu=>k530 a0 a1 p1 hu)
   let p3:=nn (fun hu=>k18 hu a3 a4)
   let p4:=fun hu=>k351 p3 hu
   let p5:=nn (fun hu=>k99 p4 hu p1)
   k271 p2 p5
  have k664:c 5 = 1 → c 41 ≠ 0 → c 39 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k461 a0 a3 hu
   let p1:=fun hu=>k15 hu a0
   let p2:=fun hu=>k641 p1 hu
   let p3:=fun hu=>k389 hu p0 a2 p2
   let p4:=nn (fun hu=>k98 a1 hu p3)
   let p5:=fun hu=>k145 hu p4
   let p6:=nn (fun hu=>k59 hu p5 a3)
   let p7:=fun hu=>k357 a0 hu
   let p8:=fun hu=>k134 hu a0
   let p9:=nn (fun hu=>k569 hu p8)
   let p10:=fun hu=>k231 p9 hu
   let p11:=fun hu=>k406 hu a1 a2 p2
   let p12:=nn (fun hu=>k30 p10 p11 hu)
   let p13:=fun hu=>k239 p12 hu
   let p14:=nn (fun hu=>k112 hu p7 p13)
   k306 p6 p14
  have k665:c 35 = 1 → c 35 ≠ 0 → c 4 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k662 hu a0 a1 a2 a3)
   let p1:=fun hu=>k275 hu a0
   let p2:=fun hu=>k395 hu a3 a2 a1
   let p3:=nn (fun hu=>k18 hu p1 p2)
   let p4:=fun hu=>k351 p3 hu
   let p5:=fun hu=>k264 p3 hu
   let p6:=fun hu=>k163 hu a0
   let p7:=fun hu=>k128 hu a0
   let p8:=fun hu=>k659 hu p4 p5 p6 p7 a2 a3
   let p9:=fun hu=>k125 hu a0
   let p10:=nn (fun hu=>k2 p8 p9 hu)
   let p11:=fun hu=>k245 p10 hu
   let p12:=fun hu=>k663 hu p0 p11 p1 p2 a2
   let p13:=nn (fun hu=>k32 hu p7 a3)
   let p14:=fun hu=>k141 p13 hu
   let p15:=fun hu=>k446 hu a2 a3 p14
   let p16:=nn (fun hu=>k654 p0 hu p15 p6 p7 a3)
   let p17:=fun hu=>k340 p16 hu
   let p18:=fun hu=>k92 p16 hu
   let p19:=fun hu=>k140 p10 hu
   let p20:=fun hu=>k664 hu p17 p18 p19
   let p21:=nn (fun hu=>k14 p12 p20 hu)
   let p22:=nn (fun hu=>k457 p21 p5 hu p19 p9)
   let p23:=fun hu=>k306 hu p22
   let p24:=nn (fun hu=>k59 p23 hu p19)
   let p25:=fun hu=>k463 p19 p21 p5 p9 hu
   let p26:=fun hu=>k643 hu
   let p27:=fun hu=>k403 hu p17 p18 p26
   let p28:=nn (fun hu=>k52 p25 p27 hu)
   let p29:=fun hu=>k117 p28 hu
   let p30:=nn (fun hu=>k98 p17 hu p29)
   k145 p24 p30
  have k666:c 12 = 0 → c 46 ≠ 2 → c 33 = 0 → c 39 = 0 → c 35 = 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k643 hu
   let p1:=fun hu=>k330 a3 hu
   let p2:=fun hu=>k315 hu a3
   let p3:=fun hu=>k33 a0 hu
   let p4:=nn (fun hu=>k436 a4 hu p2 p3)
   let p5:=fun hu=>k290 hu p4
   let p6:=fun hu=>k260 a0 hu
   let p7:=fun hu=>k653 hu a2 a1 p6
   let p8:=nn (fun hu=>k489 a4 p2 hu p3 p7)
   let p9:=fun hu=>k247 p8 hu
   let p10:=fun hu=>k197 a2 hu
   let p11:=fun hu=>k432 hu p10 p9
   let p12:=nn (fun hu=>k438 p0 p1 p5 p6 p9 p11 hu)
   let p13:=fun hu=>k242 p12 hu
   let p14:=fun hu=>k43 hu p12
   let p15:=fun hu=>k141 a0 hu
   let p16:=nn (fun hu=>k419 p13 hu p14 p15 p11 p6 p9 p5)
   k422 p16 p11 p6 p9 p5
  have k667:c 29 = 2 → c 33 = 0 → c 22 ≠ 0 → c 16 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k333 hu a1
   let p1:=fun hu=>k197 a1 hu
   let p2:=fun hu=>k242 hu a0
   let p3:=nn (fun hu=>k41 hu a3 p2)
   let p4:=fun hu=>k643 hu
   let p5:=nn (fun hu=>k391 p3 hu a2 p4)
   let p6:=fun hu=>k328 p5 hu
   let p7:=fun hu=>k122 p5 hu
   let p8:=fun hu=>k287 a0 hu
   let p9:=nn (fun hu=>k102 hu p7 p8)
   let p10:=fun hu=>k183 hu p9
   let p11:=nn (fun hu=>k488 hu p1 p6 p10)
   let p12:=fun hu=>k247 hu p11
   let p13:=fun hu=>k212 hu p9
   let p14:=nn (fun hu=>k62 p13 a4 hu)
   let p15:=fun hu=>k290 hu p14
   k6 p0 p12 p15
  have k668:c 14 = 1 → c 1 ≠ 2 → c 29 = 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a1)
   let p2:=fun hu=>k184 a0 hu
   let p3:=nn (fun hu=>k400 a2 a3 hu p2)
   k288 p1 p3
  have k669:c 24 ≠ 0 → c 14 ≠ 1 → c 33 ≠ 1 → c 23 ≠ 0 → c 46 = 2 → c 29 = 0 → c 33 ≠ 0 → c 47 ≠ 2 → c 24 ≠ 2 → c 22 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k57 a0 hu a8)
   let p1:=fun hu=>k303 hu p0
   let p2:=fun hu=>k141 hu a5
   let p3:=fun hu=>k285 a5 hu
   let p4:=fun hu=>k588 a4 hu
   let p5:=nn (fun hu=>k430 a4 a9 p1 hu a0 a2 p2 p3 a10 a1 p4)
   let p6:=fun hu=>k148 p5 hu
   let p7:=nn (fun hu=>k106 hu p6 a7)
   let p8:=fun hu=>k291 hu p7
   let p9:=fun hu=>k208 hu a4
   let p10:=nn (fun hu=>k381 p5 a6 hu p9)
   let p11:=fun hu=>k90 hu p10
   let p12:=fun hu=>k427 hu a3 p9 p11 a2
   k22 p8 p1 p12
  have k670:c 33 ≠ 1 → c 43 ≠ 1 → c 6 ≠ 0 → c 23 ≠ 0 → c 46 = 2 → c 29 = 0 → c 33 ≠ 0 → c 18 ≠ 2 → c 47 ≠ 2 → c 24 ≠ 2 → c 22 ≠ 1 → c 35 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=nn (fun hu=>k74 a6 a0 hu)
   let p1:=fun hu=>k335 hu p0
   let p2:=fun hu=>k668 hu p1 a5 a12
   let p3:=nn (fun hu=>k669 hu p2 a0 a3 a4 a5 a6 a8 a9 a10 a11)
   let p4:=fun hu=>k345 p3 hu
   let p5:=nn (fun hu=>k99 p4 a1 hu)
   let p6:=fun hu=>k58 p3 hu
   let p7:=nn (fun hu=>k394 p5 a3 p6 hu)
   let p8:=fun hu=>k208 hu a4
   let p9:=nn (fun hu=>k427 p7 a3 p8 hu a0)
   let p10:=nn (fun hu=>k420 p9 hu p2)
   let p11:=fun hu=>k327 hu p10
   let p12:=nn (fun hu=>k46 p11 hu a7)
   let p13:=fun hu=>k285 a5 hu
   let p14:=fun hu=>k249 hu p9
   let p15:=nn (fun hu=>k37 p14 p2 hu)
   let p16:=fun hu=>k185 p15 hu
   let p17:=nn (fun hu=>k102 p13 hu p16)
   k122 p12 p17
  have k671:c 16 = 2 → c 38 ≠ 0 → c 33 = 2 → c 29 ≠ 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=nn (fun hu=>k64 a3 hu p0)
   let p2:=fun hu=>k142 hu p1
   let p3:=nn (fun hu=>k32 hu p2 a4)
   let p4:=fun hu=>k335 hu a2
   let p5:=fun hu=>k199 a2 hu
   let p6:=fun hu=>k43 hu a0
   let p7:=nn (fun hu=>k656 a1 p4 p5 p1 p6 hu)
   k260 p3 p7
  have k672:c 46 = 0 → c 21 ≠ 1 → c 14 ≠ 0 → c 38 ≠ 1 → c 33 = 2 → c 33 ≠ 0 → c 47 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k227 a4 hu
   let p1:=fun hu=>k381 hu a5 a3 p0
   let p2:=fun hu=>k335 hu a4
   let p3:=fun hu=>k206 hu a0
   let p4:=nn (fun hu=>k85 p3 hu p0)
   let p5:=fun hu=>k295 hu p4
   let p6:=nn (fun hu=>k477 hu p0 p1 a5 a3 p2 a6 p5 a1 a2)
   let p7:=fun hu=>k209 hu a0
   let p8:=nn (fun hu=>k11 p7 a7 hu)
   let p9:=fun hu=>k173 p8 hu
   let p10:=nn (fun hu=>k54 hu p5 p9)
   k255 p6 p10
  have k673:c 29 = 2 → c 1 ≠ 1 → c 36 ≠ 1 → c 22 ≠ 0 → c 16 ≠ 1 → c 28 ≠ 1 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k41 hu a4 p0)
   let p2:=fun hu=>k200 p1 hu
   let p3:=nn (fun hu=>k81 p2 a2 hu)
   let p4:=fun hu=>k338 p3 hu
   let p5:=nn (fun hu=>k108 hu a6 p4)
   let p6:=fun hu=>k348 hu p5
   let p7:=nn (fun hu=>k6 p6 a1 hu)
   let p8:=fun hu=>k643 hu
   let p9:=nn (fun hu=>k391 p1 hu a3 p8)
   let p10:=fun hu=>k122 p9 hu
   let p11:=fun hu=>k287 a0 hu
   let p12:=nn (fun hu=>k102 hu p10 p11)
   let p13:=fun hu=>k212 hu p12
   let p14:=nn (fun hu=>k62 p13 a5 hu)
   k290 p7 p14
  have k674:c 29 = 1 → c 46 ≠ 2 → c 33 = 1 → c 2 ≠ 0 → c 35 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k195 a0 hu
   let p1:=nn (fun hu=>k103 hu p0 a1)
   let p2:=fun hu=>k280 hu p1
   let p3:=fun hu=>k166 a2 hu
   let p4:=fun hu=>k334 hu a2
   let p5:=fun hu=>k142 hu a0
   let p6:=nn (fun hu=>k489 a4 a3 p4 p5 hu)
   let p7:=fun hu=>k338 hu p6
   k81 p2 p3 p7
  have k675:c 29 = 2 → c 33 = 1 → c 21 ≠ 1 → c 18 ≠ 0 → c 16 ≠ 1 → c 28 ≠ 1 → c 48 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k242 hu a0
   let p1:=nn (fun hu=>k646 a3 hu a2 p0)
   let p2:=fun hu=>k200 p1 hu
   let p3:=fun hu=>k166 a1 hu
   let p4:=nn (fun hu=>k81 p2 p3 hu)
   let p5:=fun hu=>k338 p4 hu
   let p6:=nn (fun hu=>k108 hu a6 p5)
   let p7:=fun hu=>k348 hu p6
   let p8:=fun hu=>k334 hu a1
   let p9:=nn (fun hu=>k6 p7 p8 hu)
   let p10:=fun hu=>k248 p9 hu
   let p11:=fun hu=>k290 p9 hu
   let p12:=nn (fun hu=>k62 hu a5 p11)
   let p13:=fun hu=>k212 p12 hu
   let p14:=fun hu=>k527 hu a2 p10 p13
   let p15:=nn (fun hu=>k46 a3 hu p14)
   let p16:=fun hu=>k287 a0 hu
   let p17:=nn (fun hu=>k102 p13 hu p16)
   k122 p15 p17
  have k676:c 14 ≠ 0 → c 46 = 0 → c 21 ≠ 1 → c 4 ≠ 1 → c 33 = 2 → c 33 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k672 a1 a2 a0 hu a4 a5 a6 a3)
   let p1:=fun hu=>k250 hu p0
   let p2:=fun hu=>k90 hu p0
   k488 p1 p2 a2 a0
  have k677:c 33 ≠ 0 → c 36 ≠ 0 → c 29 ≠ 1 → c 46 ≠ 2 → c 33 ≠ 1 → c 21 ≠ 1 → c 47 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k74 a0 a4 hu)
   let p1:=fun hu=>k227 p0 hu
   let p2:=fun hu=>k444 hu p1 a1 a4
   let p3:=nn (fun hu=>k103 hu p2 a3)
   let p4:=nn (fun hu=>k676 hu p3 a5 a7 p0 a0 a6)
   let p5:=fun hu=>k183 p4 hu
   let p6:=fun hu=>k167 p0 hu
   let p7:=nn (fun hu=>k433 a2 hu p3 p5 p6)
   let p8:=fun hu=>k38 p4 hu
   k527 p7 a5 p8 p5
  have k678:c 14 = 0 → c 45 ≠ 2 → c 21 ≠ 1 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k38 a0 hu
   let p1:=fun hu=>k183 a0 hu
   let p2:=fun hu=>k527 hu a2 p0 p1
   let p3:=nn (fun hu=>k46 a3 hu p2)
   let p4:=nn (fun hu=>k102 p1 hu a1)
   k122 p3 p4
  have k679:c 33 ≠ 0 → c 33 ≠ 1 → c 36 ≠ 0 → c 29 = 2 → c 14 ≠ 0 → c 21 ≠ 1 → c 5 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k67 hu a3
   let p1:=fun hu=>k196 a3 hu
   let p2:=nn (fun hu=>k677 a0 a2 p0 p1 a1 a5 hu a7)
   let p3:=fun hu=>k314 hu p2
   let p4:=nn (fun hu=>k14 a6 hu p3)
   let p5:=fun hu=>k107 hu p2
   let p6:=nn (fun hu=>k517 p4 p5 hu)
   let p7:=nn (fun hu=>k74 a0 a1 hu)
   let p8:=fun hu=>k227 p7 hu
   let p9:=fun hu=>k335 hu p7
   let p10:=fun hu=>k386 hu p6 p8 p9
   let p11:=nn (fun hu=>k488 p10 hu a5 a4)
   let p12:=nn (fun hu=>k381 p6 a0 hu p8)
   k90 p11 p12
  have k680:c 5 = 1 → c 17 ≠ 2 → c 38 ≠ 1 → c 33 ≠ 0 → c 25 ≠ 2 → c 4 ≠ 1 → c 6 ≠ 0 → c 0 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k632 hu a1 a0
   let p1:=fun hu=>k448 hu a0 a4 a7 a8
   let p2:=nn (fun hu=>k581 a0 a2 p1 a3 hu)
   let p3:=fun hu=>k296 hu p2
   let p4:=fun hu=>k190 a0 hu
   let p5:=fun hu=>k629 hu p0 p3 p4
   k630 p5 p3 a6 p1 a5
  have k681:c 43 ≠ 2 → c 23 ≠ 2 → c 5 = 2 → c 8 ≠ 2 → c 39 = 1 → c 4 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k630 hu a1 a6 a0 a5)
   let p1:=fun hu=>k345 hu p0
   let p2:=fun hu=>k331 a4 hu
   let p3:=fun hu=>k16 hu a2
   let p4:=fun hu=>k641 p3 hu
   let p5:=nn (fun hu=>k95 hu p2 p4)
   let p6:=fun hu=>k118 hu p5
   let p7:=fun hu=>k341 a4 hu
   let p8:=fun hu=>k383 hu p6 p7
   k500 a2 a0 p1 p8 a3 a4
  have k682:c 25 = 0 → c 50 ≠ 2 → c 10 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 a0 hu
   let p1:=nn (fun hu=>k112 p0 hu a1)
   let p2:=fun hu=>k238 hu p1
   let p3:=fun hu=>k144 a0 hu
   let p4:=nn (fun hu=>k98 p3 a3 hu)
   let p5:=fun hu=>k152 hu p4
   k30 a2 p2 p5
  have k683:c 39 = 1 → c 38 ≠ 0 → c 5 ≠ 0 → c 2 = 2 → c 36 ≠ 2 → c 4 ≠ 1 → c 6 ≠ 0 → c 0 ≠ 0 → c 35 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k331 a0 hu
   let p1:=fun hu=>k641 a2 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k168 p2 hu
   let p4:=fun hu=>k132 a3 hu
   let p5:=nn (fun hu=>k108 p3 hu p4)
   let p6:=fun hu=>k337 hu p5
   let p7:=nn (fun hu=>k81 hu p6 a4)
   let p8:=fun hu=>k165 hu p7
   let p9:=fun hu=>k311 a3 hu
   let p10:=fun hu=>k349 hu p5
   let p11:=fun hu=>k510 hu p9 p10 a9
   let p12:=fun hu=>k532 hu p8 p11 p10
   let p13:=nn (fun hu=>k89 a1 p12 hu)
   let p14:=fun hu=>k177 hu p13
   let p15:=fun hu=>k187 hu a0
   let p16:=nn (fun hu=>k2 a7 p15 hu)
   let p17:=fun hu=>k140 p16 hu
   let p18:=fun hu=>k680 hu p14 p12 p8 p17 a5 a6 a7 a8
   let p19:=nn (fun hu=>k14 a2 p18 hu)
   let p20:=fun hu=>k358 p19 hu
   let p21:=fun hu=>k118 hu p2
   let p22:=fun hu=>k341 a0 hu
   let p23:=fun hu=>k383 hu p21 p22
   let p24:=fun hu=>k682 hu p20 p23 p22
   let p25:=nn (fun hu=>k59 p24 hu p17)
   let p26:=fun hu=>k325 hu p25
   let p27:=fun hu=>k322 p19 hu
   let p28:=nn (fun hu=>k48 hu p26 p27)
   let p29:=fun hu=>k228 hu p28
   let p30:=fun hu=>k245 p16 hu
   let p31:=nn (fun hu=>k25 p29 hu p30)
   let p32:=fun hu=>k265 hu p31
   let p33:=nn (fun hu=>k585 p19 p26 p30 a0 p12 a6 p8 hu p23)
   let p34:=fun hu=>k296 hu p33
   let p35:=nn (fun hu=>k681 hu p34 p19 p30 a0 a5 a6)
   let p36:=fun hu=>k353 hu p35
   k18 a6 p32 p36
  have k684:c 16 = 0 → c 33 = 1 → c 40 = 1 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=fun hu=>k142 a3 hu
   let p2:=nn (fun hu=>k64 p0 p1 hu)
   let p3:=fun hu=>k334 hu a1
   let p4:=fun hu=>k166 a1 hu
   let p5:=fun hu=>k42 a0 hu
   let p6:=fun hu=>k261 a3 hu
   let p7:=fun hu=>k169 a2 hu
   let p8:=nn (fun hu=>k673 p2 p3 p4 hu p5 p6 p7)
   let p9:=fun hu=>k343 p8 hu
   let p10:=fun hu=>k153 a0 hu
   let p11:=nn (fun hu=>k675 p2 a1 hu p10 p5 p6 p7)
   let p12:=fun hu=>k157 p11 hu
   k572 p9 p12
  have k685:c 29 = 2 → c 16 ≠ 1 → c 33 = 0 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 a2 hu
   let p1:=nn (fun hu=>k667 a0 a2 hu a1 a3)
   let p2:=fun hu=>k343 p1 hu
   let p3:=nn (fun hu=>k572 p2 hu)
   let p4:=fun hu=>k157 hu p3
   let p5:=fun hu=>k287 a0 hu
   let p6:=fun hu=>k242 hu a0
   let p7:=nn (fun hu=>k41 hu a1 p6)
   let p8:=fun hu=>k153 p7 hu
   let p9:=fun hu=>k678 hu p5 p4 p8
   let p10:=nn (fun hu=>k488 hu p0 p4 p9)
   let p11:=fun hu=>k184 p10 hu
   let p12:=nn (fun hu=>k102 hu p11 p5)
   let p13:=fun hu=>k212 hu p12
   let p14:=fun hu=>k333 hu a2
   let p15:=fun hu=>k247 hu p10
   let p16:=nn (fun hu=>k6 p14 p15 hu)
   let p17:=fun hu=>k290 p16 hu
   k62 p13 a3 p17
  have k686:c 6 ≠ 2 → c 24 ≠ 1 → c 22 = 0 → c 43 ≠ 2 → c 5 ≠ 0 → c 6 ≠ 0 → c 23 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k18 a5 hu a0)
   let p1:=fun hu=>k352 p0 hu
   let p2:=nn (fun hu=>k99 hu p1 a3)
   let p3:=fun hu=>k345 hu p2
   let p4:=nn (fun hu=>k57 p3 a1 hu)
   let p5:=fun hu=>k191 hu p4
   let p6:=nn (fun hu=>k14 a4 hu p5)
   let p7:=fun hu=>k220 p6 hu
   let p8:=nn (fun hu=>k396 p2 a0 p7 hu)
   let p9:=fun hu=>k228 p8 hu
   let p10:=fun hu=>k321 p6 hu
   let p11:=nn (fun hu=>k461 p6 hu a2)
   let p12:=fun hu=>k326 hu p11
   k48 p9 p10 p12
  have k687:c 5 = 1 → c 0 ≠ 0 → c 8 ≠ 2 → c 22 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k321 a0 hu
   let p1:=nn (fun hu=>k461 a0 hu a3)
   let p2:=fun hu=>k326 hu p1
   let p3:=nn (fun hu=>k48 hu p0 p2)
   let p4:=fun hu=>k228 hu p3
   let p5:=fun hu=>k140 hu p1
   let p6:=nn (fun hu=>k2 a1 hu p5)
   let p7:=fun hu=>k244 p6 hu
   k25 p4 p7 a2
  have k688:c 24 ≠ 1 → c 22 = 0 → c 43 ≠ 2 → c 5 ≠ 0 → c 6 ≠ 0 → c 23 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k268 hu a6
   let p1:=nn (fun hu=>k686 hu a0 a1 a2 a3 a4 a5 p0)
   let p2:=fun hu=>k35 a6 hu
   let p3:=nn (fun hu=>k395 p1 p2 p0 hu)
   let p4:=fun hu=>k124 hu p3
   let p5:=fun hu=>k266 p1 hu
   let p6:=fun hu=>k687 hu p4 p5 a1
   let p7:=nn (fun hu=>k14 a3 p6 hu)
   let p8:=nn (fun hu=>k471 p7 p5 a0 a2 a1 hu)
   let p9:=fun hu=>k188 hu p8
   let p10:=nn (fun hu=>k2 p4 hu p9)
   let p11:=fun hu=>k244 p10 hu
   let p12:=nn (fun hu=>k25 hu p11 p5)
   let p13:=fun hu=>k191 p7 hu
   let p14:=nn (fun hu=>k57 hu a0 p13)
   let p15:=fun hu=>k345 p14 hu
   let p16:=nn (fun hu=>k99 p15 hu a2)
   let p17:=fun hu=>k253 hu p16
   let p18:=fun hu=>k221 p7 hu
   let p19:=nn (fun hu=>k69 hu p17 p18)
   k277 p12 p19
  have k689:c 24 = 1 → c 5 ≠ 0 → c 7 ≠ 2 → c 17 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k303 hu a0
   let p1:=nn (fun hu=>k22 hu p0 a2)
   let p2:=fun hu=>k190 hu a0
   let p3:=nn (fun hu=>k14 a1 p2 hu)
   let p4:=fun hu=>k314 p3 hu
   k552 p1 a3 p4 a4
  have k690:c 39 ≠ 1 → c 41 ≠ 1 → c 25 ≠ 2 → c 0 ≠ 0 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k375 hu a3 a0 a2
   let p1:=nn (fun hu=>k98 p0 a1 hu)
   let p2:=fun hu=>k643 hu
   k389 p1 a4 a0 p2
  have k691:c 23 = 2 → c 43 ≠ 2 → c 33 = 0 → c 12 = 1 → c 5 = 2 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k268 hu a3
   let p1:=fun hu=>k173 hu a0
   let p2:=nn (fun hu=>k11 hu p0 p1)
   let p3:=fun hu=>k297 p2 hu
   let p4:=fun hu=>k16 hu a4
   let p5:=fun hu=>k257 hu a0
   let p6:=fun hu=>k225 a2 hu
   let p7:=fun hu=>k296 a0 hu
   let p8:=nn (fun hu=>k85 p6 hu p7)
   let p9:=fun hu=>k223 hu p8
   let p10:=fun hu=>k197 a2 hu
   let p11:=fun hu=>k689 hu p4 p5 p9 p10
   let p12:=fun hu=>k191 a4 hu
   let p13:=nn (fun hu=>k57 hu p11 p12)
   let p14:=fun hu=>k345 p13 hu
   let p15:=nn (fun hu=>k99 p14 hu a1)
   let p16:=fun hu=>k352 hu p15
   let p17:=nn (fun hu=>k18 p3 p16 hu)
   let p18:=fun hu=>k35 a3 hu
   let p19:=nn (fun hu=>k395 p17 p18 p0 hu)
   let p20:=fun hu=>k162 hu p19
   let p21:=fun hu=>k253 hu p15
   let p22:=fun hu=>k221 a4 hu
   let p23:=nn (fun hu=>k69 hu p21 p22)
   let p24:=fun hu=>k277 hu p23
   let p25:=fun hu=>k266 p17 hu
   let p26:=nn (fun hu=>k25 p24 hu p25)
   let p27:=fun hu=>k229 p26 hu
   let p28:=fun hu=>k322 a4 hu
   let p29:=nn (fun hu=>k48 hu p27 p28)
   let p30:=fun hu=>k324 p29 hu
   let p31:=fun hu=>k128 a3 hu
   let p32:=fun hu=>k33 hu a3
   let p33:=fun hu=>k379 hu p21 p31 p32 a1 p1
   let p34:=fun hu=>k244 hu p26
   let p35:=nn (fun hu=>k2 p33 p34 hu)
   let p36:=fun hu=>k140 p35 hu
   let p37:=nn (fun hu=>k59 p30 hu p36)
   let p38:=fun hu=>k145 p37 hu
   let p39:=nn (fun hu=>k690 hu p38 p36 p33 a5)
   let p40:=fun hu=>k316 hu p39
   let p41:=fun hu=>k55 hu a0
   let p42:=fun hu=>k165 a2 hu
   let p43:=fun hu=>k75 a2 hu
   let p44:=nn (fun hu=>k445 hu p5 p41 p0 p42 p9 p43 p10)
   let p45:=fun hu=>k282 hu p44
   let p46:=nn (fun hu=>k446 p44 p0 p18 hu)
   let p47:=fun hu=>k285 p46 hu
   let p48:=fun hu=>k683 p39 p10 p4 hu p45 p0 p3 p33 p31 p47
   k8 p20 p40 p48
  have k692:c 16 ≠ 1 → c 46 ≠ 2 → c 33 = 0 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 a3 hu
   let p1:=fun hu=>k261 a3 hu
   let p2:=fun hu=>k685 hu a0 a2 p1
   let p3:=nn (fun hu=>k64 hu p0 p2)
   let p4:=fun hu=>k194 p3 hu
   let p5:=nn (fun hu=>k103 p4 hu a1)
   let p6:=fun hu=>k75 a2 hu
   let p7:=fun hu=>k225 a2 hu
   let p8:=fun hu=>k240 hu p3
   let p9:=nn (fun hu=>k41 p8 a0 hu)
   let p10:=fun hu=>k202 p9 hu
   k390 p5 p6 p7 p10
  have k693:c 23 = 1 → c 43 ≠ 2 → c 33 = 0 → c 12 = 1 → c 5 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k225 a2 hu
   let p1:=fun hu=>k295 a0 hu
   let p2:=nn (fun hu=>k85 p0 p1 hu)
   let p3:=fun hu=>k208 p2 hu
   let p4:=nn (fun hu=>k692 hu p3 a2 a3)
   let p5:=fun hu=>k181 p4 hu
   let p6:=fun hu=>k16 hu a4
   let p7:=fun hu=>k641 p6 hu
   let p8:=nn (fun hu=>k95 hu p5 p7)
   let p9:=fun hu=>k168 p8 hu
   let p10:=fun hu=>k165 a2 hu
   let p11:=fun hu=>k201 p4 hu
   let p12:=nn (fun hu=>k81 p10 p11 hu)
   let p13:=fun hu=>k338 p12 hu
   let p14:=nn (fun hu=>k108 p9 hu p13)
   let p15:=fun hu=>k131 hu p14
   let p16:=fun hu=>k333 hu a2
   let p17:=fun hu=>k349 hu p14
   let p18:=nn (fun hu=>k6 p16 p17 hu)
   let p19:=fun hu=>k290 p18 hu
   let p20:=nn (fun hu=>k633 a3 p15 hu p19)
   let p21:=fun hu=>k124 hu p20
   let p22:=fun hu=>k330 hu p8
   let p23:=fun hu=>k162 hu p20
   let p24:=nn (fun hu=>k8 p23 p15 hu)
   let p25:=fun hu=>k317 p24 hu
   let p26:=nn (fun hu=>k91 p22 hu p25)
   let p27:=fun hu=>k187 hu p26
   let p28:=nn (fun hu=>k2 p21 p27 hu)
   let p29:=fun hu=>k271 a0 hu
   let p30:=nn (fun hu=>k99 hu p29 a1)
   let p31:=fun hu=>k345 hu p30
   let p32:=fun hu=>k118 hu p8
   let p33:=fun hu=>k341 p26 hu
   let p34:=fun hu=>k383 hu p32 p33
   let p35:=nn (fun hu=>k500 a4 a1 p31 p34 hu p26)
   k245 p28 p35
  have k694:c 43 ≠ 2 → c 33 = 0 → c 12 = 1 → c 5 = 2 → c 22 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k333 hu a1
   let p1:=fun hu=>k693 hu a0 a1 a2 a3
   let p2:=fun hu=>k691 hu a0 a1 a2 a3 a4
   let p3:=nn (fun hu=>k54 hu p1 p2)
   let p4:=fun hu=>k171 hu p3
   let p5:=fun hu=>k268 hu a2
   let p6:=nn (fun hu=>k11 p4 p5 hu)
   let p7:=fun hu=>k211 p6 hu
   let p8:=nn (fun hu=>k692 hu p7 a1 a2)
   let p9:=fun hu=>k181 p8 hu
   let p10:=fun hu=>k16 hu a3
   let p11:=fun hu=>k641 p10 hu
   let p12:=nn (fun hu=>k95 hu p9 p11)
   let p13:=fun hu=>k168 p12 hu
   let p14:=fun hu=>k165 a1 hu
   let p15:=fun hu=>k201 p8 hu
   let p16:=nn (fun hu=>k81 p14 p15 hu)
   let p17:=fun hu=>k338 p16 hu
   let p18:=nn (fun hu=>k108 p13 hu p17)
   let p19:=fun hu=>k349 hu p18
   let p20:=nn (fun hu=>k6 p0 p19 hu)
   let p21:=fun hu=>k131 hu p18
   let p22:=fun hu=>k270 p3 hu
   let p23:=nn (fun hu=>k630 p22 p2 hu a0 p5)
   let p24:=fun hu=>k274 p23 hu
   let p25:=nn (fun hu=>k633 a2 p21 p24 hu)
   k290 p20 p25
  have k695:c 43 = 2 → c 5 ≠ 0 → c 8 ≠ 2 → c 25 ≠ 2 → c 10 ≠ 0 → c 41 ≠ 1 → c 6 ≠ 0 → c 0 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k353 hu a0
   let p1:=nn (fun hu=>k18 a6 hu p0)
   let p2:=fun hu=>k265 p1 hu
   let p3:=nn (fun hu=>k25 hu p2 a2)
   let p4:=fun hu=>k228 p3 hu
   let p5:=fun hu=>k448 a0 hu a3 a7 a8
   let p6:=nn (fun hu=>k14 a1 p5 hu)
   let p7:=fun hu=>k358 p6 hu
   let p8:=fun hu=>k682 hu p7 a4 a5
   let p9:=nn (fun hu=>k59 p8 hu a3)
   let p10:=fun hu=>k325 hu p9
   let p11:=fun hu=>k322 p6 hu
   k48 p4 p10 p11
  have k696:c 43 = 0 → c 5 = 1 → c 46 ≠ 2 → c 33 = 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k190 a1 hu
   let p1:=fun hu=>k165 a3 hu
   let p2:=fun hu=>k75 a3 hu
   let p3:=fun hu=>k197 a3 hu
   let p4:=nn (fun hu=>k449 a0 p0 a2 a4 p1 hu p2 p3)
   let p5:=fun hu=>k45 p4 hu
   let p6:=fun hu=>k632 hu p5 a1
   let p7:=fun hu=>k204 hu p4
   let p8:=fun hu=>k345 hu a0
   let p9:=nn (fun hu=>k57 p8 p0 hu)
   let p10:=fun hu=>k304 hu p9
   k22 p6 p7 p10
  have k697:c 46 ≠ 2 → c 33 = 0 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k268 hu a2
   let p1:=nn (fun hu=>k692 hu a0 a1 a2)
   let p2:=fun hu=>k181 p1 hu
   let p3:=fun hu=>k643 hu
   let p4:=nn (fun hu=>k95 hu p2 p3)
   let p5:=fun hu=>k118 hu p4
   let p6:=fun hu=>k330 hu p4
   let p7:=fun hu=>k168 p4 hu
   let p8:=fun hu=>k165 a1 hu
   let p9:=fun hu=>k201 p1 hu
   let p10:=nn (fun hu=>k81 p8 p9 hu)
   let p11:=fun hu=>k338 p10 hu
   let p12:=nn (fun hu=>k108 p7 hu p11)
   let p13:=fun hu=>k131 hu p12
   let p14:=fun hu=>k333 hu a1
   let p15:=fun hu=>k349 hu p12
   let p16:=nn (fun hu=>k6 p14 p15 hu)
   let p17:=fun hu=>k290 p16 hu
   let p18:=nn (fun hu=>k633 a2 p13 hu p17)
   let p19:=fun hu=>k162 hu p18
   let p20:=nn (fun hu=>k8 p19 p13 hu)
   let p21:=fun hu=>k317 p20 hu
   let p22:=nn (fun hu=>k91 p6 hu p21)
   let p23:=fun hu=>k341 p22 hu
   let p24:=fun hu=>k383 hu p5 p23
   let p25:=fun hu=>k124 hu p18
   let p26:=fun hu=>k187 hu p22
   let p27:=nn (fun hu=>k2 p25 p26 hu)
   let p28:=fun hu=>k245 p27 hu
   let p29:=fun hu=>k501 hu p24 p28 p22
   let p30:=fun hu=>k140 p27 hu
   let p31:=fun hu=>k274 hu p18
   let p32:=fun hu=>k128 a2 hu
   let p33:=fun hu=>k695 hu p29 p28 p30 p24 p23 p31 p25 p32
   let p34:=fun hu=>k694 p33 a1 a2 hu p5
   let p35:=nn (fun hu=>k14 p29 hu p34)
   let p36:=fun hu=>k696 hu p35 a0 a1 p0
   let p37:=nn (fun hu=>k630 p36 hu p31 p33 p0)
   let p38:=fun hu=>k173 hu p37
   let p39:=nn (fun hu=>k11 hu p0 p38)
   let p40:=fun hu=>k296 p37 hu
   let p41:=fun hu=>k75 a1 hu
   let p42:=fun hu=>k444 hu p40 p8 p41
   let p43:=nn (fun hu=>k103 hu p42 a0)
   k209 p39 p43
  have k698:c 39 = 1 → c 2 ≠ 0 → c 33 = 0 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k165 a2 hu
   let p1:=nn (fun hu=>k697 hu a2 a3)
   let p2:=fun hu=>k282 hu p1
   let p3:=nn (fun hu=>k81 p0 hu p2)
   let p4:=fun hu=>k331 a0 hu
   let p5:=fun hu=>k643 hu
   let p6:=nn (fun hu=>k95 hu p4 p5)
   let p7:=fun hu=>k168 p6 hu
   let p8:=fun hu=>k316 hu a0
   let p9:=nn (fun hu=>k8 a1 p8 hu)
   let p10:=fun hu=>k132 p9 hu
   let p11:=nn (fun hu=>k108 p7 hu p10)
   k337 p3 p11
  have k699:c 25 ≠ 2 → c 39 ≠ 1 → c 0 ≠ 0 → c 5 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k375 hu a2 a1 a0
   k664 a3 p0 a1 a0
  have k700:c 6 = 2 → c 33 = 0 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k353 a0 hu
   let p1:=nn (fun hu=>k697 hu a1 a2)
   let p2:=fun hu=>k208 hu p1
   let p3:=fun hu=>k562 a1 p0 p2 hu
   let p4:=fun hu=>k268 hu a2
   let p5:=fun hu=>k299 hu a0
   let p6:=nn (fun hu=>k11 hu p4 p5)
   let p7:=fun hu=>k171 p6 hu
   let p8:=fun hu=>k197 a1 hu
   let p9:=fun hu=>k75 a1 hu
   let p10:=fun hu=>k427 hu p7 p2 p8 p9
   let p11:=fun hu=>k225 a1 hu
   let p12:=nn (fun hu=>k85 p11 hu p2)
   let p13:=fun hu=>k223 hu p12
   let p14:=fun hu=>k689 hu p3 p10 p13 p8
   let p15:=fun hu=>k20 hu a0
   let p16:=fun hu=>k688 p14 hu p0 p3 p15 p7 a2
   let p17:=fun hu=>k694 p0 a1 a2 hu p16
   let p18:=nn (fun hu=>k14 p3 hu p17)
   let p19:=fun hu=>k321 p18 hu
   let p20:=fun hu=>k35 a2 hu
   let p21:=nn (fun hu=>k395 a0 p20 p4 hu)
   let p22:=fun hu=>k162 hu p21
   let p23:=fun hu=>k698 hu p22 a1 a2
   let p24:=fun hu=>k124 hu p21
   let p25:=nn (fun hu=>k699 hu p23 p24 p18)
   let p26:=fun hu=>k326 hu p25
   let p27:=nn (fun hu=>k48 hu p19 p26)
   let p28:=fun hu=>k228 hu p27
   let p29:=fun hu=>k140 hu p25
   let p30:=nn (fun hu=>k2 p24 hu p29)
   let p31:=fun hu=>k244 p30 hu
   let p32:=fun hu=>k266 a0 hu
   k25 p28 p31 p32
  have k701:c 33 = 0 → c 12 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k697 hu a0 a1)
   let p1:=fun hu=>k268 hu a1
   let p2:=fun hu=>k35 a1 hu
   let p3:=nn (fun hu=>k446 p0 p1 p2 hu)
   let p4:=fun hu=>k211 hu p0
   let p5:=nn (fun hu=>k11 hu p1 p4)
   let p6:=fun hu=>k297 p5 hu
   let p7:=fun hu=>k700 hu a0 a1
   let p8:=nn (fun hu=>k18 p6 hu p7)
   let p9:=fun hu=>k352 p8 hu
   let p10:=fun hu=>k171 p5 hu
   let p11:=fun hu=>k225 a0 hu
   let p12:=fun hu=>k208 hu p0
   let p13:=nn (fun hu=>k85 p11 hu p12)
   let p14:=fun hu=>k295 hu p13
   let p15:=nn (fun hu=>k54 p10 p14 hu)
   let p16:=fun hu=>k272 p15 hu
   let p17:=nn (fun hu=>k99 hu p9 p16)
   let p18:=fun hu=>k197 a0 hu
   let p19:=fun hu=>k75 a0 hu
   let p20:=fun hu=>k427 hu p10 p12 p18 p19
   let p21:=fun hu=>k507 a0 p20 hu p14
   let p22:=fun hu=>k223 hu p13
   let p23:=fun hu=>k689 hu p21 p20 p22 p18
   let p24:=fun hu=>k686 p7 p23 hu p16 p21 p6 p10 p1
   let p25:=fun hu=>k694 p16 a0 a1 hu p24
   let p26:=nn (fun hu=>k14 p21 hu p25)
   let p27:=fun hu=>k220 p26 hu
   let p28:=nn (fun hu=>k396 p17 p7 p27 hu)
   let p29:=fun hu=>k228 p28 hu
   let p30:=fun hu=>k321 p26 hu
   let p31:=nn (fun hu=>k48 p29 p30 hu)
   let p32:=fun hu=>k326 p31 hu
   let p33:=fun hu=>k128 a1 hu
   let p34:=fun hu=>k33 hu a1
   let p35:=fun hu=>k379 hu p27 p33 p34 p16 p4
   let p36:=nn (fun hu=>k699 p32 hu p35 p26)
   let p37:=nn (fun hu=>k698 p36 hu a0 a1)
   let p38:=fun hu=>k309 p37 hu
   let p39:=fun hu=>k162 p37 hu
   let p40:=fun hu=>k187 hu p36
   let p41:=fun hu=>k385 hu p27 p23 p38 p39 p40 p0 p20
   k400 p3 p2 p38 p41
  have k702:c 5 = 1 → c 39 = 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k701 hu a3
   let p1:=fun hu=>k128 a3 hu
   let p2:=fun hu=>k187 hu a1
   let p3:=nn (fun hu=>k2 a2 p2 hu)
   let p4:=fun hu=>k126 p3 hu
   let p5:=nn (fun hu=>k77 hu p1 p4)
   let p6:=fun hu=>k35 a3 hu
   let p7:=fun hu=>k316 hu a1
   let p8:=nn (fun hu=>k454 p5 p6 p7 hu)
   let p9:=fun hu=>k63 p8 hu
   let p10:=fun hu=>k331 a1 hu
   let p11:=fun hu=>k15 hu a0
   let p12:=fun hu=>k641 p11 hu
   let p13:=nn (fun hu=>k95 hu p10 p12)
   let p14:=fun hu=>k168 p13 hu
   let p15:=fun hu=>k162 hu p5
   let p16:=nn (fun hu=>k8 p15 p7 hu)
   let p17:=fun hu=>k132 p16 hu
   let p18:=nn (fun hu=>k108 p14 hu p17)
   let p19:=fun hu=>k349 hu p18
   let p20:=fun hu=>k212 p8 hu
   let p21:=fun hu=>k510 hu p9 p19 p20
   let p22:=fun hu=>k532 hu p0 p21 p19
   let p23:=fun hu=>k140 p3 hu
   let p24:=fun hu=>k268 hu a3
   let p25:=fun hu=>k274 hu p5
   let p26:=nn (fun hu=>k680 a0 hu p22 p0 p23 p24 p25 a2 p1)
   let p27:=fun hu=>k448 hu a0 p23 a2 p1
   let p28:=nn (fun hu=>k581 a0 p22 p27 p0 hu)
   k224 p26 p28
  have k703:c 39 = 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k331 a0 hu
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k341 a0 hu
   let p5:=fun hu=>k383 hu p3 p4
   let p6:=fun hu=>k187 hu a0
   let p7:=nn (fun hu=>k2 a1 p6 hu)
   let p8:=fun hu=>k245 p7 hu
   let p9:=fun hu=>k501 hu p5 p8 a0
   let p10:=fun hu=>k702 hu a0 a1 a2
   let p11:=nn (fun hu=>k14 p9 p10 hu)
   let p12:=fun hu=>k358 p11 hu
   let p13:=fun hu=>k682 hu p12 p5 p4
   let p14:=fun hu=>k140 p7 hu
   let p15:=nn (fun hu=>k59 p13 hu p14)
   let p16:=fun hu=>k307 p15 hu
   let p17:=fun hu=>k128 a2 hu
   let p18:=fun hu=>k126 p7 hu
   let p19:=nn (fun hu=>k77 hu p17 p18)
   let p20:=fun hu=>k274 hu p19
   let p21:=fun hu=>k695 hu p9 p8 p14 p5 p4 p20 a1 p17
   let p22:=fun hu=>k268 hu a2
   let p23:=nn (fun hu=>k681 p21 hu p11 p8 a0 p22 p20)
   let p24:=fun hu=>k56 hu p23
   let p25:=fun hu=>k296 p23 hu
   let p26:=fun hu=>k701 hu a2
   let p27:=fun hu=>k35 a2 hu
   let p28:=fun hu=>k316 hu a0
   let p29:=nn (fun hu=>k454 p19 p27 p28 hu)
   let p30:=fun hu=>k63 p29 hu
   let p31:=fun hu=>k168 p2 hu
   let p32:=fun hu=>k162 hu p19
   let p33:=nn (fun hu=>k8 p32 p28 hu)
   let p34:=fun hu=>k132 p33 hu
   let p35:=nn (fun hu=>k108 p31 hu p34)
   let p36:=fun hu=>k349 hu p35
   let p37:=fun hu=>k212 p29 hu
   let p38:=fun hu=>k510 hu p30 p36 p37
   k525 p9 p16 p24 p25 p26 p7 p38 p36
  have k704:c 40 = 1 → c 33 = 1 → c 22 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k166 a1 hu
   let p1:=fun hu=>k684 hu a1 a0 a3
   let p2:=fun hu=>k181 hu a0
   let p3:=nn (fun hu=>k41 p1 p2 hu)
   let p4:=fun hu=>k202 p3 hu
   let p5:=nn (fun hu=>k81 hu p0 p4)
   let p6:=fun hu=>k336 p5 hu
   let p7:=fun hu=>k169 a0 hu
   let p8:=nn (fun hu=>k108 p6 p7 hu)
   let p9:=fun hu=>k350 hu p8
   let p10:=fun hu=>k142 a3 hu
   let p11:=fun hu=>k242 p3 hu
   let p12:=nn (fun hu=>k64 hu p10 p11)
   let p13:=fun hu=>k35 a3 hu
   let p14:=fun hu=>k668 hu p9 p12 p13
   let p15:=nn (fun hu=>k392 a1 p14 hu p9)
   let p16:=nn (fun hu=>k420 p15 hu p14)
   let p17:=fun hu=>k327 hu p16
   let p18:=fun hu=>k334 hu a1
   let p19:=nn (fun hu=>k6 hu p18 p9)
   let p20:=fun hu=>k288 p19 hu
   let p21:=nn (fun hu=>k400 p12 p13 p20 hu)
   let p22:=fun hu=>k122 hu p21
   let p23:=fun hu=>k155 p3 hu
   k46 p17 p22 p23
  have k705:c 1 ≠ 2 → c 45 ≠ 0 → c 18 ≠ 2 → c 33 = 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k334 hu a3
   let p1:=nn (fun hu=>k6 hu p0 a0)
   let p2:=fun hu=>k288 p1 hu
   let p3:=nn (fun hu=>k62 p2 a4 hu)
   let p4:=fun hu=>k214 p3 hu
   let p5:=nn (fun hu=>k102 a1 hu p4)
   let p6:=fun hu=>k122 hu p5
   let p7:=nn (fun hu=>k46 hu p6 a2)
   let p8:=fun hu=>k184 hu p5
   let p9:=nn (fun hu=>k392 a3 p8 hu a0)
   let p10:=nn (fun hu=>k420 p9 hu p8)
   k327 p7 p10
  have k706:c 33 = 1 → c 22 ≠ 1 → c 39 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k261 a3 hu
   let p1:=fun hu=>k142 a3 hu
   let p2:=fun hu=>k704 hu a0 a1 a3
   let p3:=fun hu=>k643 hu
   let p4:=nn (fun hu=>k95 hu p2 p3)
   let p5:=fun hu=>k180 hu p4
   let p6:=fun hu=>k388 hu a1 p5 p3
   let p7:=fun hu=>k411 hu p1 p6 p5
   let p8:=nn (fun hu=>k705 hu p7 p6 a0 p0)
   let p9:=fun hu=>k290 p8 hu
   let p10:=nn (fun hu=>k62 hu p0 p9)
   let p11:=fun hu=>k309 hu p10
   let p12:=fun hu=>k168 p4 hu
   let p13:=fun hu=>k350 p8 hu
   let p14:=nn (fun hu=>k108 p12 hu p13)
   let p15:=fun hu=>k131 hu p14
   let p16:=fun hu=>k330 hu p4
   let p17:=nn (fun hu=>k91 p16 a2 hu)
   let p18:=fun hu=>k317 hu p17
   k8 p11 p15 p18
  have k707:c 38 = 0 → c 18 ≠ 2 → c 14 ≠ 1 → c 45 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k420 a0 hu a2)
   let p1:=fun hu=>k327 hu p0
   let p2:=nn (fun hu=>k46 p1 hu a1)
   let p3:=fun hu=>k249 hu a0
   let p4:=nn (fun hu=>k37 p3 a2 hu)
   let p5:=fun hu=>k185 p4 hu
   let p6:=nn (fun hu=>k102 a3 hu p5)
   k122 p2 p6
  have k708:c 5 ≠ 0 → c 38 ≠ 0 → c 46 = 2 → c 18 ≠ 2 → c 6 ≠ 0 → c 25 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k14 a0 a6 hu)
   let p1:=fun hu=>k703 hu a7 a8
   let p2:=fun hu=>k375 hu a7 p1 a5
   let p3:=fun hu=>k588 a2 hu
   let p4:=fun hu=>k403 hu p2 p1 p3
   let p5:=fun hu=>k706 hu p4 p1 a8
   let p6:=fun hu=>k268 hu a8
   let p7:=fun hu=>k211 hu a2
   let p8:=nn (fun hu=>k11 hu p6 p7)
   let p9:=fun hu=>k171 p8 hu
   let p10:=fun hu=>k35 a8 hu
   let p11:=nn (fun hu=>k446 a2 p6 p10 hu)
   let p12:=fun hu=>k701 hu a8
   let p13:=fun hu=>k314 p0 hu
   let p14:=fun hu=>k191 p0 hu
   let p15:=fun hu=>k128 a8 hu
   let p16:=nn (fun hu=>k670 p5 hu a4 p9 a2 p11 p12 a3 p13 p14 p4 p15 p10)
   let p17:=fun hu=>k253 hu p16
   let p18:=fun hu=>k221 p0 hu
   let p19:=nn (fun hu=>k69 hu p17 p18)
   let p20:=fun hu=>k277 hu p19
   let p21:=nn (fun hu=>k74 p12 p5 hu)
   let p22:=fun hu=>k335 hu p21
   let p23:=fun hu=>k668 hu p22 p11 p10
   let p24:=nn (fun hu=>k669 hu p23 p5 p9 a2 p11 p12 p13 p14 p4 p15)
   let p25:=fun hu=>k58 p24 hu
   let p26:=fun hu=>k33 hu a8
   let p27:=fun hu=>k551 hu p13 a2 a4 p9 p26 a1 p5
   let p28:=fun hu=>k688 p25 hu p27 a0 a4 p9 a8
   let p29:=nn (fun hu=>k690 p1 hu a5 a7 p28)
   let p30:=fun hu=>k145 hu p29
   let p31:=nn (fun hu=>k59 hu p30 a5)
   let p32:=fun hu=>k306 p31 hu
   let p33:=fun hu=>k352 hu p16
   let p34:=nn (fun hu=>k18 a4 p33 hu)
   let p35:=fun hu=>k266 p34 hu
   let p36:=nn (fun hu=>k25 p20 hu p35)
   let p37:=fun hu=>k244 hu p36
   k457 p0 p20 p32 a5 p37
  have k709:c 16 ≠ 0 → c 46 ≠ 1 → c 14 ≠ 1 → c 45 ≠ 0 → c 6 ≠ 0 → c 25 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k703 hu a7 a8
   let p1:=fun hu=>k375 hu a7 p0 a5
   let p2:=fun hu=>k643 hu
   let p3:=fun hu=>k403 hu p1 p0 p2
   let p4:=fun hu=>k388 hu p3 a0 p2
   let p5:=fun hu=>k707 hu p4 a2 a3
   let p6:=fun hu=>k142 a8 hu
   let p7:=fun hu=>k701 hu a8
   let p8:=fun hu=>k706 hu p3 p0 a8
   let p9:=nn (fun hu=>k74 p7 p8 hu)
   let p10:=fun hu=>k167 p9 hu
   let p11:=fun hu=>k393 hu p6 a0 p10
   let p12:=nn (fun hu=>k103 p11 a1 hu)
   let p13:=nn (fun hu=>k708 hu p5 p12 p4 a4 a5 a6 a7 a8)
   let p14:=fun hu=>k359 p13 hu
   let p15:=nn (fun hu=>k570 p14 hu)
   let p16:=fun hu=>k179 p15 hu
   let p17:=fun hu=>k189 p13 hu
   let p18:=fun hu=>k33 hu a8
   let p19:=fun hu=>k128 a8 hu
   let p20:=nn (fun hu=>k429 p5 p12 hu p16 p17 p8 p18 p19)
   let p21:=fun hu=>k312 p13 hu
   let p22:=fun hu=>k428 hu p5 p16
   k437 p20 p21 p22 p16
  have k710:c 28 = 0 → c 48 ≠ 2 → c 6 ≠ 0 → c 25 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k701 hu a6
   let p1:=fun hu=>k703 hu a5 a6
   let p2:=fun hu=>k375 hu a5 p1 a3
   let p3:=fun hu=>k643 hu
   let p4:=fun hu=>k403 hu p2 p1 p3
   let p5:=fun hu=>k706 hu p4 p1 a6
   let p6:=nn (fun hu=>k74 p0 p5 hu)
   let p7:=fun hu=>k227 p6 hu
   let p8:=fun hu=>k288 hu a0
   let p9:=fun hu=>k335 hu p6
   let p10:=nn (fun hu=>k6 p8 hu p9)
   let p11:=fun hu=>k349 p10 hu
   let p12:=nn (fun hu=>k108 hu p11 a1)
   let p13:=fun hu=>k336 hu p12
   let p14:=fun hu=>k444 hu p7 p13 p5
   let p15:=fun hu=>k268 hu a6
   let p16:=fun hu=>k35 a6 hu
   let p17:=fun hu=>k247 p10 hu
   let p18:=fun hu=>k212 a0 hu
   let p19:=nn (fun hu=>k709 hu p14 p17 p18 a2 a3 a4 a5 a6)
   let p20:=fun hu=>k240 p19 hu
   let p21:=fun hu=>k446 hu p15 p16 p20
   let p22:=nn (fun hu=>k103 hu p14 p21)
   let p23:=fun hu=>k206 hu p22
   let p24:=nn (fun hu=>k85 p23 hu p7)
   let p25:=fun hu=>k295 hu p24
   let p26:=fun hu=>k209 hu p22
   let p27:=nn (fun hu=>k11 p26 p15 hu)
   let p28:=fun hu=>k173 p27 hu
   let p29:=nn (fun hu=>k54 hu p25 p28)
   let p30:=fun hu=>k270 p29 hu
   let p31:=nn (fun hu=>k630 p30 p28 a2 hu p15)
   let p32:=fun hu=>k142 a6 hu
   let p33:=nn (fun hu=>k64 p20 p32 hu)
   let p34:=fun hu=>k287 p33 hu
   let p35:=fun hu=>k167 p6 hu
   let p36:=nn (fun hu=>k426 p22 p32 hu p18 p35 p3)
   let p37:=fun hu=>k343 p36 hu
   let p38:=nn (fun hu=>k572 p37 hu)
   let p39:=fun hu=>k157 hu p38
   let p40:=fun hu=>k153 p19 hu
   let p41:=fun hu=>k678 hu p34 p39 p40
   let p42:=nn (fun hu=>k679 p0 p5 p13 p33 p41 p39 hu p15)
   let p43:=fun hu=>k189 p42 hu
   let p44:=nn (fun hu=>k677 p0 p13 p32 p21 p5 p39 hu p15)
   let p45:=fun hu=>k293 hu p44
   k387 p31 p25 p43 p45
  have k711:c 16 = 0 → c 28 ≠ 0 → c 48 ≠ 2 → c 6 ≠ 0 → c 33 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k701 hu a5
   let p1:=nn (fun hu=>k74 p0 a4 hu)
   let p2:=fun hu=>k227 p1 hu
   let p3:=fun hu=>k200 a0 hu
   let p4:=fun hu=>k444 hu p2 p3 a4
   let p5:=fun hu=>k268 hu a5
   let p6:=fun hu=>k35 a5 hu
   let p7:=fun hu=>k240 a0 hu
   let p8:=fun hu=>k446 hu p5 p6 p7
   let p9:=nn (fun hu=>k103 hu p4 p8)
   let p10:=fun hu=>k206 hu p9
   let p11:=nn (fun hu=>k85 p10 hu p2)
   let p12:=fun hu=>k295 hu p11
   let p13:=fun hu=>k209 hu p9
   let p14:=nn (fun hu=>k11 p13 p5 hu)
   let p15:=fun hu=>k173 p14 hu
   let p16:=nn (fun hu=>k54 hu p12 p15)
   let p17:=fun hu=>k270 p16 hu
   let p18:=fun hu=>k142 a5 hu
   let p19:=nn (fun hu=>k64 p7 p18 hu)
   let p20:=nn (fun hu=>k504 p0 p2 p3 hu p4 a2)
   let p21:=fun hu=>k247 p20 hu
   let p22:=fun hu=>k261 a5 hu
   let p23:=nn (fun hu=>k62 a1 p22 hu)
   let p24:=fun hu=>k290 hu p23
   let p25:=fun hu=>k643 hu
   let p26:=nn (fun hu=>k423 hu a0 a1 p21 p24 p25)
   let p27:=fun hu=>k159 hu p26
   let p28:=fun hu=>k51 p26 hu
   let p29:=nn (fun hu=>k679 p0 a4 p3 p19 p27 p28 hu p5)
   let p30:=fun hu=>k189 p29 hu
   let p31:=nn (fun hu=>k432 p26 hu p21)
   let p32:=fun hu=>k90 p31 hu
   let p33:=nn (fun hu=>k410 p11 hu p0 p32)
   let p34:=fun hu=>k205 hu p33
   let p35:=fun hu=>k387 hu p12 p30 p34
   k630 p17 p15 a3 p35 p5
  have k712:c 48 ≠ 2 → c 6 ≠ 0 → c 25 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k710 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k703 hu a4 a5
   let p2:=fun hu=>k375 hu a4 p1 a2
   let p3:=fun hu=>k643 hu
   let p4:=fun hu=>k403 hu p2 p1 p3
   let p5:=fun hu=>k706 hu p4 p1 a5
   let p6:=fun hu=>k711 hu p0 a0 a1 p5 a5
   let p7:=fun hu=>k142 a5 hu
   let p8:=fun hu=>k388 hu p4 p6 p3
   let p9:=fun hu=>k411 hu p7 p8 p6
   let p10:=fun hu=>k261 a5 hu
   let p11:=nn (fun hu=>k62 p0 p10 hu)
   let p12:=fun hu=>k214 p11 hu
   let p13:=nn (fun hu=>k102 p9 hu p12)
   let p14:=fun hu=>k184 hu p13
   let p15:=nn (fun hu=>k709 p6 hu p14 p9 a1 a2 a3 a4 a5)
   let p16:=fun hu=>k701 hu a5
   let p17:=nn (fun hu=>k74 p16 p5 hu)
   let p18:=fun hu=>k167 p17 hu
   let p19:=nn (fun hu=>k390 p15 p5 hu p18)
   let p20:=fun hu=>k707 hu p8 p14 p9
   let p21:=nn (fun hu=>k425 p19 hu p20 p5)
   let p22:=nn (fun hu=>k428 p21 p20 hu)
   let p23:=fun hu=>k179 hu p22
   let p24:=nn (fun hu=>k570 hu p23)
   let p25:=fun hu=>k359 hu p24
   let p26:=fun hu=>k148 p22 hu
   let p27:=fun hu=>k205 hu p21
   let p28:=fun hu=>k294 hu p19
   let p29:=fun hu=>k268 hu a5
   let p30:=fun hu=>k35 a5 hu
   let p31:=fun hu=>k227 p17 hu
   let p32:=nn (fun hu=>k444 p15 p31 hu p5)
   let p33:=fun hu=>k336 p32 hu
   let p34:=nn (fun hu=>k108 p33 hu a0)
   let p35:=fun hu=>k131 hu p34
   let p36:=fun hu=>k452 hu p26 p27 p28 p29 p30 p35 p0
   k14 p25 a3 p36
  have k713:c 38 ≠ 0 → c 16 ≠ 0 → c 6 ≠ 0 → c 25 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k701 hu a6
   let p1:=fun hu=>k703 hu a5 a6
   let p2:=fun hu=>k375 hu a5 p1 a3
   let p3:=fun hu=>k643 hu
   let p4:=fun hu=>k403 hu p2 p1 p3
   let p5:=fun hu=>k706 hu p4 p1 a6
   let p6:=nn (fun hu=>k74 p0 p5 hu)
   let p7:=fun hu=>k199 p6 hu
   let p8:=nn (fun hu=>k89 a0 hu p7)
   let p9:=fun hu=>k250 hu p8
   let p10:=fun hu=>k142 a6 hu
   let p11:=fun hu=>k388 hu p4 a1 p3
   let p12:=fun hu=>k411 hu p10 p11 a1
   let p13:=nn (fun hu=>k709 a1 hu p9 p12 a2 a3 a4 a5 a6)
   let p14:=nn (fun hu=>k712 hu a2 a3 a4 a5 a6)
   let p15:=fun hu=>k338 hu p14
   let p16:=nn (fun hu=>k390 p13 p5 hu p15)
   let p17:=nn (fun hu=>k425 p16 hu a0 p5)
   let p18:=nn (fun hu=>k428 p17 a0 hu)
   let p19:=fun hu=>k179 hu p18
   let p20:=nn (fun hu=>k570 hu p19)
   let p21:=fun hu=>k359 hu p20
   let p22:=fun hu=>k205 hu p17
   let p23:=fun hu=>k176 hu p8
   let p24:=fun hu=>k689 hu p21 p22 p23 a0
   let p25:=nn (fun hu=>k14 p21 a4 hu)
   let p26:=fun hu=>k191 p25 hu
   let p27:=nn (fun hu=>k57 hu p24 p26)
   let p28:=fun hu=>k345 p27 hu
   let p29:=fun hu=>k294 hu p16
   let p30:=fun hu=>k394 hu p29 p24 p22
   let p31:=nn (fun hu=>k99 p28 hu p30)
   let p32:=fun hu=>k253 hu p31
   let p33:=fun hu=>k221 p25 hu
   let p34:=nn (fun hu=>k69 hu p32 p33)
   let p35:=fun hu=>k277 hu p34
   let p36:=fun hu=>k688 p24 hu p30 p21 a2 p29 a6
   let p37:=nn (fun hu=>k690 p1 hu a3 a5 p36)
   let p38:=fun hu=>k145 hu p37
   let p39:=nn (fun hu=>k59 hu p38 a3)
   let p40:=fun hu=>k324 hu p39
   let p41:=fun hu=>k322 p25 hu
   let p42:=nn (fun hu=>k48 p40 hu p41)
   let p43:=fun hu=>k229 hu p42
   let p44:=fun hu=>k352 hu p31
   let p45:=nn (fun hu=>k18 a2 p44 hu)
   let p46:=fun hu=>k266 p45 hu
   k25 p35 p43 p46
  have k714:c 16 ≠ 0 → c 6 ≠ 0 → c 25 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k713 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k703 hu a4 a5
   let p2:=fun hu=>k375 hu a4 p1 a2
   let p3:=fun hu=>k643 hu
   let p4:=fun hu=>k403 hu p2 p1 p3
   let p5:=fun hu=>k388 hu p4 a0 p3
   let p6:=fun hu=>k142 a5 hu
   let p7:=fun hu=>k411 hu p6 p5 a0
   let p8:=nn (fun hu=>k707 p0 p5 hu p7)
   let p9:=nn (fun hu=>k712 hu a1 a2 a3 a4 a5)
   let p10:=fun hu=>k350 hu p9
   let p11:=fun hu=>k184 p8 hu
   let p12:=nn (fun hu=>k416 p6 hu p5 a0 p11)
   let p13:=fun hu=>k35 a5 hu
   k668 p8 p10 p12 p13
  have k715:c 6 ≠ 0 → c 25 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k714 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k200 p0 hu
   let p2:=nn (fun hu=>k712 hu a0 a1 a2 a3 a4)
   let p3:=fun hu=>k338 hu p2
   let p4:=nn (fun hu=>k81 p1 hu p3)
   let p5:=fun hu=>k281 p4 hu
   let p6:=fun hu=>k268 hu a4
   let p7:=fun hu=>k35 a4 hu
   let p8:=fun hu=>k240 p0 hu
   let p9:=fun hu=>k446 hu p6 p7 p8
   let p10:=nn (fun hu=>k103 hu p5 p9)
   let p11:=fun hu=>k206 hu p10
   let p12:=fun hu=>k701 hu a4
   let p13:=fun hu=>k643 hu
   let p14:=fun hu=>k703 hu a3 a4
   let p15:=fun hu=>k375 hu a3 p14 a1
   let p16:=fun hu=>k403 hu p15 p14 p13
   let p17:=fun hu=>k43 p0 hu
   let p18:=fun hu=>k153 p0 hu
   let p19:=nn (fun hu=>k440 p13 p16 p17 hu p18)
   let p20:=fun hu=>k684 p0 hu p19 a4
   let p21:=nn (fun hu=>k74 p12 p20 hu)
   let p22:=fun hu=>k227 p21 hu
   let p23:=nn (fun hu=>k85 p11 hu p22)
   let p24:=fun hu=>k295 hu p23
   let p25:=fun hu=>k209 hu p10
   let p26:=nn (fun hu=>k11 p25 p6 hu)
   let p27:=fun hu=>k173 p26 hu
   let p28:=nn (fun hu=>k54 hu p24 p27)
   let p29:=fun hu=>k255 hu p28
   let p30:=fun hu=>k270 p28 hu
   let p31:=nn (fun hu=>k630 p30 p27 a0 hu p6)
   let p32:=fun hu=>k254 hu p31
   let p33:=nn (fun hu=>k498 p29 p22 p12 p30 p32 hu p24)
   let p34:=fun hu=>k90 hu p33
   let p35:=fun hu=>k250 hu p33
   let p36:=fun hu=>k432 hu p34 p35
   let p37:=fun hu=>k142 a4 hu
   let p38:=fun hu=>k180 p0 hu
   let p39:=fun hu=>k350 hu p2
   let p40:=nn (fun hu=>k438 p13 p38 p39 hu p35 p36 p17)
   let p41:=fun hu=>k212 p40 hu
   let p42:=nn (fun hu=>k433 p37 hu p10 p41 p3)
   let p43:=fun hu=>k329 p42 hu
   let p44:=nn (fun hu=>k50 p36 hu p43)
   let p45:=nn (fun hu=>k426 p10 p37 hu p41 p3 p13)
   let p46:=fun hu=>k343 p45 hu
   let p47:=nn (fun hu=>k572 p46 hu)
   k157 p44 p47
  have k716:c 16 = 0 → c 31 ≠ 2 → c 46 ≠ 2 → c 23 ≠ 2 → c 43 ≠ 0 → c 33 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k701 hu a6
   let p1:=nn (fun hu=>k74 p0 a5 hu)
   let p2:=fun hu=>k227 p1 hu
   let p3:=fun hu=>k200 a0 hu
   let p4:=fun hu=>k444 hu p2 p3 a5
   let p5:=nn (fun hu=>k103 hu p4 a2)
   let p6:=fun hu=>k206 hu p5
   let p7:=nn (fun hu=>k85 p6 hu p2)
   let p8:=fun hu=>k295 hu p7
   let p9:=nn (fun hu=>k54 hu p8 a3)
   let p10:=fun hu=>k255 hu p9
   let p11:=nn (fun hu=>k498 p10 p2 p0 a4 a1 hu p8)
   let p12:=fun hu=>k90 hu p11
   let p13:=fun hu=>k250 hu p11
   let p14:=fun hu=>k432 hu p12 p13
   let p15:=fun hu=>k142 a6 hu
   let p16:=fun hu=>k643 hu
   let p17:=fun hu=>k180 a0 hu
   let p18:=fun hu=>k335 hu p1
   let p19:=fun hu=>k43 a0 hu
   let p20:=nn (fun hu=>k438 p16 p17 p18 hu p13 p14 p19)
   let p21:=fun hu=>k212 p20 hu
   let p22:=fun hu=>k167 p1 hu
   let p23:=nn (fun hu=>k433 p15 hu p5 p21 p22)
   let p24:=fun hu=>k329 p23 hu
   let p25:=nn (fun hu=>k50 p14 hu p24)
   let p26:=nn (fun hu=>k426 p5 p15 hu p21 p22 p16)
   let p27:=fun hu=>k343 p26 hu
   let p28:=nn (fun hu=>k572 p27 hu)
   k157 p25 p28
  have k717:c 38 ≠ 0 → c 43 = 2 → c 37 = 0 → c 37 ≠ 2 → c 38 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k294 hu a2
   let p1:=fun hu=>k427 hu p0 a3 a0 a5
   let p2:=nn (fun hu=>k394 a1 p0 hu p1)
   let p3:=nn (fun hu=>k89 a0 hu a4)
   let p4:=fun hu=>k176 hu p3
   let p5:=nn (fun hu=>k689 p2 hu p1 p4 a0)
   let p6:=nn (fun hu=>k425 a2 hu a0 a5)
   let p7:=nn (fun hu=>k428 p6 a0 hu)
   let p8:=fun hu=>k179 hu p7
   let p9:=nn (fun hu=>k570 hu p8)
   k359 p5 p9
  have k718:c 25 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 a3 hu
   let p1:=nn (fun hu=>k715 hu a0 a1 a2 a3)
   let p2:=fun hu=>k351 p1 hu
   let p3:=fun hu=>k264 p1 hu
   let p4:=fun hu=>k274 p1 hu
   let p5:=fun hu=>k128 a3 hu
   let p6:=nn (fun hu=>k77 p4 p5 hu)
   let p7:=fun hu=>k126 hu p6
   let p8:=nn (fun hu=>k2 a2 hu p7)
   let p9:=fun hu=>k244 p8 hu
   let p10:=nn (fun hu=>k25 p3 p9 hu)
   let p11:=fun hu=>k279 p10 hu
   let p12:=fun hu=>k297 hu p1
   let p13:=fun hu=>k268 hu a3
   let p14:=nn (fun hu=>k11 p12 p13 hu)
   let p15:=fun hu=>k211 p14 hu
   let p16:=fun hu=>k173 p14 hu
   let p17:=fun hu=>k703 hu a2 a3
   let p18:=fun hu=>k375 hu a2 p17 a0
   let p19:=fun hu=>k643 hu
   let p20:=fun hu=>k403 hu p18 p17 p19
   let p21:=fun hu=>k706 hu p20 p17 a3
   let p22:=fun hu=>k716 hu p11 p15 p16 p2 p21 a3
   let p23:=fun hu=>k701 hu a3
   let p24:=nn (fun hu=>k74 p23 p21 hu)
   let p25:=fun hu=>k167 p24 hu
   let p26:=fun hu=>k393 hu p0 p22 p25
   let p27:=nn (fun hu=>k103 p26 hu p15)
   let p28:=nn (fun hu=>k390 p27 p21 hu p25)
   let p29:=fun hu=>k294 hu p28
   let p30:=nn (fun hu=>k54 p29 hu p16)
   let p31:=fun hu=>k271 p30 hu
   let p32:=nn (fun hu=>k99 p2 p31 hu)
   let p33:=fun hu=>k227 p24 hu
   let p34:=fun hu=>k199 p24 hu
   let p35:=nn (fun hu=>k717 hu p32 p28 p33 p34 p21)
   let p36:=fun hu=>k256 hu p30
   let p37:=fun hu=>k33 hu a3
   let p38:=fun hu=>k388 hu p20 p22 p19
   let p39:=fun hu=>k411 hu p0 p38 p22
   let p40:=nn (fun hu=>k431 p35 p15 p20 p36 p21 p37 p39 hu p25 p19)
   let p41:=fun hu=>k335 hu p24
   let p42:=fun hu=>k35 a3 hu
   let p43:=fun hu=>k668 p40 p41 hu p42
   let p44:=fun hu=>k184 p40 hu
   k416 p0 p43 p38 p22 p44
  have k719:c 18 ≠ 2 → c 16 ≠ 0 → c 1 ≠ 2 → c 38 = 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k142 a4 hu
   let p1:=fun hu=>k411 hu p0 a0 a1
   let p2:=nn (fun hu=>k707 a3 a0 hu p1)
   let p3:=fun hu=>k184 p2 hu
   let p4:=nn (fun hu=>k416 p0 hu a0 a1 p3)
   let p5:=fun hu=>k35 a4 hu
   k668 p2 a2 p4 p5
  have k720:c 16 ≠ 0 → c 1 ≠ 2 → c 38 = 0 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k719 hu a0 a1 a2 a3)
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k388 p0 hu a0 p1)
   let p3:=fun hu=>k234 hu a2
   let p4:=nn (fun hu=>k571 p3 hu)
   let p5:=fun hu=>k193 p4 hu
   let p6:=fun hu=>k47 hu p0
   k439 p2 p5 p6
  have k721:c 33 ≠ 1 → c 38 = 0 → c 8 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 hu a1
   let p1:=nn (fun hu=>k74 p0 a0 hu)
   let p2:=fun hu=>k227 p1 hu
   let p3:=fun hu=>k335 hu p1
   let p4:=nn (fun hu=>k720 hu p3 a1 a3)
   let p5:=fun hu=>k200 p4 hu
   let p6:=fun hu=>k444 hu p2 p5 a0
   let p7:=fun hu=>k268 hu a3
   let p8:=fun hu=>k35 a3 hu
   let p9:=fun hu=>k240 p4 hu
   let p10:=fun hu=>k446 hu p7 p8 p9
   let p11:=nn (fun hu=>k103 hu p6 p10)
   let p12:=fun hu=>k206 hu p11
   let p13:=nn (fun hu=>k85 p12 hu p2)
   let p14:=fun hu=>k295 hu p13
   let p15:=fun hu=>k209 hu p11
   let p16:=nn (fun hu=>k11 p15 p7 hu)
   let p17:=fun hu=>k173 p16 hu
   let p18:=nn (fun hu=>k54 hu p14 p17)
   let p19:=fun hu=>k270 p18 hu
   let p20:=fun hu=>k142 a3 hu
   let p21:=nn (fun hu=>k64 p9 p20 hu)
   let p22:=fun hu=>k249 hu a1
   let p23:=fun hu=>k234 hu a1
   let p24:=nn (fun hu=>k571 p23 hu)
   let p25:=fun hu=>k193 p24 hu
   let p26:=nn (fun hu=>k679 p0 a0 p5 p21 p22 p25 hu p7)
   let p27:=fun hu=>k189 p26 hu
   let p28:=nn (fun hu=>k677 p0 p5 p20 p10 a0 p25 hu p7)
   let p29:=fun hu=>k293 hu p28
   let p30:=fun hu=>k387 hu p14 p27 p29
   let p31:=nn (fun hu=>k630 p19 p17 hu p30 p7)
   let p32:=fun hu=>k264 p31 hu
   let p33:=fun hu=>k255 hu p18
   let p34:=fun hu=>k90 a1 hu
   let p35:=nn (fun hu=>k498 p33 p2 p0 p19 hu p34 p14)
   let p36:=fun hu=>k279 hu p35
   k25 p32 a2 p36
  have k722:c 38 = 0 → c 8 ≠ 1 → c 39 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k261 a3 hu
   let p1:=nn (fun hu=>k721 hu a0 a1 a3)
   let p2:=nn (fun hu=>k706 p1 hu a2 a3)
   let p3:=fun hu=>k216 hu p2
   let p4:=fun hu=>k53 hu p2
   let p5:=fun hu=>k643 hu
   let p6:=fun hu=>k391 hu p3 p4 p5
   let p7:=nn (fun hu=>k720 p6 hu a0 a3)
   let p8:=fun hu=>k290 p7 hu
   let p9:=nn (fun hu=>k62 hu p0 p8)
   let p10:=fun hu=>k309 hu p9
   let p11:=fun hu=>k119 p2 hu
   let p12:=nn (fun hu=>k95 hu p11 p5)
   let p13:=fun hu=>k168 p12 hu
   let p14:=fun hu=>k350 p7 hu
   let p15:=nn (fun hu=>k108 p13 hu p14)
   let p16:=fun hu=>k131 hu p15
   let p17:=fun hu=>k330 hu p12
   let p18:=nn (fun hu=>k91 p17 a2 hu)
   let p19:=fun hu=>k317 hu p18
   k8 p10 p16 p19
  have k723:c 1 = 2 → c 39 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k261 a2 hu
   let p1:=fun hu=>k290 a0 hu
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k309 hu p2
   let p4:=fun hu=>k701 hu a2
   let p5:=fun hu=>k335 a0 hu
   let p6:=nn (fun hu=>k74 p4 hu p5)
   let p7:=nn (fun hu=>k706 p6 hu a1 a2)
   let p8:=fun hu=>k119 p7 hu
   let p9:=fun hu=>k643 hu
   let p10:=nn (fun hu=>k95 hu p8 p9)
   let p11:=fun hu=>k168 p10 hu
   let p12:=fun hu=>k350 a0 hu
   let p13:=nn (fun hu=>k108 p11 hu p12)
   let p14:=fun hu=>k131 hu p13
   let p15:=fun hu=>k330 hu p10
   let p16:=nn (fun hu=>k91 p15 a1 hu)
   let p17:=fun hu=>k317 hu p16
   k8 p3 p14 p17
  have k724:c 33 = 1 → c 16 ≠ 0 → c 38 ≠ 0 → c 39 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k706 a0 hu a3 a4)
   let p1:=fun hu=>k723 hu a3 a4
   let p2:=nn (fun hu=>k392 a0 hu a2 p1)
   let p3:=fun hu=>k160 p2 hu
   let p4:=nn (fun hu=>k439 p0 p3 hu)
   let p5:=fun hu=>k142 a4 hu
   let p6:=fun hu=>k35 a4 hu
   let p7:=fun hu=>k668 p2 p1 hu p6
   let p8:=fun hu=>k184 p2 hu
   let p9:=nn (fun hu=>k416 p5 p7 hu a1 p8)
   k47 p4 p9
  have k725:c 37 = 0 → c 37 ≠ 2 → c 38 ≠ 2 → c 33 ≠ 1 → c 38 ≠ 0 → c 8 ≠ 1 → c 5 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k717 a4 hu a0 a1 a2 a3
   let p1:=fun hu=>k294 hu a0
   let p2:=nn (fun hu=>k425 a0 hu a4 a3)
   let p3:=nn (fun hu=>k428 p2 a4 hu)
   let p4:=fun hu=>k179 hu p3
   let p5:=nn (fun hu=>k570 hu p4)
   let p6:=fun hu=>k359 hu p5
   let p7:=fun hu=>k427 hu p1 a1 a4 a3
   let p8:=nn (fun hu=>k89 a4 hu a2)
   let p9:=fun hu=>k176 hu p8
   let p10:=fun hu=>k689 hu p6 p7 p9 a4
   let p11:=nn (fun hu=>k14 p6 a6 hu)
   let p12:=fun hu=>k191 p11 hu
   let p13:=nn (fun hu=>k57 hu p10 p12)
   let p14:=fun hu=>k345 p13 hu
   let p15:=nn (fun hu=>k99 p14 hu p0)
   let p16:=fun hu=>k253 hu p15
   let p17:=fun hu=>k221 p11 hu
   let p18:=nn (fun hu=>k69 hu p16 p17)
   let p19:=fun hu=>k277 hu p18
   let p20:=nn (fun hu=>k397 hu p0 p1 a7 p16 p19)
   let p21:=nn (fun hu=>k25 p19 a5 hu)
   k266 p20 p21
  have k726:c 5 = 0 → c 46 = 2 → c 33 ≠ 1 → c 38 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k359 a0 hu
   let p1:=nn (fun hu=>k570 p0 hu)
   let p2:=fun hu=>k179 p1 hu
   let p3:=fun hu=>k189 a0 hu
   let p4:=fun hu=>k33 hu a4
   let p5:=fun hu=>k128 a4 hu
   let p6:=nn (fun hu=>k429 a3 a1 hu p2 p3 a2 p4 p5)
   let p7:=fun hu=>k312 a0 hu
   let p8:=fun hu=>k428 hu a3 p2
   k437 p6 p7 p8 p2
  have k727:c 16 ≠ 0 → c 8 ≠ 1 → c 5 ≠ 1 → c 39 ≠ 1 → c 12 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k142 a4 hu
   let p1:=fun hu=>k701 hu a4
   let p2:=fun hu=>k722 hu a1 a3 a4
   let p3:=fun hu=>k724 hu a0 p2 a3 a4
   let p4:=nn (fun hu=>k74 p1 p3 hu)
   let p5:=fun hu=>k167 p4 hu
   let p6:=fun hu=>k393 hu p0 a0 p5
   let p7:=fun hu=>k227 p4 hu
   let p8:=fun hu=>k199 p4 hu
   let p9:=fun hu=>k268 hu a4
   let p10:=fun hu=>k725 hu p7 p8 p3 p2 a1 a2 p9
   let p11:=nn (fun hu=>k85 p10 hu p7)
   let p12:=fun hu=>k207 p11 hu
   let p13:=nn (fun hu=>k103 p6 p12 hu)
   let p14:=fun hu=>k726 hu p13 p3 p2 a4
   let p15:=fun hu=>k211 hu p13
   let p16:=nn (fun hu=>k11 hu p9 p15)
   let p17:=fun hu=>k171 p16 hu
   let p18:=fun hu=>k427 hu p17 p7 p2 p3
   let p19:=nn (fun hu=>k89 p2 hu p8)
   let p20:=fun hu=>k176 hu p19
   let p21:=fun hu=>k689 hu p14 p18 p20 p2
   let p22:=nn (fun hu=>k14 p14 a2 hu)
   let p23:=fun hu=>k191 p22 hu
   let p24:=nn (fun hu=>k57 hu p21 p23)
   let p25:=fun hu=>k345 p24 hu
   let p26:=fun hu=>k314 p22 hu
   let p27:=fun hu=>k297 p16 hu
   let p28:=fun hu=>k33 hu a4
   let p29:=fun hu=>k551 hu p26 p13 p27 p17 p28 p2 p3
   let p30:=nn (fun hu=>k99 p25 hu p29)
   let p31:=fun hu=>k253 hu p30
   let p32:=fun hu=>k221 p22 hu
   let p33:=nn (fun hu=>k69 hu p31 p32)
   let p34:=fun hu=>k277 hu p33
   let p35:=fun hu=>k352 hu p30
   let p36:=nn (fun hu=>k18 p27 p35 hu)
   let p37:=fun hu=>k266 p36 hu
   k25 p34 a1 p37
  have k728:c 5 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k718 hu a0 a1 a2)
   let p1:=fun hu=>k140 hu p0
   let p2:=nn (fun hu=>k2 a1 hu p1)
   let p3:=fun hu=>k244 p2 hu
   let p4:=fun hu=>k703 hu a1 a2
   let p5:=fun hu=>k722 hu p3 p4 a2
   let p6:=fun hu=>k701 hu a2
   let p7:=nn (fun hu=>k727 hu p3 a0 p4 a2)
   let p8:=fun hu=>k180 p7 hu
   let p9:=fun hu=>k643 hu
   let p10:=nn (fun hu=>k95 p8 hu p9)
   let p11:=fun hu=>k684 p7 hu p10 a2
   let p12:=nn (fun hu=>k74 p6 p11 hu)
   let p13:=fun hu=>k199 p12 hu
   let p14:=nn (fun hu=>k89 p5 hu p13)
   let p15:=fun hu=>k250 hu p14
   let p16:=fun hu=>k432 hu p5 p15
   let p17:=fun hu=>k142 a2 hu
   let p18:=fun hu=>k227 p12 hu
   let p19:=fun hu=>k200 p7 hu
   let p20:=fun hu=>k444 hu p18 p19 p11
   let p21:=fun hu=>k268 hu a2
   let p22:=fun hu=>k35 a2 hu
   let p23:=fun hu=>k240 p7 hu
   let p24:=fun hu=>k446 hu p21 p22 p23
   let p25:=nn (fun hu=>k103 hu p20 p24)
   let p26:=fun hu=>k723 hu p4 a2
   let p27:=fun hu=>k43 p7 hu
   let p28:=nn (fun hu=>k438 p9 p8 p26 hu p15 p16 p27)
   let p29:=fun hu=>k212 p28 hu
   let p30:=fun hu=>k167 p12 hu
   let p31:=nn (fun hu=>k433 p17 hu p25 p29 p30)
   let p32:=fun hu=>k329 p31 hu
   let p33:=nn (fun hu=>k50 p16 hu p32)
   let p34:=nn (fun hu=>k426 p25 p17 hu p29 p30 p9)
   let p35:=fun hu=>k343 p34 hu
   let p36:=nn (fun hu=>k572 p35 hu)
   k157 p33 p36
  have k729:c 16 = 0 → c 33 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k728 hu a2 a3)
   let p1:=fun hu=>k321 p0 hu
   let p2:=fun hu=>k703 hu a2 a3
   let p3:=nn (fun hu=>k699 hu p2 a2 p0)
   let p4:=fun hu=>k326 hu p3
   let p5:=nn (fun hu=>k48 hu p1 p4)
   let p6:=fun hu=>k228 hu p5
   let p7:=fun hu=>k140 hu p3
   let p8:=nn (fun hu=>k2 a2 hu p7)
   let p9:=fun hu=>k244 p8 hu
   let p10:=nn (fun hu=>k25 p6 p9 hu)
   let p11:=fun hu=>k268 hu a3
   let p12:=fun hu=>k35 a3 hu
   let p13:=fun hu=>k240 a0 hu
   let p14:=fun hu=>k446 hu p11 p12 p13
   let p15:=fun hu=>k701 hu a3
   let p16:=nn (fun hu=>k74 p15 a1 hu)
   let p17:=fun hu=>k227 p16 hu
   let p18:=fun hu=>k200 a0 hu
   let p19:=fun hu=>k444 hu p17 p18 a1
   let p20:=nn (fun hu=>k103 hu p19 p14)
   let p21:=fun hu=>k209 hu p20
   let p22:=nn (fun hu=>k11 p21 p11 hu)
   let p23:=fun hu=>k173 p22 hu
   let p24:=fun hu=>k299 p22 hu
   let p25:=fun hu=>k220 p0 hu
   let p26:=fun hu=>k396 hu p24 p25 p6
   let p27:=nn (fun hu=>k716 a0 hu p14 p23 p26 a1 a3)
   k279 p10 p27
  have k730:c 23 ≠ 0 → c 37 ≠ 2 → c 33 ≠ 1 → c 6 ≠ 2 → c 38 ≠ 0 → c 8 ≠ 0 → c 31 ≠ 1 → c 24 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k397 a3 hu a0 a8 a6 a5)
   let p1:=fun hu=>k427 hu a0 a1 a4 a2
   k394 p0 a0 a7 p1
  have k731:c 33 ≠ 1 → c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k701 hu a2
   let p1:=nn (fun hu=>k74 p0 a0 hu)
   let p2:=fun hu=>k227 p1 hu
   let p3:=nn (fun hu=>k728 hu a1 a2)
   let p4:=fun hu=>k321 p3 hu
   let p5:=fun hu=>k703 hu a1 a2
   let p6:=nn (fun hu=>k699 hu p5 a1 p3)
   let p7:=fun hu=>k326 hu p6
   let p8:=nn (fun hu=>k48 hu p4 p7)
   let p9:=fun hu=>k228 hu p8
   let p10:=fun hu=>k140 hu p6
   let p11:=nn (fun hu=>k2 a1 hu p10)
   let p12:=fun hu=>k244 p11 hu
   let p13:=nn (fun hu=>k25 p9 p12 hu)
   let p14:=fun hu=>k266 hu p13
   let p15:=fun hu=>k729 hu a0 a1 a2
   let p16:=fun hu=>k723 hu p5 a2
   let p17:=fun hu=>k720 p15 p16 hu a2
   let p18:=fun hu=>k220 p3 hu
   let p19:=fun hu=>k190 p3 hu
   let p20:=fun hu=>k268 hu a2
   let p21:=nn (fun hu=>k730 hu p2 a0 p14 p17 p9 p18 p19 p20)
   let p22:=fun hu=>k171 hu p21
   let p23:=nn (fun hu=>k11 p22 p20 hu)
   let p24:=fun hu=>k142 a2 hu
   let p25:=fun hu=>k167 p1 hu
   let p26:=fun hu=>k393 hu p24 p15 p25
   let p27:=fun hu=>k294 p21 hu
   let p28:=fun hu=>k390 hu a0 p27 p25
   let p29:=nn (fun hu=>k103 p26 p28 hu)
   k211 p23 p29
  have k732:c 33 = 1 → c 16 = 0 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k180 a1 hu
   let p1:=fun hu=>k684 a1 a0 hu a2
   let p2:=fun hu=>k643 hu
   k95 p0 p1 p2
  have k733:c 33 = 1 → c 38 ≠ 0 → c 12 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k724 a0 hu a1 a3 a2)
   k732 a0 p0 a2
  have k734:c 0 ≠ 0 → c 12 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k731 hu a0 a1)
   let p1:=fun hu=>k732 p0 hu a1
   let p2:=fun hu=>k703 hu a0 a1
   let p3:=fun hu=>k723 hu p2 a1
   let p4:=nn (fun hu=>k733 p0 hu a1 p2)
   k720 p1 p3 p4 a1
  have k735:c 38 ≠ 0 → c 33 = 1 → c 12 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k732 a1 hu a2
   let p1:=nn (fun hu=>k733 a1 a0 a2 hu)
   let p2:=fun hu=>k316 hu p1
   let p3:=nn (fun hu=>k734 hu a2)
   let p4:=fun hu=>k124 p3 hu
   let p5:=nn (fun hu=>k633 a2 p2 p4 hu)
   let p6:=fun hu=>k290 hu p5
   let p7:=nn (fun hu=>k392 a1 hu a0 p6)
   let p8:=fun hu=>k160 p7 hu
   let p9:=fun hu=>k35 a2 hu
   let p10:=fun hu=>k668 p7 p6 hu p9
   let p11:=fun hu=>k142 a2 hu
   let p12:=nn (fun hu=>k64 p10 p11 hu)
   let p13:=fun hu=>k242 hu p12
   let p14:=nn (fun hu=>k646 hu p0 p8 p13)
   let p15:=fun hu=>k268 hu a2
   let p16:=fun hu=>k395 hu p9 p15 p4
   let p17:=fun hu=>k63 hu p5
   let p18:=fun hu=>k184 p7 hu
   let p19:=fun hu=>k128 a2 hu
   let p20:=nn (fun hu=>k77 p4 p19 hu)
   let p21:=fun hu=>k164 hu p20
   let p22:=nn (fun hu=>k412 p11 p16 p15 hu p0 p17 p18 p21)
   k47 p14 p22
  have k736:c 1 = 2 → c 12 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k723 a0 hu a1)
   let p1:=fun hu=>k316 hu p0
   let p2:=nn (fun hu=>k734 hu a1)
   let p3:=fun hu=>k124 p2 hu
   let p4:=fun hu=>k290 a0 hu
   k633 a1 p1 p3 p4
  have k737:c 38 = 0 → c 12 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k197 hu a0
   let p1:=fun hu=>k736 hu a1
   let p2:=nn (fun hu=>k720 hu p1 a0 a1)
   let p3:=fun hu=>k732 hu p2 a1
   let p4:=nn (fun hu=>k74 p0 p3 hu)
   let p5:=fun hu=>k227 p4 hu
   let p6:=fun hu=>k200 p2 hu
   let p7:=fun hu=>k444 hu p5 p6 p3
   let p8:=fun hu=>k268 hu a1
   let p9:=fun hu=>k35 a1 hu
   let p10:=fun hu=>k240 p2 hu
   let p11:=fun hu=>k446 hu p8 p9 p10
   let p12:=nn (fun hu=>k103 hu p7 p11)
   let p13:=fun hu=>k206 hu p12
   let p14:=fun hu=>k90 a0 hu
   let p15:=fun hu=>k142 a1 hu
   let p16:=nn (fun hu=>k64 p10 p15 hu)
   let p17:=fun hu=>k249 hu a0
   let p18:=fun hu=>k234 hu a0
   let p19:=nn (fun hu=>k571 p18 hu)
   let p20:=fun hu=>k193 p19 hu
   let p21:=nn (fun hu=>k679 p0 p3 p6 p16 p17 p20 hu p8)
   let p22:=nn (fun hu=>k734 hu a1)
   let p23:=fun hu=>k209 hu p12
   let p24:=nn (fun hu=>k11 p23 p8 hu)
   let p25:=fun hu=>k173 p24 hu
   let p26:=fun hu=>k124 p22 hu
   let p27:=fun hu=>k395 hu p9 p8 p26
   let p28:=nn (fun hu=>k721 p3 a0 hu a1)
   let p29:=fun hu=>k278 p28 hu
   let p30:=fun hu=>k243 p22 hu
   let p31:=fun hu=>k396 hu p27 p29 p30
   k645 p4 p13 p14 p0 p21 p22 p25 p31 p30
  have k738:c 16 = 0 → c 12 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k737 hu a1
   let p1:=fun hu=>k701 hu a1
   let p2:=fun hu=>k732 hu a0 a1
   let p3:=nn (fun hu=>k74 p1 p2 hu)
   let p4:=fun hu=>k199 p3 hu
   let p5:=nn (fun hu=>k89 p0 hu p4)
   let p6:=fun hu=>k250 hu p5
   let p7:=fun hu=>k432 hu p0 p6
   let p8:=fun hu=>k142 a1 hu
   let p9:=fun hu=>k227 p3 hu
   let p10:=fun hu=>k200 a0 hu
   let p11:=fun hu=>k444 hu p9 p10 p2
   let p12:=fun hu=>k268 hu a1
   let p13:=fun hu=>k35 a1 hu
   let p14:=fun hu=>k240 a0 hu
   let p15:=fun hu=>k446 hu p12 p13 p14
   let p16:=nn (fun hu=>k103 hu p11 p15)
   let p17:=fun hu=>k643 hu
   let p18:=fun hu=>k180 a0 hu
   let p19:=fun hu=>k736 hu a1
   let p20:=fun hu=>k43 a0 hu
   let p21:=nn (fun hu=>k438 p17 p18 p19 hu p6 p7 p20)
   let p22:=fun hu=>k212 p21 hu
   let p23:=fun hu=>k167 p3 hu
   let p24:=nn (fun hu=>k433 p8 hu p16 p22 p23)
   let p25:=fun hu=>k329 p24 hu
   let p26:=nn (fun hu=>k50 p7 hu p25)
   let p27:=nn (fun hu=>k426 p16 p8 hu p22 p23 p17)
   let p28:=fun hu=>k343 p27 hu
   let p29:=nn (fun hu=>k572 p28 hu)
   k157 p26 p29
  have k739:c 37 = 0 → c 12 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k87 a0 hu
   let p1:=fun hu=>k225 hu a0
   let p2:=fun hu=>k737 hu a1
   let p3:=fun hu=>k735 p2 hu a1
   let p4:=nn (fun hu=>k74 p1 p3 hu)
   let p5:=fun hu=>k199 p4 hu
   let p6:=fun hu=>k35 a1 hu
   let p7:=fun hu=>k268 hu a1
   let p8:=nn (fun hu=>k734 hu a1)
   let p9:=fun hu=>k124 p8 hu
   let p10:=fun hu=>k395 hu p6 p7 p9
   let p11:=fun hu=>k717 p2 hu a0 p0 p5 p3
   let p12:=fun hu=>k294 hu a0
   let p13:=fun hu=>k243 p8 hu
   let p14:=nn (fun hu=>k397 p10 p11 p12 p7 hu p13)
   let p15:=fun hu=>k278 hu p14
   let p16:=fun hu=>k220 hu p14
   k725 a0 p0 p5 p3 p2 p15 p16 p7
  have k740:c 12 = 1 → False :=fun a0=>
   let p0:=fun hu=>k268 hu a0
   let p1:=fun hu=>k142 a0 hu
   let p2:=fun hu=>k738 hu a0
   let p3:=fun hu=>k701 hu a0
   let p4:=fun hu=>k737 hu a0
   let p5:=fun hu=>k735 p4 hu a0
   let p6:=nn (fun hu=>k74 p3 p5 hu)
   let p7:=fun hu=>k167 p6 hu
   let p8:=fun hu=>k393 hu p1 p2 p7
   let p9:=fun hu=>k739 hu a0
   let p10:=fun hu=>k390 hu p5 p9 p7
   let p11:=nn (fun hu=>k103 p8 p10 hu)
   let p12:=fun hu=>k211 hu p11
   let p13:=nn (fun hu=>k11 hu p0 p12)
   let p14:=fun hu=>k171 p13 hu
   let p15:=fun hu=>k227 p6 hu
   let p16:=fun hu=>k35 a0 hu
   let p17:=nn (fun hu=>k734 hu a0)
   let p18:=fun hu=>k124 p17 hu
   let p19:=fun hu=>k395 hu p16 p0 p18
   let p20:=fun hu=>k243 p17 hu
   let p21:=fun hu=>k726 hu p11 p5 p4 a0
   let p22:=fun hu=>k427 hu p14 p15 p4 p5
   let p23:=fun hu=>k199 p6 hu
   let p24:=nn (fun hu=>k89 p4 hu p23)
   let p25:=fun hu=>k176 hu p24
   let p26:=fun hu=>k689 hu p21 p22 p25 p4
   let p27:=nn (fun hu=>k730 p14 p15 p5 p19 p4 p20 hu p26 p0)
   let p28:=fun hu=>k253 p27 hu
   let p29:=nn (fun hu=>k85 p9 hu p15)
   let p30:=fun hu=>k295 hu p29
   let p31:=nn (fun hu=>k54 p14 p30 hu)
   let p32:=fun hu=>k272 p31 hu
   let p33:=nn (fun hu=>k99 hu p28 p32)
   let p34:=fun hu=>k345 hu p33
   let p35:=fun hu=>k220 hu p27
   let p36:=nn (fun hu=>k14 p21 p35 hu)
   let p37:=fun hu=>k191 p36 hu
   k57 p34 p26 p37
  have k741:c 5 ≠ 0 → c 7 ≠ 2 → c 24 ≠ 0 → c 17 ≠ 1 → c 5 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k689 hu a0 a1 a3 a5
   let p1:=nn (fun hu=>k14 a0 a4 hu)
   let p2:=fun hu=>k191 p1 hu
   k57 a2 p0 p2
  have k742:c 43 = 0 → c 37 = 1 → c 5 ≠ 1 → c 6 ≠ 2 → c 38 ≠ 0 → c 46 ≠ 1 → c 4 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k295 hu a1
   let p1:=fun hu=>k86 hu a1
   let p2:=fun hu=>k270 hu a0
   let p3:=fun hu=>k427 hu p2 a7 a4 a8
   let p4:=fun hu=>k345 hu a0
   let p5:=fun hu=>k223 hu a1
   let p6:=nn (fun hu=>k741 hu p3 p4 p5 a2 a4)
   let p7:=fun hu=>k359 p6 hu
   let p8:=nn (fun hu=>k570 p7 hu)
   let p9:=fun hu=>k179 p8 hu
   let p10:=fun hu=>k428 hu a4 p9
   let p11:=fun hu=>k434 hu p0 p1 p10
   let p12:=fun hu=>k312 p6 hu
   let p13:=fun hu=>k437 hu p12 p10 p9
   k22 p11 p13 p3
  have k743:c 29 = 1 → c 14 ≠ 1 → c 21 ≠ 0 → c 1 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k421 a0 hu a2 a4 a1 a3)
   let p1:=nn (fun hu=>k423 a2 p0 a4 a1 a3 hu)
   k643 p1
  have k744:c 33 = 0 → c 16 ≠ 1 → c 35 = 2 → c 29 ≠ 0 → c 12 ≠ 2 → c 46 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k701 a0 hu
   let p1:=nn (fun hu=>k32 hu p0 a4)
   let p2:=fun hu=>k79 hu a2
   let p3:=fun hu=>k666 p1 a5 a0 hu a2 p2
   let p4:=nn (fun hu=>k654 a0 p3 a5 hu p0 a4)
   let p5:=fun hu=>k310 p4 hu
   let p6:=fun hu=>k685 hu a1 a0 p5
   let p7:=nn (fun hu=>k64 a3 hu p6)
   let p8:=fun hu=>k9 hu p4
   let p9:=fun hu=>k260 p1 hu
   let p10:=fun hu=>k653 hu a0 a5 p9
   let p11:=nn (fun hu=>k489 a2 p8 hu p0 p10)
   let p12:=fun hu=>k247 p11 hu
   let p13:=fun hu=>k432 hu a6 p12
   let p14:=fun hu=>k7 p11 hu
   k743 p7 p12 p13 p14 p9
  have k745:c 37 = 1 → c 31 = 1 → c 8 = 2 → c 38 ≠ 0 → c 36 ≠ 2 → c 46 ≠ 1 → c 4 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k295 hu a0
   let p1:=fun hu=>k220 hu a1
   let p2:=fun hu=>k266 hu a2
   let p3:=fun hu=>k742 hu a0 p1 p2 a3 a5 a6 a7 a8
   let p4:=fun hu=>k253 a1 hu
   let p5:=nn (fun hu=>k99 p3 p4 hu)
   let p6:=fun hu=>k272 hu p5
   let p7:=nn (fun hu=>k54 hu p0 p6)
   let p8:=fun hu=>k171 hu p7
   let p9:=nn (fun hu=>k11 p8 a6 hu)
   let p10:=fun hu=>k211 p9 hu
   let p11:=nn (fun hu=>k103 hu a5 p10)
   let p12:=fun hu=>k280 hu p11
   let p13:=nn (fun hu=>k81 p12 hu a4)
   let p14:=fun hu=>k201 hu p13
   let p15:=fun hu=>k740 hu
   let p16:=fun hu=>k269 p9 hu
   let p17:=nn (fun hu=>k32 hu p15 p16)
   let p18:=fun hu=>k127 p17 hu
   let p19:=fun hu=>k665 hu p18 a6 p16
   let p20:=nn (fun hu=>k77 p18 p19 hu)
   let p21:=fun hu=>k141 p17 hu
   let p22:=fun hu=>k744 hu p14 p20 p21 p16 p10 a3
   let p23:=nn (fun hu=>k74 p22 a8 hu)
   let p24:=fun hu=>k671 hu a3 p23 p21 p16
   let p25:=nn (fun hu=>k41 hu p14 p24)
   let p26:=fun hu=>k260 p17 hu
   let p27:=fun hu=>k255 hu p7
   let p28:=fun hu=>k72 a1 hu
   let p29:=nn (fun hu=>k498 p27 a7 p22 p3 p28 hu p0)
   let p30:=fun hu=>k250 hu p29
   let p31:=fun hu=>k335 hu p23
   let p32:=fun hu=>k643 hu
   let p33:=nn (fun hu=>k423 hu p25 p26 p30 p31 p32)
   k432 p33 a3 p30
  have k746:c 31 = 1 → c 8 = 2 → c 8 ≠ 1 → c 38 ≠ 0 → c 36 ≠ 2 → c 46 ≠ 1 → c 4 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k745 hu a0 a1 a3 a4 a5 a6 a7 a8
   let p1:=nn (fun hu=>k85 hu p0 a7)
   let p2:=nn (fun hu=>k425 p1 hu a3 a8)
   let p3:=fun hu=>k220 hu a0
   let p4:=nn (fun hu=>k725 p1 a7 hu a8 a3 a2 p3 a6)
   k177 p2 p4
  have k747:c 37 = 0 → c 5 ≠ 0 → c 31 ≠ 1 → c 6 ≠ 2 → c 8 ≠ 0 → c 38 ≠ 0 → c 4 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k425 a0 hu a5 a8)
   let p1:=fun hu=>k294 hu a0
   let p2:=nn (fun hu=>k397 a3 hu p1 a6 a2 a4)
   let p3:=nn (fun hu=>k717 a5 p2 a0 a7 hu a8)
   k177 p0 p3
  have k748:c 17 = 2 → c 5 ≠ 0 → c 31 ≠ 1 → c 6 ≠ 2 → c 8 ≠ 0 → c 38 ≠ 0 → c 36 ≠ 2 → c 46 ≠ 1 → c 4 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k89 a5 hu p0)
   let p2:=fun hu=>k250 hu p1
   let p3:=fun hu=>k432 hu a5 p2
   let p4:=fun hu=>k740 hu
   let p5:=fun hu=>k205 hu a0
   let p6:=fun hu=>k45 hu a0
   let p7:=fun hu=>k689 hu a1 p5 p6 a5
   let p8:=nn (fun hu=>k730 hu a9 a10 a3 a5 a4 a2 p7 a8)
   let p9:=fun hu=>k171 hu p8
   let p10:=nn (fun hu=>k11 p9 a8 hu)
   let p11:=fun hu=>k269 p10 hu
   let p12:=nn (fun hu=>k32 hu p4 p11)
   let p13:=fun hu=>k260 p12 hu
   let p14:=fun hu=>k211 p10 hu
   let p15:=nn (fun hu=>k103 hu a7 p14)
   let p16:=fun hu=>k280 hu p15
   let p17:=nn (fun hu=>k81 p16 hu a6)
   let p18:=fun hu=>k201 hu p17
   let p19:=fun hu=>k127 p12 hu
   let p20:=fun hu=>k665 hu p19 a8 p11
   let p21:=nn (fun hu=>k77 p19 p20 hu)
   let p22:=fun hu=>k141 p12 hu
   let p23:=fun hu=>k744 hu p18 p21 p22 p11 p14 a5
   let p24:=nn (fun hu=>k74 p23 a10 hu)
   let p25:=fun hu=>k335 hu p24
   let p26:=fun hu=>k641 a1 hu
   let p27:=fun hu=>k423 p3 hu p13 p2 p25 p26
   let p28:=fun hu=>k671 hu a5 p24 p22 p11
   k41 p27 p18 p28
  have k749:c 4 = 2 → c 17 ≠ 2 → c 37 = 1 → c 38 ≠ 0 → c 36 ≠ 2 → c 46 ≠ 1 → c 4 ≠ 1 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k88 a2 hu
   let p1:=fun hu=>k295 hu a2
   let p2:=fun hu=>k86 hu a2
   let p3:=fun hu=>k434 hu p1 p2 a1
   let p4:=fun hu=>k223 hu a2
   let p5:=nn (fun hu=>k44 hu p4 a1)
   let p6:=fun hu=>k135 p5 hu
   let p7:=fun hu=>k211 a0 hu
   let p8:=nn (fun hu=>k103 hu a5 p7)
   let p9:=fun hu=>k280 hu p8
   let p10:=nn (fun hu=>k81 p9 hu a4)
   let p11:=fun hu=>k201 hu p10
   let p12:=fun hu=>k740 hu
   let p13:=fun hu=>k269 a0 hu
   let p14:=nn (fun hu=>k32 hu p12 p13)
   let p15:=fun hu=>k127 p14 hu
   let p16:=fun hu=>k665 hu p15 a6 p13
   let p17:=nn (fun hu=>k77 p15 p16 hu)
   let p18:=fun hu=>k141 p14 hu
   let p19:=fun hu=>k744 hu p11 p17 p18 p13 p7 a3
   let p20:=nn (fun hu=>k74 p19 a7 hu)
   let p21:=fun hu=>k335 hu p20
   let p22:=fun hu=>k413 p0 p1 p3 p6 hu p21
   let p23:=fun hu=>k432 hu a3 p22
   let p24:=fun hu=>k671 hu a3 p20 p18 p13
   let p25:=nn (fun hu=>k41 hu p11 p24)
   let p26:=fun hu=>k260 p14 hu
   let p27:=fun hu=>k643 hu
   k423 p23 p25 p26 p22 p21 p27
  have k750:c 8 ≠ 0 → c 8 ≠ 1 → c 38 ≠ 0 → c 36 ≠ 2 → c 46 ≠ 1 → c 4 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k25 a0 a1 hu)
   let p1:=fun hu=>k746 hu p0 a1 a2 a3 a4 a5 a6 a7
   let p2:=fun hu=>k279 p0 hu
   let p3:=nn (fun hu=>k69 hu p1 p2)
   let p4:=fun hu=>k219 hu p3
   let p5:=fun hu=>k266 hu p0
   let p6:=fun hu=>k748 hu p4 p1 p5 a0 a2 a3 a4 a5 a6 a7
   let p7:=fun hu=>k747 hu p4 p1 p5 a0 a2 a5 a6 a7
   let p8:=nn (fun hu=>k85 p7 hu a6)
   let p9:=fun hu=>k749 hu p6 p8 a2 a3 a4 a5 a7
   let p10:=nn (fun hu=>k11 hu a5 p9)
   let p11:=fun hu=>k171 p10 hu
   let p12:=fun hu=>k427 hu p11 a6 a2 a7
   let p13:=fun hu=>k223 hu p8
   let p14:=fun hu=>k689 hu p4 p12 p13 a2
   k730 p11 a6 a7 p5 a2 a0 p1 p14 a5
  have k751:c 35 ≠ 1 → c 39 = 1 → c 5 ≠ 0 → c 35 ≠ 2 → c 29 ≠ 2 → c 37 = 1 → c 17 ≠ 2 → c 8 = 0 → c 38 ≠ 0 → c 36 ≠ 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k77 hu a0 a3)
   let p1:=fun hu=>k162 hu p0
   let p2:=fun hu=>k316 hu a1
   let p3:=nn (fun hu=>k8 p1 p2 hu)
   let p4:=fun hu=>k264 hu a7
   let p5:=fun hu=>k124 hu p0
   let p6:=nn (fun hu=>k683 a1 a8 a2 p3 a9 a10 p4 p5 a0 hu)
   let p7:=fun hu=>k331 a1 hu
   let p8:=fun hu=>k641 a2 hu
   let p9:=nn (fun hu=>k95 hu p7 p8)
   let p10:=fun hu=>k180 hu p9
   let p11:=nn (fun hu=>k384 p6 hu p10 a4)
   let p12:=fun hu=>k328 p11 hu
   let p13:=fun hu=>k183 hu p6
   let p14:=nn (fun hu=>k488 hu a8 p12 p13)
   let p15:=fun hu=>k168 p9 hu
   let p16:=fun hu=>k132 p3 hu
   let p17:=nn (fun hu=>k108 p15 hu p16)
   let p18:=fun hu=>k337 hu p17
   let p19:=nn (fun hu=>k81 hu p18 a9)
   let p20:=fun hu=>k165 hu p19
   let p21:=nn (fun hu=>k410 a5 a6 p20 hu)
   let p22:=fun hu=>k349 hu p17
   let p23:=nn (fun hu=>k532 p21 p20 hu p22)
   k39 p14 p23
  have k752:c 14 = 1 → c 48 ≠ 0 → c 0 = 2 → c 50 ≠ 1 → c 5 ≠ 0 → c 30 ≠ 0 → c 7 ≠ 0 → c 23 ≠ 1 → c 36 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k39 a0 hu
   let p1:=fun hu=>k247 hu a0
   let p2:=nn (fun hu=>k525 a4 a3 a7 a9 hu a2 p0 p1)
   let p3:=fun hu=>k165 p2 hu
   let p4:=nn (fun hu=>k81 p3 hu a8)
   let p5:=nn (fun hu=>k413 a9 a7 a6 a5 a0 hu)
   let p6:=fun hu=>k350 p5 hu
   let p7:=nn (fun hu=>k108 a1 hu p6)
   k337 p4 p7
  have k753:c 48 = 2 → c 21 ≠ 0 → c 14 ≠ 1 → c 35 ≠ 0 → c 16 ≠ 0 → c 2 ≠ 1 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k132 hu a0
   let p1:=nn (fun hu=>k8 hu a5 p0)
   let p2:=nn (fun hu=>k407 a6 a2 a1 a4 hu a3 a0)
   k309 p1 p2
  have k754:c 17 ≠ 2 → c 5 ≠ 2 → c 8 = 0 → c 38 ≠ 0 → c 36 ≠ 2 → c 46 ≠ 1 → c 4 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k228 a2 hu
   let p1:=fun hu=>k425 hu a0 a3 a8
   let p2:=nn (fun hu=>k85 p1 hu a7)
   let p3:=fun hu=>k295 hu p2
   let p4:=fun hu=>k434 hu p3 p1 a0
   let p5:=fun hu=>k749 hu a0 p2 a3 a4 a5 a6 a8
   let p6:=nn (fun hu=>k11 hu a6 p5)
   let p7:=fun hu=>k171 p6 hu
   let p8:=fun hu=>k427 hu p7 a7 a3 a8
   let p9:=nn (fun hu=>k22 p4 hu p8)
   let p10:=fun hu=>k472 hu p9 a0
   let p11:=nn (fun hu=>k14 p10 hu a1)
   let p12:=fun hu=>k321 p11 hu
   let p13:=nn (fun hu=>k48 p0 p12 hu)
   let p14:=fun hu=>k326 p13 hu
   let p15:=fun hu=>k243 hu a2
   let p16:=nn (fun hu=>k699 p14 hu p15 p11)
   let p17:=fun hu=>k331 p16 hu
   let p18:=fun hu=>k643 hu
   let p19:=nn (fun hu=>k95 hu p17 p18)
   let p20:=fun hu=>k168 p19 hu
   let p21:=fun hu=>k267 p6 hu
   let p22:=fun hu=>k731 a8 p15 hu
   let p23:=nn (fun hu=>k32 p21 p22 hu)
   let p24:=fun hu=>k129 p23 hu
   let p25:=fun hu=>k143 p23 hu
   let p26:=nn (fun hu=>k751 hu p16 p10 p24 p25 p2 a0 a2 a3 a4 a6)
   let p27:=fun hu=>k125 hu p26
   let p28:=nn (fun hu=>k2 p15 p27 hu)
   let p29:=fun hu=>k357 p11 hu
   let p30:=fun hu=>k223 hu p2
   let p31:=nn (fun hu=>k44 hu p30 a0)
   let p32:=fun hu=>k135 p31 hu
   let p33:=fun hu=>k752 hu p20 p28 p29 p10 p32 p4 p3 a4 a7
   let p34:=fun hu=>k432 hu a3 p33
   let p35:=fun hu=>k78 hu p26
   let p36:=fun hu=>k180 hu p19
   let p37:=fun hu=>k163 hu p26
   let p38:=fun hu=>k753 hu p34 p33 p35 p36 p37 p23
   let p39:=nn (fun hu=>k108 p20 hu p38)
   let p40:=fun hu=>k349 hu p39
   let p41:=fun hu=>k337 hu p39
   let p42:=nn (fun hu=>k81 hu p41 a4)
   let p43:=fun hu=>k165 hu p42
   let p44:=nn (fun hu=>k410 p2 a0 p43 hu)
   let p45:=fun hu=>k262 p23 hu
   let p46:=nn (fun hu=>k609 p40 p44 p43 p45 hu)
   let p47:=nn (fun hu=>k384 p46 hu p36 p25)
   let p48:=fun hu=>k212 hu p46
   let p49:=nn (fun hu=>k525 p10 p29 p3 a7 p43 p28 hu p40)
   let p50:=fun hu=>k248 hu p49
   k422 p47 p34 p48 p33 p50
  have k755:c 48 = 1 → c 16 ≠ 0 → c 21 ≠ 0 → c 38 = 1 → c 36 ≠ 2 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k337 hu a0
   let p1:=nn (fun hu=>k81 hu p0 a4)
   let p2:=fun hu=>k165 hu p1
   let p3:=fun hu=>k349 hu a0
   let p4:=nn (fun hu=>k532 a3 p2 hu p3)
   let p5:=fun hu=>k408 p4 hu a2 a1
   let p6:=fun hu=>k280 p1 hu
   let p7:=nn (fun hu=>k103 p6 a5 hu)
   let p8:=fun hu=>k196 hu p7
   let p9:=nn (fun hu=>k64 hu p5 p8)
   let p10:=fun hu=>k141 hu p9
   let p11:=fun hu=>k740 hu
   let p12:=nn (fun hu=>k32 p10 p11 hu)
   let p13:=fun hu=>k285 p9 hu
   let p14:=nn (fun hu=>k510 p4 hu p3 p13)
   k262 p12 p14
  have k756:c 5 ≠ 2 → c 8 = 0 → c 38 ≠ 0 → c 36 ≠ 2 → c 46 ≠ 1 → c 4 ≠ 1 → c 37 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k228 a1 hu
   let p1:=nn (fun hu=>k754 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p2:=nn (fun hu=>k428 p1 a2 hu)
   let p3:=fun hu=>k179 hu p2
   let p4:=nn (fun hu=>k570 hu p3)
   let p5:=fun hu=>k359 hu p4
   let p6:=nn (fun hu=>k14 p5 hu a0)
   let p7:=fun hu=>k321 p6 hu
   let p8:=nn (fun hu=>k48 p0 p7 hu)
   let p9:=fun hu=>k326 p8 hu
   let p10:=fun hu=>k243 hu a1
   let p11:=nn (fun hu=>k699 p9 hu p10 p6)
   let p12:=fun hu=>k316 hu p11
   let p13:=fun hu=>k331 p11 hu
   let p14:=fun hu=>k643 hu
   let p15:=nn (fun hu=>k95 hu p13 p14)
   let p16:=fun hu=>k168 p15 hu
   let p17:=fun hu=>k180 hu p15
   let p18:=fun hu=>k177 p1 hu
   let p19:=nn (fun hu=>k89 a2 hu p18)
   let p20:=fun hu=>k250 hu p19
   let p21:=fun hu=>k432 hu a2 p20
   let p22:=fun hu=>k755 hu p17 p21 p19 a3 a4
   let p23:=nn (fun hu=>k108 p16 p22 hu)
   let p24:=fun hu=>k132 hu p23
   let p25:=nn (fun hu=>k8 hu p12 p24)
   let p26:=fun hu=>k162 p25 hu
   let p27:=fun hu=>k309 p25 hu
   let p28:=fun hu=>k407 hu p20 p21 p17 p27 p26 p23
   let p29:=fun hu=>k665 hu p26 a5 p28
   let p30:=fun hu=>k187 hu p11
   let p31:=nn (fun hu=>k2 p10 p30 hu)
   let p32:=fun hu=>k126 p31 hu
   k77 p26 p29 p32
  have k757:c 17 = 1 → c 38 ≠ 0 → c 37 ≠ 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k45 a0 hu
   let p1:=fun hu=>k425 hu p0 a1 a3
   let p2:=fun hu=>k223 a0 hu
   k85 p1 p2 a2
  have k758:c 2 = 1 → c 0 ≠ 1 → c 31 ≠ 1 → c 43 ≠ 2 → c 12 = 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=fun hu=>k34 hu a4
   let p2:=fun hu=>k269 hu a4
   let p3:=fun hu=>k379 hu a2 p0 p1 a3 p2
   let p4:=nn (fun hu=>k2 p3 a1 hu)
   let p5:=fun hu=>k316 a0 hu
   let p6:=nn (fun hu=>k91 a5 p5 hu)
   k188 p4 p6
  have k759:c 2 ≠ 1 → c 12 = 2 → c 16 ≠ 0 → c 48 = 2 → c 21 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k132 hu a3
   let p1:=nn (fun hu=>k8 hu a0 p0)
   let p2:=nn (fun hu=>k753 a3 a4 a5 hu a2 a0 a1)
   k162 p1 p2
  have k760:c 8 ≠ 0 → c 8 ≠ 1 → c 6 ≠ 0 → c 36 ≠ 2 → c 46 ≠ 1 → c 33 ≠ 1 → c 37 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k750 a0 a1 a7 a3 a4 hu a6 a5)
   let p1:=nn (fun hu=>k25 a0 a1 hu)
   let p2:=fun hu=>k266 hu p1
   let p3:=nn (fun hu=>k18 a2 hu p2)
   k298 p0 p3
  have k761:c 1 ≠ 2 → c 21 ≠ 0 → c 14 ≠ 1 → c 12 = 0 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k643 hu
   let p1:=fun hu=>k260 a3 hu
   let p2:=fun hu=>k141 a3 hu
   let p3:=fun hu=>k743 hu a2 a1 a0 p1
   let p4:=nn (fun hu=>k64 p2 p3 hu)
   let p5:=fun hu=>k242 hu p4
   k438 p0 a4 a0 p1 a2 a1 p5
  have k762:c 5 = 2 → c 43 ≠ 0 → c 50 ≠ 0 → c 6 ≠ 1 → c 8 ≠ 2 → c 25 ≠ 2 → c 0 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k457 a0 hu a2 a5 a6)
   let p1:=fun hu=>k277 p0 hu
   let p2:=fun hu=>k221 a0 hu
   let p3:=nn (fun hu=>k69 p1 hu p2)
   let p4:=fun hu=>k506 hu p1 a4 a3
   let p5:=nn (fun hu=>k99 a1 hu p4)
   k253 p3 p5
  have k763:c 5 = 0 → c 6 ≠ 1 → c 8 ≠ 2 → c 33 = 0 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k219 a0 hu
   let p1:=fun hu=>k506 hu p0 a2 a1
   k562 a3 p1 a4 a0
  have k764:c 43 = 0 → c 38 ≠ 0 → c 33 ≠ 1 → c 37 ≠ 2 → c 5 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k427 hu p0 a3 a1 a2
   let p2:=fun hu=>k345 hu a0
   let p3:=nn (fun hu=>k741 a5 p1 p2 hu a4 a1)
   k757 p3 a1 a3 a2
  have k765:c 36 = 2 → c 16 ≠ 0 → c 39 ≠ 0 → c 46 ≠ 1 → c 33 = 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k282 a0 hu
   let p1:=fun hu=>k701 a4 hu
   let p2:=nn (fun hu=>k654 a4 a2 p0 a5 p1 hu)
   let p3:=fun hu=>k202 hu a0
   let p4:=nn (fun hu=>k41 a1 hu p3)
   let p5:=fun hu=>k83 hu a0
   let p6:=nn (fun hu=>k495 p4 p5 hu a3)
   k143 p2 p6
  have k766:c 33 = 0 → c 33 ≠ 1 → c 37 ≠ 2 → c 2 ≠ 1 → c 0 = 2 → c 8 ≠ 2 → c 6 ≠ 1 → c 5 = 2 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k701 a0 hu
   let p1:=fun hu=>k197 a0 hu
   let p2:=fun hu=>k17 hu a7
   let p3:=fun hu=>k764 hu p1 a1 a2 p2 a8
   let p4:=fun hu=>k140 a4 hu
   let p5:=fun hu=>k5 hu a4
   let p6:=nn (fun hu=>k762 a7 p3 hu a6 a5 p4 p5)
   let p7:=fun hu=>k306 hu p6
   let p8:=nn (fun hu=>k59 p7 hu p4)
   let p9:=fun hu=>k145 p8 hu
   let p10:=fun hu=>k4 hu a4
   let p11:=fun hu=>k325 hu p8
   let p12:=fun hu=>k322 a7 hu
   let p13:=nn (fun hu=>k48 hu p11 p12)
   let p14:=fun hu=>k228 hu p13
   let p15:=fun hu=>k463 p4 a7 p14 p5 hu
   let p16:=nn (fun hu=>k690 hu p9 p4 p10 p15)
   let p17:=fun hu=>k331 p16 hu
   let p18:=fun hu=>k126 a4 hu
   let p19:=fun hu=>k593 a0 a2 a6 p18 hu
   let p20:=nn (fun hu=>k95 hu p17 p19)
   let p21:=fun hu=>k180 hu p20
   let p22:=fun hu=>k168 p20 hu
   let p23:=fun hu=>k165 a0 hu
   let p24:=fun hu=>k92 hu p16
   let p25:=fun hu=>k444 hu a2 p23 a1
   let p26:=fun hu=>k765 hu p21 p24 p25 a0 a3
   let p27:=nn (fun hu=>k81 p23 hu p26)
   let p28:=fun hu=>k337 p27 hu
   let p29:=nn (fun hu=>k108 p22 p28 hu)
   let p30:=fun hu=>k333 hu a0
   let p31:=fun hu=>k350 hu p29
   let p32:=nn (fun hu=>k6 p30 hu p31)
   let p33:=fun hu=>k247 p32 hu
   let p34:=fun hu=>k432 hu p1 p33
   let p35:=fun hu=>k759 a3 hu p21 p29 p34 p33
   let p36:=nn (fun hu=>k32 hu p0 p35)
   let p37:=fun hu=>k132 hu p29
   let p38:=nn (fun hu=>k8 hu a3 p37)
   let p39:=fun hu=>k309 p38 hu
   let p40:=fun hu=>k743 hu p33 p34 p31 p39
   let p41:=fun hu=>k201 hu p27
   let p42:=nn (fun hu=>k41 p21 p41 hu)
   let p43:=fun hu=>k242 p42 hu
   let p44:=nn (fun hu=>k64 hu p40 p43)
   k141 p36 p44
  have k767:c 46 ≠ 1 → c 2 ≠ 1 → c 16 ≠ 0 → c 48 ≠ 0 → c 38 ≠ 0 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k335 hu a5
   let p1:=fun hu=>k199 a5 hu
   let p2:=fun hu=>k740 hu
   let p3:=nn (fun hu=>k89 a4 hu p1)
   let p4:=fun hu=>k250 hu p3
   let p5:=fun hu=>k432 hu a4 p4
   let p6:=fun hu=>k167 a5 hu
   let p7:=fun hu=>k755 hu a2 p5 p3 p6 a0
   let p8:=nn (fun hu=>k108 a3 p7 hu)
   let p9:=fun hu=>k759 a1 hu a2 p8 p5 p4
   let p10:=nn (fun hu=>k32 hu p2 p9)
   let p11:=fun hu=>k260 p10 hu
   let p12:=fun hu=>k656 a4 p0 p1 hu a2 p11
   let p13:=fun hu=>k393 hu p12 a2 p6
   let p14:=fun hu=>k141 p10 hu
   let p15:=nn (fun hu=>k64 p14 p12 hu)
   let p16:=fun hu=>k196 p15 hu
   k103 p13 a0 p16
  have k768:c 46 = 1 → c 5 = 2 → c 4 ≠ 2 → c 39 ≠ 1 → c 39 ≠ 2 → c 25 ≠ 2 → c 0 ≠ 1 → c 0 ≠ 0 → c 38 ≠ 0 → c 33 = 2 → c 33 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k167 a9 hu
   let p1:=nn (fun hu=>k390 a0 a10 hu p0)
   let p2:=fun hu=>k199 a9 hu
   let p3:=fun hu=>k17 hu a1
   let p4:=fun hu=>k210 hu a0
   let p5:=nn (fun hu=>k725 p1 a11 p2 a10 a8 hu p3 p4)
   let p6:=fun hu=>k26 hu p5
   let p7:=nn (fun hu=>k457 a1 p6 hu a5 a6)
   let p8:=fun hu=>k306 hu p7
   let p9:=fun hu=>k463 a5 a1 p6 a6 hu
   let p10:=nn (fun hu=>k690 a3 hu a5 a7 p9)
   let p11:=fun hu=>k145 hu p10
   k59 p8 p11 a5
  have k769:c 4 = 0 → c 0 = 2 → c 12 ≠ 0 → c 39 ≠ 1 → c 46 ≠ 1 → c 38 ≠ 0 → c 37 ≠ 2 → c 33 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k140 a1 hu
   let p1:=fun hu=>k4 hu a1
   let p2:=fun hu=>k757 hu a5 a6 a7
   let p3:=fun hu=>k375 hu p1 a3 p0
   let p4:=fun hu=>k664 hu p3 a3 p0
   let p5:=nn (fun hu=>k14 a8 p4 hu)
   let p6:=fun hu=>k314 p5 hu
   let p7:=fun hu=>k552 hu p2 p6 a5
   let p8:=fun hu=>k209 a0 hu
   let p9:=nn (fun hu=>k103 p8 a4 hu)
   let p10:=fun hu=>k297 a0 hu
   let p11:=fun hu=>k171 a0 hu
   let p12:=fun hu=>k551 hu p6 p9 p10 p11 a2 a5 a7
   let p13:=fun hu=>k427 hu p11 a6 a5 a7
   let p14:=fun hu=>k188 a1 hu
   let p15:=fun hu=>k553 p7 p12 p5 p13 p10 hu p14
   let p16:=nn (fun hu=>k690 a3 hu p0 p1 p15)
   let p17:=fun hu=>k145 hu p16
   let p18:=nn (fun hu=>k59 hu p17 p0)
   let p19:=fun hu=>k764 hu a5 a7 a6 p4 a8
   let p20:=nn (fun hu=>k99 p19 hu p12)
   let p21:=fun hu=>k352 hu p20
   let p22:=fun hu=>k245 a1 hu
   let p23:=fun hu=>k5 hu a1
   let p24:=nn (fun hu=>k762 p5 p19 hu p21 p22 p0 p23)
   k306 p18 p24
  have k770:c 0 = 2 → c 12 = 2 → c 39 ≠ 1 → c 46 ≠ 1 → c 38 ≠ 0 → c 37 ≠ 2 → c 33 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k4 hu a0
   let p1:=fun hu=>k140 a0 hu
   let p2:=fun hu=>k375 hu p0 a2 p1
   let p3:=fun hu=>k664 hu p2 a2 p1
   let p4:=nn (fun hu=>k14 a7 p3 hu)
   let p5:=fun hu=>k764 hu a4 a6 a5 p3 a7
   let p6:=fun hu=>k34 hu a1
   let p7:=fun hu=>k769 hu a0 p6 a2 a3 a4 a5 a6 a7
   let p8:=fun hu=>k269 hu a1
   let p9:=nn (fun hu=>k11 p7 hu p8)
   let p10:=fun hu=>k298 p9 hu
   let p11:=fun hu=>k245 a0 hu
   let p12:=fun hu=>k5 hu a0
   let p13:=nn (fun hu=>k762 p4 p5 hu p10 p11 p1 p12)
   let p14:=fun hu=>k306 hu p13
   let p15:=nn (fun hu=>k59 p14 hu p1)
   let p16:=fun hu=>k757 hu a4 a5 a6
   let p17:=fun hu=>k314 p4 hu
   let p18:=fun hu=>k552 hu p16 p17 a4
   let p19:=fun hu=>k126 a0 hu
   let p20:=fun hu=>k188 a0 hu
   let p21:=fun hu=>k536 p4 p18 p19 hu p9 p20
   let p22:=nn (fun hu=>k690 a2 hu p1 p0 p21)
   k145 p15 p22
  have k771:c 5 = 2 → c 43 ≠ 2 → c 31 ≠ 0 → c 38 ≠ 0 → c 37 ≠ 2 → c 33 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k221 a0 hu
   let p1:=nn (fun hu=>k69 a2 hu p0)
   let p2:=fun hu=>k17 hu a0
   let p3:=fun hu=>k764 hu a3 a5 a4 p2 a6
   let p4:=nn (fun hu=>k99 p3 hu a1)
   k253 p1 p4
  have k772:c 5 = 1 → c 19 ≠ 0 → c 0 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k321 a0 hu
   let p1:=nn (fun hu=>k48 a1 p0 hu)
   let p2:=nn (fun hu=>k699 hu a3 a2 a0)
   k326 p1 p2
  have k773:c 0 ≠ 0 → c 12 = 2 → c 39 ≠ 1 → c 46 ≠ 1 → c 38 ≠ 0 → c 33 = 2 → c 33 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k227 a5 hu
   let p1:=fun hu=>k770 hu a1 a2 a3 a4 p0 a6 a7
   let p2:=nn (fun hu=>k2 a0 hu p1)
   let p3:=fun hu=>k244 p2 hu
   let p4:=fun hu=>k125 p2 hu
   let p5:=fun hu=>k129 a1 hu
   let p6:=nn (fun hu=>k77 hu p4 p5)
   let p7:=fun hu=>k274 hu p6
   let p8:=fun hu=>k167 a5 hu
   let p9:=nn (fun hu=>k760 hu p3 p7 p8 a3 a6 p0 a4)
   let p10:=fun hu=>k228 p9 hu
   let p11:=fun hu=>k772 hu p10 a0 a2
   let p12:=nn (fun hu=>k14 a7 p11 hu)
   let p13:=fun hu=>k277 p9 hu
   let p14:=nn (fun hu=>k771 p12 hu p13 a4 p0 a6 a7)
   let p15:=fun hu=>k27 p9 hu
   let p16:=nn (fun hu=>k506 p14 p13 p15 hu)
   let p17:=fun hu=>k298 hu p16
   let p18:=fun hu=>k269 hu a1
   let p19:=nn (fun hu=>k11 hu p17 p18)
   let p20:=fun hu=>k199 a5 hu
   let p21:=fun hu=>k717 a4 p14 hu p0 p20 a6
   let p22:=nn (fun hu=>k85 p21 hu p0)
   let p23:=fun hu=>k295 hu p22
   let p24:=fun hu=>k272 hu p14
   let p25:=nn (fun hu=>k54 hu p23 p24)
   k171 p19 p25
  have k774:c 12 = 2 → c 39 ≠ 1 → c 46 ≠ 1 → c 38 ≠ 0 → c 33 = 2 → c 33 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k773 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k124 p0 hu
   let p2:=fun hu=>k129 a0 hu
   let p3:=nn (fun hu=>k77 p1 hu p2)
   let p4:=fun hu=>k163 hu p3
   let p5:=fun hu=>k199 a4 hu
   let p6:=nn (fun hu=>k89 a3 hu p5)
   let p7:=fun hu=>k250 hu p6
   let p8:=fun hu=>k432 hu a3 p7
   let p9:=fun hu=>k186 p0 hu
   let p10:=nn (fun hu=>k91 p9 a1 hu)
   let p11:=fun hu=>k317 hu p10
   let p12:=nn (fun hu=>k8 hu p4 p11)
   let p13:=fun hu=>k309 p12 hu
   let p14:=fun hu=>k335 hu a4
   let p15:=fun hu=>k641 a6 hu
   let p16:=fun hu=>k423 p8 hu p13 p7 p14 p15
   let p17:=fun hu=>k130 p12 hu
   k767 a2 p4 p16 p17 a3 a4
  have k775:c 12 = 0 → c 46 ≠ 1 → c 38 ≠ 0 → c 33 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k199 a3 hu
   let p1:=nn (fun hu=>k89 a2 hu p0)
   let p2:=fun hu=>k250 hu p1
   let p3:=fun hu=>k432 hu a2 p2
   let p4:=fun hu=>k335 hu a3
   let p5:=fun hu=>k260 a0 hu
   let p6:=fun hu=>k743 hu p2 p3 p4 p5
   let p7:=fun hu=>k643 hu
   let p8:=fun hu=>k141 a0 hu
   let p9:=fun hu=>k34 a0 hu
   let p10:=fun hu=>k671 hu a2 a3 p8 p9
   let p11:=nn (fun hu=>k438 p7 hu p4 p5 p2 p3 p10)
   let p12:=fun hu=>k180 hu p11
   let p13:=fun hu=>k167 a3 hu
   let p14:=fun hu=>k393 hu p6 p12 p13
   let p15:=nn (fun hu=>k64 p8 p6 hu)
   let p16:=fun hu=>k196 p15 hu
   k103 p14 a1 p16
  have k776:c 12 = 2 → c 46 ≠ 1 → c 5 ≠ 0 → c 38 ≠ 0 → c 33 = 2 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k774 a0 hu a1 a3 a4 a5 a2)
   let p1:=fun hu=>k316 hu p0
   let p2:=fun hu=>k331 p0 hu
   let p3:=fun hu=>k641 a2 hu
   let p4:=nn (fun hu=>k95 hu p2 p3)
   let p5:=fun hu=>k180 hu p4
   let p6:=fun hu=>k168 p4 hu
   k767 a1 p1 p5 p6 a3 a4
  have k777:c 46 ≠ 1 → c 38 ≠ 0 → c 33 = 2 → c 33 ≠ 1 → c 5 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k775 hu a0 a1 a2
   let p1:=fun hu=>k740 hu
   let p2:=fun hu=>k776 hu a0 a4 a1 a2 a3
   k32 p0 p1 p2
  have k778:c 8 ≠ 1 → c 12 = 2 → c 46 = 1 → c 33 = 2 → c 38 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k167 a3 hu
   let p1:=nn (fun hu=>k390 a2 a5 hu p0)
   let p2:=fun hu=>k227 a3 hu
   let p3:=fun hu=>k199 a3 hu
   let p4:=fun hu=>k717 a4 hu p1 p2 p3 a5
   let p5:=fun hu=>k210 hu a2
   let p6:=fun hu=>k269 hu a1
   let p7:=nn (fun hu=>k11 hu p5 p6)
   let p8:=fun hu=>k171 p7 hu
   let p9:=nn (fun hu=>k725 p1 p2 p3 a5 a4 a0 hu p5)
   let p10:=fun hu=>k220 p9 hu
   let p11:=nn (fun hu=>k444 a2 p2 hu a5)
   let p12:=fun hu=>k200 hu p11
   let p13:=fun hu=>k336 p11 hu
   let p14:=nn (fun hu=>k89 a4 hu p3)
   let p15:=fun hu=>k76 hu a3
   let p16:=fun hu=>k262 a1 hu
   let p17:=fun hu=>k195 hu a2
   let p18:=fun hu=>k143 a1 hu
   let p19:=nn (fun hu=>k64 hu p17 p18)
   let p20:=fun hu=>k285 p19 hu
   let p21:=nn (fun hu=>k609 hu p14 p15 p16 p20)
   let p22:=fun hu=>k349 p21 hu
   let p23:=nn (fun hu=>k108 p13 p22 hu)
   let p24:=fun hu=>k250 hu p14
   let p25:=fun hu=>k432 hu a4 p24
   let p26:=nn (fun hu=>k759 hu a1 p12 p23 p25 p24)
   let p27:=fun hu=>k163 p26 hu
   let p28:=fun hu=>k34 hu a1
   let p29:=fun hu=>k379 hu p10 p27 p28 p4 p6
   let p30:=fun hu=>k316 p26 hu
   let p31:=nn (fun hu=>k772 p9 hu p29 p30)
   let p32:=fun hu=>k228 hu p31
   let p33:=nn (fun hu=>k397 hu p4 p8 p5 p10 p32)
   let p34:=nn (fun hu=>k25 p32 a0 hu)
   k266 p33 p34
  have k779:c 12 = 2 → c 46 = 1 → c 33 = 2 → c 38 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k167 a2 hu
   let p1:=nn (fun hu=>k390 a1 a4 hu p0)
   let p2:=nn (fun hu=>k425 p1 hu a3 a4)
   let p3:=nn (fun hu=>k428 p2 a3 hu)
   let p4:=fun hu=>k179 hu p3
   let p5:=nn (fun hu=>k570 hu p4)
   let p6:=fun hu=>k359 hu p5
   let p7:=fun hu=>k227 a2 hu
   let p8:=nn (fun hu=>k444 a1 p7 hu a4)
   let p9:=fun hu=>k200 hu p8
   let p10:=fun hu=>k336 p8 hu
   let p11:=fun hu=>k199 a2 hu
   let p12:=nn (fun hu=>k89 a3 hu p11)
   let p13:=fun hu=>k76 hu a2
   let p14:=fun hu=>k262 a0 hu
   let p15:=fun hu=>k195 hu a1
   let p16:=fun hu=>k143 a0 hu
   let p17:=nn (fun hu=>k64 hu p15 p16)
   let p18:=fun hu=>k285 p17 hu
   let p19:=nn (fun hu=>k609 hu p12 p13 p14 p18)
   let p20:=fun hu=>k349 p19 hu
   let p21:=nn (fun hu=>k108 p10 p20 hu)
   let p22:=fun hu=>k250 hu p12
   let p23:=fun hu=>k432 hu a3 p22
   let p24:=nn (fun hu=>k759 hu a0 p9 p21 p23 p22)
   let p25:=nn (fun hu=>k778 hu a0 a1 a2 a3 a4)
   let p26:=fun hu=>k244 hu p25
   let p27:=fun hu=>k278 p25 hu
   let p28:=fun hu=>k717 a3 hu p1 p7 p11 a4
   let p29:=nn (fun hu=>k758 p24 p26 p27 p28 a0 hu)
   let p30:=fun hu=>k340 p29 hu
   let p31:=fun hu=>k316 p24 hu
   let p32:=fun hu=>k163 p24 hu
   let p33:=fun hu=>k34 hu a0
   let p34:=fun hu=>k269 hu a0
   let p35:=fun hu=>k379 hu p27 p32 p33 p28 p34
   let p36:=nn (fun hu=>k2 p35 p26 hu)
   let p37:=fun hu=>k140 p36 hu
   let p38:=fun hu=>k664 hu p30 p31 p37
   let p39:=fun hu=>k93 p29 hu
   let p40:=fun hu=>k768 a1 hu p34 p31 p39 p37 p26 p35 a3 a2 a4 p7
   k14 p6 p38 p40
  have k780:c 46 = 1 → c 33 = 2 → c 38 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k167 a1 hu
   let p1:=nn (fun hu=>k390 a0 a3 hu p0)
   let p2:=fun hu=>k294 hu p1
   let p3:=fun hu=>k739 p1 hu
   let p4:=fun hu=>k779 hu a0 a1 a2 a3
   let p5:=nn (fun hu=>k32 hu p3 p4)
   let p6:=fun hu=>k267 hu p5
   let p7:=fun hu=>k210 hu a0
   let p8:=nn (fun hu=>k11 p6 p7 hu)
   let p9:=fun hu=>k173 p8 hu
   let p10:=nn (fun hu=>k54 p2 hu p9)
   let p11:=fun hu=>k271 p10 hu
   let p12:=fun hu=>k227 a1 hu
   let p13:=fun hu=>k199 a1 hu
   let p14:=fun hu=>k717 a2 hu p1 p12 p13 a3
   let p15:=nn (fun hu=>k99 hu p11 p14)
   let p16:=fun hu=>k127 p5 hu
   let p17:=fun hu=>k395 hu p4 p7 p16
   let p18:=nn (fun hu=>k425 p1 hu a2 a3)
   let p19:=nn (fun hu=>k428 p18 a2 hu)
   let p20:=fun hu=>k179 hu p19
   let p21:=nn (fun hu=>k570 hu p20)
   let p22:=fun hu=>k359 hu p21
   let p23:=fun hu=>k205 hu p18
   let p24:=fun hu=>k256 hu p10
   let p25:=nn (fun hu=>k22 hu p24 p23)
   let p26:=fun hu=>k302 p25 hu
   let p27:=fun hu=>k757 hu a2 p12 a3
   let p28:=nn (fun hu=>k741 p22 p23 p26 p27 hu a2)
   let p29:=fun hu=>k220 p28 hu
   let p30:=nn (fun hu=>k396 p15 p17 p29 hu)
   let p31:=fun hu=>k243 hu p30
   let p32:=fun hu=>k665 hu p16 p7 p4
   let p33:=nn (fun hu=>k77 p16 p32 hu)
   let p34:=fun hu=>k126 hu p33
   let p35:=nn (fun hu=>k2 p31 hu p34)
   let p36:=fun hu=>k228 p30 hu
   let p37:=nn (fun hu=>k772 p28 p36 p31 hu)
   k187 p35 p37
  have k781:c 40 = 0 → c 2 ≠ 1 → c 46 ≠ 1 → c 33 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k180 hu a0
   let p1:=fun hu=>k168 a0 hu
   k767 a2 a1 p0 p1 a4 a3
  have k782:c 33 = 2 → c 38 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 a0 hu
   let p1:=fun hu=>k757 hu a1 p0 a2
   let p2:=fun hu=>k780 hu a0 a1 a2
   let p3:=nn (fun hu=>k777 p2 a1 a0 a2 hu)
   let p4:=fun hu=>k359 p3 hu
   let p5:=nn (fun hu=>k570 p4 hu)
   let p6:=fun hu=>k179 p5 hu
   let p7:=fun hu=>k428 hu a1 p6
   let p8:=nn (fun hu=>k44 hu p1 p7)
   let p9:=fun hu=>k203 hu p8
   let p10:=fun hu=>k312 p3 hu
   let p11:=fun hu=>k437 hu p10 p7 p6
   let p12:=nn (fun hu=>k22 p9 p11 hu)
   let p13:=nn (fun hu=>k427 p12 hu p0 a1 a2)
   let p14:=fun hu=>k171 hu p13
   let p15:=fun hu=>k775 hu p2 a1 a0
   let p16:=fun hu=>k740 hu
   let p17:=nn (fun hu=>k32 p15 p16 hu)
   let p18:=fun hu=>k269 hu p17
   let p19:=nn (fun hu=>k11 p14 hu p18)
   let p20:=fun hu=>k298 p19 hu
   let p21:=fun hu=>k189 p3 hu
   let p22:=fun hu=>k222 p8 hu
   let p23:=nn (fun hu=>k85 p22 hu p0)
   let p24:=fun hu=>k295 hu p23
   let p25:=nn (fun hu=>k491 p12 hu p21 p24)
   let p26:=fun hu=>k353 hu p25
   let p27:=nn (fun hu=>k18 hu p20 p26)
   let p28:=fun hu=>k274 p27 hu
   let p29:=fun hu=>k129 p17 hu
   let p30:=nn (fun hu=>k77 p28 hu p29)
   let p31:=fun hu=>k163 hu p30
   let p32:=fun hu=>k781 hu p31 p2 a0 a1
   let p33:=fun hu=>k643 hu
   let p34:=nn (fun hu=>k95 p32 hu p33)
   let p35:=fun hu=>k125 hu p30
   let p36:=fun hu=>k219 p3 hu
   let p37:=nn (fun hu=>k506 p25 p36 hu p20)
   let p38:=fun hu=>k245 hu p37
   let p39:=nn (fun hu=>k2 hu p35 p38)
   let p40:=fun hu=>k186 p39 hu
   let p41:=nn (fun hu=>k648 p34 hu p40 p31)
   let p42:=fun hu=>k132 hu p41
   let p43:=nn (fun hu=>k8 hu p31 p42)
   let p44:=fun hu=>k199 a0 hu
   let p45:=nn (fun hu=>k89 a1 hu p44)
   let p46:=fun hu=>k250 hu p45
   let p47:=fun hu=>k432 hu a1 p46
   let p48:=nn (fun hu=>k759 p31 p17 hu p41 p47 p46)
   let p49:=fun hu=>k335 hu a0
   let p50:=nn (fun hu=>k423 p47 p48 hu p46 p49 p33)
   k309 p43 p50
  have k783:c 48 = 2 → c 28 ≠ 2 → c 2 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 hu a0
   let p1:=nn (fun hu=>k8 hu a2 p0)
   let p2:=fun hu=>k309 p1 hu
   let p3:=fun hu=>k350 hu a0
   let p4:=nn (fun hu=>k6 a3 hu p3)
   let p5:=fun hu=>k289 p4 hu
   k62 p2 p5 a1
  have k784:c 37 ≠ 2 → c 46 ≠ 1 → c 33 = 0 → c 0 = 2 → c 12 = 2 → c 39 ≠ 1 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k197 a2 hu
   let p1:=fun hu=>k75 a2 hu
   let p2:=fun hu=>k245 a3 hu
   let p3:=fun hu=>k763 hu a6 p2 a2 a0
   k770 a3 a4 a5 a1 p0 a0 p1 p3
  have k785:c 46 ≠ 1 → c 33 = 0 → c 25 ≠ 2 → c 0 ≠ 0 → c 39 ≠ 2 → c 36 ≠ 0 → c 12 = 2 → c 39 ≠ 1 → c 35 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k91 hu a7 a4)
   let p1:=fun hu=>k340 p0 hu
   let p2:=fun hu=>k664 hu p1 a7 a2
   let p3:=fun hu=>k125 hu a8
   let p4:=nn (fun hu=>k2 a3 p3 hu)
   let p5:=fun hu=>k275 hu a8
   let p6:=nn (fun hu=>k784 hu a0 a1 p4 a6 a7 p5)
   let p7:=fun hu=>k208 p6 hu
   let p8:=nn (fun hu=>k103 hu a0 p7)
   let p9:=fun hu=>k209 hu p8
   let p10:=fun hu=>k269 hu a6
   let p11:=nn (fun hu=>k11 p9 hu p10)
   let p12:=fun hu=>k172 p11 hu
   let p13:=fun hu=>k296 hu p6
   let p14:=nn (fun hu=>k54 hu p12 p13)
   let p15:=fun hu=>k270 p14 hu
   let p16:=fun hu=>k224 hu p6
   let p17:=fun hu=>k80 a8 hu
   let p18:=fun hu=>k197 a1 hu
   let p19:=fun hu=>k538 p16 p17 hu p18 a5 p11 a4
   let p20:=nn (fun hu=>k690 a7 hu a2 a3 p19)
   let p21:=fun hu=>k145 hu p20
   let p22:=nn (fun hu=>k59 hu p21 a2)
   let p23:=fun hu=>k306 p22 hu
   let p24:=fun hu=>k245 p4 hu
   let p25:=fun hu=>k762 hu p15 p23 p5 p24 a2 p3
   let p26:=nn (fun hu=>k14 hu p2 p25)
   let p27:=fun hu=>k219 p26 hu
   let p28:=fun hu=>k506 hu p27 p24 p5
   k530 p26 a1 p28 p12
  have k786:c 33 = 0 → c 48 ≠ 2 → c 12 = 2 → c 40 = 1 → c 35 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k125 hu a4
   let p1:=fun hu=>k163 hu a4
   let p2:=nn (fun hu=>k648 a3 a1 hu p1)
   let p3:=fun hu=>k340 p2 hu
   let p4:=fun hu=>k93 p2 hu
   let p5:=fun hu=>k464 hu p0 p3 p4
   let p6:=fun hu=>k186 hu p2
   let p7:=fun hu=>k165 a0 hu
   let p8:=fun hu=>k331 hu a3
   let p9:=nn (fun hu=>k785 hu a0 p5 p6 p4 p7 a2 p8 a4)
   let p10:=fun hu=>k195 hu p9
   let p11:=fun hu=>k143 a2 hu
   let p12:=nn (fun hu=>k64 hu p10 p11)
   let p13:=fun hu=>k240 hu p12
   let p14:=fun hu=>k181 hu a3
   let p15:=fun hu=>k75 a0 hu
   let p16:=fun hu=>k225 a0 hu
   let p17:=nn (fun hu=>k390 p9 p15 p16 hu)
   let p18:=fun hu=>k202 hu p17
   k41 p13 p14 p18
  have k787:c 5 = 0 → c 23 ≠ 1 → c 37 = 2 → c 8 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k509 a2 hu a0 a1)
   let p1:=fun hu=>k219 a0 hu
   let p2:=fun hu=>k506 hu p1 a3 a4
   let p3:=fun hu=>k189 a0 hu
   k491 p0 p2 p3 a1
  have k788:c 33 = 1 → c 46 ≠ 1 → c 33 ≠ 0 → c 25 ≠ 2 → c 0 ≠ 0 → c 39 ≠ 2 → c 36 ≠ 0 → c 48 ≠ 2 → c 4 ≠ 2 → c 39 ≠ 1 → c 35 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k334 hu a0
   let p1:=nn (fun hu=>k504 a2 hu a6 p0 a1 a7)
   let p2:=fun hu=>k208 p1 hu
   let p3:=nn (fun hu=>k103 hu a1 p2)
   let p4:=fun hu=>k209 hu p3
   let p5:=nn (fun hu=>k11 p4 hu a8)
   let p6:=fun hu=>k172 p5 hu
   let p7:=nn (fun hu=>k91 hu a9 a5)
   let p8:=fun hu=>k78 hu a10
   let p9:=fun hu=>k128 hu a10
   let p10:=nn (fun hu=>k493 p7 hu p8 p0 p9 a7)
   let p11:=fun hu=>k245 p10 hu
   let p12:=fun hu=>k275 hu a10
   let p13:=fun hu=>k787 hu p6 p1 p11 p12
   let p14:=fun hu=>k340 p7 hu
   let p15:=fun hu=>k664 hu p14 a9 a3
   let p16:=nn (fun hu=>k14 p13 p15 hu)
   let p17:=fun hu=>k296 hu p1
   let p18:=nn (fun hu=>k54 hu p6 p17)
   let p19:=fun hu=>k270 p18 hu
   let p20:=fun hu=>k125 hu a10
   let p21:=nn (fun hu=>k762 p16 p19 hu p12 p11 a3 p20)
   let p22:=fun hu=>k306 hu p21
   let p23:=fun hu=>k87 hu p1
   let p24:=fun hu=>k224 hu p1
   let p25:=fun hu=>k434 hu p6 p23 p24
   let p26:=fun hu=>k80 a10 hu
   let p27:=fun hu=>k536 p16 p25 p26 hu p5 a5
   let p28:=nn (fun hu=>k690 a9 hu a3 a4 p27)
   let p29:=fun hu=>k145 hu p28
   k59 p22 p29 a3
  have k789:c 46 ≠ 1 → c 48 ≠ 2 → c 12 = 2 → c 40 = 1 → c 35 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k786 hu a1 a2 a3 a4
   let p1:=fun hu=>k125 hu a4
   let p2:=fun hu=>k163 hu a4
   let p3:=nn (fun hu=>k648 a3 a1 hu p2)
   let p4:=fun hu=>k340 p3 hu
   let p5:=fun hu=>k93 p3 hu
   let p6:=fun hu=>k464 hu p1 p4 p5
   let p7:=fun hu=>k186 hu p3
   let p8:=fun hu=>k169 a3 hu
   let p9:=nn (fun hu=>k108 hu p8 a1)
   let p10:=fun hu=>k336 hu p9
   let p11:=fun hu=>k269 hu a2
   let p12:=fun hu=>k331 hu a3
   let p13:=fun hu=>k788 hu a0 p0 p6 p7 p5 p10 a1 p11 p12 a4
   let p14:=nn (fun hu=>k74 p0 p13 hu)
   let p15:=nn (fun hu=>k782 p14 hu p13)
   let p16:=fun hu=>k227 p14 hu
   let p17:=nn (fun hu=>k504 p0 p16 p10 hu a0 a1)
   let p18:=fun hu=>k247 p17 hu
   let p19:=nn (fun hu=>k661 a1 p16 p8 a0 p10 p0 hu p2)
   let p20:=fun hu=>k212 p19 hu
   let p21:=nn (fun hu=>k707 p15 hu p18 p20)
   let p22:=fun hu=>k119 hu a3
   let p23:=fun hu=>k97 a3 hu
   let p24:=nn (fun hu=>k388 p21 p22 hu p23)
   let p25:=fun hu=>k240 p24 hu
   let p26:=fun hu=>k123 p21 hu
   let p27:=nn (fun hu=>k102 p20 hu p26)
   let p28:=fun hu=>k286 hu p27
   let p29:=fun hu=>k143 a2 hu
   k64 p25 p28 p29
  have k790:c 48 ≠ 2 → c 12 = 2 → c 40 = 1 → c 35 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k789 hu a0 a1 a2 a3)
   let p1:=fun hu=>k195 hu p0
   let p2:=fun hu=>k143 a1 hu
   let p3:=nn (fun hu=>k64 hu p1 p2)
   let p4:=fun hu=>k240 hu p3
   let p5:=fun hu=>k181 hu a2
   let p6:=fun hu=>k169 a2 hu
   let p7:=nn (fun hu=>k108 hu p6 a0)
   let p8:=fun hu=>k336 hu p7
   let p9:=fun hu=>k281 hu p0
   let p10:=nn (fun hu=>k81 p8 p9 hu)
   let p11:=fun hu=>k202 hu p10
   k41 p4 p5 p11
  have k791:c 5 = 2 → c 31 ≠ 1 → c 37 ≠ 2 → c 38 ≠ 1 → c 33 ≠ 0 → c 43 ≠ 2 → c 6 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k221 a0 hu
   let p1:=nn (fun hu=>k69 hu a1 p0)
   let p2:=fun hu=>k252 p1 hu
   let p3:=nn (fun hu=>k630 p2 hu a6 a5 a7)
   let p4:=fun hu=>k56 hu p3
   let p5:=nn (fun hu=>k498 hu a2 a4 p2 p0 a3 p4)
   let p6:=nn (fun hu=>k99 p2 hu a5)
   let p7:=fun hu=>k346 hu p6
   let p8:=fun hu=>k191 a0 hu
   let p9:=nn (fun hu=>k57 hu p7 p8)
   k302 p5 p9
  have k792:c 40 = 0 → c 0 ≠ 0 → c 39 ≠ 1 → c 12 = 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=fun hu=>k330 hu a0
   let p2:=nn (fun hu=>k91 p1 a2 hu)
   let p3:=fun hu=>k317 hu p2
   let p4:=fun hu=>k405 hu a1 a2 p3
   let p5:=fun hu=>k129 a3 hu
   let p6:=nn (fun hu=>k77 hu p4 p5)
   let p7:=fun hu=>k162 hu p6
   let p8:=nn (fun hu=>k8 p7 hu p3)
   let p9:=fun hu=>k131 p8 hu
   let p10:=nn (fun hu=>k415 a3 p4 hu p3)
   let p11:=fun hu=>k288 hu p10
   let p12:=nn (fun hu=>k6 p11 a4 hu)
   let p13:=fun hu=>k350 p12 hu
   k108 p0 p9 p13
  have k793:c 8 ≠ 2 → c 43 ≠ 2 → c 4 = 0 → c 5 = 2 → c 1 ≠ 1 → c 23 ≠ 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k281 hu a6
   let p1:=fun hu=>k195 hu a6
   let p2:=fun hu=>k267 a2 hu
   let p3:=fun hu=>k740 hu
   let p4:=nn (fun hu=>k32 p2 p3 hu)
   let p5:=fun hu=>k143 p4 hu
   let p6:=nn (fun hu=>k64 hu p1 p5)
   let p7:=fun hu=>k240 hu p6
   let p8:=fun hu=>k297 a2 hu
   let p9:=fun hu=>k12 a2 hu
   let p10:=nn (fun hu=>k630 hu a5 p8 a1 p9)
   let p11:=fun hu=>k252 hu p10
   let p12:=fun hu=>k221 a3 hu
   let p13:=nn (fun hu=>k69 p11 hu p12)
   let p14:=fun hu=>k278 hu p13
   let p15:=nn (fun hu=>k25 hu p14 a0)
   let p16:=fun hu=>k243 hu p15
   let p17:=fun hu=>k681 a1 a5 a3 a0 hu p9 p8
   let p18:=fun hu=>k792 hu p16 p17 p4 a4
   let p19:=fun hu=>k16 hu a3
   let p20:=fun hu=>k641 p19 hu
   let p21:=nn (fun hu=>k95 p18 hu p20)
   let p22:=fun hu=>k181 hu p21
   let p23:=nn (fun hu=>k41 p7 p22 hu)
   let p24:=fun hu=>k202 p23 hu
   let p25:=nn (fun hu=>k81 hu p0 p24)
   let p26:=fun hu=>k336 p25 hu
   let p27:=fun hu=>k169 p21 hu
   let p28:=nn (fun hu=>k108 p26 p27 hu)
   let p29:=fun hu=>k350 hu p28
   let p30:=nn (fun hu=>k6 hu a4 p29)
   let p31:=fun hu=>k132 hu p28
   let p32:=fun hu=>k405 hu p16 p17 p31
   let p33:=nn (fun hu=>k415 p4 p32 hu p31)
   k288 p30 p33
  have k794:c 8 = 2 → c 16 ≠ 0 → c 12 = 2 → c 6 ≠ 0 → c 1 ≠ 1 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k266 hu a0
   let p1:=nn (fun hu=>k18 a3 hu p0)
   let p2:=fun hu=>k275 p1 hu
   let p3:=fun hu=>k129 a2 hu
   let p4:=nn (fun hu=>k77 hu p2 p3)
   let p5:=fun hu=>k124 hu p4
   let p6:=fun hu=>k245 hu a0
   let p7:=nn (fun hu=>k2 p5 hu p6)
   let p8:=fun hu=>k187 p7 hu
   let p9:=fun hu=>k792 hu p5 p8 a2 a4
   let p10:=fun hu=>k642 a2 hu
   let p11:=nn (fun hu=>k95 p9 hu p10)
   let p12:=fun hu=>k181 hu p11
   let p13:=nn (fun hu=>k41 a1 p12 hu)
   let p14:=fun hu=>k202 p13 hu
   let p15:=nn (fun hu=>k81 hu a5 p14)
   let p16:=fun hu=>k336 p15 hu
   let p17:=fun hu=>k169 p11 hu
   let p18:=nn (fun hu=>k108 p16 p17 hu)
   let p19:=fun hu=>k350 hu p18
   let p20:=nn (fun hu=>k6 hu a4 p19)
   let p21:=fun hu=>k132 hu p18
   let p22:=nn (fun hu=>k415 a2 p2 hu p21)
   k288 p20 p22
  have k795:c 48 = 2 → c 12 = 2 → c 35 ≠ 1 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k350 hu a0
   let p1:=nn (fun hu=>k6 hu a3 p0)
   let p2:=fun hu=>k132 hu a0
   let p3:=nn (fun hu=>k415 a1 a2 hu p2)
   k288 p1 p3
  have k796:c 36 = 2 → c 16 ≠ 1 → c 46 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k41 hu a1 p0)
   let p2:=fun hu=>k240 p1 hu
   let p3:=fun hu=>k282 a0 hu
   let p4:=nn (fun hu=>k103 a2 hu p3)
   let p5:=fun hu=>k195 hu p4
   k64 p2 p5 a3
  have k797:c 40 = 1 → c 12 = 2 → c 6 ≠ 0 → c 43 = 2 → c 47 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k353 hu a3
   let p1:=nn (fun hu=>k18 a2 hu p0)
   let p2:=fun hu=>k298 hu p1
   let p3:=fun hu=>k269 hu a1
   let p4:=nn (fun hu=>k11 hu p2 p3)
   let p5:=fun hu=>k209 p4 hu
   let p6:=fun hu=>k169 a0 hu
   let p7:=fun hu=>k275 p1 hu
   let p8:=fun hu=>k795 hu a1 p7 a5
   let p9:=nn (fun hu=>k108 hu p6 p8)
   let p10:=fun hu=>k336 hu p9
   let p11:=fun hu=>k181 hu a0
   let p12:=fun hu=>k143 a1 hu
   let p13:=fun hu=>k796 hu p11 p5 p12
   let p14:=nn (fun hu=>k81 p10 hu p13)
   let p15:=fun hu=>k281 p14 hu
   let p16:=nn (fun hu=>k103 p5 p15 hu)
   let p17:=fun hu=>k171 p4 hu
   let p18:=fun hu=>k34 hu a1
   let p19:=fun hu=>k166 hu p14
   let p20:=fun hu=>k348 hu p9
   let p21:=nn (fun hu=>k6 p20 a5 hu)
   let p22:=fun hu=>k335 p21 hu
   let p23:=nn (fun hu=>k74 hu p19 p22)
   let p24:=fun hu=>k197 p23 hu
   k551 a3 a4 p16 a2 p17 p18 p24 p19
  have k798:c 12 = 2 → c 6 ≠ 0 → c 43 = 2 → c 5 = 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k353 hu a2
   let p1:=nn (fun hu=>k18 a1 hu p0)
   let p2:=fun hu=>k275 p1 hu
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k77 hu p2 p3)
   let p5:=fun hu=>k124 hu p4
   let p6:=fun hu=>k314 a3 hu
   let p7:=fun hu=>k797 hu a0 a1 a2 p6 a4
   let p8:=fun hu=>k16 hu a3
   let p9:=fun hu=>k641 p8 hu
   let p10:=nn (fun hu=>k95 hu p7 p9)
   let p11:=nn (fun hu=>k792 p10 p5 hu a0 a4)
   let p12:=fun hu=>k187 hu p11
   let p13:=nn (fun hu=>k2 p5 p12 hu)
   let p14:=fun hu=>k180 hu p10
   let p15:=fun hu=>k168 p10 hu
   let p16:=fun hu=>k795 hu a0 p2 a4
   let p17:=nn (fun hu=>k108 p15 hu p16)
   let p18:=fun hu=>k337 hu p17
   let p19:=fun hu=>k794 hu p14 a0 a1 a4 p18
   let p20:=fun hu=>k118 hu p10
   let p21:=fun hu=>k341 p11 hu
   let p22:=fun hu=>k383 hu p20 p21
   let p23:=nn (fun hu=>k695 a2 p8 p19 hu p22 p21 a1 p5 p2)
   k140 p13 p23
  have k799:c 46 ≠ 2 → c 46 ≠ 1 → c 2 ≠ 1 → c 36 ≠ 1 → c 40 = 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k180 hu a4
   let p1:=nn (fun hu=>k103 hu a1 a0)
   let p2:=fun hu=>k280 hu p1
   let p3:=nn (fun hu=>k81 p2 a3 hu)
   let p4:=fun hu=>k202 hu p3
   let p5:=nn (fun hu=>k41 p0 hu p4)
   let p6:=fun hu=>k241 p5 hu
   let p7:=fun hu=>k330 hu a4
   let p8:=fun hu=>k740 hu
   let p9:=fun hu=>k654 hu p7 a0 a2 p8 a5
   let p10:=fun hu=>k167 hu p3
   let p11:=nn (fun hu=>k74 p9 hu p10)
   let p12:=fun hu=>k198 p11 hu
   k651 p0 p6 p12 p9 p8 a5
  have k800:c 39 = 2 → c 6 = 2 → c 43 ≠ 2 → c 5 = 0 → c 4 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k320 a3 hu
   let p1:=fun hu=>k276 a1 hu
   let p2:=nn (fun hu=>k77 a5 hu p1)
   let p3:=fun hu=>k94 hu a0
   let p4:=fun hu=>k317 hu a0
   let p5:=nn (fun hu=>k405 p2 hu p3 p4)
   let p6:=fun hu=>k243 p5 hu
   let p7:=fun hu=>k266 a1 hu
   let p8:=nn (fun hu=>k25 p6 hu p7)
   let p9:=fun hu=>k229 p8 hu
   let p10:=fun hu=>k138 p5 hu
   let p11:=fun hu=>k356 a3 hu
   let p12:=fun hu=>k740 hu
   let p13:=fun hu=>k382 a0 a3 a5 p12 a2 a4 hu
   let p14:=nn (fun hu=>k112 p11 hu p13)
   let p15:=fun hu=>k307 hu p14
   let p16:=nn (fun hu=>k59 p10 p15 hu)
   let p17:=fun hu=>k326 hu p16
   k48 p0 p9 p17
  have k801:c 6 = 2 → c 43 ≠ 2 → c 5 = 0 → c 4 ≠ 2 → c 39 ≠ 0 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k800 hu a0 a1 a2 a3 a5
   let p1:=nn (fun hu=>k91 a4 hu p0)
   let p2:=fun hu=>k643 hu
   let p3:=fun hu=>k414 p1 hu p2
   let p4:=fun hu=>k266 a0 hu
   k501 a2 p3 p4 p1
  have k802:c 33 ≠ 0 → c 43 ≠ 2 → c 5 = 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k581 a2 hu a1 a0 a3)
   let p1:=fun hu=>k198 hu p0
   let p2:=fun hu=>k90 hu p0
   let p3:=fun hu=>k782 hu p2 p1
   k74 a0 p1 p3
  have k803:c 33 = 0 → c 46 = 2 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k701 a0 hu
   let p1:=fun hu=>k331 a2 hu
   let p2:=fun hu=>k588 a1 hu
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k168 p3 hu
   let p5:=fun hu=>k165 a0 hu
   let p6:=fun hu=>k282 hu a1
   let p7:=nn (fun hu=>k81 p5 hu p6)
   let p8:=fun hu=>k337 p7 hu
   let p9:=nn (fun hu=>k108 p4 p8 hu)
   let p10:=fun hu=>k316 hu a2
   let p11:=fun hu=>k333 hu a0
   let p12:=nn (fun hu=>k783 p9 hu p10 p11)
   let p13:=fun hu=>k262 hu p12
   let p14:=nn (fun hu=>k32 hu p0 p13)
   let p15:=fun hu=>k350 hu p9
   let p16:=nn (fun hu=>k6 p11 hu p15)
   let p17:=fun hu=>k247 p16 hu
   let p18:=fun hu=>k197 a0 hu
   let p19:=fun hu=>k432 hu p18 p17
   let p20:=fun hu=>k63 hu p12
   let p21:=fun hu=>k743 hu p17 p19 p15 p20
   let p22:=fun hu=>k196 hu a1
   let p23:=nn (fun hu=>k64 hu p21 p22)
   k141 p14 p23
  have k804:c 38 = 1 → c 33 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k198 hu a0
   let p1:=fun hu=>k90 hu a0
   let p2:=fun hu=>k782 hu p1 p0
   k74 a1 p0 p2
  have k805:c 23 ≠ 1 → c 5 ≠ 0 → c 23 ≠ 0 → c 17 ≠ 2 → c 1 ≠ 1 → c 36 ≠ 1 → c 33 ≠ 0 → c 4 ≠ 2 → c 37 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k740 hu
   let p1:=fun hu=>k804 hu a6
   let p2:=nn (fun hu=>k497 a3 hu a8 a6 p1 a0)
   let p3:=fun hu=>k331 a9 hu
   let p4:=fun hu=>k641 a1 hu
   let p5:=nn (fun hu=>k95 hu p3 p4)
   let p6:=fun hu=>k118 hu p5
   let p7:=fun hu=>k341 a9 hu
   let p8:=fun hu=>k383 hu p6 p7
   let p9:=fun hu=>k381 hu a6 p1 a8
   let p10:=nn (fun hu=>k502 p2 p8 p9 hu a9 a0)
   let p11:=fun hu=>k180 hu p5
   let p12:=fun hu=>k302 p2 hu
   let p13:=nn (fun hu=>k54 a2 a0 hu)
   let p14:=fun hu=>k272 p13 hu
   let p15:=fun hu=>k802 a6 p14 hu a8
   let p16:=nn (fun hu=>k14 a1 p15 hu)
   let p17:=fun hu=>k191 p16 hu
   let p18:=nn (fun hu=>k57 p12 hu p17)
   let p19:=fun hu=>k346 p18 hu
   let p20:=nn (fun hu=>k99 hu p19 p14)
   let p21:=fun hu=>k351 hu p20
   let p22:=fun hu=>k794 p10 p11 hu p21 a4 a5
   let p23:=nn (fun hu=>k32 hu p0 p22)
   let p24:=fun hu=>k267 hu p23
   let p25:=fun hu=>k266 hu p10
   let p26:=nn (fun hu=>k18 p21 hu p25)
   let p27:=fun hu=>k298 hu p26
   k11 p24 p27 a7
  have k806:c 5 ≠ 1 → c 8 ≠ 2 → c 12 = 2 → c 6 ≠ 0 → c 4 ≠ 1 → c 5 ≠ 0 → c 1 ≠ 1 → c 33 ≠ 0 → c 37 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k14 a5 a0 hu)
   let p1:=fun hu=>k804 hu a7
   let p2:=fun hu=>k798 a2 a3 hu p0 a6
   let p3:=fun hu=>k331 a9 hu
   let p4:=fun hu=>k641 a5 hu
   let p5:=nn (fun hu=>k95 hu p3 p4)
   let p6:=fun hu=>k118 hu p5
   let p7:=fun hu=>k341 a9 hu
   let p8:=fun hu=>k383 hu p6 p7
   k580 p0 a9 p1 p2 a1 a7 a8 p8
  have k807:c 5 ≠ 0 → c 23 ≠ 0 → c 17 ≠ 2 → c 1 ≠ 1 → c 36 ≠ 1 → c 33 ≠ 0 → c 4 ≠ 2 → c 37 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k187 hu a8
   let p1:=nn (fun hu=>k805 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
   let p2:=fun hu=>k172 hu p1
   let p3:=nn (fun hu=>k11 hu p2 a6)
   let p4:=fun hu=>k804 hu a5
   let p5:=fun hu=>k331 a8 hu
   let p6:=fun hu=>k641 a0 hu
   let p7:=nn (fun hu=>k95 hu p5 p6)
   let p8:=fun hu=>k180 hu p7
   let p9:=fun hu=>k267 p3 hu
   let p10:=fun hu=>k740 hu
   let p11:=nn (fun hu=>k32 p9 p10 hu)
   let p12:=fun hu=>k297 p3 hu
   let p13:=fun hu=>k794 hu p8 p11 p12 a3 a4
   let p14:=nn (fun hu=>k806 hu p13 p11 p12 p2 a0 a3 a5 a7 a8)
   let p15:=fun hu=>k357 p14 hu
   let p16:=fun hu=>k604 p3 p4 a5 p14 p15 hu a0 p2
   let p17:=nn (fun hu=>k2 hu p0 p16)
   let p18:=nn (fun hu=>k634 p11 hu p4 a5 p14 p2)
   k124 p17 p18
  have k808:c 4 = 0 → c 8 = 2 → c 1 ≠ 1 → c 36 ≠ 1 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k267 a0 hu
   let p1:=fun hu=>k740 hu
   let p2:=fun hu=>k297 a0 hu
   let p3:=fun hu=>k794 a1 a4 hu p2 a2 a3
   k32 p0 p1 p3
  have k809:c 46 = 2 → c 39 = 1 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k803 hu a0 a1
   let p1:=fun hu=>k804 hu p0
   let p2:=nn (fun hu=>k89 a2 p1 hu)
   let p3:=fun hu=>k177 hu p2
   let p4:=fun hu=>k410 hu p3 p0 p1
   let p5:=fun hu=>k208 hu a0
   let p6:=nn (fun hu=>k85 hu p4 p5)
   let p7:=fun hu=>k294 hu p6
   let p8:=fun hu=>k199 hu p2
   let p9:=nn (fun hu=>k74 p0 hu p8)
   let p10:=fun hu=>k334 hu p9
   let p11:=fun hu=>k166 p9 hu
   let p12:=fun hu=>k211 hu a0
   let p13:=nn (fun hu=>k807 hu p7 p3 p10 p11 p0 p12 p5 a1)
   let p14:=fun hu=>k331 a1 hu
   let p15:=fun hu=>k588 a0 hu
   let p16:=nn (fun hu=>k95 hu p14 p15)
   let p17:=fun hu=>k118 hu p16
   let p18:=fun hu=>k341 a1 hu
   let p19:=fun hu=>k383 hu p17 p18
   let p20:=nn (fun hu=>k501 p13 p19 hu a1)
   let p21:=fun hu=>k180 hu p16
   let p22:=fun hu=>k808 hu p20 p10 p11 p21
   let p23:=nn (fun hu=>k11 p22 hu p12)
   let p24:=fun hu=>k298 p23 hu
   let p25:=fun hu=>k266 hu p20
   let p26:=nn (fun hu=>k18 hu p24 p25)
   let p27:=fun hu=>k351 p26 hu
   let p28:=fun hu=>k219 p13 hu
   let p29:=fun hu=>k279 p20 hu
   let p30:=nn (fun hu=>k69 p28 hu p29)
   let p31:=fun hu=>k253 p30 hu
   let p32:=fun hu=>k172 p23 hu
   let p33:=nn (fun hu=>k54 p7 p32 hu)
   let p34:=fun hu=>k272 p33 hu
   k99 p27 p31 p34
  have k810:c 12 = 2 → c 4 ≠ 0 → c 36 ≠ 1 → c 46 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k269 hu a0
   let p1:=nn (fun hu=>k11 a1 hu p0)
   let p2:=fun hu=>k210 p1 hu
   let p3:=nn (fun hu=>k103 hu p2 a3)
   let p4:=fun hu=>k280 hu p3
   let p5:=fun hu=>k143 a0 hu
   let p6:=fun hu=>k495 hu p4 p5 p2
   let p7:=nn (fun hu=>k41 a4 p6 hu)
   let p8:=nn (fun hu=>k81 p4 a2 hu)
   k202 p7 p8
  have k811:c 33 = 1 → c 8 = 2 → c 46 ≠ 2 → c 40 = 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k180 hu a3
   let p1:=fun hu=>k198 a0 hu
   let p2:=fun hu=>k75 hu a0
   let p3:=fun hu=>k740 hu
   let p4:=fun hu=>k334 hu a0
   let p5:=fun hu=>k166 a0 hu
   let p6:=fun hu=>k808 hu a1 p4 p5 p0
   let p7:=fun hu=>k810 hu p6 p5 a2 p0
   let p8:=nn (fun hu=>k651 p0 hu p1 p2 p3 p7)
   let p9:=nn (fun hu=>k799 a2 hu a4 p5 a3 p7)
   k195 p8 p9
  have k812:c 8 = 2 → c 39 = 1 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k809 hu a1 a2
   let p1:=fun hu=>k331 a1 hu
   let p2:=fun hu=>k643 hu
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k316 hu a1
   let p5:=fun hu=>k811 hu a0 p0 p3 p4
   let p6:=fun hu=>k782 hu a2 p5
   let p7:=nn (fun hu=>k74 hu p5 p6)
   let p8:=fun hu=>k92 hu a1
   let p9:=fun hu=>k740 hu
   let p10:=nn (fun hu=>k654 p7 p8 p0 p4 p9 hu)
   let p11:=fun hu=>k168 p3 hu
   let p12:=fun hu=>k262 p10 hu
   let p13:=fun hu=>k333 hu p7
   let p14:=fun hu=>k783 hu p12 p4 p13
   let p15:=nn (fun hu=>k108 p11 hu p14)
   let p16:=fun hu=>k349 hu p15
   let p17:=fun hu=>k337 hu p15
   let p18:=fun hu=>k180 hu p3
   let p19:=fun hu=>k808 hu a0 p16 p17 p18
   k810 p10 p19 p17 p0 p18
  have k813:c 6 = 2 → c 23 ≠ 2 → c 33 = 0 → c 8 ≠ 2 → c 46 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k331 a5 hu
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k341 a5 hu
   let p5:=fun hu=>k383 hu p3 p4
   let p6:=fun hu=>k501 hu p5 a3 a5
   let p7:=fun hu=>k92 hu a5
   let p8:=fun hu=>k316 hu a5
   let p9:=fun hu=>k701 a2 hu
   let p10:=nn (fun hu=>k654 a2 p7 a4 p8 p9 hu)
   let p11:=fun hu=>k168 p2 hu
   let p12:=fun hu=>k262 p10 hu
   let p13:=fun hu=>k333 hu a2
   let p14:=fun hu=>k783 hu p12 p8 p13
   let p15:=nn (fun hu=>k108 p11 hu p14)
   let p16:=fun hu=>k337 hu p15
   let p17:=fun hu=>k180 hu p2
   let p18:=nn (fun hu=>k810 p10 hu p16 a4 p17)
   let p19:=fun hu=>k12 p18 hu
   let p20:=nn (fun hu=>k598 a0 a1 hu p19)
   let p21:=fun hu=>k696 p20 hu a4 a2 p19
   let p22:=fun hu=>k353 a0 hu
   let p23:=fun hu=>k20 hu a0
   let p24:=fun hu=>k681 p22 a1 hu a3 a5 p19 p23
   k14 p6 p21 p24
  have k814:c 33 ≠ 1 → c 39 = 1 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k782 hu a2 a0
   let p1:=nn (fun hu=>k74 hu a0 p0)
   let p2:=fun hu=>k92 hu a1
   let p3:=fun hu=>k809 hu a1 a2
   let p4:=fun hu=>k316 hu a1
   let p5:=fun hu=>k740 hu
   let p6:=nn (fun hu=>k654 p1 p2 p3 p4 p5 hu)
   let p7:=fun hu=>k331 a1 hu
   let p8:=fun hu=>k643 hu
   let p9:=nn (fun hu=>k95 hu p7 p8)
   let p10:=fun hu=>k168 p9 hu
   let p11:=fun hu=>k262 p6 hu
   let p12:=fun hu=>k333 hu p1
   let p13:=fun hu=>k783 hu p11 p4 p12
   let p14:=nn (fun hu=>k108 p10 hu p13)
   let p15:=fun hu=>k337 hu p14
   let p16:=fun hu=>k180 hu p9
   let p17:=nn (fun hu=>k810 p6 hu p15 p3 p16)
   let p18:=fun hu=>k297 p17 hu
   let p19:=fun hu=>k165 p1 hu
   let p20:=nn (fun hu=>k81 p19 p15 hu)
   let p21:=nn (fun hu=>k765 p20 p16 p2 hu p1 p4)
   let p22:=nn (fun hu=>k444 p21 hu p19 a0)
   let p23:=fun hu=>k296 hu p22
   let p24:=fun hu=>k812 hu a1 a2
   let p25:=fun hu=>k813 hu p23 p1 p24 p3 a1
   let p26:=nn (fun hu=>k18 p18 hu p25)
   let p27:=fun hu=>k224 hu p22
   let p28:=fun hu=>k118 hu p9
   let p29:=fun hu=>k341 a1 hu
   let p30:=fun hu=>k383 hu p28 p29
   let p31:=fun hu=>k501 hu p30 p24 a1
   let p32:=fun hu=>k275 p26 hu
   let p33:=fun hu=>k129 p6 hu
   let p34:=nn (fun hu=>k77 hu p32 p33)
   let p35:=fun hu=>k124 hu p34
   let p36:=fun hu=>k187 hu a1
   let p37:=nn (fun hu=>k2 p35 p36 hu)
   let p38:=fun hu=>k140 p37 hu
   let p39:=fun hu=>k695 hu p31 p24 p38 p30 p29 p18 p35 p32
   let p40:=fun hu=>k349 hu p14
   let p41:=fun hu=>k793 p24 p39 p17 hu p40 p23 p21
   let p42:=nn (fun hu=>k14 p31 hu p41)
   let p43:=fun hu=>k357 p42 hu
   k605 p26 p27 p23 p42 p43 p37 p31
  have k815:c 6 = 1 → c 6 ≠ 0 → c 17 ≠ 2 → c 38 ≠ 1 → c 33 ≠ 0 → c 8 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k331 a6 hu
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k341 a6 hu
   let p5:=fun hu=>k383 hu p3 p4
   let p6:=fun hu=>k501 hu p5 a5 a6
   let p7:=fun hu=>k265 a0 hu
   let p8:=nn (fun hu=>k25 hu p7 a5)
   let p9:=fun hu=>k243 hu p8
   let p10:=fun hu=>k187 hu a6
   let p11:=nn (fun hu=>k2 p9 p10 hu)
   let p12:=fun hu=>k140 p11 hu
   let p13:=fun hu=>k298 hu a0
   let p14:=fun hu=>k275 a0 hu
   let p15:=fun hu=>k680 hu a2 a3 a4 p12 p13 a1 p9 p14
   let p16:=nn (fun hu=>k14 p6 p15 hu)
   let p17:=fun hu=>k695 hu p6 a5 p12 p5 p4 a1 p9 p14
   let p18:=fun hu=>k352 a0 hu
   let p19:=nn (fun hu=>k99 hu p18 p17)
   let p20:=fun hu=>k345 hu p19
   k500 p16 p17 p20 p5 a5 a6
  have k816:c 4 ≠ 1 → c 6 = 2 → c 6 ≠ 0 → c 17 ≠ 2 → c 1 ≠ 1 → c 36 ≠ 1 → c 33 ≠ 0 → c 8 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k331 a8 hu
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k341 a8 hu
   let p5:=fun hu=>k383 hu p3 p4
   let p6:=fun hu=>k501 hu p5 a7 a8
   let p7:=fun hu=>k299 hu a1
   let p8:=nn (fun hu=>k11 hu a0 p7)
   let p9:=fun hu=>k171 p8 hu
   let p10:=nn (fun hu=>k807 p6 p9 a3 a4 a5 a6 p7 hu a8)
   let p11:=fun hu=>k296 hu p10
   let p12:=nn (fun hu=>k598 a1 p11 hu a0)
   let p13:=fun hu=>k353 a1 hu
   let p14:=fun hu=>k681 p13 p11 hu a7 a8 a0 a2
   let p15:=nn (fun hu=>k14 p6 hu p14)
   let p16:=fun hu=>k190 p15 hu
   let p17:=nn (fun hu=>k629 p12 hu p11 p16)
   k632 p17 a3 p15
  have k817:c 4 = 1 → c 36 ≠ 1 → c 46 ≠ 2 → c 40 = 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=nn (fun hu=>k799 a2 p0 a4 a1 a3 hu)
   let p2:=fun hu=>k12 hu a0
   let p3:=fun hu=>k180 hu a3
   k810 p1 p2 a1 a2 p3
  have k818:c 6 ≠ 0 → c 4 ≠ 1 → c 17 ≠ 2 → c 1 ≠ 1 → c 38 ≠ 1 → c 36 ≠ 1 → c 33 ≠ 0 → c 8 ≠ 2 → c 39 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k815 hu a0 a2 a4 a6 a7 a8
   let p1:=fun hu=>k816 a1 hu a0 a2 a3 a5 a6 a7 a8
   k18 a0 p0 p1
  have k819:c 39 = 1 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k331 a0 hu
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k180 hu p2
   let p4:=fun hu=>k118 hu p2
   let p5:=fun hu=>k341 a0 hu
   let p6:=fun hu=>k383 hu p4 p5
   let p7:=fun hu=>k812 hu a0 a1
   let p8:=fun hu=>k501 hu p6 p7 a0
   let p9:=nn (fun hu=>k814 hu a0 a1)
   let p10:=fun hu=>k75 hu p9
   let p11:=fun hu=>k166 p9 hu
   let p12:=fun hu=>k809 hu a0 a1
   let p13:=fun hu=>k316 hu a0
   let p14:=fun hu=>k817 hu p11 p12 p2 p13
   let p15:=fun hu=>k198 p9 hu
   let p16:=nn (fun hu=>k89 a1 p15 hu)
   let p17:=fun hu=>k177 hu p16
   let p18:=fun hu=>k334 hu p9
   let p19:=nn (fun hu=>k818 hu p14 p17 p18 p15 p11 p10 p7 a0)
   let p20:=fun hu=>k351 p19 hu
   let p21:=fun hu=>k740 hu
   let p22:=nn (fun hu=>k657 p3 p8 p10 p20 p13 p21 p14 hu)
   let p23:=fun hu=>k297 hu p19
   k810 p22 p23 p11 p12 p3
  have k820:c 4 ≠ 1 → c 0 ≠ 1 → c 43 ≠ 0 → c 4 ≠ 0 → c 35 ≠ 0 → c 8 ≠ 0 → c 33 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k11 a3 a0 hu)
   let p1:=fun hu=>k211 p0 hu
   let p2:=fun hu=>k269 p0 hu
   let p3:=fun hu=>k665 hu a4 a0 p2
   let p4:=nn (fun hu=>k77 a4 p3 hu)
   let p5:=fun hu=>k126 hu p4
   let p6:=nn (fun hu=>k2 hu a1 p5)
   let p7:=fun hu=>k740 hu
   let p8:=nn (fun hu=>k659 p6 a2 a5 hu p7 a0 p2)
   let p9:=fun hu=>k9 hu p8
   let p10:=fun hu=>k674 hu p1 a6 p9 p4
   let p11:=fun hu=>k198 a6 hu
   let p12:=fun hu=>k75 hu a6
   let p13:=nn (fun hu=>k651 hu p10 p11 p12 p7 p2)
   let p14:=fun hu=>k166 a6 hu
   let p15:=fun hu=>k334 hu a6
   let p16:=nn (fun hu=>k489 p4 p9 p15 p7 hu)
   let p17:=fun hu=>k338 hu p16
   let p18:=nn (fun hu=>k81 hu p14 p17)
   k200 p13 p18
  have k821:c 2 = 1 → c 48 ≠ 2 → c 35 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k77 a2 p0 hu)
   let p2:=fun hu=>k9 hu a0
   let p3:=fun hu=>k740 hu
   k489 p1 p2 a3 p3 a1
  have k822:c 46 ≠ 2 → c 4 = 1 → c 0 ≠ 1 → c 35 ≠ 0 → c 33 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k210 a1 hu
   let p1:=fun hu=>k75 hu a4
   let p2:=fun hu=>k166 a4 hu
   let p3:=nn (fun hu=>k103 hu p0 a0)
   let p4:=fun hu=>k280 hu p3
   let p5:=nn (fun hu=>k81 p4 p2 hu)
   let p6:=fun hu=>k338 p5 hu
   let p7:=fun hu=>k334 hu a4
   let p8:=fun hu=>k821 hu p6 a3 p7
   let p9:=fun hu=>k817 a1 p2 a0 hu p8
   let p10:=fun hu=>k541 a1 hu
   let p11:=nn (fun hu=>k95 p9 hu p10)
   let p12:=nn (fun hu=>k648 p11 p6 hu p8)
   let p13:=fun hu=>k340 p12 hu
   let p14:=fun hu=>k93 p12 hu
   let p15:=fun hu=>k464 hu a2 p13 p14
   let p16:=fun hu=>k186 hu p12
   let p17:=fun hu=>k13 a1 hu
   let p18:=fun hu=>k788 a4 p0 p1 p15 p16 p14 p4 p6 p17 a5 hu
   let p19:=fun hu=>k169 p11 hu
   let p20:=nn (fun hu=>k108 hu p19 p6)
   let p21:=fun hu=>k130 hu p20
   let p22:=fun hu=>k268 a1 hu
   let p23:=fun hu=>k489 hu p21 p7 p22 p6
   k77 a3 p18 p23
  have k823:c 39 = 2 → c 25 ≠ 2 → c 5 = 0 → c 43 ≠ 2 → c 4 ≠ 2 → c 0 ≠ 1 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k188 hu a0
   let p1:=nn (fun hu=>k2 hu a5 p0)
   let p2:=fun hu=>k138 p1 hu
   let p3:=nn (fun hu=>k59 p2 hu a1)
   let p4:=fun hu=>k356 a2 hu
   let p5:=fun hu=>k740 hu
   let p6:=fun hu=>k382 a0 a2 a6 p5 a3 a4 hu
   let p7:=nn (fun hu=>k112 p4 hu p6)
   k307 p3 p7
  have k824:c 6 = 0 → c 8 ≠ 2 → c 17 ≠ 2 → c 33 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=fun hu=>k19 a0 hu
   let p2:=fun hu=>k264 a0 hu
   let p3:=nn (fun hu=>k25 p2 hu a1)
   let p4:=fun hu=>k244 hu p3
   let p5:=fun hu=>k351 a0 hu
   let p6:=fun hu=>k297 hu a0
   let p7:=nn (fun hu=>k820 hu p4 p5 p6 p0 p2 a3)
   let p8:=fun hu=>k172 p7 hu
   let p9:=nn (fun hu=>k822 hu p7 p4 p0 a3 a4)
   let p10:=fun hu=>k208 hu p9
   let p11:=fun hu=>k75 hu a3
   let p12:=fun hu=>k198 a3 hu
   let p13:=nn (fun hu=>k497 a2 hu p10 p11 p12 p8)
   let p14:=fun hu=>k302 p13 hu
   let p15:=fun hu=>k23 p13 hu
   let p16:=fun hu=>k387 hu p8 p14 p15
   let p17:=fun hu=>k632 p13 a2 hu
   let p18:=nn (fun hu=>k99 p5 hu p16)
   let p19:=fun hu=>k346 hu p18
   let p20:=nn (fun hu=>k57 p14 p19 hu)
   let p21:=fun hu=>k191 hu p20
   let p22:=nn (fun hu=>k14 hu p17 p21)
   let p23:=fun hu=>k219 p22 hu
   let p24:=fun hu=>k320 p22 hu
   let p25:=fun hu=>k229 p3 hu
   let p26:=nn (fun hu=>k48 p24 p25 hu)
   let p27:=fun hu=>k326 p26 hu
   let p28:=fun hu=>k13 p7 hu
   let p29:=fun hu=>k823 hu p27 p22 p16 p28 p4 p0
   let p30:=nn (fun hu=>k91 hu a4 p29)
   let p31:=fun hu=>k186 hu p30
   let p32:=fun hu=>k404 hu p1 p16 p23 p31
   let p33:=nn (fun hu=>k77 p0 hu p32)
   let p34:=nn (fun hu=>k405 p33 p31 a4 hu)
   let p35:=fun hu=>k166 a3 hu
   let p36:=fun hu=>k282 hu p9
   let p37:=nn (fun hu=>k81 hu p35 p36)
   let p38:=fun hu=>k336 p37 hu
   let p39:=fun hu=>k330 p30 hu
   let p40:=fun hu=>k643 hu
   let p41:=nn (fun hu=>k95 p39 hu p40)
   let p42:=fun hu=>k169 p41 hu
   let p43:=nn (fun hu=>k108 p38 p42 hu)
   k132 p34 p43
  have k825:c 0 ≠ 0 → c 48 ≠ 0 → c 35 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 hu a2
   let p1:=nn (fun hu=>k2 a0 p0 hu)
   let p2:=fun hu=>k188 p1 hu
   let p3:=nn (fun hu=>k91 hu a3 p2)
   let p4:=fun hu=>k330 p3 hu
   let p5:=nn (fun hu=>k405 a2 a0 a3 hu)
   let p6:=fun hu=>k132 p5 hu
   let p7:=nn (fun hu=>k108 a1 hu p6)
   let p8:=fun hu=>k169 hu p7
   let p9:=fun hu=>k643 hu
   k95 p4 p8 p9
  have k826:c 4 = 1 → c 35 ≠ 0 → c 8 ≠ 2 → c 17 ≠ 2 → c 33 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k166 a4 hu
   let p1:=fun hu=>k824 hu a2 a3 a4 a5
   let p2:=fun hu=>k298 a0 hu
   let p3:=nn (fun hu=>k18 p1 p2 hu)
   let p4:=fun hu=>k276 p3 hu
   let p5:=nn (fun hu=>k77 a1 hu p4)
   let p6:=fun hu=>k125 hu p5
   let p7:=nn (fun hu=>k822 hu a0 p6 a1 a4 a5)
   let p8:=fun hu=>k282 hu p7
   let p9:=nn (fun hu=>k81 hu p0 p8)
   let p10:=fun hu=>k336 p9 hu
   let p11:=nn (fun hu=>k825 hu p10 p5 a5)
   let p12:=fun hu=>k243 p11 hu
   let p13:=nn (fun hu=>k25 p12 hu a2)
   let p14:=fun hu=>k278 p13 hu
   let p15:=fun hu=>k353 p3 hu
   let p16:=fun hu=>k13 a0 hu
   let p17:=fun hu=>k186 p11 hu
   let p18:=fun hu=>k801 p3 p15 hu p16 p17 a1
   let p19:=fun hu=>k208 hu p7
   let p20:=fun hu=>k75 hu a4
   let p21:=fun hu=>k198 a4 hu
   let p22:=fun hu=>k172 a0 hu
   let p23:=nn (fun hu=>k497 a3 hu p19 p20 p21 p22)
   let p24:=fun hu=>k632 p23 a3 hu
   let p25:=nn (fun hu=>k14 p18 p24 hu)
   let p26:=fun hu=>k221 p25 hu
   let p27:=nn (fun hu=>k69 hu p14 p26)
   let p28:=fun hu=>k252 p27 hu
   let p29:=fun hu=>k302 p23 hu
   let p30:=fun hu=>k191 p25 hu
   let p31:=nn (fun hu=>k57 p29 hu p30)
   let p32:=fun hu=>k346 p31 hu
   k99 p28 p32 p15
  have k827:c 0 = 0 → c 4 ≠ 1 → c 35 ≠ 0 → c 6 ≠ 0 → c 8 ≠ 2 → c 33 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k25 p0 hu a4)
   let p2:=fun hu=>k265 hu p1
   let p3:=nn (fun hu=>k18 a3 p2 hu)
   let p4:=fun hu=>k186 a0 hu
   let p5:=nn (fun hu=>k91 p4 a6 hu)
   let p6:=fun hu=>k353 p3 hu
   let p7:=fun hu=>k299 hu p3
   let p8:=fun hu=>k800 p5 p3 p6 hu p7 a2
   let p9:=nn (fun hu=>k395 p3 hu a1 a2)
   let p10:=fun hu=>k198 a5 hu
   let p11:=fun hu=>k75 hu a5
   let p12:=fun hu=>k634 p9 a2 p10 p11 hu a1
   let p13:=nn (fun hu=>k14 p8 p12 hu)
   let p14:=fun hu=>k278 p1 hu
   let p15:=nn (fun hu=>k791 p13 p14 hu p10 p11 p6 a3 a1)
   let p16:=fun hu=>k296 hu p15
   let p17:=fun hu=>k221 p13 hu
   let p18:=nn (fun hu=>k69 hu p14 p17)
   let p19:=fun hu=>k252 p18 hu
   k598 p3 p16 p19 a1
  have k828:c 36 = 0 → c 46 ≠ 2 → c 12 ≠ 2 → c 33 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k200 hu a0
   let p1:=fun hu=>k280 a0 hu
   let p2:=nn (fun hu=>k103 p1 hu a1)
   let p3:=fun hu=>k195 hu p2
   let p4:=fun hu=>k198 a3 hu
   let p5:=fun hu=>k75 hu a3
   let p6:=fun hu=>k740 hu
   k651 p0 p3 p4 p5 p6 a2
  have k829:c 39 ≠ 0 → c 0 ≠ 0 → c 4 ≠ 1 → c 35 ≠ 0 → c 33 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k91 a0 a5 hu)
   let p1:=fun hu=>k317 hu p0
   let p2:=fun hu=>k405 hu a1 a5 p1
   let p3:=nn (fun hu=>k77 a3 p2 hu)
   let p4:=fun hu=>k129 hu p3
   let p5:=fun hu=>k734 a1 hu
   let p6:=nn (fun hu=>k32 hu p5 p4)
   let p7:=fun hu=>k141 p6 hu
   let p8:=fun hu=>k446 hu a2 p4 p7
   let p9:=fun hu=>k828 hu p8 p4 a4
   let p10:=fun hu=>k166 a4 hu
   let p11:=nn (fun hu=>k81 p9 p10 hu)
   let p12:=fun hu=>k338 p11 hu
   let p13:=fun hu=>k334 hu a4
   let p14:=fun hu=>k821 hu p12 a3 p13
   let p15:=fun hu=>k648 hu p12 a0 p14
   let p16:=fun hu=>k332 p0 hu
   let p17:=nn (fun hu=>k95 hu p15 p16)
   let p18:=fun hu=>k180 hu p17
   let p19:=fun hu=>k198 a4 hu
   let p20:=fun hu=>k75 hu a4
   let p21:=nn (fun hu=>k651 p18 hu p19 p20 p5 p4)
   let p22:=nn (fun hu=>k799 p8 hu p14 p10 p17 p4)
   k195 p21 p22
  have k830:c 12 ≠ 2 → c 2 ≠ 0 → c 4 ≠ 1 → c 35 ≠ 0 → c 33 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k740 hu
   let p1:=nn (fun hu=>k32 hu p0 a0)
   let p2:=fun hu=>k141 p1 hu
   let p3:=fun hu=>k446 hu a2 a0 p2
   let p4:=fun hu=>k828 hu p3 a0 a4
   let p5:=fun hu=>k166 a4 hu
   let p6:=nn (fun hu=>k81 p4 p5 hu)
   let p7:=fun hu=>k665 hu a3 a2 a0
   let p8:=nn (fun hu=>k77 a3 p7 hu)
   let p9:=fun hu=>k334 hu a4
   let p10:=nn (fun hu=>k489 p8 a1 p9 p0 hu)
   k338 p6 p10
  have k831:c 0 ≠ 0 → c 4 ≠ 1 → c 39 ≠ 1 → c 35 ≠ 0 → c 33 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k829 hu a0 a1 a3 a4 a2)
   let p1:=fun hu=>k315 hu p0
   let p2:=nn (fun hu=>k830 hu p1 a1 a3 a4)
   let p3:=fun hu=>k129 p2 hu
   let p4:=nn (fun hu=>k77 a3 hu p3)
   let p5:=nn (fun hu=>k825 a0 hu p4 a2)
   let p6:=fun hu=>k330 p0 hu
   let p7:=fun hu=>k643 hu
   let p8:=nn (fun hu=>k95 p6 hu p7)
   let p9:=nn (fun hu=>k790 hu p2 p8 p4)
   k110 p5 p9
  have k832:c 4 ≠ 1 → c 35 ≠ 0 → c 39 ≠ 1 → c 6 ≠ 0 → c 8 ≠ 2 → c 33 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k827 hu a0 a1 a3 a4 a5 a2
   k831 p0 a0 a2 a1 a5
  have k833:c 35 ≠ 0 → c 8 ≠ 2 → c 17 ≠ 2 → c 33 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k826 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k824 hu a1 a2 a3 a4
   k832 p0 a0 a4 p1 a1 a3
  have k834:c 8 = 0 → c 31 ≠ 1 → c 5 ≠ 0 → c 0 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=fun hu=>k772 hu p0 a3 a4
   let p2:=nn (fun hu=>k14 a2 p1 hu)
   let p3:=fun hu=>k277 a0 hu
   let p4:=nn (fun hu=>k69 p3 a1 hu)
   k221 p2 p4
  have k835:c 39 = 0 → c 0 ≠ 1 → c 43 ≠ 0 → c 5 ≠ 0 → c 4 = 1 → c 36 ≠ 0 → c 0 ≠ 0 → c 35 ≠ 2 → c 8 ≠ 2 → c 17 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k92 a0 hu
   let p1:=nn (fun hu=>k2 a6 a1 hu)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k93 a0 hu
   let p4:=fun hu=>k538 a9 a7 hu a10 a5 a4 p3
   let p5:=nn (fun hu=>k690 p0 hu p2 a6 p4)
   let p6:=fun hu=>k145 hu p5
   let p7:=nn (fun hu=>k59 hu p6 p2)
   let p8:=fun hu=>k340 a0 hu
   let p9:=fun hu=>k664 hu p8 p0 p2
   let p10:=nn (fun hu=>k14 a3 p9 hu)
   let p11:=fun hu=>k298 a4 hu
   let p12:=nn (fun hu=>k762 p10 a2 hu p11 a8 p2 a1)
   k306 p7 p12
  have k836:c 8 ≠ 2 → c 33 = 1 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k198 a1 hu
   let p1:=nn (fun hu=>k89 a2 p0 hu)
   let p2:=fun hu=>k177 hu p1
   let p3:=fun hu=>k819 hu a2
   let p4:=nn (fun hu=>k833 hu a0 p2 a1 p3)
   let p5:=fun hu=>k124 hu p4
   let p6:=fun hu=>k127 hu p4
   let p7:=fun hu=>k735 a2 a1 hu
   let p8:=nn (fun hu=>k32 p6 p7 hu)
   let p9:=fun hu=>k334 hu a1
   let p10:=fun hu=>k792 hu p5 p3 p8 p9
   let p11:=fun hu=>k643 hu
   let p12:=nn (fun hu=>k95 p10 hu p11)
   let p13:=fun hu=>k169 p12 hu
   let p14:=fun hu=>k78 p4 hu
   let p15:=fun hu=>k795 hu p8 p14 p9
   let p16:=nn (fun hu=>k108 hu p13 p15)
   let p17:=fun hu=>k336 hu p16
   let p18:=fun hu=>k166 a1 hu
   let p19:=nn (fun hu=>k81 p17 p18 hu)
   let p20:=fun hu=>k181 hu p12
   let p21:=fun hu=>k143 p8 hu
   let p22:=nn (fun hu=>k796 p19 p20 hu p21)
   let p23:=fun hu=>k209 hu p22
   let p24:=fun hu=>k269 hu p8
   let p25:=nn (fun hu=>k11 p23 hu p24)
   let p26:=fun hu=>k172 p25 hu
   let p27:=fun hu=>k75 hu a1
   let p28:=fun hu=>k104 p22 hu
   let p29:=nn (fun hu=>k480 p19 p27 hu p28)
   let p30:=fun hu=>k296 hu p29
   let p31:=nn (fun hu=>k54 hu p26 p30)
   let p32:=fun hu=>k270 p31 hu
   let p33:=fun hu=>k824 hu a0 p2 a1 p3
   let p34:=fun hu=>k298 p25 hu
   let p35:=nn (fun hu=>k18 p33 p34 hu)
   let p36:=fun hu=>k353 p35 hu
   let p37:=nn (fun hu=>k99 p32 hu p36)
   let p38:=fun hu=>k253 hu p37
   let p39:=fun hu=>k787 hu p26 p29 a0 p34
   let p40:=fun hu=>k834 hu p38 p39 p5 p3
   let p41:=nn (fun hu=>k25 p40 hu a0)
   let p42:=fun hu=>k244 hu p41
   let p43:=nn (fun hu=>k2 p5 p42 hu)
   let p44:=fun hu=>k79 p4 hu
   let p45:=fun hu=>k835 hu p42 p32 p39 p25 p17 p5 p44 a0 p2 a2
   let p46:=nn (fun hu=>k91 p45 p3 hu)
   k188 p43 p46
  have k837:c 35 = 0 → c 8 = 2 → c 1 ≠ 1 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 hu a0
   let p1:=fun hu=>k124 hu a0
   let p2:=fun hu=>k734 p1 hu
   let p3:=nn (fun hu=>k32 p0 p2 hu)
   let p4:=fun hu=>k274 hu a0
   let p5:=nn (fun hu=>k794 a1 hu p3 p4 a2 a3)
   let p6:=fun hu=>k200 p5 hu
   let p7:=fun hu=>k42 p5 hu
   let p8:=fun hu=>k266 hu a1
   let p9:=nn (fun hu=>k18 p4 hu p8)
   let p10:=fun hu=>k298 hu p9
   let p11:=fun hu=>k269 hu p3
   let p12:=nn (fun hu=>k11 hu p10 p11)
   let p13:=fun hu=>k209 p12 hu
   let p14:=fun hu=>k143 p3 hu
   let p15:=fun hu=>k796 hu p7 p13 p14
   k81 p6 a3 p15
  have k838:c 6 = 1 → c 8 = 2 → c 33 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k298 hu a0
   let p1:=fun hu=>k334 hu a2
   let p2:=fun hu=>k166 a2 hu
   let p3:=fun hu=>k837 hu a1 p1 p2
   let p4:=fun hu=>k275 a0 hu
   let p5:=nn (fun hu=>k77 p3 p4 hu)
   let p6:=fun hu=>k129 hu p5
   let p7:=fun hu=>k740 hu
   let p8:=nn (fun hu=>k32 hu p7 p6)
   let p9:=fun hu=>k141 p8 hu
   let p10:=fun hu=>k446 hu p0 p6 p9
   let p11:=nn (fun hu=>k830 p6 hu p0 p3 a2)
   let p12:=fun hu=>k9 p11 hu
   let p13:=fun hu=>k811 a2 a1 p10 hu p12
   let p14:=fun hu=>k643 hu
   let p15:=nn (fun hu=>k95 p13 hu p14)
   let p16:=fun hu=>k828 hu p10 p6 a2
   let p17:=nn (fun hu=>k81 p16 p2 hu)
   let p18:=fun hu=>k338 p17 hu
   let p19:=nn (fun hu=>k831 hu p0 a3 p3 a2)
   let p20:=fun hu=>k186 p19 hu
   k648 p15 p18 p20 p12
  have k839:c 4 ≠ 1 → c 43 ≠ 0 → c 4 ≠ 0 → c 35 ≠ 0 → c 8 ≠ 0 → c 33 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k831 hu a0 a6 a3 a5)
   let p1:=nn (fun hu=>k820 a0 hu a1 a2 a3 a4 a5)
   k3 p0 p1
  have k840:c 7 = 0 → c 23 ≠ 1 → c 43 ≠ 0 → c 31 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k302 a0 hu
   let p1:=fun hu=>k23 a0 hu
   let p2:=fun hu=>k387 hu a1 p0 p1
   let p3:=nn (fun hu=>k99 a2 hu p2)
   let p4:=fun hu=>k253 hu p3
   let p5:=nn (fun hu=>k69 hu p4 a3)
   let p6:=fun hu=>k219 hu p5
   let p7:=fun hu=>k632 a0 a4 hu
   let p8:=fun hu=>k346 hu p3
   let p9:=nn (fun hu=>k57 p0 p8 hu)
   let p10:=fun hu=>k191 hu p9
   k14 p6 p7 p10
  have k841:c 33 = 1 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k89 a1 p0 hu)
   let p2:=fun hu=>k177 hu p1
   let p3:=nn (fun hu=>k836 hu a0 a1)
   let p4:=fun hu=>k819 hu a1
   let p5:=fun hu=>k838 hu p3 a0 p4
   let p6:=fun hu=>k266 hu p3
   let p7:=nn (fun hu=>k18 hu p5 p6)
   let p8:=fun hu=>k351 p7 hu
   let p9:=fun hu=>k297 hu p7
   let p10:=fun hu=>k334 hu a0
   let p11:=fun hu=>k166 a0 hu
   let p12:=fun hu=>k837 hu p3 p10 p11
   let p13:=fun hu=>k27 hu p3
   let p14:=nn (fun hu=>k839 hu p8 p9 p12 p13 a0 p4)
   let p15:=fun hu=>k172 p14 hu
   let p16:=fun hu=>k279 p3 hu
   let p17:=fun hu=>k840 hu p15 p8 p16 p2
   let p18:=fun hu=>k75 hu a0
   let p19:=nn (fun hu=>k497 p2 p17 hu p18 p0 p15)
   let p20:=fun hu=>k208 p19 hu
   let p21:=fun hu=>k210 p14 hu
   let p22:=nn (fun hu=>k103 hu p21 p20)
   let p23:=fun hu=>k280 hu p22
   let p24:=nn (fun hu=>k81 p23 p11 hu)
   let p25:=fun hu=>k338 p24 hu
   let p26:=fun hu=>k821 hu p25 p12 p10
   let p27:=nn (fun hu=>k822 p20 p14 hu p12 a0 p4)
   let p28:=fun hu=>k125 p27 hu
   let p29:=nn (fun hu=>k77 p12 p28 hu)
   let p30:=fun hu=>k129 hu p29
   let p31:=fun hu=>k799 p20 p21 p26 p11 hu p30
   let p32:=fun hu=>k245 hu p3
   let p33:=fun hu=>k735 a1 a0 hu
   let p34:=fun hu=>k493 hu p32 p12 p10 p33 p25
   let p35:=fun hu=>k648 hu p25 p34 p26
   let p36:=fun hu=>k643 hu
   k95 p31 p35 p36
  have k842:c 1 ≠ 1 → c 48 ≠ 2 → c 36 ≠ 1 → c 46 ≠ 2 → c 35 ≠ 0 → c 4 = 1 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k821 hu a1 a4 a0
   let p1:=fun hu=>k817 a5 a2 a3 hu p0
   let p2:=fun hu=>k268 a5 hu
   let p3:=fun hu=>k493 hu a6 a4 a0 p2 a1
   let p4:=fun hu=>k648 hu a1 p3 p0
   let p5:=fun hu=>k541 a5 hu
   k95 p1 p4 p5
  have k843:c 36 ≠ 1 → c 46 ≠ 2 → c 35 ≠ 0 → c 4 = 1 → c 0 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k210 a3 hu
   let p1:=nn (fun hu=>k103 hu p0 a1)
   let p2:=fun hu=>k280 hu p1
   let p3:=nn (fun hu=>k81 p2 a0 hu)
   let p4:=fun hu=>k338 p3 hu
   let p5:=nn (fun hu=>k842 hu p4 a0 a1 a2 a3 a4)
   let p6:=fun hu=>k7 p5 hu
   let p7:=fun hu=>k247 p5 hu
   let p8:=fun hu=>k432 hu a5 p7
   let p9:=fun hu=>k349 p5 hu
   let p10:=nn (fun hu=>k108 hu p9 p4)
   let p11:=fun hu=>k168 hu p10
   let p12:=fun hu=>k761 p6 p8 p7 hu p11
   let p13:=fun hu=>k268 a3 hu
   let p14:=nn (fun hu=>k32 p12 p13 hu)
   let p15:=fun hu=>k541 a3 hu
   let p16:=nn (fun hu=>k95 p11 hu p15)
   let p17:=fun hu=>k790 p4 p14 p16 hu
   let p18:=fun hu=>k129 p14 hu
   k77 a2 p17 p18
  have k844:c 28 = 0 → c 35 ≠ 0 → c 0 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k260 hu a0
   let p1:=fun hu=>k740 hu
   let p2:=nn (fun hu=>k32 p0 p1 hu)
   let p3:=fun hu=>k129 p2 hu
   let p4:=nn (fun hu=>k77 a1 hu p3)
   let p5:=fun hu=>k125 hu p4
   let p6:=nn (fun hu=>k2 hu p5 a2)
   let p7:=fun hu=>k186 p6 hu
   let p8:=fun hu=>k309 hu a0
   let p9:=fun hu=>k163 hu p4
   let p10:=nn (fun hu=>k8 p8 p9 hu)
   let p11:=fun hu=>k317 p10 hu
   k91 p7 a3 p11
  have k845:c 35 = 1 → c 40 = 1 → c 48 ≠ 2 → c 0 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a3)
   let p2:=fun hu=>k163 hu a0
   let p3:=nn (fun hu=>k648 a1 a2 hu p2)
   k186 p1 p3
  have k846:c 46 ≠ 2 → c 35 ≠ 0 → c 4 = 1 → c 0 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k841 hu a4
   let p1:=fun hu=>k782 hu a4 p0
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=nn (fun hu=>k843 hu a0 a1 a2 a3 a4)
   let p4:=fun hu=>k201 hu p3
   let p5:=fun hu=>k337 p3 hu
   let p6:=fun hu=>k819 hu a4
   let p7:=fun hu=>k844 hu a1 a3 p6
   let p8:=fun hu=>k653 hu p2 a0 p7
   let p9:=nn (fun hu=>k108 hu p5 p8)
   let p10:=fun hu=>k168 hu p9
   let p11:=fun hu=>k541 a2 hu
   let p12:=nn (fun hu=>k95 p10 hu p11)
   let p13:=fun hu=>k845 hu p12 p8 a3
   let p14:=nn (fun hu=>k77 a1 p13 hu)
   let p15:=fun hu=>k210 a2 hu
   let p16:=nn (fun hu=>k103 hu p15 a0)
   let p17:=fun hu=>k194 hu p16
   let p18:=fun hu=>k129 hu p14
   k744 p2 p4 p14 p17 p18 a0 a4
  have k847:c 48 ≠ 2 → c 35 = 2 → c 48 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k108 hu a2 a0)
   let p1:=fun hu=>k130 hu p0
   let p2:=fun hu=>k740 hu
   let p3:=nn (fun hu=>k489 a1 p1 hu p2 a0)
   let p4:=fun hu=>k7 p3 hu
   let p5:=fun hu=>k247 p3 hu
   let p6:=fun hu=>k432 hu a3 p5
   let p7:=fun hu=>k129 hu a1
   let p8:=nn (fun hu=>k32 hu p2 p7)
   let p9:=fun hu=>k168 hu p0
   k761 p4 p6 p5 p8 p9
  have k848:c 35 = 2 → c 48 ≠ 1 → c 29 ≠ 2 → c 28 ≠ 0 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k740 hu
   let p1:=fun hu=>k129 hu a0
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k141 p2 hu
   let p4:=nn (fun hu=>k64 p3 hu a2)
   let p5:=fun hu=>k841 hu a4
   let p6:=fun hu=>k782 hu a4 p5
   let p7:=nn (fun hu=>k74 hu p5 p6)
   let p8:=fun hu=>k333 hu p7
   let p9:=nn (fun hu=>k847 hu a0 a1 a4)
   let p10:=fun hu=>k350 hu p9
   let p11:=nn (fun hu=>k6 p8 hu p10)
   let p12:=fun hu=>k247 p11 hu
   let p13:=fun hu=>k432 hu a4 p12
   k743 p4 p12 p13 p10 a3
  have k849:c 4 = 1 → c 8 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=fun hu=>k298 a0 hu
   let p2:=fun hu=>k266 hu a1
   let p3:=nn (fun hu=>k18 hu p1 p2)
   let p4:=fun hu=>k274 p3 hu
   let p5:=fun hu=>k841 hu a2
   let p6:=fun hu=>k782 hu a2 p5
   let p7:=nn (fun hu=>k74 hu p5 p6)
   let p8:=fun hu=>k165 p7 hu
   let p9:=fun hu=>k245 hu a1
   let p10:=nn (fun hu=>k846 hu p4 a0 p9 a2)
   let p11:=fun hu=>k282 hu p10
   let p12:=nn (fun hu=>k81 p8 hu p11)
   let p13:=fun hu=>k337 p12 hu
   let p14:=fun hu=>k196 hu p10
   let p15:=fun hu=>k819 hu a2
   let p16:=fun hu=>k844 hu p4 p9 p15
   let p17:=fun hu=>k848 hu p13 p14 p16 a2
   let p18:=nn (fun hu=>k77 p4 hu p17)
   let p19:=fun hu=>k163 hu p18
   let p20:=fun hu=>k125 hu p18
   let p21:=nn (fun hu=>k2 hu p20 p9)
   let p22:=fun hu=>k186 p21 hu
   let p23:=nn (fun hu=>k91 p22 p15 hu)
   let p24:=fun hu=>k317 hu p23
   let p25:=nn (fun hu=>k8 hu p19 p24)
   let p26:=fun hu=>k130 p25 hu
   let p27:=nn (fun hu=>k108 p26 p13 hu)
   let p28:=fun hu=>k333 hu p7
   let p29:=nn (fun hu=>k783 p27 hu p19 p28)
   let p30:=fun hu=>k262 hu p29
   let p31:=nn (fun hu=>k32 hu p0 p30)
   let p32:=fun hu=>k350 hu p27
   let p33:=nn (fun hu=>k6 p28 hu p32)
   let p34:=fun hu=>k247 p33 hu
   let p35:=fun hu=>k432 hu a2 p34
   let p36:=fun hu=>k743 hu p34 p35 p32 p16
   let p37:=nn (fun hu=>k64 hu p36 p14)
   k141 p31 p37
  have k850:c 48 = 2 → c 8 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k841 hu a2
   let p1:=fun hu=>k782 hu a2 p0
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k225 p2 hu
   let p4:=fun hu=>k338 hu a0
   let p5:=fun hu=>k390 hu p0 p3 p4
   let p6:=fun hu=>k27 hu a1
   let p7:=fun hu=>k28 hu a1
   let p8:=fun hu=>k849 hu a1 a2
   let p9:=nn (fun hu=>k750 p6 p7 a2 p4 p5 p8 hu p0)
   let p10:=fun hu=>k208 p9 hu
   let p11:=nn (fun hu=>k103 hu p5 p10)
   let p12:=fun hu=>k209 hu p11
   let p13:=nn (fun hu=>k11 p12 p8 hu)
   let p14:=nn (fun hu=>k653 a0 p2 p10 hu)
   let p15:=fun hu=>k245 hu a1
   let p16:=fun hu=>k819 hu a2
   let p17:=nn (fun hu=>k844 p14 hu p15 p16)
   let p18:=fun hu=>k127 hu p17
   let p19:=fun hu=>k740 hu
   let p20:=nn (fun hu=>k32 p18 p19 hu)
   k269 p13 p20
  have k851:c 46 = 1 → c 35 = 0 → c 46 ≠ 0 → c 29 ≠ 2 → c 8 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k841 hu a5
   let p1:=fun hu=>k782 hu a5 p0
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k225 p2 hu
   let p4:=nn (fun hu=>k390 a0 p0 p3 hu)
   let p5:=nn (fun hu=>k796 p4 hu a2 a3)
   let p6:=fun hu=>k281 hu a0
   let p7:=nn (fun hu=>k837 a1 a4 hu p6)
   let p8:=fun hu=>k349 p7 hu
   let p9:=fun hu=>k850 hu a4 a5
   let p10:=nn (fun hu=>k108 hu p8 p9)
   let p11:=fun hu=>k168 hu p10
   let p12:=fun hu=>k643 hu
   let p13:=nn (fun hu=>k95 p11 hu p12)
   k181 p5 p13
  have k852:c 12 = 2 → c 35 ≠ 2 → c 8 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k27 hu a2
   let p1:=fun hu=>k28 hu a2
   let p2:=fun hu=>k849 hu a2 a3
   let p3:=fun hu=>k269 hu a0
   let p4:=nn (fun hu=>k11 hu p2 p3)
   let p5:=fun hu=>k209 p4 hu
   let p6:=fun hu=>k297 p4 hu
   let p7:=fun hu=>k266 hu a2
   let p8:=nn (fun hu=>k18 p6 hu p7)
   let p9:=fun hu=>k275 p8 hu
   let p10:=nn (fun hu=>k77 hu p9 a1)
   let p11:=fun hu=>k143 a0 hu
   let p12:=fun hu=>k851 hu p10 p5 p11 a2 a3
   let p13:=nn (fun hu=>k103 p5 p12 hu)
   let p14:=fun hu=>k282 hu p13
   let p15:=fun hu=>k208 hu p13
   let p16:=fun hu=>k841 hu a3
   k750 p0 p1 a3 p14 p12 p2 p15 p16
  have k853:c 35 ≠ 2 → c 8 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k740 hu
   let p1:=fun hu=>k852 hu a0 a1 a2
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k127 p2 hu
   let p4:=fun hu=>k849 hu a1 a2
   let p5:=fun hu=>k665 hu p3 p4 p1
   k77 p3 p5 a0
  have k854:c 8 = 2 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k841 hu a1
   let p1:=fun hu=>k782 hu a1 p0
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k245 hu a0
   let p4:=nn (fun hu=>k853 hu a0 a1)
   let p5:=fun hu=>k79 hu p4
   let p6:=fun hu=>k850 hu a0 a1
   let p7:=nn (fun hu=>k847 p6 p4 hu a1)
   let p8:=fun hu=>k349 hu p7
   let p9:=fun hu=>k740 hu
   let p10:=fun hu=>k493 hu p3 p5 p8 p9 p6
   let p11:=fun hu=>k849 hu a0 a1
   let p12:=fun hu=>k129 hu p4
   let p13:=nn (fun hu=>k32 hu p9 p12)
   let p14:=fun hu=>k141 p13 hu
   let p15:=fun hu=>k446 hu p11 p12 p14
   let p16:=fun hu=>k131 hu p7
   k654 p2 p10 p15 p16 p9 p12
  have k855:c 46 ≠ 2 → c 35 = 2 → c 12 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k841 hu a3
   let p1:=fun hu=>k782 hu a3 p0
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k740 hu
   let p4:=nn (fun hu=>k32 hu p3 a2)
   let p5:=fun hu=>k79 hu a1
   let p6:=fun hu=>k666 p4 a0 p2 hu a1 p5
   let p7:=fun hu=>k126 hu a1
   let p8:=fun hu=>k819 hu a3
   let p9:=fun hu=>k844 hu p5 p7 p8
   let p10:=fun hu=>k653 hu p2 a0 p9
   let p11:=nn (fun hu=>k847 p10 a1 hu a3)
   let p12:=fun hu=>k131 hu p11
   k654 p2 p6 a0 p12 p3 a2
  have k856:c 35 = 2 → c 12 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k841 hu a2
   let p1:=fun hu=>k740 hu
   let p2:=nn (fun hu=>k32 hu p1 a1)
   let p3:=nn (fun hu=>k855 hu a0 a1 a2)
   let p4:=fun hu=>k105 hu p3
   let p5:=fun hu=>k775 p2 p4 a2 hu
   let p6:=nn (fun hu=>k74 hu p0 p5)
   let p7:=fun hu=>k165 p6 hu
   let p8:=fun hu=>k196 hu p3
   let p9:=fun hu=>k79 hu a0
   let p10:=fun hu=>k126 hu a0
   let p11:=fun hu=>k819 hu a2
   let p12:=fun hu=>k844 hu p9 p10 p11
   let p13:=nn (fun hu=>k848 a0 hu p8 p12 a2)
   let p14:=fun hu=>k337 hu p13
   let p15:=fun hu=>k282 hu p3
   k81 p7 p14 p15
  have k857:c 48 = 0 → c 37 ≠ 2 → c 12 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k740 hu
   let p1:=nn (fun hu=>k32 hu p0 a2)
   let p2:=fun hu=>k127 p1 hu
   let p3:=fun hu=>k110 a0 hu
   let p4:=fun hu=>k109 a0 hu
   let p5:=fun hu=>k847 p3 hu p4 a3
   let p6:=nn (fun hu=>k77 p2 hu p5)
   let p7:=fun hu=>k275 hu p6
   let p8:=fun hu=>k854 hu a3
   let p9:=fun hu=>k841 hu a3
   let p10:=fun hu=>k336 hu a0
   let p11:=fun hu=>k444 hu a1 p10 p9
   let p12:=fun hu=>k775 p1 p11 a3 hu
   let p13:=nn (fun hu=>k74 hu p9 p12)
   let p14:=fun hu=>k763 hu p7 p8 p13 a1
   let p15:=fun hu=>k168 hu a0
   let p16:=fun hu=>k643 hu
   let p17:=nn (fun hu=>k95 p15 hu p16)
   let p18:=fun hu=>k163 hu p6
   let p19:=nn (fun hu=>k648 p17 p3 hu p18)
   let p20:=fun hu=>k340 p19 hu
   let p21:=fun hu=>k819 hu a3
   let p22:=nn (fun hu=>k845 p6 p17 p3 hu)
   let p23:=fun hu=>k140 p22 hu
   let p24:=fun hu=>k664 hu p20 p21 p23
   let p25:=fun hu=>k766 p13 p9 a1 p18 p22 p8 p7 hu p14
   k14 p14 p24 p25
  have k858:c 46 = 2 → c 12 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k740 hu
   let p1:=nn (fun hu=>k32 hu p0 a1)
   let p2:=fun hu=>k141 p1 hu
   let p3:=fun hu=>k196 hu a0
   let p4:=nn (fun hu=>k64 p2 hu p3)
   let p5:=fun hu=>k841 hu a2
   let p6:=fun hu=>k105 hu a0
   let p7:=fun hu=>k775 p1 p6 a2 hu
   let p8:=nn (fun hu=>k74 hu p5 p7)
   let p9:=fun hu=>k333 hu p8
   let p10:=fun hu=>k208 hu a0
   let p11:=fun hu=>k857 hu p10 a1 a2
   let p12:=fun hu=>k165 p8 hu
   let p13:=fun hu=>k282 hu a0
   let p14:=nn (fun hu=>k81 p12 hu p13)
   let p15:=fun hu=>k337 p14 hu
   let p16:=nn (fun hu=>k108 p11 p15 hu)
   let p17:=fun hu=>k350 hu p16
   let p18:=nn (fun hu=>k6 p9 hu p17)
   let p19:=fun hu=>k247 p18 hu
   let p20:=fun hu=>k432 hu a2 p19
   let p21:=fun hu=>k260 p1 hu
   k743 p4 p19 p20 p17 p21
  have k859:c 12 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k740 hu
   let p1:=nn (fun hu=>k32 hu p0 a0)
   let p2:=fun hu=>k127 p1 hu
   let p3:=fun hu=>k856 hu a0 a1
   let p4:=nn (fun hu=>k77 p2 hu p3)
   let p5:=nn (fun hu=>k665 p4 p2 hu a0)
   let p6:=fun hu=>k172 p5 hu
   let p7:=fun hu=>k858 hu a0 a1
   let p8:=nn (fun hu=>k846 p7 p2 p5 hu a1)
   let p9:=fun hu=>k4 hu p8
   let p10:=fun hu=>k819 hu a1
   let p11:=nn (fun hu=>k825 p9 hu p4 p10)
   let p12:=nn (fun hu=>k857 p11 hu a0 a1)
   let p13:=fun hu=>k296 hu p12
   let p14:=nn (fun hu=>k54 hu p6 p13)
   let p15:=fun hu=>k841 hu a1
   let p16:=fun hu=>k782 hu a1 p15
   let p17:=nn (fun hu=>k74 hu p15 p16)
   let p18:=fun hu=>k163 hu p4
   let p19:=nn (fun hu=>k654 p17 hu p7 p18 p0 a0)
   let p20:=fun hu=>k125 hu p4
   let p21:=fun hu=>k854 hu a1
   let p22:=fun hu=>k275 hu p4
   let p23:=fun hu=>k787 hu p6 p12 p21 p22
   let p24:=fun hu=>k165 p17 hu
   let p25:=fun hu=>k224 hu p12
   let p26:=nn (fun hu=>k835 p19 p20 hu p23 p5 p24 p9 p3 p21 p25 a1)
   k270 p14 p26
  have k860:c 23 ≠ 1 → c 39 = 0 → c 35 = 0 → c 37 = 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k296 hu a3
   let p1:=nn (fun hu=>k54 hu a0 p0)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k854 hu a4
   let p4:=fun hu=>k171 hu p1
   let p5:=nn (fun hu=>k859 hu a4)
   let p6:=fun hu=>k269 hu p5
   let p7:=nn (fun hu=>k11 p4 hu p6)
   let p8:=fun hu=>k298 p7 hu
   let p9:=fun hu=>k787 hu a0 a3 p3 p8
   let p10:=fun hu=>k841 hu a4
   let p11:=fun hu=>k227 hu a3
   let p12:=nn (fun hu=>k74 hu p10 p11)
   let p13:=fun hu=>k165 p12 hu
   let p14:=fun hu=>k124 hu a2
   let p15:=fun hu=>k79 a2 hu
   let p16:=fun hu=>k224 hu a3
   let p17:=nn (fun hu=>k835 a1 hu p2 p9 p7 p13 p14 p15 p3 p16 a4)
   let p18:=fun hu=>k244 p17 hu
   let p19:=nn (fun hu=>k25 hu p18 p3)
   let p20:=fun hu=>k274 hu a2
   let p21:=nn (fun hu=>k18 p20 p8 hu)
   let p22:=fun hu=>k353 p21 hu
   let p23:=nn (fun hu=>k99 p2 hu p22)
   let p24:=fun hu=>k253 hu p23
   let p25:=fun hu=>k92 a1 hu
   k834 p19 p24 p9 p14 p25
  have k861:c 46 ≠ 0 → c 16 ≠ 1 → c 46 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k841 hu a3
   let p1:=fun hu=>k782 hu a3 p0
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=nn (fun hu=>k103 a0 hu a2)
   let p4:=fun hu=>k281 hu p3
   let p5:=nn (fun hu=>k859 hu a3)
   let p6:=fun hu=>k143 p5 hu
   let p7:=fun hu=>k796 hu a1 a0 p6
   let p8:=nn (fun hu=>k81 hu p4 p7)
   k165 p2 p8
  have k862:c 48 = 0 → c 37 = 2 → c 46 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k168 hu a0
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k95 p0 hu p1)
   let p3:=fun hu=>k181 hu p2
   let p4:=nn (fun hu=>k861 hu p3 a2 a3)
   let p5:=fun hu=>k209 hu p4
   let p6:=nn (fun hu=>k859 hu a3)
   let p7:=fun hu=>k269 hu p6
   let p8:=nn (fun hu=>k11 p5 hu p7)
   let p9:=fun hu=>k172 p8 hu
   let p10:=fun hu=>k296 hu a1
   let p11:=nn (fun hu=>k54 hu p9 p10)
   let p12:=fun hu=>k270 p11 hu
   let p13:=fun hu=>k110 a0 hu
   let p14:=fun hu=>k790 p13 p6 p2 hu
   let p15:=fun hu=>k109 a0 hu
   let p16:=fun hu=>k847 p13 hu p15 a3
   let p17:=nn (fun hu=>k77 hu p14 p16)
   let p18:=fun hu=>k274 hu p17
   let p19:=fun hu=>k298 p8 hu
   let p20:=nn (fun hu=>k18 p18 p19 hu)
   let p21:=fun hu=>k353 p20 hu
   let p22:=nn (fun hu=>k99 p12 hu p21)
   let p23:=fun hu=>k253 hu p22
   let p24:=fun hu=>k854 hu a3
   let p25:=fun hu=>k787 hu p9 a1 p24 p19
   let p26:=fun hu=>k124 hu p17
   let p27:=fun hu=>k819 hu a3
   let p28:=fun hu=>k834 hu p23 p25 p26 p27
   let p29:=fun hu=>k860 p9 hu p17 a1 a3
   let p30:=nn (fun hu=>k91 p29 p27 hu)
   let p31:=fun hu=>k188 hu p30
   let p32:=nn (fun hu=>k2 p26 hu p31)
   let p33:=fun hu=>k244 p32 hu
   k25 p28 p33 p24
  have k863:c 40 = 1 → c 37 = 2 → c 46 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k181 hu a0
   let p1:=nn (fun hu=>k861 hu p0 a2 a3)
   let p2:=fun hu=>k209 hu p1
   let p3:=nn (fun hu=>k859 hu a3)
   let p4:=fun hu=>k269 hu p3
   let p5:=nn (fun hu=>k11 p2 hu p4)
   let p6:=fun hu=>k172 p5 hu
   let p7:=fun hu=>k296 hu a1
   let p8:=nn (fun hu=>k54 hu p6 p7)
   let p9:=fun hu=>k270 p8 hu
   let p10:=fun hu=>k862 hu a1 a2 a3
   let p11:=fun hu=>k169 a0 hu
   let p12:=nn (fun hu=>k108 p10 p11 hu)
   let p13:=fun hu=>k262 p3 hu
   let p14:=fun hu=>k841 hu a3
   let p15:=fun hu=>k227 hu a1
   let p16:=nn (fun hu=>k74 hu p14 p15)
   let p17:=fun hu=>k333 hu p16
   let p18:=nn (fun hu=>k783 p12 p13 hu p17)
   let p19:=fun hu=>k163 p18 hu
   let p20:=fun hu=>k129 p3 hu
   let p21:=nn (fun hu=>k77 hu p19 p20)
   let p22:=fun hu=>k274 hu p21
   let p23:=fun hu=>k298 p5 hu
   let p24:=nn (fun hu=>k18 p22 p23 hu)
   let p25:=fun hu=>k353 p24 hu
   let p26:=nn (fun hu=>k99 p9 hu p25)
   let p27:=fun hu=>k253 hu p26
   let p28:=fun hu=>k854 hu a3
   let p29:=fun hu=>k787 hu p6 a1 p28 p23
   let p30:=fun hu=>k124 hu p21
   let p31:=fun hu=>k331 hu a0
   let p32:=fun hu=>k834 hu p27 p29 p30 p31
   let p33:=fun hu=>k860 p6 hu p21 a1 a3
   let p34:=nn (fun hu=>k91 p33 p31 hu)
   let p35:=fun hu=>k188 hu p34
   let p36:=nn (fun hu=>k2 p30 hu p35)
   let p37:=fun hu=>k244 p36 hu
   k25 p32 p37 p28
  have k864:c 4 = 1 → c 37 = 2 → c 46 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k863 hu a1 a2 a3
   let p1:=fun hu=>k541 a0 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k330 hu p2
   let p4:=fun hu=>k819 hu a3
   let p5:=nn (fun hu=>k91 p3 p4 hu)
   let p6:=fun hu=>k188 hu p5
   let p7:=nn (fun hu=>k846 a2 hu a0 p6 a3)
   let p8:=fun hu=>k124 hu p7
   let p9:=nn (fun hu=>k2 p8 hu p6)
   let p10:=fun hu=>k244 p9 hu
   let p11:=fun hu=>k854 hu a3
   let p12:=nn (fun hu=>k25 hu p10 p11)
   let p13:=fun hu=>k172 a0 hu
   let p14:=fun hu=>k296 hu a1
   let p15:=nn (fun hu=>k54 hu p13 p14)
   let p16:=fun hu=>k270 p15 hu
   let p17:=fun hu=>k274 hu p7
   let p18:=fun hu=>k298 a0 hu
   let p19:=nn (fun hu=>k18 p17 p18 hu)
   let p20:=fun hu=>k353 p19 hu
   let p21:=nn (fun hu=>k99 p16 hu p20)
   let p22:=fun hu=>k253 hu p21
   let p23:=fun hu=>k787 hu p13 a1 p11 p18
   k834 p12 p22 p23 p8 p4
  have k865:c 37 = 2 → c 46 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k863 hu a0 a1 a2
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k330 hu p2
   let p4:=fun hu=>k819 hu a2
   let p5:=nn (fun hu=>k91 p3 p4 hu)
   let p6:=fun hu=>k864 hu a0 a1 a2
   let p7:=nn (fun hu=>k859 hu a2)
   let p8:=fun hu=>k269 hu p7
   let p9:=nn (fun hu=>k11 hu p6 p8)
   let p10:=fun hu=>k297 p9 hu
   let p11:=fun hu=>k862 hu a0 a1 a2
   let p12:=fun hu=>k209 p9 hu
   let p13:=nn (fun hu=>k103 p12 hu a1)
   let p14:=fun hu=>k841 hu a2
   let p15:=fun hu=>k87 hu a0
   let p16:=nn (fun hu=>k390 p13 p14 p15 hu)
   let p17:=fun hu=>k338 p16 hu
   let p18:=nn (fun hu=>k108 p11 hu p17)
   let p19:=fun hu=>k349 hu p18
   let p20:=nn (fun hu=>k792 p2 hu p4 p7 p19)
   let p21:=fun hu=>k243 p20 hu
   let p22:=fun hu=>k854 hu a2
   let p23:=nn (fun hu=>k25 p21 hu p22)
   let p24:=fun hu=>k265 hu p23
   let p25:=nn (fun hu=>k18 p10 p24 hu)
   let p26:=fun hu=>k353 p25 hu
   let p27:=fun hu=>k124 p20 hu
   let p28:=fun hu=>k800 p5 p25 p26 hu p8 p27
   let p29:=fun hu=>k296 hu a0
   let p30:=nn (fun hu=>k598 p25 p29 hu p6)
   let p31:=fun hu=>k227 hu a0
   let p32:=nn (fun hu=>k74 hu p14 p31)
   let p33:=fun hu=>k696 p30 hu a1 p32 p6
   let p34:=fun hu=>k793 p22 p26 p9 hu p19 p29 p13
   k14 p28 p33 p34
  have k866:c 46 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k841 hu a1
   let p1:=fun hu=>k782 hu a1 p0
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k165 p2 hu
   let p4:=nn (fun hu=>k859 hu a1)
   let p5:=fun hu=>k143 p4 hu
   let p6:=fun hu=>k865 hu a0 a1
   let p7:=fun hu=>k444 hu p6 p3 p0
   let p8:=fun hu=>k495 hu p3 p5 p7
   let p9:=nn (fun hu=>k861 hu p8 a0 a1)
   let p10:=fun hu=>k209 hu p9
   let p11:=fun hu=>k269 hu p4
   let p12:=nn (fun hu=>k11 p10 hu p11)
   let p13:=fun hu=>k298 p12 hu
   let p14:=fun hu=>k854 hu a1
   let p15:=fun hu=>k763 hu p13 p14 p2 p6
   let p16:=fun hu=>k819 hu a1
   let p17:=fun hu=>k770 hu p4 p16 p7 a1 p6 p0 p15
   let p18:=nn (fun hu=>k846 a0 hu p12 p17 a1)
   let p19:=fun hu=>k124 hu p18
   let p20:=nn (fun hu=>k2 p19 hu p17)
   let p21:=fun hu=>k244 p20 hu
   let p22:=nn (fun hu=>k25 hu p21 p14)
   let p23:=fun hu=>k228 p22 hu
   let p24:=fun hu=>k772 hu p23 p19 p16
   let p25:=fun hu=>k274 hu p18
   let p26:=nn (fun hu=>k18 p25 p13 hu)
   let p27:=fun hu=>k353 p26 hu
   let p28:=fun hu=>k277 p22 hu
   let p29:=fun hu=>k771 hu p27 p28 a1 p6 p0 p15
   k14 p15 p24 p29
  have k867:c 35 = 0 → c 6 ≠ 1 → c 38 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k841 hu a2
   let p1:=fun hu=>k782 hu a2 p0
   let p2:=nn (fun hu=>k74 hu p0 p1)
   let p3:=fun hu=>k274 hu a0
   let p4:=nn (fun hu=>k18 p3 a1 hu)
   let p5:=fun hu=>k353 p4 hu
   let p6:=nn (fun hu=>k866 hu a2)
   let p7:=fun hu=>k208 hu p6
   let p8:=fun hu=>k562 p2 p5 p7 hu
   let p9:=fun hu=>k124 hu a0
   let p10:=nn (fun hu=>k859 hu a2)
   let p11:=fun hu=>k819 hu a2
   let p12:=fun hu=>k105 hu p6
   let p13:=fun hu=>k770 hu p10 p11 p12 a2 p7 p0 p8
   let p14:=nn (fun hu=>k2 p9 hu p13)
   let p15:=fun hu=>k244 p14 hu
   let p16:=fun hu=>k282 hu p6
   let p17:=nn (fun hu=>k760 hu p15 p3 p16 p12 p0 p7 a2)
   let p18:=nn (fun hu=>k834 p17 hu p8 p9 p11)
   let p19:=fun hu=>k220 hu p18
   let p20:=fun hu=>k70 hu p18
   let p21:=fun hu=>k771 hu p5 p20 a2 p7 p0 p8
   k14 p8 p19 p21
  have k868:c 35 = 1 → c 38 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k859 hu a1)
   let p1:=fun hu=>k262 p0 hu
   let p2:=fun hu=>k163 hu a0
   let p3:=fun hu=>k841 hu a1
   let p4:=fun hu=>k782 hu a1 p3
   let p5:=nn (fun hu=>k74 hu p3 p4)
   let p6:=fun hu=>k333 hu p5
   let p7:=fun hu=>k783 hu p1 p2 p6
   let p8:=fun hu=>k790 p7 p0 hu a0
   let p9:=fun hu=>k643 hu
   let p10:=nn (fun hu=>k95 hu p8 p9)
   let p11:=fun hu=>k168 p10 hu
   let p12:=fun hu=>k165 p5 hu
   let p13:=nn (fun hu=>k866 hu a1)
   let p14:=fun hu=>k282 hu p13
   let p15:=nn (fun hu=>k81 p12 hu p14)
   let p16:=fun hu=>k337 p15 hu
   k108 p11 p16 p7
  have k869:c 38 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k868 hu a0
   let p1:=nn (fun hu=>k859 hu a0)
   let p2:=fun hu=>k129 p1 hu
   let p3:=nn (fun hu=>k77 hu p0 p2)
   let p4:=nn (fun hu=>k867 p3 hu a0)
   let p5:=fun hu=>k265 p4 hu
   let p6:=nn (fun hu=>k866 hu a0)
   let p7:=fun hu=>k282 hu p6
   let p8:=fun hu=>k105 hu p6
   let p9:=fun hu=>k298 hu p4
   let p10:=fun hu=>k208 hu p6
   let p11:=fun hu=>k841 hu a0
   let p12:=nn (fun hu=>k750 hu p5 a0 p7 p8 p9 p10 p11)
   let p13:=nn (fun hu=>k756 hu p12 a0 p7 p8 p9 p10 p11)
   let p14:=fun hu=>k314 p13 hu
   let p15:=fun hu=>k274 hu p3
   let p16:=fun hu=>k211 hu p6
   let p17:=nn (fun hu=>k11 hu p9 p16)
   let p18:=fun hu=>k171 p17 hu
   let p19:=fun hu=>k34 hu p1
   let p20:=fun hu=>k551 hu p14 p6 p15 p18 p19 a0 p11
   let p21:=fun hu=>k277 p12 hu
   let p22:=fun hu=>k16 hu p13
   k771 p13 p20 p21 a0 p10 p11 p22
  have k870:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k90 hu a0
   k869 p0
  have k871:c 33 = 0 → False :=fun a0=>
   let p0:=fun hu=>k197 a0 hu
   k869 p0
  have k872:c 15 = 0 → False :=fun a0=>
   let p0:=fun hu=>k234 a0 hu
   k869 p0
  have k873:c 14 = 0 → False :=fun a0=>
   let p0:=fun hu=>k249 a0 hu
   k869 p0
  have k874:c 21 = 1 → False :=fun a0=>
   let p0:=fun hu=>k51 hu a0
   let p1:=fun hu=>k160 hu a0
   let p2:=fun hu=>k420 hu p0 p1
   k869 p2
  have k875:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k301 hu a0
   let p1:=nn (fun hu=>k571 hu p0)
   k872 p1
  have k876:c 37 ≠ 2 → c 39 = 1 → c 8 ≠ 2 → c 35 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k331 a1 hu
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k95 hu p0 p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k341 a1 hu
   let p5:=fun hu=>k383 hu p3 p4
   let p6:=fun hu=>k501 hu p5 a2 a1
   let p7:=fun hu=>k124 hu a3
   let p8:=fun hu=>k187 hu a1
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k870 hu
   let p12:=fun hu=>k78 a3 hu
   let p13:=fun hu=>k871 hu
   let p14:=fun hu=>k586 hu p10 p11 p7 p12 p13 a0
   let p15:=nn (fun hu=>k14 p6 p14 hu)
   let p16:=fun hu=>k274 hu a3
   let p17:=fun hu=>k695 hu p6 a2 p10 p5 p4 p16 p7 p12
   k580 p15 a1 p11 p17 a2 p13 a0 p5
  have k877:c 48 = 1 → c 40 = 0 → c 35 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k274 hu a2
   let p1:=fun hu=>k337 hu a0
   let p2:=fun hu=>k124 hu a2
   let p3:=fun hu=>k127 hu a2
   let p4:=fun hu=>k734 p2 hu
   let p5:=nn (fun hu=>k32 p3 p4 hu)
   let p6:=fun hu=>k349 hu a0
   let p7:=nn (fun hu=>k792 a1 p2 hu p5 p6)
   let p8:=fun hu=>k837 a2 hu p6 p1
   let p9:=nn (fun hu=>k876 hu p7 p8 a2)
   let p10:=fun hu=>k208 p9 hu
   let p11:=fun hu=>k131 hu a0
   let p12:=fun hu=>k817 hu p1 p10 a1 p11
   let p13:=fun hu=>k224 hu p9
   let p14:=fun hu=>k870 hu
   let p15:=fun hu=>k871 hu
   k818 p0 p12 p13 p6 p14 p1 p15 p8 p7
  have k878:c 40 = 0 → c 35 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k869 hu)
   let p1:=fun hu=>k168 a0 hu
   let p2:=fun hu=>k877 hu a0 a1
   let p3:=nn (fun hu=>k108 p1 p2 hu)
   let p4:=fun hu=>k127 hu a1
   let p5:=fun hu=>k124 hu a1
   let p6:=fun hu=>k734 p5 hu
   let p7:=nn (fun hu=>k32 p4 p6 hu)
   let p8:=fun hu=>k78 a1 hu
   let p9:=nn (fun hu=>k795 p3 p7 p8 hu)
   let p10:=fun hu=>k247 p9 hu
   let p11:=fun hu=>k132 hu p3
   let p12:=nn (fun hu=>k415 p7 p8 hu p11)
   let p13:=fun hu=>k212 p12 hu
   let p14:=nn (fun hu=>k707 p0 hu p10 p13)
   let p15:=fun hu=>k180 hu a0
   let p16:=fun hu=>k96 a0 hu
   let p17:=nn (fun hu=>k388 p14 hu p15 p16)
   let p18:=fun hu=>k874 hu
   let p19:=fun hu=>k47 hu p14
   k439 p17 p18 p19
  have k879:c 1 = 1 → c 35 = 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k869 hu)
   let p1:=fun hu=>k247 a0 hu
   let p2:=fun hu=>k289 a0 hu
   let p3:=fun hu=>k127 hu a1
   let p4:=fun hu=>k334 a0 hu
   let p5:=fun hu=>k124 hu a1
   let p6:=fun hu=>k731 p4 p5 hu
   let p7:=nn (fun hu=>k32 p3 p6 hu)
   let p8:=fun hu=>k262 p7 hu
   let p9:=nn (fun hu=>k62 hu p2 p8)
   let p10:=fun hu=>k212 p9 hu
   let p11:=nn (fun hu=>k707 p0 hu p1 p10)
   let p12:=fun hu=>k878 hu a1
   let p13:=fun hu=>k643 hu
   let p14:=nn (fun hu=>k95 p12 hu p13)
   let p15:=fun hu=>k119 hu p14
   let p16:=nn (fun hu=>k388 p11 p15 hu p13)
   let p17:=fun hu=>k873 hu
   let p18:=nn (fun hu=>k37 p17 p1 hu)
   let p19:=fun hu=>k185 p18 hu
   let p20:=nn (fun hu=>k102 p10 hu p19)
   let p21:=fun hu=>k286 hu p20
   let p22:=fun hu=>k143 p7 hu
   let p23:=nn (fun hu=>k64 hu p21 p22)
   k240 p16 p23
  have k880:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k878 hu a0
   let p1:=fun hu=>k643 hu
   let p2:=nn (fun hu=>k95 p0 hu p1)
   let p3:=fun hu=>k331 hu p2
   let p4:=fun hu=>k124 hu a0
   let p5:=fun hu=>k169 p2 hu
   let p6:=fun hu=>k127 hu a0
   let p7:=fun hu=>k734 p4 hu
   let p8:=nn (fun hu=>k32 p6 p7 hu)
   let p9:=fun hu=>k78 a0 hu
   let p10:=fun hu=>k879 hu a0
   let p11:=fun hu=>k795 hu p8 p9 p10
   let p12:=nn (fun hu=>k108 hu p5 p11)
   let p13:=fun hu=>k336 hu p12
   let p14:=fun hu=>k871 hu
   let p15:=fun hu=>k348 hu p12
   let p16:=nn (fun hu=>k6 p15 p10 hu)
   let p17:=fun hu=>k335 p16 hu
   let p18:=nn (fun hu=>k74 p14 hu p17)
   let p19:=fun hu=>k166 p18 hu
   let p20:=nn (fun hu=>k81 p13 p19 hu)
   let p21:=fun hu=>k181 hu p2
   let p22:=fun hu=>k143 p8 hu
   let p23:=nn (fun hu=>k796 p20 p21 hu p22)
   let p24:=fun hu=>k209 hu p23
   let p25:=fun hu=>k269 hu p8
   let p26:=nn (fun hu=>k11 p24 hu p25)
   let p27:=fun hu=>k172 p26 hu
   let p28:=fun hu=>k104 p23 hu
   let p29:=nn (fun hu=>k480 p20 p14 hu p28)
   let p30:=fun hu=>k296 hu p29
   let p31:=nn (fun hu=>k54 hu p27 p30)
   let p32:=fun hu=>k270 p31 hu
   let p33:=fun hu=>k274 hu a0
   let p34:=fun hu=>k298 p26 hu
   let p35:=nn (fun hu=>k18 p33 p34 hu)
   let p36:=fun hu=>k353 p35 hu
   let p37:=nn (fun hu=>k99 p32 hu p36)
   let p38:=fun hu=>k253 hu p37
   let p39:=fun hu=>k837 a0 hu p10 p19
   let p40:=fun hu=>k787 hu p27 p29 p39 p34
   let p41:=fun hu=>k834 hu p38 p40 p4 p3
   let p42:=nn (fun hu=>k25 p41 hu p39)
   let p43:=fun hu=>k244 hu p42
   let p44:=nn (fun hu=>k2 p4 p43 hu)
   let p45:=fun hu=>k140 p44 hu
   let p46:=fun hu=>k188 p44 hu
   let p47:=fun hu=>k529 p29 hu p35 p27 p46
   let p48:=nn (fun hu=>k690 p3 hu p45 p4 p47)
   let p49:=fun hu=>k145 hu p48
   let p50:=nn (fun hu=>k59 hu p49 p45)
   let p51:=fun hu=>k375 hu p4 p3 p45
   let p52:=fun hu=>k664 hu p51 p3 p45
   let p53:=nn (fun hu=>k14 p40 p52 hu)
   let p54:=nn (fun hu=>k457 p53 p41 hu p45 p43)
   k306 p50 p54
  have k881:c 8 ≠ 2 → c 37 ≠ 2 → c 28 = 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k880 hu
   let p1:=fun hu=>k260 hu a2
   let p2:=fun hu=>k740 hu
   let p3:=nn (fun hu=>k32 p1 p2 hu)
   let p4:=fun hu=>k129 p3 hu
   let p5:=nn (fun hu=>k77 p0 hu p4)
   let p6:=fun hu=>k125 hu p5
   let p7:=fun hu=>k288 hu a2
   let p8:=nn (fun hu=>k6 p7 a3 hu)
   let p9:=fun hu=>k350 p8 hu
   let p10:=fun hu=>k790 p9 p3 hu p5
   let p11:=fun hu=>k643 hu
   let p12:=nn (fun hu=>k95 hu p10 p11)
   let p13:=fun hu=>k118 hu p12
   let p14:=fun hu=>k330 hu p12
   let p15:=fun hu=>k309 hu a2
   let p16:=fun hu=>k821 hu p9 p0 a3
   let p17:=nn (fun hu=>k8 p15 p16 hu)
   let p18:=fun hu=>k317 p17 hu
   let p19:=nn (fun hu=>k91 p14 hu p18)
   let p20:=fun hu=>k341 p19 hu
   let p21:=fun hu=>k383 hu p13 p20
   let p22:=fun hu=>k501 hu p21 a0 p19
   let p23:=fun hu=>k875 hu
   let p24:=fun hu=>k871 hu
   let p25:=fun hu=>k335 p8 hu
   let p26:=nn (fun hu=>k74 p24 hu p25)
   let p27:=fun hu=>k226 p26 hu
   let p28:=nn (fun hu=>k85 hu p27 a1)
   let p29:=fun hu=>k294 hu p28
   let p30:=fun hu=>k166 p26 hu
   let p31:=fun hu=>k269 hu p3
   let p32:=nn (fun hu=>k807 p22 p29 hu a3 p30 p24 p31 a1 p19)
   let p33:=fun hu=>k137 p32 hu
   let p34:=nn (fun hu=>k68 hu p23 p33)
   let p35:=fun hu=>k147 p34 hu
   let p36:=fun hu=>k517 hu p35 p23
   let p37:=nn (fun hu=>k14 p22 p36 hu)
   let p38:=fun hu=>k870 hu
   let p39:=nn (fun hu=>k580 p37 p19 p38 hu a0 p24 a1 p21)
   let p40:=fun hu=>k100 hu p39
   let p41:=nn (fun hu=>k798 p3 hu p39 p37 a3)
   let p42:=fun hu=>k297 hu p41
   let p43:=fun hu=>k264 p41 hu
   let p44:=nn (fun hu=>k820 hu p6 p40 p42 p0 p43 p26)
   let p45:=fun hu=>k272 hu p39
   let p46:=nn (fun hu=>k54 p29 hu p45)
   k172 p44 p46
  have k882:c 37 ≠ 2 → c 28 = 0 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k880 hu
   let p1:=fun hu=>k260 hu a1
   let p2:=fun hu=>k740 hu
   let p3:=nn (fun hu=>k32 p1 p2 hu)
   let p4:=fun hu=>k129 p3 hu
   let p5:=nn (fun hu=>k77 p0 hu p4)
   let p6:=fun hu=>k275 hu p5
   let p7:=nn (fun hu=>k881 hu a0 a1 a2)
   let p8:=fun hu=>k266 hu p7
   let p9:=nn (fun hu=>k18 hu p6 p8)
   let p10:=fun hu=>k351 p9 hu
   let p11:=fun hu=>k871 hu
   let p12:=fun hu=>k288 hu a1
   let p13:=nn (fun hu=>k6 p12 a2 hu)
   let p14:=fun hu=>k335 p13 hu
   let p15:=nn (fun hu=>k74 p11 hu p14)
   let p16:=fun hu=>k226 p15 hu
   let p17:=nn (fun hu=>k85 hu p16 a0)
   let p18:=fun hu=>k294 hu p17
   let p19:=fun hu=>k125 hu p5
   let p20:=fun hu=>k297 hu p9
   let p21:=fun hu=>k27 hu p7
   let p22:=nn (fun hu=>k820 hu p19 p10 p20 p0 p21 p15)
   let p23:=fun hu=>k172 p22 hu
   let p24:=nn (fun hu=>k54 p18 p23 hu)
   let p25:=fun hu=>k272 p24 hu
   let p26:=nn (fun hu=>k99 p10 hu p25)
   let p27:=fun hu=>k253 hu p26
   let p28:=fun hu=>k279 p7 hu
   let p29:=nn (fun hu=>k69 hu p27 p28)
   let p30:=fun hu=>k219 hu p29
   let p31:=fun hu=>k870 hu
   let p32:=nn (fun hu=>k498 hu a0 p11 p10 p28 p31 p23)
   let p33:=fun hu=>k291 p32 hu
   let p34:=fun hu=>k875 hu
   let p35:=fun hu=>k517 hu p33 p34
   let p36:=fun hu=>k302 p32 hu
   let p37:=fun hu=>k346 hu p26
   let p38:=nn (fun hu=>k57 p36 p37 hu)
   let p39:=fun hu=>k191 hu p38
   k14 p30 p35 p39
  have k883:c 28 = 0 → c 1 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k260 hu a0
   let p1:=fun hu=>k740 hu
   let p2:=nn (fun hu=>k32 p0 p1 hu)
   let p3:=fun hu=>k871 hu
   let p4:=nn (fun hu=>k882 hu a0 a1)
   let p5:=fun hu=>k227 hu p4
   let p6:=nn (fun hu=>k74 p3 hu p5)
   let p7:=fun hu=>k166 p6 hu
   let p8:=fun hu=>k208 p4 hu
   let p9:=fun hu=>k288 hu a0
   let p10:=nn (fun hu=>k6 p9 a1 hu)
   let p11:=fun hu=>k350 p10 hu
   let p12:=fun hu=>k880 hu
   let p13:=fun hu=>k129 p2 hu
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k790 p11 p2 hu p14
   let p16:=fun hu=>k643 hu
   let p17:=nn (fun hu=>k95 hu p15 p16)
   let p18:=fun hu=>k180 hu p17
   let p19:=nn (fun hu=>k810 p2 hu p7 p8 p18)
   let p20:=fun hu=>k297 p19 hu
   let p21:=fun hu=>k821 hu p11 p12 a1
   let p22:=fun hu=>k817 hu p7 p8 p17 p21
   let p23:=fun hu=>k224 hu p4
   let p24:=fun hu=>k870 hu
   let p25:=fun hu=>k811 p6 hu p8 p17 p21
   let p26:=nn (fun hu=>k833 p12 p25 p23 p6 hu)
   k818 p20 p22 p23 a1 p24 p7 p3 p25 p26
  have k884:c 8 ≠ 2 → c 37 = 2 → c 12 = 2 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k871 hu
   let p1:=fun hu=>k227 hu a1
   let p2:=nn (fun hu=>k74 p0 hu p1)
   let p3:=fun hu=>k166 p2 hu
   let p4:=fun hu=>k208 a1 hu
   let p5:=fun hu=>k880 hu
   let p6:=fun hu=>k224 hu a1
   let p7:=nn (fun hu=>k833 p5 a0 p6 p2 hu)
   let p8:=fun hu=>k331 p7 hu
   let p9:=fun hu=>k642 a2 hu
   let p10:=nn (fun hu=>k95 hu p8 p9)
   let p11:=fun hu=>k180 hu p10
   let p12:=nn (fun hu=>k810 a2 hu p3 p4 p11)
   let p13:=fun hu=>k129 a2 hu
   let p14:=nn (fun hu=>k77 p5 hu p13)
   let p15:=fun hu=>k163 hu p14
   let p16:=fun hu=>k817 hu p3 p4 p10 p15
   let p17:=fun hu=>k870 hu
   let p18:=nn (fun hu=>k818 hu p16 p6 a3 p17 p3 p0 a0 p7)
   k297 p12 p18
  have k885:c 37 = 2 → c 12 = 2 → c 1 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=fun hu=>k880 hu
   let p2:=fun hu=>k129 a1 hu
   let p3:=nn (fun hu=>k77 p1 hu p2)
   let p4:=fun hu=>k125 hu p3
   let p5:=fun hu=>k275 hu p3
   let p6:=nn (fun hu=>k884 hu a0 a1 a2)
   let p7:=fun hu=>k266 hu p6
   let p8:=nn (fun hu=>k18 hu p5 p7)
   let p9:=fun hu=>k351 p8 hu
   let p10:=fun hu=>k297 hu p8
   let p11:=fun hu=>k27 hu p6
   let p12:=fun hu=>k871 hu
   let p13:=fun hu=>k227 hu a0
   let p14:=nn (fun hu=>k74 p12 hu p13)
   let p15:=nn (fun hu=>k820 hu p4 p9 p10 p1 p11 p14)
   let p16:=fun hu=>k163 hu p3
   let p17:=fun hu=>k811 p14 p6 p0 hu p16
   let p18:=fun hu=>k642 a1 hu
   let p19:=nn (fun hu=>k95 p17 hu p18)
   let p20:=fun hu=>k331 hu p19
   k822 p0 p15 p4 p1 p14 p20
  have k886:c 23 ≠ 1 → c 43 ≠ 0 → c 37 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k871 hu
   let p1:=fun hu=>k870 hu
   let p2:=nn (fun hu=>k498 hu a2 p0 a1 a3 p1 a0)
   let p3:=fun hu=>k302 p2 hu
   let p4:=fun hu=>k23 p2 hu
   let p5:=fun hu=>k387 hu a0 p3 p4
   let p6:=nn (fun hu=>k99 a1 hu p5)
   let p7:=fun hu=>k253 hu p6
   let p8:=nn (fun hu=>k69 hu p7 a3)
   let p9:=fun hu=>k219 hu p8
   let p10:=fun hu=>k291 p2 hu
   let p11:=fun hu=>k875 hu
   let p12:=fun hu=>k517 hu p10 p11
   let p13:=fun hu=>k346 hu p6
   let p14:=nn (fun hu=>k57 p3 p13 hu)
   let p15:=fun hu=>k191 hu p14
   k14 p9 p12 p15
  have k887:c 8 = 2 → c 37 ≠ 2 → c 6 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k266 hu a0
   let p1:=nn (fun hu=>k18 hu a2 p0)
   let p2:=fun hu=>k297 hu p1
   let p3:=nn (fun hu=>k11 p2 hu a3)
   let p4:=fun hu=>k351 p1 hu
   let p5:=fun hu=>k279 a0 hu
   let p6:=nn (fun hu=>k886 hu p4 a1 p5)
   k172 p3 p6
  have k888:c 39 ≠ 1 → c 39 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k91 hu a0 a1)
   let p1:=fun hu=>k186 hu p0
   let p2:=fun hu=>k880 hu
   let p3:=fun hu=>k129 a2 hu
   let p4:=nn (fun hu=>k77 p2 hu p3)
   let p5:=nn (fun hu=>k825 p1 hu p4 a0)
   let p6:=fun hu=>k330 p0 hu
   let p7:=fun hu=>k642 a2 hu
   let p8:=nn (fun hu=>k95 p6 hu p7)
   let p9:=nn (fun hu=>k790 hu a2 p8 p4)
   k110 p5 p9
  have k889:c 39 = 1 → c 5 = 0 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k501 a1 hu a2 a0)
   let p1:=fun hu=>k331 a0 hu
   let p2:=fun hu=>k643 hu
   let p3:=nn (fun hu=>k95 hu p1 p2)
   let p4:=fun hu=>k118 hu p3
   let p5:=fun hu=>k341 a0 hu
   k383 p0 p4 p5
  have k890:c 31 = 2 → c 37 ≠ 2 → c 12 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k880 hu
   let p1:=fun hu=>k129 a2 hu
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k871 hu
   let p4:=fun hu=>k254 a0 hu
   let p5:=fun hu=>k802 p3 p4 hu a1
   let p6:=fun hu=>k221 hu a0
   let p7:=nn (fun hu=>k14 hu p5 p6)
   let p8:=fun hu=>k279 hu a0
   let p9:=fun hu=>k889 hu p7 p8
   let p10:=nn (fun hu=>k888 p9 hu a2)
   let p11:=fun hu=>k317 hu p10
   let p12:=nn (fun hu=>k405 p2 hu p9 p11)
   let p13:=fun hu=>k243 p12 hu
   let p14:=nn (fun hu=>k25 p13 hu p8)
   let p15:=fun hu=>k320 p7 hu
   let p16:=fun hu=>k269 hu a2
   let p17:=fun hu=>k125 hu p2
   let p18:=nn (fun hu=>k823 p10 hu p7 p4 p16 p17 p0)
   let p19:=fun hu=>k326 hu p18
   let p20:=nn (fun hu=>k48 p15 hu p19)
   k229 p14 p20
  have k891:c 43 ≠ 0 → c 31 ≠ 2 → c 37 ≠ 2 → c 6 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k886 hu a0 a2 a1)
   let p1:=fun hu=>k172 hu p0
   let p2:=nn (fun hu=>k11 hu p1 a4)
   let p3:=fun hu=>k56 p0 hu
   let p4:=fun hu=>k598 hu p3 a0 p1
   let p5:=nn (fun hu=>k18 hu a3 p4)
   k297 p2 p5
  have k892:c 12 = 2 → c 1 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k885 hu a0 a1
   let p1:=fun hu=>k890 hu p0 a0
   let p2:=fun hu=>k880 hu
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k77 p2 hu p3)
   let p5:=fun hu=>k275 hu p4
   let p6:=fun hu=>k269 hu a0
   let p7:=nn (fun hu=>k891 hu p1 p0 p5 p6)
   let p8:=fun hu=>k252 hu p7
   let p9:=nn (fun hu=>k69 p8 hu p1)
   let p10:=fun hu=>k278 hu p9
   let p11:=fun hu=>k887 hu p0 p5 p6
   let p12:=nn (fun hu=>k25 hu p10 p11)
   let p13:=fun hu=>k243 hu p12
   let p14:=fun hu=>k125 hu p4
   let p15:=nn (fun hu=>k2 p13 p14 hu)
   let p16:=fun hu=>k188 p15 hu
   let p17:=nn (fun hu=>k888 hu p16 a0)
   let p18:=fun hu=>k889 p17 hu p11
   let p19:=fun hu=>k871 hu
   let p20:=fun hu=>k100 p7 hu
   let p21:=fun hu=>k802 p19 p20 hu p0
   let p22:=nn (fun hu=>k14 p18 p21 hu)
   let p23:=fun hu=>k345 hu p7
   let p24:=fun hu=>k642 a0 hu
   let p25:=fun hu=>k414 p17 hu p24
   k500 p22 p20 p23 p25 p11 p17
  have k893:c 39 ≠ 1 → c 0 ≠ 0 → c 35 = 1 → c 37 ≠ 2 → c 46 ≠ 1 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k871 hu
   let p1:=nn (fun hu=>k825 a1 hu a2 a0)
   let p2:=fun hu=>k336 hu p1
   let p3:=fun hu=>k80 a2 hu
   let p4:=fun hu=>k128 hu a2
   let p5:=fun hu=>k490 hu p3 a1 a0 p4
   let p6:=nn (fun hu=>k62 a5 hu p5)
   let p7:=fun hu=>k289 hu p6
   let p8:=fun hu=>k110 p1 hu
   k504 p0 a3 p2 p7 a4 p8
  have k894:c 39 = 1 → c 43 ≠ 2 → c 8 ≠ 2 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k889 a0 hu a2
   let p1:=fun hu=>k871 hu
   let p2:=fun hu=>k802 p1 a1 hu a3
   let p3:=fun hu=>k870 hu
   let p4:=fun hu=>k331 a0 hu
   let p5:=fun hu=>k643 hu
   let p6:=nn (fun hu=>k95 hu p4 p5)
   let p7:=fun hu=>k118 hu p6
   let p8:=fun hu=>k341 a0 hu
   let p9:=fun hu=>k383 hu p7 p8
   let p10:=fun hu=>k580 hu a0 p3 a1 a2 p1 a3 p9
   k14 p0 p2 p10
  have k895:c 43 = 0 → c 37 ≠ 2 → c 6 ≠ 1 → c 46 ≠ 1 → c 4 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k252 hu a0
   let p1:=fun hu=>k100 a0 hu
   let p2:=fun hu=>k887 hu a1 a2 a4
   let p3:=fun hu=>k894 hu p1 p2 a1
   let p4:=fun hu=>k880 hu
   let p5:=fun hu=>k351 hu a0
   let p6:=nn (fun hu=>k18 p5 a2 hu)
   let p7:=fun hu=>k276 p6 hu
   let p8:=nn (fun hu=>k77 p4 hu p7)
   let p9:=nn (fun hu=>k893 p3 hu p8 a1 a3 a5)
   let p10:=fun hu=>k243 p9 hu
   let p11:=nn (fun hu=>k25 p10 hu p2)
   let p12:=fun hu=>k278 p11 hu
   let p13:=fun hu=>k186 p9 hu
   let p14:=fun hu=>k801 p6 p1 hu a4 p13 p4
   let p15:=fun hu=>k871 hu
   let p16:=fun hu=>k802 p15 p1 hu a1
   let p17:=nn (fun hu=>k14 p14 p16 hu)
   let p18:=fun hu=>k221 p17 hu
   k69 p0 p12 p18
  have k896:c 35 = 1 → c 5 = 0 → c 43 ≠ 2 → c 8 ≠ 2 → c 37 ≠ 2 → c 46 ≠ 1 → c 4 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k320 a1 hu
   let p1:=fun hu=>k889 hu a1 a3
   let p2:=nn (fun hu=>k893 p1 hu a0 a4 a5 a7)
   let p3:=fun hu=>k243 p2 hu
   let p4:=nn (fun hu=>k25 p3 hu a3)
   let p5:=fun hu=>k229 p4 hu
   let p6:=nn (fun hu=>k48 p0 p5 hu)
   let p7:=fun hu=>k186 p2 hu
   let p8:=nn (fun hu=>k91 p7 p1 hu)
   let p9:=fun hu=>k125 hu a0
   let p10:=fun hu=>k78 hu a0
   let p11:=nn (fun hu=>k823 p8 hu a1 a2 a6 p9 p10)
   k326 p6 p11
  have k897:c 37 ≠ 2 → c 6 ≠ 1 → c 46 ≠ 1 → c 4 ≠ 2 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k871 hu
   let p1:=fun hu=>k895 hu a0 a1 a2 a3 a4
   let p2:=nn (fun hu=>k891 p1 hu a0 a1 a3)
   let p3:=fun hu=>k254 p2 hu
   let p4:=fun hu=>k802 p0 p3 hu a0
   let p5:=fun hu=>k221 hu p2
   let p6:=nn (fun hu=>k14 hu p4 p5)
   let p7:=fun hu=>k320 p6 hu
   let p8:=fun hu=>k880 hu
   let p9:=fun hu=>k887 hu a0 a1 a3
   let p10:=fun hu=>k896 hu p6 p3 p9 a0 a2 a3 a4
   let p11:=nn (fun hu=>k77 p8 p10 hu)
   let p12:=fun hu=>k71 hu p2
   let p13:=nn (fun hu=>k404 p11 a1 p3 p12 hu)
   let p14:=fun hu=>k243 p13 hu
   let p15:=nn (fun hu=>k25 p14 hu p9)
   let p16:=fun hu=>k229 p15 hu
   let p17:=nn (fun hu=>k48 p7 p16 hu)
   let p18:=fun hu=>k186 p13 hu
   let p19:=fun hu=>k894 hu p3 p9 a0
   let p20:=nn (fun hu=>k91 p18 p19 hu)
   let p21:=fun hu=>k3 p13 hu
   let p22:=nn (fun hu=>k823 p20 hu p6 p3 a3 p21 p8)
   k326 p17 p22
  have k898:c 4 ≠ 2 → c 1 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k643 hu
   let p1:=fun hu=>k874 hu
   let p2:=nn (fun hu=>k869 hu)
   let p3:=fun hu=>k740 hu
   let p4:=fun hu=>k892 hu a1
   let p5:=nn (fun hu=>k32 hu p3 p4)
   let p6:=fun hu=>k267 hu p5
   let p7:=nn (fun hu=>k11 p6 hu a0)
   let p8:=fun hu=>k210 p7 hu
   let p9:=fun hu=>k298 p7 hu
   let p10:=fun hu=>k883 hu a1
   let p11:=nn (fun hu=>k897 hu p9 p8 a0 p10)
   let p12:=fun hu=>k208 p11 hu
   let p13:=nn (fun hu=>k103 hu p8 p12)
   let p14:=fun hu=>k280 hu p13
   let p15:=fun hu=>k871 hu
   let p16:=fun hu=>k227 hu p11
   let p17:=nn (fun hu=>k74 p15 hu p16)
   let p18:=fun hu=>k166 p17 hu
   let p19:=nn (fun hu=>k81 p14 p18 hu)
   let p20:=fun hu=>k202 hu p19
   let p21:=fun hu=>k141 p5 hu
   let p22:=nn (fun hu=>k647 hu p2 p20 p21)
   let p23:=fun hu=>k153 p22 hu
   let p24:=fun hu=>k439 hu p1 p23
   let p25:=nn (fun hu=>k440 p0 p24 p20 hu p23)
   let p26:=fun hu=>k338 p19 hu
   let p27:=fun hu=>k880 hu
   let p28:=fun hu=>k821 hu p26 p27 a1
   let p29:=nn (fun hu=>k648 p25 p26 hu p28)
   let p30:=nn (fun hu=>k842 a1 p26 p18 p12 p27 p7 hu)
   let p31:=fun hu=>k5 hu p30
   let p32:=nn (fun hu=>k822 p12 p7 p31 p27 p17 hu)
   k92 p29 p32
  have k899:c 33 = 1 → c 1 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k841 a0 hu)
   let p1:=nn (fun hu=>k898 hu a1)
   let p2:=fun hu=>k211 p1 hu
   let p3:=fun hu=>k892 hu a1
   let p4:=fun hu=>k828 hu p2 p3 a0
   let p5:=fun hu=>k166 a0 hu
   let p6:=nn (fun hu=>k81 p4 p5 hu)
   let p7:=fun hu=>k202 hu p6
   let p8:=fun hu=>k740 hu
   let p9:=nn (fun hu=>k32 hu p8 p3)
   let p10:=fun hu=>k141 p9 hu
   let p11:=nn (fun hu=>k647 hu p0 p7 p10)
   let p12:=fun hu=>k338 p6 hu
   let p13:=fun hu=>k13 hu p1
   let p14:=fun hu=>k880 hu
   let p15:=nn (fun hu=>k830 p3 hu p13 p14 a0)
   let p16:=fun hu=>k315 p15 hu
   let p17:=fun hu=>k9 p15 hu
   let p18:=fun hu=>k648 hu p12 p16 p17
   let p19:=fun hu=>k643 hu
   let p20:=nn (fun hu=>k95 hu p18 p19)
   k180 p11 p20
  have k900:c 46 = 0 → c 1 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k871 hu
   let p1:=fun hu=>k899 hu a1
   let p2:=nn (fun hu=>k74 p0 p1 hu)
   let p3:=fun hu=>k206 hu a0
   let p4:=fun hu=>k870 hu
   let p5:=fun hu=>k873 hu
   let p6:=fun hu=>k874 hu
   let p7:=nn (fun hu=>k898 hu a1)
   let p8:=fun hu=>k13 hu p7
   let p9:=nn (fun hu=>k676 p5 a0 p6 p8 p2 p0 hu)
   let p10:=fun hu=>k107 hu p9
   let p11:=fun hu=>k875 hu
   let p12:=fun hu=>k517 hu p10 p11
   let p13:=fun hu=>k314 hu p9
   let p14:=nn (fun hu=>k14 hu p12 p13)
   let p15:=fun hu=>k880 hu
   let p16:=fun hu=>k892 hu a1
   let p17:=fun hu=>k665 hu p15 p8 p16
   let p18:=nn (fun hu=>k77 p15 p17 hu)
   let p19:=fun hu=>k227 p2 hu
   let p20:=nn (fun hu=>k85 p3 hu p19)
   let p21:=fun hu=>k295 hu p20
   let p22:=fun hu=>k173 p7 hu
   let p23:=nn (fun hu=>k54 hu p21 p22)
   let p24:=fun hu=>k270 p23 hu
   let p25:=fun hu=>k189 p14 hu
   let p26:=fun hu=>k293 hu p9
   let p27:=fun hu=>k387 hu p21 p25 p26
   let p28:=nn (fun hu=>k630 p24 p22 hu p27 p8)
   let p29:=fun hu=>k19 p28 hu
   let p30:=fun hu=>k219 p14 hu
   let p31:=nn (fun hu=>k404 p18 p29 p27 p30 hu)
   let p32:=fun hu=>k264 p28 hu
   k645 p2 p3 p4 p0 p14 p31 p22 p24 p32
  have k901:c 1 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k900 hu a0
   let p1:=nn (fun hu=>k898 hu a0)
   let p2:=fun hu=>k211 p1 hu
   let p3:=nn (fun hu=>k103 p0 hu p2)
   let p4:=fun hu=>k195 hu p3
   let p5:=fun hu=>k870 hu
   let p6:=fun hu=>k871 hu
   let p7:=fun hu=>k740 hu
   let p8:=fun hu=>k892 hu a0
   let p9:=nn (fun hu=>k651 hu p4 p5 p6 p7 p8)
   let p10:=fun hu=>k899 hu a0
   let p11:=nn (fun hu=>k74 p6 p10 hu)
   let p12:=fun hu=>k227 p11 hu
   let p13:=nn (fun hu=>k444 p3 p12 hu p10)
   k200 p9 p13
  have k902:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k247 hu a0
   k901 p0
  have k903:c 28 = 1 → False :=fun a0=>
   let p0:=fun hu=>k289 hu a0
   k901 p0
  have k904:c 33 = 1 → False :=fun a0=>
   let p0:=fun hu=>k334 hu a0
   k899 a0 p0
  have k905:c 21 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k873 hu
   let p1:=fun hu=>k902 hu
   let p2:=nn (fun hu=>k37 p0 p1 hu)
   let p3:=fun hu=>k874 hu
   let p4:=nn (fun hu=>k50 a0 p3 hu)
   k161 p2 p4
  have k906:c 14 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k873 hu
   let p1:=fun hu=>k902 hu
   k37 p0 p1 a0
  have k907:c 33 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k871 hu
   let p1:=fun hu=>k904 hu
   k74 p0 p1 a0
  have k908:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k156 hu a0
   k905 p0
  have k909:c 18 = 0 → False :=fun a0=>
   let p0:=fun hu=>k327 a0 hu
   k905 p0
  have k910:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k185 hu a0
   k906 p0
  have k911:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k167 hu a0
   k907 p0
  have k912:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k227 hu a0
   k907 p0
  have k913:c 22 = 1 → False :=fun a0=>
   let p0:=fun hu=>k344 a0 hu
   let p1:=nn (fun hu=>k572 hu p0)
   k908 p1
  have k914:c 18 ≠ 2 → c 16 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k909 hu
   let p1:=nn (fun hu=>k46 p0 hu a0)
   let p2:=fun hu=>k411 hu a2 a0 a1
   let p3:=fun hu=>k910 hu
   let p4:=nn (fun hu=>k102 p2 hu p3)
   k122 p1 p4
  have k915:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k913 hu
   let p1:=fun hu=>k281 hu a0
   let p2:=fun hu=>k911 hu
   let p3:=nn (fun hu=>k81 hu p1 p2)
   let p4:=fun hu=>k200 hu p3
   let p5:=fun hu=>k643 hu
   let p6:=fun hu=>k388 hu p0 p4 p5
   let p7:=fun hu=>k195 hu a0
   k914 p6 p4 p7
  have k916:c 4 ≠ 1 → c 12 ≠ 2 → c 46 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k907 hu)
   let p1:=fun hu=>k206 hu a2
   let p2:=fun hu=>k870 hu
   let p3:=fun hu=>k871 hu
   let p4:=fun hu=>k912 hu
   let p5:=nn (fun hu=>k85 p1 hu p4)
   let p6:=fun hu=>k295 hu p5
   let p7:=fun hu=>k209 hu a2
   let p8:=nn (fun hu=>k11 p7 a0 hu)
   let p9:=fun hu=>k173 p8 hu
   let p10:=nn (fun hu=>k54 hu p6 p9)
   let p11:=fun hu=>k255 hu p10
   let p12:=fun hu=>k270 p10 hu
   let p13:=nn (fun hu=>k658 p2 p11 p6 p4 hu p3 p12)
   let p14:=fun hu=>k880 hu
   let p15:=fun hu=>k665 hu p14 a0 a1
   let p16:=nn (fun hu=>k77 p14 p15 hu)
   let p17:=nn (fun hu=>k886 p6 p12 p4 hu)
   let p18:=fun hu=>k254 p17 hu
   let p19:=nn (fun hu=>k630 p12 p9 hu p18 a0)
   let p20:=fun hu=>k19 p19 hu
   let p21:=fun hu=>k71 hu p17
   let p22:=nn (fun hu=>k404 p16 p20 p18 p21 hu)
   let p23:=fun hu=>k264 p19 hu
   k645 p0 p1 p2 p3 p13 p22 p9 p12 p23
  have k917:c 28 ≠ 0 → c 46 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k912 hu
   let p1:=fun hu=>k903 hu
   let p2:=nn (fun hu=>k62 a0 p1 hu)
   let p3:=fun hu=>k262 hu p2
   let p4:=nn (fun hu=>k916 hu p3 a1)
   let p5:=fun hu=>k298 p4 hu
   let p6:=fun hu=>k104 a1 hu
   let p7:=fun hu=>k13 p4 hu
   k897 p0 p5 p6 p7 a0
  have k918:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k194 hu a0
   let p1:=nn (fun hu=>k917 hu a0)
   let p2:=fun hu=>k63 p1 hu
   let p3:=fun hu=>k740 hu
   let p4:=fun hu=>k212 p1 hu
   let p5:=fun hu=>k514 hu p2 p3 p4
   let p6:=nn (fun hu=>k64 p0 hu p5)
   let p7:=fun hu=>k910 hu
   let p8:=nn (fun hu=>k102 p4 hu p7)
   k286 p6 p8
  have k919:c 46 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k918 hu
   let p1:=fun hu=>k915 hu
   k103 p0 p1 a0
  have k920:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k196 a0 hu
   k919 p0
  have k921:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k211 a0 hu
   k919 p0
  have k922:c 45 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k869 hu)
   let p1:=fun hu=>k902 hu
   let p2:=nn (fun hu=>k707 p0 hu p1 a0)
   let p3:=fun hu=>k913 hu
   let p4:=fun hu=>k910 hu
   let p5:=nn (fun hu=>k102 a0 hu p4)
   let p6:=fun hu=>k286 hu p5
   let p7:=fun hu=>k920 hu
   let p8:=nn (fun hu=>k64 hu p6 p7)
   let p9:=fun hu=>k240 hu p8
   let p10:=fun hu=>k643 hu
   k388 p2 p3 p9 p10
  have k923:c 28 = 0 → False :=fun a0=>
   let p0:=fun hu=>k212 a0 hu
   k922 p0
  have k924:c 28 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k923 hu
   let p1:=fun hu=>k903 hu
   k62 p0 p1 a0
  have k925:c 6 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k912 hu
   let p1:=fun hu=>k915 hu
   let p2:=fun hu=>k921 hu
   let p3:=fun hu=>k923 hu
   k897 p0 a0 p1 p2 p3
  have k926:c 12 = 2 → False :=fun a0=>
   let p0:=fun hu=>k262 a0 hu
   k924 p0
  have k927:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k298 a0 hu
   k925 p0
  have k928:c 12 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k740 hu
   let p1:=fun hu=>k926 hu
   k32 a0 p0 p1
  have k929:False :=
   let p0:=fun hu=>k927 hu
   let p1:=fun hu=>k921 hu
   let p2:=nn (fun hu=>k11 hu p0 p1)
   let p3:=nn (fun hu=>k928 hu)
   k267 p2 p3
  exact k929
