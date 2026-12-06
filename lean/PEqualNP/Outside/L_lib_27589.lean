import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27589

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

end PEqualNP.Outside.L_lib_27589

open PEqualNP.Outside.L_lib_27589 in
theorem PEqualNP.Outside.L_lib_27589 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 29), (0, 42), (0, 44), (1, 12), (1, 20), (1, 42), (2, 4), (2, 26), (2, 38), (2, 46), (3, 6), (3, 43), (3, 45), (4, 39), (4, 45), (5, 17), (5, 21), (5, 32), (5, 37), (5, 48), (6, 7), (6, 34), (6, 36), (7, 30), (7, 31), (7, 33), (8, 20), (8, 40), (8, 42), (9, 18), (9, 29), (9, 42), (10, 26), (10, 43), (10, 45), (11, 24), (11, 29), (11, 43), (11, 44), (12, 21), (12, 22), (12, 34), (13, 18), (13, 40), (13, 42), (14, 15), (14, 16), (14, 25), (14, 35), (15, 23), (15, 32), (16, 25), (16, 28), (16, 32), (17, 19), (17, 24), (17, 44), (18, 19), (18, 27), (19, 22), (19, 40), (20, 24), (20, 43), (21, 42), (22, 23), (22, 27), (23, 35), (24, 40), (25, 28), (25, 37), (26, 39), (26, 47), (27, 29), (27, 43), (28, 32), (28, 37), (30, 45), (30, 46), (31, 36), (31, 38), (31, 46), (33, 34), (33, 45), (34, 41), (35, 37), (36, 45), (38, 45), (39, 41), (39, 43), (41, 45), (42, 48), (44, 48), (45, 47), (46, 47)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 16) (col0 25) (col0 n)
  have h : ∀ e ∈ [(0, 29), (0, 42), (0, 44), (1, 12), (1, 20), (1, 42), (2, 4), (2, 26), (2, 38), (2, 46), (3, 6), (3, 43), (3, 45), (4, 39), (4, 45), (5, 17), (5, 21), (5, 32), (5, 37), (5, 48), (6, 7), (6, 34), (6, 36), (7, 30), (7, 31), (7, 33), (8, 20), (8, 40), (8, 42), (9, 18), (9, 29), (9, 42), (10, 26), (10, 43), (10, 45), (11, 24), (11, 29), (11, 43), (11, 44), (12, 21), (12, 22), (12, 34), (13, 18), (13, 40), (13, 42), (14, 15), (14, 16), (14, 25), (14, 35), (15, 23), (15, 32), (16, 25), (16, 28), (16, 32), (17, 19), (17, 24), (17, 44), (18, 19), (18, 27), (19, 22), (19, 40), (20, 24), (20, 43), (21, 42), (22, 23), (22, 27), (23, 35), (24, 40), (25, 28), (25, 37), (26, 39), (26, 47), (27, 29), (27, 43), (28, 32), (28, 37), (30, 45), (30, 46), (31, 36), (31, 38), (31, 46), (33, 34), (33, 45), (34, 41), (35, 37), (36, 45), (38, 45), (39, 41), (39, 43), (41, 45), (42, 48), (44, 48), (45, 47), (46, 47)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 16) (col0 25) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 16 = 0 := perm_left (col0 16) (col0 25)
  have cv0 : c 25 = 1 := perm_right (col0 16) (col0 25) h_uv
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
  have e93 := (peel h).1
  have k0 : c 16 ≠ 0 → False := fun h => h cu0
  have k1 : c 25 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k10 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k13 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k14 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k15 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k16 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k17 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k18 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k19 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k20 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k21 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k22 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k23 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k24 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k25 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k26 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k27 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k28 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k30 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k31 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k32 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k33 : c 24 = 0 → c 24 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k35 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k36 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k37 : c 27 = 0 → c 27 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k38 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k39 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k40 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k41 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k42 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k43 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k45 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k46 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k48 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k49 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k50 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k51 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 34 = 1 → c 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k54 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k55 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k56 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k57 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k58 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k59 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k60 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k61 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k63 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k64 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k65 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k66 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k67 : c 46 = 0 → c 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k68 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k69 : c 47 = 1 → c 47 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k70 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k71 : c 0 = 0 → c 29 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k72 : c 0 = 1 → c 29 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k73 : c 0 = 0 → c 42 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k74 : c 0 = 1 → c 42 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k75 : c 0 = 2 → c 42 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k76 : c 0 = 0 → c 44 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k77 : c 0 = 1 → c 44 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k78 : c 0 = 2 → c 44 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k79 : c 1 = 0 → c 12 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k80 : c 1 = 1 → c 12 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k81 : c 1 = 2 → c 12 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k82 : c 1 = 0 → c 20 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k83 : c 1 = 1 → c 20 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k84 : c 1 = 0 → c 42 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k85 : c 1 = 1 → c 42 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k86 : c 1 = 2 → c 42 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k87 : c 2 = 0 → c 4 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k88 : c 2 = 1 → c 4 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k89 : c 2 = 2 → c 4 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k90 : c 2 = 0 → c 26 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k91 : c 2 = 1 → c 26 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k92 : c 2 = 2 → c 26 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k93 : c 2 = 0 → c 38 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k94 : c 2 = 1 → c 38 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k95 : c 2 = 2 → c 38 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k96 : c 2 = 0 → c 46 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k97 : c 2 = 1 → c 46 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k98 : c 2 = 2 → c 46 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k99 : c 3 = 0 → c 6 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k100 : c 3 = 1 → c 6 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k101 : c 3 = 2 → c 6 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k102 : c 3 = 0 → c 43 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k103 : c 3 = 1 → c 43 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k104 : c 3 = 2 → c 43 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k105 : c 3 = 0 → c 45 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k106 : c 3 = 1 → c 45 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k107 : c 3 = 2 → c 45 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k108 : c 4 = 0 → c 39 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k109 : c 4 = 1 → c 39 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k110 : c 4 = 2 → c 39 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k111 : c 4 = 0 → c 45 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k112 : c 4 = 1 → c 45 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k113 : c 4 = 2 → c 45 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k114 : c 5 = 2 → c 17 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k115 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k116 : c 5 = 1 → c 32 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k117 : c 5 = 0 → c 37 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k118 : c 5 = 2 → c 48 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k119 : c 6 = 0 → c 7 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k120 : c 6 = 1 → c 7 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k121 : c 6 = 2 → c 7 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k122 : c 6 = 0 → c 34 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k123 : c 6 = 1 → c 34 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k124 : c 6 = 2 → c 34 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k125 : c 6 = 0 → c 36 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k126 : c 6 = 1 → c 36 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k127 : c 6 = 2 → c 36 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k128 : c 7 = 0 → c 30 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k129 : c 7 = 1 → c 30 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k130 : c 7 = 2 → c 30 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k131 : c 7 = 0 → c 31 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k132 : c 7 = 1 → c 31 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k133 : c 7 = 2 → c 31 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k134 : c 7 = 0 → c 33 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k135 : c 7 = 1 → c 33 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k136 : c 7 = 2 → c 33 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k137 : c 8 = 0 → c 20 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k138 : c 8 = 1 → c 20 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k139 : c 8 = 2 → c 20 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k140 : c 8 = 0 → c 40 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k141 : c 8 = 1 → c 40 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k142 : c 8 = 2 → c 40 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k143 : c 8 = 0 → c 42 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k144 : c 8 = 1 → c 42 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k145 : c 8 = 2 → c 42 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k146 : c 9 = 0 → c 18 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k147 : c 9 = 1 → c 18 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k148 : c 9 = 2 → c 18 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k149 : c 9 = 0 → c 29 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k150 : c 9 = 1 → c 29 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k151 : c 9 = 2 → c 29 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k152 : c 9 = 0 → c 42 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k153 : c 9 = 1 → c 42 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k154 : c 9 = 2 → c 42 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k155 : c 10 = 0 → c 26 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k156 : c 10 = 1 → c 26 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k157 : c 10 = 2 → c 26 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k158 : c 10 = 0 → c 43 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k159 : c 10 = 1 → c 43 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k160 : c 10 = 2 → c 43 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k161 : c 10 = 0 → c 45 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k162 : c 10 = 1 → c 45 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k163 : c 10 = 2 → c 45 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k164 : c 11 = 0 → c 24 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k165 : c 11 = 1 → c 24 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k166 : c 11 = 2 → c 24 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k167 : c 11 = 0 → c 29 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k168 : c 11 = 1 → c 29 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k169 : c 11 = 2 → c 29 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k170 : c 11 = 0 → c 43 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k171 : c 11 = 1 → c 43 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k172 : c 11 = 2 → c 43 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k173 : c 11 = 0 → c 44 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k174 : c 11 = 1 → c 44 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k175 : c 11 = 2 → c 44 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k176 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k177 : c 12 = 1 → c 21 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k178 : c 12 = 0 → c 22 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k179 : c 12 = 1 → c 22 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k180 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k181 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k182 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k183 : c 13 = 0 → c 18 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k184 : c 13 = 1 → c 18 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k185 : c 13 = 2 → c 18 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k186 : c 13 = 0 → c 40 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k187 : c 13 = 1 → c 40 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k188 : c 13 = 2 → c 40 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k189 : c 13 = 0 → c 42 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k190 : c 13 = 1 → c 42 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k191 : c 13 = 2 → c 42 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k192 : c 14 = 2 → c 15 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k193 : c 14 = 0 → c 16 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k194 : c 14 = 1 → c 25 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k195 : c 14 = 2 → c 35 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k196 : c 15 = 0 → c 23 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k197 : c 15 = 1 → c 32 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k198 : c 16 = 0 → c 28 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k199 : c 16 = 0 → c 32 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k200 : c 17 = 0 → c 19 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k201 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k202 : c 17 = 0 → c 24 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k203 : c 17 = 1 → c 24 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k204 : c 17 = 0 → c 44 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k205 : c 17 = 1 → c 44 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k206 : c 18 = 0 → c 19 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k207 : c 18 = 1 → c 19 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k208 : c 18 = 2 → c 19 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k209 : c 18 = 0 → c 27 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k210 : c 18 = 1 → c 27 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k211 : c 18 = 2 → c 27 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k212 : c 19 = 0 → c 22 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k213 : c 19 = 1 → c 22 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k214 : c 19 = 0 → c 40 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k215 : c 19 = 1 → c 40 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k216 : c 19 = 2 → c 40 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k217 : c 20 = 0 → c 24 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k218 : c 20 = 1 → c 24 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k219 : c 20 = 2 → c 24 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k220 : c 20 = 0 → c 43 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k221 : c 20 = 1 → c 43 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k222 : c 20 = 2 → c 43 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k223 : c 21 = 0 → c 42 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k224 : c 21 = 1 → c 42 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k225 : c 22 = 2 → c 23 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k226 : c 22 = 0 → c 27 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k227 : c 22 = 1 → c 27 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k228 : c 23 = 1 → c 35 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k229 : c 24 = 0 → c 40 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k230 : c 24 = 1 → c 40 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k231 : c 24 = 2 → c 40 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k232 : c 25 = 1 → c 28 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k233 : c 25 = 1 → c 37 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k234 : c 26 = 0 → c 39 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k235 : c 26 = 1 → c 39 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k236 : c 26 = 2 → c 39 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k237 : c 26 = 0 → c 47 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k238 : c 26 = 1 → c 47 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k239 : c 26 = 2 → c 47 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k240 : c 27 = 0 → c 29 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k241 : c 27 = 1 → c 29 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k242 : c 27 = 2 → c 29 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k243 : c 27 = 0 → c 43 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k244 : c 27 = 1 → c 43 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k245 : c 27 = 2 → c 43 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k246 : c 28 = 2 → c 32 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k247 : c 28 = 2 → c 37 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k248 : c 30 = 0 → c 45 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k249 : c 30 = 1 → c 45 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k250 : c 30 = 2 → c 45 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k251 : c 30 = 0 → c 46 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k252 : c 30 = 1 → c 46 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k253 : c 30 = 2 → c 46 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k254 : c 31 = 0 → c 36 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k255 : c 31 = 1 → c 36 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k256 : c 31 = 2 → c 36 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k257 : c 31 = 0 → c 38 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k258 : c 31 = 1 → c 38 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k259 : c 31 = 2 → c 38 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k260 : c 31 = 0 → c 46 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k261 : c 31 = 1 → c 46 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k262 : c 31 = 2 → c 46 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k263 : c 33 = 0 → c 34 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k264 : c 33 = 1 → c 34 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k265 : c 33 = 2 → c 34 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k266 : c 33 = 0 → c 45 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k267 : c 33 = 1 → c 45 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k268 : c 33 = 2 → c 45 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k269 : c 34 = 0 → c 41 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k270 : c 34 = 1 → c 41 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k271 : c 34 = 2 → c 41 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k272 : c 35 = 0 → c 37 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k273 : c 36 = 0 → c 45 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k274 : c 36 = 1 → c 45 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k275 : c 36 = 2 → c 45 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k276 : c 38 = 0 → c 45 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k277 : c 38 = 1 → c 45 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k278 : c 38 = 2 → c 45 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k279 : c 39 = 0 → c 41 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k280 : c 39 = 1 → c 41 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k281 : c 39 = 2 → c 41 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k282 : c 39 = 0 → c 43 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k283 : c 39 = 1 → c 43 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k284 : c 39 = 2 → c 43 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k285 : c 41 = 0 → c 45 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k286 : c 41 = 1 → c 45 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k287 : c 41 = 2 → c 45 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k288 : c 42 = 0 → c 48 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k289 : c 42 = 1 → c 48 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k290 : c 44 = 0 → c 48 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k291 : c 44 = 1 → c 48 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k292 : c 45 = 0 → c 47 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k293 : c 45 = 1 → c 47 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k294 : c 45 = 2 → c 47 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k295 : c 46 = 0 → c 47 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k296 : c 46 = 1 → c 47 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k297 : c 46 = 2 → c 47 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k298:c 14 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k193 a0 p0
  have k299:c 14 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k194 a0 p0
  have k300:c 14 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k298 hu
   let p1:=fun hu=>k299 hu
   k21 p0 p1 a0
  have k301:c 15 = 2 → False :=fun a0=>
   let p0:=fun hu=>k192 hu a0
   k300 p0
  have k302:c 35 = 2 → False :=fun a0=>
   let p0:=fun hu=>k195 hu a0
   k300 p0
  have k303:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k198 p0 a0
  have k304:c 32 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k199 p0 a0
  have k305:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k232 p0 a0
  have k306:c 28 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k303 hu
   let p1:=fun hu=>k305 hu
   k38 p0 p1 a0
  have k307:c 37 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k233 p0 a0
  have k308:c 32 = 2 → False :=fun a0=>
   let p0:=fun hu=>k246 hu a0
   k306 p0
  have k309:c 32 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k304 hu
   let p1:=fun hu=>k308 hu
   k47 p0 a0 p1
  have k310:c 5 = 1 → False :=fun a0=>
   let p0:=fun hu=>k116 a0 hu
   k309 p0
  have k311:c 15 = 1 → False :=fun a0=>
   let p0:=fun hu=>k197 a0 hu
   k309 p0
  have k312:c 15 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k311 hu
   let p1:=fun hu=>k301 hu
   k22 a0 p0 p1
  have k313:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k196 hu a0
   k312 p0
  have k314:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k247 hu a0
   k306 p0
  have k315:c 37 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k307 hu
   let p1:=fun hu=>k314 hu
   k55 a0 p0 p1
  have k316:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k117 a0 hu
   k315 p0
  have k317:c 5 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k316 hu
   let p1:=fun hu=>k310 hu
   k8 p0 p1 a0
  have k318:c 17 = 2 → False :=fun a0=>
   let p0:=fun hu=>k114 hu a0
   k317 p0
  have k319:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k115 hu a0
   k317 p0
  have k320:c 48 = 2 → False :=fun a0=>
   let p0:=fun hu=>k118 hu a0
   k317 p0
  have k321:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k272 a0 hu
   k315 p0
  have k322:c 35 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k321 hu
   let p1:=fun hu=>k302 hu
   k53 p0 a0 p1
  have k323:c 23 = 1 → False :=fun a0=>
   let p0:=fun hu=>k228 a0 hu
   k322 p0
  have k324:c 23 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k313 hu
   let p1:=fun hu=>k323 hu
   k31 p0 p1 a0
  have k325:c 22 = 2 → False :=fun a0=>
   let p0:=fun hu=>k225 a0 hu
   k324 p0
  have k326:c 43 = 2 → c 45 = 1 → c 46 = 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k106 hu a1
   let p1:=fun hu=>k104 hu a0
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k99 p2 hu
   let p4:=fun hu=>k261 hu a2
   let p5:=fun hu=>k97 hu a2
   let p6:=fun hu=>k162 hu a1
   let p7:=fun hu=>k160 hu a0
   let p8:=nn (fun hu=>k16 hu p6 p7)
   let p9:=fun hu=>k155 p8 hu
   let p10:=nn (fun hu=>k34 p9 hu a3)
   let p11:=fun hu=>k235 p10 hu
   let p12:=fun hu=>k284 hu a0
   let p13:=nn (fun hu=>k57 hu p11 p12)
   let p14:=fun hu=>k108 hu p13
   let p15:=fun hu=>k112 hu a1
   let p16:=nn (fun hu=>k7 p14 p15 hu)
   let p17:=fun hu=>k89 hu p16
   let p18:=nn (fun hu=>k4 hu p5 p17)
   let p19:=fun hu=>k93 p18 hu
   let p20:=fun hu=>k277 hu a1
   let p21:=nn (fun hu=>k56 p19 p20 hu)
   let p22:=fun hu=>k259 hu p21
   let p23:=nn (fun hu=>k44 hu p4 p22)
   let p24:=fun hu=>k254 p23 hu
   let p25:=fun hu=>k274 hu a1
   let p26:=nn (fun hu=>k54 p24 p25 hu)
   let p27:=fun hu=>k127 hu p26
   let p28:=nn (fun hu=>k9 p3 hu p27)
   let p29:=fun hu=>k123 p28 hu
   let p30:=fun hu=>k279 p13 hu
   let p31:=fun hu=>k286 hu a1
   let p32:=nn (fun hu=>k59 p30 p31 hu)
   let p33:=fun hu=>k271 hu p32
   let p34:=nn (fun hu=>k49 hu p29 p33)
   let p35:=fun hu=>k263 hu p34
   let p36:=fun hu=>k267 hu a1
   let p37:=fun hu=>k131 hu p23
   let p38:=fun hu=>k120 p28 hu
   let p39:=nn (fun hu=>k12 p37 p38 hu)
   let p40:=fun hu=>k136 p39 hu
   k48 p35 p36 p40
  have k327:c 34 = 0 → c 6 ≠ 2 → c 7 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k122 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a1)
   let p2:=fun hu=>k120 p1 hu
   let p3:=fun hu=>k263 hu a0
   let p4:=nn (fun hu=>k48 p3 a3 hu)
   let p5:=fun hu=>k136 hu p4
   k12 a2 p2 p5
  have k328:c 19 = 1 → c 9 ≠ 2 → c 29 ≠ 0 → c 27 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k207 hu a0
   let p1:=fun hu=>k213 a0 hu
   let p2:=fun hu=>k325 hu
   let p3:=nn (fun hu=>k30 hu p1 p2)
   let p4:=fun hu=>k226 p3 hu
   let p5:=nn (fun hu=>k36 p4 a3 hu)
   let p6:=fun hu=>k211 hu p5
   let p7:=nn (fun hu=>k24 hu p0 p6)
   let p8:=fun hu=>k146 hu p7
   let p9:=fun hu=>k242 p5 hu
   let p10:=nn (fun hu=>k39 a2 hu p9)
   let p11:=fun hu=>k150 hu p10
   k15 p8 p11 a1
  have k329:c 40 = 1 → c 8 ≠ 2 → c 24 ≠ 0 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k141 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a1)
   let p2:=fun hu=>k137 p1 hu
   let p3:=fun hu=>k230 hu a0
   let p4:=nn (fun hu=>k32 a2 p3 hu)
   let p5:=fun hu=>k219 hu p4
   k27 p2 a3 p5
  have k330:c 40 = 2 → c 19 ≠ 1 → c 24 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k216 hu a0
   let p1:=nn (fun hu=>k26 hu a1 p0)
   let p2:=fun hu=>k200 hu p1
   let p3:=fun hu=>k231 hu a0
   let p4:=nn (fun hu=>k32 a2 hu p3)
   let p5:=fun hu=>k203 hu p4
   let p6:=fun hu=>k318 hu
   k23 p2 p5 p6
  have k331:c 42 = 2 → c 29 ≠ 0 → c 24 ≠ 0 → c 27 ≠ 1 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k145 hu a0
   let p1:=fun hu=>k329 hu p0 a2 a4
   let p2:=fun hu=>k154 hu a0
   let p3:=fun hu=>k328 hu p2 a1 a3
   let p4:=fun hu=>k330 hu p3 a2
   let p5:=nn (fun hu=>k58 hu p1 p4)
   let p6:=fun hu=>k186 hu p5
   let p7:=fun hu=>k191 hu a0
   let p8:=nn (fun hu=>k20 p6 hu p7)
   let p9:=fun hu=>k184 p8 hu
   let p10:=fun hu=>k214 hu p5
   let p11:=nn (fun hu=>k26 p10 p3 hu)
   let p12:=fun hu=>k208 hu p11
   let p13:=nn (fun hu=>k24 hu p9 p12)
   let p14:=fun hu=>k146 hu p13
   let p15:=nn (fun hu=>k15 p14 hu p2)
   let p16:=fun hu=>k150 p15 hu
   let p17:=fun hu=>k209 p13 hu
   let p18:=nn (fun hu=>k36 p17 a3 hu)
   let p19:=fun hu=>k242 p18 hu
   k39 a1 p16 p19
  have k332:c 43 = 1 → c 44 = 2 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k171 hu a0
   let p1:=fun hu=>k175 hu a1
   let p2:=nn (fun hu=>k17 hu p0 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k164 p2 hu
   let p5:=fun hu=>k244 hu a0
   let p6:=fun hu=>k221 hu a0
   let p7:=fun hu=>k331 hu p3 p4 p5 p6
   let p8:=nn (fun hu=>k60 hu a2 p7)
   let p9:=fun hu=>k73 hu p8
   let p10:=fun hu=>k78 hu a1
   let p11:=nn (fun hu=>k2 p9 hu p10)
   let p12:=fun hu=>k72 p11 hu
   let p13:=nn (fun hu=>k39 p3 p12 hu)
   let p14:=fun hu=>k151 hu p13
   let p15:=fun hu=>k328 hu p14 p3 p5
   let p16:=fun hu=>k242 hu p13
   let p17:=nn (fun hu=>k36 hu p5 p16)
   let p18:=fun hu=>k209 hu p17
   let p19:=fun hu=>k152 hu p8
   let p20:=nn (fun hu=>k15 p19 hu p14)
   let p21:=fun hu=>k147 p20 hu
   let p22:=nn (fun hu=>k24 p18 p21 hu)
   let p23:=fun hu=>k208 p22 hu
   let p24:=nn (fun hu=>k26 hu p15 p23)
   let p25:=fun hu=>k214 p24 hu
   let p26:=fun hu=>k189 hu p8
   let p27:=fun hu=>k185 hu p22
   let p28:=nn (fun hu=>k20 p26 hu p27)
   let p29:=fun hu=>k187 p28 hu
   let p30:=fun hu=>k330 hu p15 p4
   k58 p25 p29 p30
  have k333:c 40 = 0 → c 12 ≠ 0 → c 24 ≠ 1 → c 20 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k140 hu a0
   let p1:=fun hu=>k229 hu a0
   let p2:=nn (fun hu=>k32 p1 a2 hu)
   let p3:=fun hu=>k219 hu p2
   let p4:=nn (fun hu=>k27 a3 hu p3)
   let p5:=fun hu=>k138 hu p4
   let p6:=nn (fun hu=>k14 p0 p5 hu)
   let p7:=fun hu=>k145 p6 hu
   let p8:=nn (fun hu=>k60 hu a4 p7)
   let p9:=fun hu=>k223 hu p8
   let p10:=fun hu=>k319 hu
   let p11:=nn (fun hu=>k29 p9 hu p10)
   let p12:=fun hu=>k177 hu p11
   let p13:=fun hu=>k84 hu p8
   let p14:=fun hu=>k83 hu p4
   let p15:=nn (fun hu=>k3 p13 p14 hu)
   let p16:=fun hu=>k81 p15 hu
   k18 a1 p12 p16
  have k334:c 42 = 0 → c 1 ≠ 1 → c 12 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k223 hu a0
   let p1:=fun hu=>k319 hu
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k177 hu p2
   let p4:=fun hu=>k84 hu a0
   let p5:=nn (fun hu=>k3 p4 a1 hu)
   let p6:=fun hu=>k81 p5 hu
   k18 a2 p3 p6
  have k335:c 27 = 1 → c 18 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 hu a0
   let p1:=fun hu=>k325 hu
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k212 hu p2
   let p4:=fun hu=>k210 hu a0
   let p5:=nn (fun hu=>k24 a1 p4 hu)
   let p6:=fun hu=>k208 p5 hu
   k26 p3 a2 p6
  have k336:c 42 = 2 → c 40 = 1 → c 29 ≠ 1 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 hu a1
   let p1:=fun hu=>k191 hu a0
   let p2:=nn (fun hu=>k20 hu p0 p1)
   let p3:=fun hu=>k183 p2 hu
   let p4:=fun hu=>k215 hu a1
   let p5:=fun hu=>k335 hu p3 p4
   let p6:=nn (fun hu=>k36 a3 p5 hu)
   let p7:=fun hu=>k242 p6 hu
   let p8:=nn (fun hu=>k39 hu a2 p7)
   let p9:=fun hu=>k149 hu p8
   let p10:=fun hu=>k211 hu p6
   let p11:=nn (fun hu=>k24 p3 hu p10)
   let p12:=fun hu=>k147 hu p11
   let p13:=fun hu=>k154 hu a0
   k15 p9 p12 p13
  have k337:c 40 = 1 → c 12 ≠ 0 → c 29 ≠ 1 → c 27 ≠ 0 → c 20 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k336 hu a0 a2 a3
   let p1:=nn (fun hu=>k60 hu a5 p0)
   let p2:=nn (fun hu=>k334 p1 hu a1)
   let p3:=fun hu=>k83 p2 hu
   let p4:=fun hu=>k143 hu p1
   let p5:=fun hu=>k141 hu a0
   let p6:=nn (fun hu=>k14 p4 p5 hu)
   let p7:=fun hu=>k139 p6 hu
   k27 a4 p3 p7
  have k338:c 40 = 2 → c 29 ≠ 1 → c 24 ≠ 1 → c 27 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k231 hu a0
   let p1:=nn (fun hu=>k32 hu a2 p0)
   let p2:=fun hu=>k202 hu p1
   let p3:=fun hu=>k318 hu
   let p4:=nn (fun hu=>k23 p2 hu p3)
   let p5:=fun hu=>k201 p4 hu
   let p6:=fun hu=>k216 hu a0
   let p7:=nn (fun hu=>k26 hu p5 p6)
   let p8:=fun hu=>k206 hu p7
   let p9:=fun hu=>k335 hu p8 p5
   let p10:=nn (fun hu=>k36 a3 p9 hu)
   let p11:=fun hu=>k211 hu p10
   let p12:=nn (fun hu=>k24 p8 hu p11)
   let p13:=fun hu=>k184 hu p12
   let p14:=fun hu=>k188 hu a0
   let p15:=nn (fun hu=>k20 hu p13 p14)
   let p16:=fun hu=>k189 p15 hu
   let p17:=fun hu=>k242 p10 hu
   let p18:=nn (fun hu=>k39 hu a1 p17)
   let p19:=fun hu=>k149 hu p18
   let p20:=fun hu=>k147 hu p12
   let p21:=nn (fun hu=>k15 p19 p20 hu)
   let p22:=fun hu=>k154 p21 hu
   k60 p16 a4 p22
  have k339:c 36 = 0 → c 34 ≠ 0 → c 6 ≠ 2 → c 33 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k9 p0 hu a2)
   let p2:=fun hu=>k120 p1 hu
   let p3:=fun hu=>k254 hu a0
   let p4:=nn (fun hu=>k44 p3 a4 hu)
   let p5:=fun hu=>k133 hu p4
   let p6:=nn (fun hu=>k12 hu p2 p5)
   let p7:=fun hu=>k134 p6 hu
   let p8:=fun hu=>k123 p1 hu
   let p9:=nn (fun hu=>k49 a1 p8 hu)
   let p10:=fun hu=>k265 hu p9
   k48 p7 a3 p10
  have k340:c 2 = 0 → c 39 ≠ 0 → c 4 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k90 a0 hu
   let p1:=nn (fun hu=>k34 p0 hu a3)
   let p2:=fun hu=>k235 p1 hu
   let p3:=fun hu=>k87 a0 hu
   let p4:=nn (fun hu=>k7 p3 a2 hu)
   let p5:=fun hu=>k110 p4 hu
   k57 a1 p2 p5
  have k341:c 44 = 2 → c 45 = 1 → c 46 = 1 → c 26 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 hu a1
   let p1:=fun hu=>k277 hu a1
   let p2:=fun hu=>k332 hu a0 a4
   let p3:=fun hu=>k326 hu a1 a2 a3
   let p4:=nn (fun hu=>k62 hu p2 p3)
   let p5:=fun hu=>k282 hu p4
   let p6:=fun hu=>k112 hu a1
   let p7:=fun hu=>k340 hu p5 p6 a3
   let p8:=fun hu=>k97 hu a2
   let p9:=nn (fun hu=>k4 p7 p8 hu)
   let p10:=fun hu=>k95 p9 hu
   let p11:=nn (fun hu=>k56 hu p1 p10)
   let p12:=fun hu=>k257 hu p11
   let p13:=fun hu=>k261 hu a2
   let p14:=nn (fun hu=>k44 p12 p13 hu)
   let p15:=fun hu=>k256 p14 hu
   let p16:=nn (fun hu=>k54 hu p0 p15)
   let p17:=fun hu=>k102 hu p4
   let p18:=fun hu=>k106 hu a1
   let p19:=nn (fun hu=>k6 p17 p18 hu)
   let p20:=fun hu=>k101 p19 hu
   let p21:=fun hu=>k267 hu a1
   let p22:=nn (fun hu=>k339 p16 hu p20 p21 p13)
   let p23:=fun hu=>k180 hu p22
   let p24:=fun hu=>k170 hu p4
   let p25:=fun hu=>k175 hu a0
   let p26:=nn (fun hu=>k17 p24 hu p25)
   let p27:=fun hu=>k165 p26 hu
   let p28:=fun hu=>k220 hu p4
   let p29:=fun hu=>k333 hu p23 p27 p28 a4
   let p30:=fun hu=>k168 p26 hu
   let p31:=fun hu=>k243 hu p4
   let p32:=fun hu=>k337 hu p23 p30 p31 p28 a4
   let p33:=fun hu=>k338 hu p30 p27 p31 a4
   k58 p29 p32 p33
  have k342:c 40 = 2 → c 27 ≠ 0 → c 44 = 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k76 hu a2
   let p1:=fun hu=>k204 hu a2
   let p2:=fun hu=>k318 hu
   let p3:=nn (fun hu=>k23 p1 hu p2)
   let p4:=fun hu=>k203 p3 hu
   let p5:=nn (fun hu=>k338 a0 hu p4 a1 a3)
   let p6:=fun hu=>k72 hu p5
   let p7:=nn (fun hu=>k2 p0 p6 hu)
   let p8:=fun hu=>k75 p7 hu
   let p9:=nn (fun hu=>k60 hu a3 p8)
   let p10:=fun hu=>k189 hu p9
   let p11:=fun hu=>k201 p3 hu
   let p12:=fun hu=>k216 hu a0
   let p13:=nn (fun hu=>k26 hu p11 p12)
   let p14:=fun hu=>k206 hu p13
   let p15:=fun hu=>k241 hu p5
   let p16:=nn (fun hu=>k36 a1 p15 hu)
   let p17:=fun hu=>k211 hu p16
   let p18:=nn (fun hu=>k24 p14 hu p17)
   let p19:=fun hu=>k184 hu p18
   let p20:=fun hu=>k188 hu a0
   k20 p10 p19 p20
  have k343:c 43 = 0 → c 44 = 0 → c 38 ≠ 1 → c 36 ≠ 1 → c 33 ≠ 1 → c 4 ≠ 1 → c 3 ≠ 1 → c 46 = 1 → c 26 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k220 hu a0
   let p1:=fun hu=>k76 hu a1
   let p2:=fun hu=>k282 hu a0
   let p3:=fun hu=>k340 hu p2 a5 a8
   let p4:=fun hu=>k97 hu a7
   let p5:=nn (fun hu=>k4 p3 p4 hu)
   let p6:=fun hu=>k95 p5 hu
   let p7:=nn (fun hu=>k56 hu a2 p6)
   let p8:=fun hu=>k257 hu p7
   let p9:=fun hu=>k261 hu a7
   let p10:=nn (fun hu=>k44 p8 p9 hu)
   let p11:=fun hu=>k256 p10 hu
   let p12:=nn (fun hu=>k54 hu a3 p11)
   let p13:=fun hu=>k102 hu a0
   let p14:=nn (fun hu=>k6 p13 a6 hu)
   let p15:=fun hu=>k101 p14 hu
   let p16:=nn (fun hu=>k339 p12 hu p15 a4 p9)
   let p17:=fun hu=>k180 hu p16
   let p18:=fun hu=>k204 hu a1
   let p19:=fun hu=>k318 hu
   let p20:=nn (fun hu=>k23 p18 hu p19)
   let p21:=fun hu=>k203 p20 hu
   let p22:=fun hu=>k333 hu p17 p21 p0 a9
   let p23:=fun hu=>k243 hu a0
   let p24:=fun hu=>k342 hu p23 a1 a9
   let p25:=nn (fun hu=>k58 p22 hu p24)
   let p26:=nn (fun hu=>k337 p25 p17 hu p23 p0 a9)
   let p27:=fun hu=>k72 hu p26
   let p28:=nn (fun hu=>k2 p1 p27 hu)
   let p29:=fun hu=>k75 p28 hu
   let p30:=nn (fun hu=>k60 hu a9 p29)
   let p31:=nn (fun hu=>k334 p30 hu p17)
   let p32:=fun hu=>k83 p31 hu
   let p33:=fun hu=>k143 hu p30
   let p34:=fun hu=>k141 hu p25
   let p35:=nn (fun hu=>k14 p33 p34 hu)
   let p36:=fun hu=>k139 p35 hu
   k27 p0 p32 p36
  have k344:c 40 = 1 → c 8 ≠ 2 → c 29 ≠ 2 → c 0 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k141 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a1)
   let p2:=fun hu=>k143 p1 hu
   let p3:=nn (fun hu=>k60 p2 a4 hu)
   let p4:=fun hu=>k75 hu p3
   let p5:=nn (fun hu=>k2 a3 hu p4)
   let p6:=fun hu=>k72 p5 hu
   let p7:=nn (fun hu=>k336 p3 a0 p6 hu)
   let p8:=nn (fun hu=>k39 hu p6 a2)
   k240 p7 p8
  have k345:c 45 = 1 → c 46 = 1 → c 26 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu a3
   let p1:=fun hu=>k289 hu a3
   let p2:=fun hu=>k341 hu a0 a1 a2 p1
   let p3:=nn (fun hu=>k63 hu p0 p2)
   let p4:=fun hu=>k204 hu p3
   let p5:=fun hu=>k318 hu
   let p6:=nn (fun hu=>k23 p4 hu p5)
   let p7:=fun hu=>k201 p6 hu
   let p8:=fun hu=>k203 p6 hu
   let p9:=fun hu=>k173 hu p3
   let p10:=fun hu=>k277 hu a0
   let p11:=fun hu=>k274 hu a0
   let p12:=fun hu=>k267 hu a0
   let p13:=fun hu=>k112 hu a0
   let p14:=fun hu=>k106 hu a0
   let p15:=fun hu=>k343 hu p3 p10 p11 p12 p13 p14 a1 a2 p1
   let p16:=fun hu=>k326 hu a0 a1 a2
   let p17:=nn (fun hu=>k62 p15 hu p16)
   let p18:=fun hu=>k171 hu p17
   let p19:=nn (fun hu=>k17 p9 p18 hu)
   let p20:=fun hu=>k166 p19 hu
   let p21:=nn (fun hu=>k32 hu p8 p20)
   let p22:=fun hu=>k229 p21 hu
   let p23:=fun hu=>k217 hu p21
   let p24:=fun hu=>k221 hu p17
   let p25:=nn (fun hu=>k27 p23 p24 hu)
   let p26:=fun hu=>k139 hu p25
   let p27:=fun hu=>k169 p19 hu
   let p28:=fun hu=>k76 hu p3
   let p29:=fun hu=>k344 hu p26 p27 p28 p1
   let p30:=nn (fun hu=>k58 p22 p29 hu)
   let p31:=fun hu=>k216 hu p30
   let p32:=nn (fun hu=>k26 hu p7 p31)
   let p33:=fun hu=>k206 hu p32
   let p34:=nn (fun hu=>k342 p30 hu p3 p1)
   let p35:=fun hu=>k240 p34 hu
   let p36:=nn (fun hu=>k39 p35 hu p27)
   let p37:=fun hu=>k72 hu p36
   let p38:=nn (fun hu=>k2 p28 p37 hu)
   let p39:=fun hu=>k75 p38 hu
   let p40:=nn (fun hu=>k60 hu p1 p39)
   let p41:=fun hu=>k189 hu p40
   let p42:=fun hu=>k188 hu p30
   let p43:=nn (fun hu=>k20 p41 hu p42)
   let p44:=fun hu=>k184 p43 hu
   let p45:=fun hu=>k152 hu p40
   let p46:=fun hu=>k150 hu p36
   let p47:=nn (fun hu=>k15 p45 p46 hu)
   let p48:=fun hu=>k148 p47 hu
   k24 p33 p44 p48
  have k346:c 42 = 0 → c 29 = 1 → c 18 ≠ 0 → c 40 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k73 hu a0
   let p1:=fun hu=>k72 hu a1
   let p2:=nn (fun hu=>k2 p0 p1 hu)
   let p3:=fun hu=>k78 p2 hu
   let p4:=nn (fun hu=>k63 hu a4 p3)
   let p5:=fun hu=>k204 hu p4
   let p6:=fun hu=>k318 hu
   let p7:=nn (fun hu=>k23 p5 hu p6)
   let p8:=fun hu=>k203 p7 hu
   let p9:=fun hu=>k173 hu p4
   let p10:=fun hu=>k168 hu a1
   let p11:=nn (fun hu=>k17 p9 p10 hu)
   let p12:=fun hu=>k166 p11 hu
   let p13:=nn (fun hu=>k32 hu p8 p12)
   let p14:=fun hu=>k189 hu a0
   let p15:=fun hu=>k152 hu a0
   let p16:=fun hu=>k150 hu a1
   let p17:=nn (fun hu=>k15 p15 p16 hu)
   let p18:=fun hu=>k148 p17 hu
   let p19:=nn (fun hu=>k24 a2 hu p18)
   let p20:=fun hu=>k184 hu p19
   let p21:=nn (fun hu=>k20 p14 p20 hu)
   let p22:=fun hu=>k188 p21 hu
   let p23:=nn (fun hu=>k58 hu a3 p22)
   k229 p13 p23
  have k347:c 29 = 1 → c 27 = 0 → c 40 ≠ 1 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k226 hu a1
   let p1:=fun hu=>k325 hu
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k213 hu p2
   let p4:=fun hu=>k168 hu a0
   let p5:=fun hu=>k72 hu a0
   let p6:=fun hu=>k209 hu a1
   let p7:=fun hu=>k291 hu a3
   let p8:=fun hu=>k346 hu a0 p6 a2 p7
   let p9:=fun hu=>k289 hu a3
   let p10:=nn (fun hu=>k60 p8 p9 hu)
   let p11:=fun hu=>k75 hu p10
   let p12:=nn (fun hu=>k2 hu p5 p11)
   let p13:=fun hu=>k76 p12 hu
   let p14:=nn (fun hu=>k63 p13 p7 hu)
   let p15:=fun hu=>k175 hu p14
   let p16:=nn (fun hu=>k17 hu p4 p15)
   let p17:=fun hu=>k164 p16 hu
   let p18:=fun hu=>k330 hu p3 p17
   let p19:=nn (fun hu=>k58 hu a2 p18)
   let p20:=fun hu=>k140 hu p19
   let p21:=fun hu=>k40 hu a0
   let p22:=fun hu=>k37 a1 hu
   let p23:=nn (fun hu=>k331 p10 p21 p17 p22 hu)
   let p24:=fun hu=>k138 hu p23
   let p25:=fun hu=>k145 hu p10
   k14 p20 p24 p25
  have k348:c 43 = 2 → c 10 ≠ 0 → c 4 ≠ 0 → c 2 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k16 a1 hu p0)
   let p2:=fun hu=>k156 p1 hu
   let p3:=nn (fun hu=>k34 hu p2 a4)
   let p4:=fun hu=>k234 p3 hu
   let p5:=fun hu=>k284 hu a0
   let p6:=nn (fun hu=>k57 p4 hu p5)
   let p7:=fun hu=>k109 hu p6
   let p8:=fun hu=>k90 hu p3
   let p9:=nn (fun hu=>k4 p8 a3 hu)
   let p10:=fun hu=>k89 p9 hu
   k7 a2 p7 p10
  have k349:c 27 = 0 → c 40 ≠ 1 → c 43 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k62 p0 hu a2)
   let p2:=fun hu=>k171 hu p1
   let p3:=fun hu=>k240 a0 hu
   let p4:=fun hu=>k347 hu a0 a1 a3
   let p5:=nn (fun hu=>k39 p3 p4 hu)
   let p6:=fun hu=>k169 hu p5
   let p7:=nn (fun hu=>k17 hu p2 p6)
   let p8:=fun hu=>k291 hu a3
   let p9:=fun hu=>k289 hu a3
   let p10:=fun hu=>k332 p1 hu p9
   let p11:=nn (fun hu=>k63 hu p8 p10)
   k173 p7 p11
  have k350:c 43 = 1 → c 27 ≠ 0 → c 40 ≠ 1 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu a3
   let p1:=fun hu=>k289 hu a3
   let p2:=fun hu=>k332 a0 hu p1
   let p3:=nn (fun hu=>k63 hu p0 p2)
   let p4:=fun hu=>k342 hu a1 p3 p1
   let p5:=nn (fun hu=>k58 hu a2 p4)
   let p6:=fun hu=>k229 hu p5
   let p7:=fun hu=>k204 hu p3
   let p8:=fun hu=>k318 hu
   let p9:=nn (fun hu=>k23 p7 hu p8)
   let p10:=fun hu=>k203 p9 hu
   let p11:=fun hu=>k173 hu p3
   let p12:=fun hu=>k171 hu a0
   let p13:=nn (fun hu=>k17 p11 p12 hu)
   let p14:=fun hu=>k166 p13 hu
   k32 p6 p10 p14
  have k351:c 4 ≠ 1 → c 39 ≠ 0 → c 4 ≠ 0 → c 2 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k340 hu a1 a0 a4
   let p1:=nn (fun hu=>k7 a2 a0 hu)
   let p2:=fun hu=>k89 hu p1
   k4 p0 a3 p2
  have k352:c 34 = 2 → c 7 ≠ 2 → c 36 ≠ 0 → c 33 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k265 hu a0
   let p1:=nn (fun hu=>k48 a3 hu p0)
   let p2:=fun hu=>k135 hu p1
   let p3:=nn (fun hu=>k12 hu p2 a1)
   let p4:=fun hu=>k119 hu p3
   let p5:=fun hu=>k124 hu a0
   let p6:=nn (fun hu=>k9 p4 hu p5)
   let p7:=fun hu=>k126 p6 hu
   let p8:=fun hu=>k131 p3 hu
   let p9:=nn (fun hu=>k44 p8 a4 hu)
   let p10:=fun hu=>k256 p9 hu
   k54 a2 p7 p10
  have k353:c 44 = 0 → c 12 ≠ 0 → c 20 ≠ 0 → c 27 ≠ 0 → c 40 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 hu a3 a0 a5
   let p1:=nn (fun hu=>k58 hu a4 p0)
   let p2:=fun hu=>k204 hu a0
   let p3:=fun hu=>k318 hu
   let p4:=nn (fun hu=>k23 p2 hu p3)
   let p5:=fun hu=>k203 p4 hu
   k333 p1 a1 p5 a2 a5
  have k354:c 40 ≠ 1 → c 34 ≠ 2 → c 43 ≠ 2 → c 41 ≠ 0 → c 4 ≠ 0 → c 2 ≠ 1 → c 26 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k349 hu a0 a2 a7
   let p1:=fun hu=>k350 hu p0 a0 a7
   let p2:=nn (fun hu=>k62 hu p1 a2)
   let p3:=fun hu=>k282 hu p2
   let p4:=nn (fun hu=>k351 hu p3 a4 a5 a6)
   let p5:=fun hu=>k109 p4 hu
   let p6:=nn (fun hu=>k57 p3 p5 hu)
   let p7:=fun hu=>k281 p6 hu
   let p8:=nn (fun hu=>k59 a3 hu p7)
   let p9:=fun hu=>k270 hu p8
   let p10:=nn (fun hu=>k49 hu p9 a1)
   let p11:=fun hu=>k180 hu p10
   let p12:=fun hu=>k170 hu p2
   let p13:=fun hu=>k220 hu p2
   let p14:=fun hu=>k289 hu a7
   let p15:=fun hu=>k353 hu p11 p13 p0 a0 p14
   let p16:=fun hu=>k291 hu a7
   let p17:=nn (fun hu=>k63 p15 p16 hu)
   let p18:=fun hu=>k175 hu p17
   let p19:=nn (fun hu=>k17 p12 hu p18)
   let p20:=fun hu=>k165 p19 hu
   let p21:=fun hu=>k333 hu p11 p20 p13 p14
   let p22:=fun hu=>k168 p19 hu
   let p23:=fun hu=>k338 hu p22 p20 p0 p14
   k58 p21 a0 p23
  have k355:c 43 = 0 → c 12 ≠ 0 → c 40 = 1 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 hu a3
   let p1:=fun hu=>k291 hu a3
   let p2:=fun hu=>k170 hu a0
   let p3:=fun hu=>k243 hu a0
   let p4:=fun hu=>k220 hu a0
   let p5:=nn (fun hu=>k337 a2 a1 hu p3 p4 p0)
   let p6:=fun hu=>k168 hu p5
   let p7:=nn (fun hu=>k17 p2 p6 hu)
   let p8:=fun hu=>k175 p7 hu
   let p9:=nn (fun hu=>k63 hu p1 p8)
   let p10:=fun hu=>k76 hu p9
   let p11:=fun hu=>k72 hu p5
   let p12:=nn (fun hu=>k2 p10 p11 hu)
   let p13:=fun hu=>k75 p12 hu
   let p14:=nn (fun hu=>k60 hu p0 p13)
   let p15:=fun hu=>k41 p5 hu
   let p16:=nn (fun hu=>k344 a2 hu p15 p10 p0)
   let p17:=fun hu=>k139 p16 hu
   let p18:=nn (fun hu=>k27 p4 hu p17)
   let p19:=fun hu=>k83 hu p18
   k334 p14 p19 a1
  have k356:c 6 = 1 → c 7 ≠ 2 → c 36 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=nn (fun hu=>k12 hu p0 a1)
   let p2:=fun hu=>k131 p1 hu
   let p3:=fun hu=>k126 a0 hu
   let p4:=nn (fun hu=>k54 a2 p3 hu)
   let p5:=fun hu=>k256 hu p4
   k44 p2 a3 p5
  have k357:c 43 = 1 → c 40 = 1 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k230 hu a1
   let p1:=fun hu=>k291 hu a2
   let p2:=fun hu=>k289 hu a2
   let p3:=fun hu=>k332 a0 hu p2
   let p4:=nn (fun hu=>k63 hu p1 p3)
   let p5:=fun hu=>k173 hu p4
   let p6:=fun hu=>k171 hu a0
   let p7:=nn (fun hu=>k17 p5 p6 hu)
   let p8:=fun hu=>k166 p7 hu
   let p9:=nn (fun hu=>k32 hu p0 p8)
   let p10:=fun hu=>k217 hu p9
   let p11:=fun hu=>k221 hu a0
   let p12:=fun hu=>k169 p7 hu
   let p13:=fun hu=>k76 hu p4
   let p14:=nn (fun hu=>k344 a1 hu p12 p13 p2)
   let p15:=fun hu=>k139 p14 hu
   k27 p10 p11 p15
  have k358:c 34 ≠ 2 → c 43 ≠ 2 → c 48 = 1 → c 41 ≠ 0 → c 4 ≠ 0 → c 2 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k354 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k357 hu p0 a2
   let p2:=nn (fun hu=>k62 hu p1 a1)
   let p3:=nn (fun hu=>k355 p2 hu p0 a2)
   let p4:=fun hu=>k180 p3 hu
   let p5:=nn (fun hu=>k49 p4 hu a0)
   let p6:=fun hu=>k270 p5 hu
   let p7:=fun hu=>k282 hu p2
   let p8:=nn (fun hu=>k351 hu p7 a4 a5 a6)
   let p9:=fun hu=>k109 p8 hu
   let p10:=nn (fun hu=>k57 p7 p9 hu)
   let p11:=fun hu=>k281 p10 hu
   k59 a3 p6 p11
  have k359:c 46 = 1 → c 47 = 2 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 hu a1
   let p1:=fun hu=>k345 hu a0 p0 a2
   let p2:=fun hu=>k294 hu a1
   let p3:=nn (fun hu=>k64 hu p1 p2)
   let p4:=fun hu=>k161 hu p3
   let p5:=fun hu=>k111 hu p3
   let p6:=fun hu=>k97 hu a0
   let p7:=fun hu=>k348 hu p4 p5 p6 p0
   let p8:=fun hu=>k285 hu p3
   let p9:=nn (fun hu=>k358 hu p7 a2 p8 p5 p6 p0)
   let p10:=fun hu=>k248 hu p3
   let p11:=fun hu=>k252 hu a0
   let p12:=nn (fun hu=>k42 p10 p11 hu)
   let p13:=fun hu=>k130 hu p12
   let p14:=fun hu=>k273 hu p3
   let p15:=fun hu=>k266 hu p3
   let p16:=fun hu=>k261 hu a0
   k352 p9 p13 p14 p15 p16
  have k360:c 36 = 2 → c 6 ≠ 1 → c 7 ≠ 2 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k9 hu a1 p0)
   let p2:=fun hu=>k119 p1 hu
   let p3:=fun hu=>k256 hu a0
   let p4:=nn (fun hu=>k44 a3 hu p3)
   let p5:=fun hu=>k132 hu p4
   k12 p2 p5 a2
  have k361:c 43 = 1 → c 43 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 a0 hu a2
   let p1:=fun hu=>k349 hu p0 a1 a2
   k350 a0 p1 p0 a2
  have k362:c 12 ≠ 0 → c 40 ≠ 1 → c 43 = 0 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k170 hu a2
   let p1:=fun hu=>k220 hu a2
   let p2:=fun hu=>k243 hu a2
   let p3:=fun hu=>k289 hu a3
   let p4:=fun hu=>k353 hu a0 p1 p2 a1 p3
   let p5:=fun hu=>k291 hu a3
   let p6:=nn (fun hu=>k63 p4 p5 hu)
   let p7:=fun hu=>k175 hu p6
   let p8:=nn (fun hu=>k17 p0 hu p7)
   let p9:=fun hu=>k165 p8 hu
   let p10:=fun hu=>k333 hu a0 p9 p1 p3
   let p11:=fun hu=>k168 p8 hu
   let p12:=fun hu=>k338 hu p11 p9 p2 p3
   k58 p10 a1 p12
  have k363:c 6 ≠ 1 → c 6 ≠ 2 → c 7 ≠ 2 → c 36 ≠ 1 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k9 hu a0 a1)
   let p1:=fun hu=>k125 p0 hu
   let p2:=fun hu=>k360 hu a0 a2 a4
   k54 p1 a3 p2
  have k364:c 12 ≠ 0 → c 43 = 0 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k355 a1 a0 hu a2
   k362 a0 p0 a1 a2
  have k365:c 36 = 0 → c 6 ≠ 1 → c 3 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 a0 hu
   let p1:=nn (fun hu=>k64 p0 hu a3)
   let p2:=fun hu=>k106 hu p1
   let p3:=fun hu=>k125 hu a0
   let p4:=nn (fun hu=>k9 p3 a1 hu)
   let p5:=fun hu=>k101 hu p4
   k6 a2 p2 p5
  have k366:c 6 = 2 → c 34 ≠ 2 → c 43 ≠ 2 → c 47 = 2 → c 48 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k361 hu a2 a4
   let p1:=nn (fun hu=>k62 hu p0 a2)
   let p2:=fun hu=>k102 hu p1
   let p3:=fun hu=>k101 hu a0
   let p4:=nn (fun hu=>k6 p2 hu p3)
   let p5:=fun hu=>k106 p4 hu
   let p6:=fun hu=>k294 hu a3
   let p7:=nn (fun hu=>k64 hu p5 p6)
   let p8:=fun hu=>k285 hu p7
   let p9:=fun hu=>k111 hu p7
   let p10:=fun hu=>k239 hu a3
   let p11:=nn (fun hu=>k358 a1 a2 a4 p8 p9 hu p10)
   let p12:=fun hu=>k276 hu p7
   let p13:=fun hu=>k359 hu a3 a4
   let p14:=fun hu=>k297 hu a3
   let p15:=nn (fun hu=>k66 hu p13 p14)
   let p16:=fun hu=>k260 hu p15
   let p17:=fun hu=>k11 hu a0
   let p18:=fun hu=>k365 hu p17 p2 p6
   let p19:=fun hu=>k127 a0 hu
   let p20:=nn (fun hu=>k54 p18 hu p19)
   let p21:=fun hu=>k255 hu p20
   let p22:=nn (fun hu=>k44 p16 p21 hu)
   let p23:=fun hu=>k259 p22 hu
   let p24:=nn (fun hu=>k56 p12 hu p23)
   k94 p11 p24
  have k367:c 45 = 0 → c 34 ≠ 2 → c 43 ≠ 2 → c 47 = 2 → c 48 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k361 hu a2 a4
   let p1:=nn (fun hu=>k62 hu p0 a2)
   let p2:=nn (fun hu=>k364 hu p1 a4)
   let p3:=fun hu=>k180 p2 hu
   let p4:=nn (fun hu=>k49 p3 hu a1)
   let p5:=fun hu=>k123 hu p4
   let p6:=fun hu=>k366 hu a1 a2 a3 a4
   let p7:=fun hu=>k359 hu a3 a4
   let p8:=fun hu=>k297 hu a3
   let p9:=nn (fun hu=>k66 hu p7 p8)
   let p10:=fun hu=>k260 hu p9
   let p11:=fun hu=>k276 hu a0
   let p12:=fun hu=>k285 hu a0
   let p13:=fun hu=>k111 hu a0
   let p14:=fun hu=>k239 hu a3
   let p15:=nn (fun hu=>k358 a1 a2 a4 p12 p13 hu p14)
   let p16:=fun hu=>k94 p15 hu
   let p17:=nn (fun hu=>k56 p11 p16 hu)
   let p18:=fun hu=>k259 hu p17
   let p19:=nn (fun hu=>k44 p10 hu p18)
   let p20:=fun hu=>k255 p19 hu
   let p21:=nn (fun hu=>k363 p5 p6 hu p20 p10)
   let p22:=fun hu=>k266 hu a0
   let p23:=fun hu=>k264 hu p4
   let p24:=nn (fun hu=>k48 p22 p23 hu)
   k136 p21 p24
  have k368:c 34 ≠ 2 → c 43 ≠ 2 → c 47 = 2 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k366 hu a0 a1 a2 a3
   let p1:=fun hu=>k359 hu a2 a3
   let p2:=fun hu=>k297 hu a2
   let p3:=nn (fun hu=>k66 hu p1 p2)
   let p4:=fun hu=>k251 hu p3
   let p5:=fun hu=>k367 hu a0 a1 a2 a3
   let p6:=fun hu=>k294 hu a2
   let p7:=nn (fun hu=>k64 p5 hu p6)
   let p8:=fun hu=>k249 hu p7
   let p9:=nn (fun hu=>k42 p4 p8 hu)
   let p10:=fun hu=>k130 hu p9
   let p11:=fun hu=>k274 hu p7
   let p12:=fun hu=>k260 hu p3
   let p13:=nn (fun hu=>k363 hu p0 p10 p11 p12)
   let p14:=fun hu=>k361 hu a1 a3
   let p15:=nn (fun hu=>k62 hu p14 a1)
   let p16:=nn (fun hu=>k364 hu p15 a3)
   let p17:=fun hu=>k180 p16 hu
   let p18:=nn (fun hu=>k49 p17 hu a0)
   k123 p13 p18
  have k369:c 45 = 1 → c 34 = 2 → c 46 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k124 hu a1
   let p1:=fun hu=>k251 hu a2
   let p2:=fun hu=>k249 hu a0
   let p3:=nn (fun hu=>k42 p1 p2 hu)
   let p4:=fun hu=>k130 hu p3
   let p5:=fun hu=>k274 hu a0
   let p6:=fun hu=>k260 hu a2
   let p7:=nn (fun hu=>k363 hu p0 p4 p5 p6)
   let p8:=fun hu=>k267 hu a0
   let p9:=fun hu=>k265 hu a1
   let p10:=nn (fun hu=>k48 hu p8 p9)
   let p11:=fun hu=>k134 hu p10
   let p12:=nn (fun hu=>k12 p11 hu p4)
   k120 p7 p12
  have k370:c 43 ≠ 2 → c 47 = 2 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k368 hu a0 a1 a2)
   let p1:=fun hu=>k359 hu a1 a2
   let p2:=fun hu=>k297 hu a1
   let p3:=nn (fun hu=>k66 hu p1 p2)
   let p4:=fun hu=>k369 hu p0 p3
   let p5:=fun hu=>k294 hu a1
   let p6:=nn (fun hu=>k64 hu p4 p5)
   let p7:=fun hu=>k273 hu p6
   let p8:=fun hu=>k266 hu p6
   let p9:=fun hu=>k276 hu p6
   let p10:=fun hu=>k96 hu p3
   let p11:=fun hu=>k111 hu p6
   let p12:=fun hu=>k361 hu a0 a2
   let p13:=nn (fun hu=>k62 hu p12 a0)
   let p14:=fun hu=>k282 hu p13
   let p15:=fun hu=>k285 hu p6
   let p16:=fun hu=>k271 p0 hu
   let p17:=nn (fun hu=>k59 p15 hu p16)
   let p18:=fun hu=>k280 hu p17
   let p19:=nn (fun hu=>k57 p14 p18 hu)
   let p20:=fun hu=>k110 hu p19
   let p21:=nn (fun hu=>k7 p11 hu p20)
   let p22:=fun hu=>k88 hu p21
   let p23:=nn (fun hu=>k4 p10 p22 hu)
   let p24:=fun hu=>k95 p23 hu
   let p25:=nn (fun hu=>k56 p9 hu p24)
   let p26:=fun hu=>k258 hu p25
   let p27:=nn (fun hu=>k352 p0 hu p7 p8 p26)
   let p28:=fun hu=>k260 hu p3
   let p29:=nn (fun hu=>k44 p28 p26 hu)
   k133 p27 p29
  have k371:c 45 = 0 → c 43 = 2 → c 31 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k266 hu a0
   let p1:=fun hu=>k273 hu a0
   let p2:=fun hu=>k276 hu a0
   let p3:=fun hu=>k161 hu a0
   let p4:=fun hu=>k111 hu a0
   let p5:=nn (fun hu=>k348 a1 p3 p4 hu a3)
   let p6:=fun hu=>k94 p5 hu
   let p7:=nn (fun hu=>k56 p2 p6 hu)
   let p8:=fun hu=>k259 hu p7
   let p9:=nn (fun hu=>k44 a2 hu p8)
   let p10:=fun hu=>k255 p9 hu
   let p11:=nn (fun hu=>k54 p1 p10 hu)
   let p12:=fun hu=>k105 hu a0
   let p13:=fun hu=>k104 hu a1
   let p14:=nn (fun hu=>k6 p12 hu p13)
   let p15:=fun hu=>k100 p14 hu
   let p16:=nn (fun hu=>k360 p11 p15 hu a2)
   let p17:=fun hu=>k136 p16 hu
   let p18:=nn (fun hu=>k48 p0 hu p17)
   let p19:=fun hu=>k127 hu p11
   let p20:=nn (fun hu=>k9 hu p15 p19)
   let p21:=fun hu=>k122 p20 hu
   let p22:=fun hu=>k285 hu a0
   let p23:=fun hu=>k91 p5 hu
   let p24:=nn (fun hu=>k34 hu p23 a3)
   let p25:=fun hu=>k234 p24 hu
   let p26:=fun hu=>k284 hu a1
   let p27:=nn (fun hu=>k57 p25 hu p26)
   let p28:=fun hu=>k280 p27 hu
   let p29:=nn (fun hu=>k59 p22 p28 hu)
   let p30:=fun hu=>k271 hu p29
   let p31:=nn (fun hu=>k49 p21 hu p30)
   k264 p18 p31
  have k372:c 47 = 2 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k370 hu a0 a1)
   let p1:=fun hu=>k359 hu a0 a1
   let p2:=fun hu=>k297 hu a0
   let p3:=nn (fun hu=>k66 hu p1 p2)
   let p4:=fun hu=>k260 hu p3
   let p5:=fun hu=>k239 hu a0
   let p6:=fun hu=>k371 hu p0 p4 p5
   let p7:=fun hu=>k294 hu a0
   let p8:=nn (fun hu=>k64 p6 hu p7)
   let p9:=fun hu=>k162 hu p8
   let p10:=fun hu=>k160 hu p0
   let p11:=nn (fun hu=>k16 hu p9 p10)
   let p12:=fun hu=>k155 p11 hu
   let p13:=nn (fun hu=>k34 p12 hu p5)
   let p14:=fun hu=>k235 p13 hu
   let p15:=fun hu=>k284 hu p0
   let p16:=nn (fun hu=>k57 hu p14 p15)
   let p17:=fun hu=>k108 hu p16
   let p18:=fun hu=>k112 hu p8
   let p19:=fun hu=>k96 hu p3
   let p20:=fun hu=>k91 hu p13
   let p21:=nn (fun hu=>k4 p19 p20 hu)
   let p22:=fun hu=>k89 p21 hu
   k7 p17 p18 p22
  have k373:c 20 = 1 → c 9 ≠ 2 → c 18 ≠ 0 → c 19 ≠ 1 → c 1 ≠ 0 → c 40 ≠ 1 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k83 hu a0
   let p1:=nn (fun hu=>k3 a4 p0 hu)
   let p2:=fun hu=>k86 p1 hu
   let p3:=nn (fun hu=>k60 hu a6 p2)
   let p4:=fun hu=>k143 hu p3
   let p5:=fun hu=>k138 hu a0
   let p6:=nn (fun hu=>k14 p4 p5 hu)
   let p7:=fun hu=>k142 p6 hu
   let p8:=nn (fun hu=>k58 hu a5 p7)
   let p9:=fun hu=>k214 hu p8
   let p10:=fun hu=>k152 hu p3
   let p11:=nn (fun hu=>k15 p10 hu a1)
   let p12:=fun hu=>k147 p11 hu
   let p13:=nn (fun hu=>k24 a2 p12 hu)
   let p14:=fun hu=>k208 p13 hu
   k26 p9 a3 p14
  have k374:c 12 = 0 → c 40 ≠ 1 → c 43 = 2 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 a0 hu
   let p1:=fun hu=>k325 hu
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=fun hu=>k227 p2 hu
   let p4:=fun hu=>k245 hu a2
   let p5:=nn (fun hu=>k36 hu p3 p4)
   let p6:=fun hu=>k209 hu p5
   let p7:=fun hu=>k289 hu a3
   let p8:=fun hu=>k240 p5 hu
   let p9:=fun hu=>k347 hu p5 a1 a3
   let p10:=nn (fun hu=>k39 p8 p9 hu)
   let p11:=fun hu=>k151 hu p10
   let p12:=fun hu=>k213 hu p2
   let p13:=fun hu=>k79 hu a0
   let p14:=fun hu=>k373 hu p11 p6 p12 p13 a1 p7
   let p15:=fun hu=>k222 hu a2
   let p16:=nn (fun hu=>k27 hu p14 p15)
   let p17:=fun hu=>k217 p16 hu
   let p18:=fun hu=>k331 hu p8 p17 p3 p14
   let p19:=nn (fun hu=>k60 hu p7 p18)
   let p20:=fun hu=>k152 hu p19
   let p21:=nn (fun hu=>k15 p20 hu p11)
   let p22:=fun hu=>k147 p21 hu
   let p23:=fun hu=>k330 hu p12 p17
   let p24:=nn (fun hu=>k58 hu a1 p23)
   let p25:=fun hu=>k214 hu p24
   let p26:=nn (fun hu=>k26 p25 p12 hu)
   let p27:=fun hu=>k208 hu p26
   k24 p6 p22 p27
  have k375:c 40 ≠ 1 → c 12 ≠ 2 → c 43 = 2 → c 48 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k374 hu a0 a2 a3
   let p1:=nn (fun hu=>k18 p0 hu a1)
   let p2:=fun hu=>k80 hu p1
   let p3:=fun hu=>k334 hu p2 p0
   let p4:=fun hu=>k289 hu a3
   let p5:=nn (fun hu=>k60 p3 p4 hu)
   let p6:=fun hu=>k86 hu p5
   let p7:=nn (fun hu=>k3 hu p2 p6)
   let p8:=fun hu=>k82 p7 hu
   let p9:=fun hu=>k222 hu a2
   let p10:=nn (fun hu=>k27 p8 hu p9)
   let p11:=fun hu=>k218 p10 hu
   let p12:=fun hu=>k333 hu p0 p11 p8 p4
   let p13:=fun hu=>k179 p1 hu
   let p14:=fun hu=>k325 hu
   let p15:=nn (fun hu=>k30 hu p13 p14)
   let p16:=fun hu=>k226 p15 hu
   let p17:=fun hu=>k245 hu a2
   let p18:=nn (fun hu=>k36 p16 hu p17)
   let p19:=fun hu=>k241 p18 hu
   let p20:=fun hu=>k338 hu p19 p11 p16 p4
   k58 p12 a0 p20
  have k376:c 12 ≠ 0 → c 40 = 1 → c 12 ≠ 2 → c 27 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k18 a0 hu a2)
   let p1:=fun hu=>k179 p0 hu
   let p2:=fun hu=>k325 hu
   let p3:=nn (fun hu=>k30 hu p1 p2)
   let p4:=fun hu=>k226 p3 hu
   let p5:=nn (fun hu=>k36 p4 hu a3)
   let p6:=fun hu=>k80 hu p0
   let p7:=fun hu=>k334 hu p6 a0
   let p8:=nn (fun hu=>k60 p7 a4 hu)
   let p9:=nn (fun hu=>k336 p8 a1 hu p4)
   k241 p5 p9
  have k377:c 42 = 2 → c 1 ≠ 0 → c 8 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k145 hu a0
   let p1:=nn (fun hu=>k14 hu a2 p0)
   let p2:=fun hu=>k137 p1 hu
   let p3:=fun hu=>k86 hu a0
   let p4:=nn (fun hu=>k3 a1 hu p3)
   let p5:=fun hu=>k83 p4 hu
   k27 p2 p5 a3
  have k378:c 12 ≠ 2 → c 43 = 2 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k375 hu a0 a1 a2)
   let p1:=fun hu=>k245 hu a1
   let p2:=fun hu=>k289 hu a2
   let p3:=nn (fun hu=>k376 hu p0 a0 p1 p2)
   let p4:=fun hu=>k178 p3 hu
   let p5:=fun hu=>k325 hu
   let p6:=nn (fun hu=>k30 p4 hu p5)
   let p7:=fun hu=>k227 p6 hu
   let p8:=nn (fun hu=>k36 hu p7 p1)
   let p9:=fun hu=>k240 p8 hu
   let p10:=fun hu=>k79 hu p3
   let p11:=fun hu=>k141 hu p0
   let p12:=fun hu=>k222 hu a1
   let p13:=fun hu=>k377 hu p10 p11 p12
   let p14:=nn (fun hu=>k60 hu p2 p13)
   let p15:=fun hu=>k152 hu p14
   let p16:=fun hu=>k209 hu p8
   let p17:=fun hu=>k189 hu p14
   let p18:=fun hu=>k187 hu p0
   let p19:=nn (fun hu=>k20 p17 p18 hu)
   let p20:=fun hu=>k185 p19 hu
   let p21:=nn (fun hu=>k24 p16 hu p20)
   let p22:=fun hu=>k147 hu p21
   let p23:=nn (fun hu=>k15 p15 p22 hu)
   let p24:=fun hu=>k151 p23 hu
   let p25:=nn (fun hu=>k39 p9 hu p24)
   let p26:=fun hu=>k168 hu p25
   let p27:=fun hu=>k172 hu a1
   let p28:=nn (fun hu=>k17 hu p26 p27)
   let p29:=fun hu=>k173 p28 hu
   let p30:=fun hu=>k291 hu a2
   let p31:=fun hu=>k73 hu p14
   let p32:=fun hu=>k72 hu p25
   let p33:=nn (fun hu=>k2 p31 p32 hu)
   let p34:=fun hu=>k78 p33 hu
   k63 p29 p30 p34
  have k379:c 31 = 1 → c 34 ≠ 2 → c 6 ≠ 0 → c 46 ≠ 0 → c 33 ≠ 1 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=nn (fun hu=>k66 a3 p0 hu)
   let p2:=fun hu=>k253 hu p1
   let p3:=nn (fun hu=>k42 hu a5 p2)
   let p4:=fun hu=>k128 hu p3
   let p5:=fun hu=>k132 hu a0
   let p6:=nn (fun hu=>k12 p4 p5 hu)
   let p7:=fun hu=>k121 hu p6
   let p8:=nn (fun hu=>k9 a2 hu p7)
   let p9:=fun hu=>k327 hu p7 p4 a4
   let p10:=nn (fun hu=>k49 p9 hu a1)
   k123 p8 p10
  have k380:c 31 = 2 → c 45 = 1 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k277 hu a1
   let p1:=fun hu=>k259 a0 hu
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k93 hu p2
   let p4:=fun hu=>k293 a1 hu
   let p5:=fun hu=>k372 hu a2
   let p6:=nn (fun hu=>k68 hu p4 p5)
   let p7:=fun hu=>k295 hu p6
   let p8:=fun hu=>k262 a0 hu
   let p9:=nn (fun hu=>k66 p7 hu p8)
   let p10:=fun hu=>k97 hu p9
   let p11:=nn (fun hu=>k4 p3 p10 hu)
   let p12:=nn (fun hu=>k345 a1 p9 hu a2)
   k92 p11 p12
  have k381:c 43 = 2 → c 45 = 1 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 hu a1
   let p1:=fun hu=>k104 hu a0
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k99 p2 hu
   let p4:=nn (fun hu=>k378 hu a0 a2)
   let p5:=fun hu=>k182 p4 hu
   let p6:=fun hu=>k293 a1 hu
   let p7:=fun hu=>k372 hu a2
   let p8:=nn (fun hu=>k68 hu p6 p7)
   let p9:=fun hu=>k295 hu p8
   let p10:=fun hu=>k267 hu a1
   let p11:=fun hu=>k249 hu a1
   let p12:=fun hu=>k379 hu p5 p3 p9 p10 p11
   let p13:=fun hu=>k380 hu a1 a2
   let p14:=nn (fun hu=>k44 hu p12 p13)
   let p15:=fun hu=>k254 p14 hu
   let p16:=fun hu=>k274 hu a1
   let p17:=nn (fun hu=>k54 p15 p16 hu)
   let p18:=fun hu=>k127 hu p17
   let p19:=nn (fun hu=>k9 p3 hu p18)
   let p20:=fun hu=>k131 hu p14
   let p21:=fun hu=>k327 hu p18 p20 p10
   let p22:=nn (fun hu=>k49 p21 hu p5)
   k123 p19 p22
  have k382:c 45 = 1 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k381 hu a0 a1
   let p1:=fun hu=>k361 hu p0 a1
   let p2:=nn (fun hu=>k62 hu p1 p0)
   let p3:=fun hu=>k282 hu p2
   let p4:=fun hu=>k112 hu a0
   let p5:=fun hu=>k158 hu p2
   let p6:=fun hu=>k162 hu a0
   let p7:=nn (fun hu=>k16 p5 p6 hu)
   let p8:=fun hu=>k157 p7 hu
   let p9:=fun hu=>k340 hu p3 p4 p8
   let p10:=fun hu=>k293 a0 hu
   let p11:=fun hu=>k372 hu a1
   let p12:=nn (fun hu=>k68 hu p10 p11)
   let p13:=fun hu=>k237 hu p12
   let p14:=nn (fun hu=>k34 p13 hu p8)
   let p15:=fun hu=>k91 hu p14
   let p16:=fun hu=>k295 hu p12
   let p17:=fun hu=>k345 a0 hu p8 a1
   let p18:=nn (fun hu=>k66 p16 p17 hu)
   let p19:=fun hu=>k98 hu p18
   k4 p9 p15 p19
  have k383:c 26 = 1 → c 10 ≠ 0 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=fun hu=>k372 hu a2
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k292 hu p2
   let p4:=fun hu=>k382 hu a2
   let p5:=fun hu=>k156 hu a0
   let p6:=nn (fun hu=>k16 a1 p5 hu)
   let p7:=fun hu=>k163 p6 hu
   k64 p3 p4 p7
  have k384:c 2 = 0 → c 46 = 2 → c 26 ≠ 1 → c 34 ≠ 0 → c 39 ≠ 0 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k87 a0 hu
   let p1:=fun hu=>k90 a0 hu
   let p2:=nn (fun hu=>k34 p1 a2 hu)
   let p3:=fun hu=>k236 p2 hu
   let p4:=nn (fun hu=>k57 a4 hu p3)
   let p5:=fun hu=>k109 hu p4
   let p6:=nn (fun hu=>k7 p0 p5 hu)
   let p7:=fun hu=>k113 p6 hu
   let p8:=nn (fun hu=>k64 hu a5 p7)
   let p9:=fun hu=>k248 hu p8
   let p10:=fun hu=>k253 hu a1
   let p11:=nn (fun hu=>k42 p9 hu p10)
   let p12:=fun hu=>k129 hu p11
   let p13:=fun hu=>k266 hu p8
   let p14:=fun hu=>k285 hu p8
   let p15:=fun hu=>k280 p4 hu
   let p16:=nn (fun hu=>k59 p14 p15 hu)
   let p17:=fun hu=>k271 hu p16
   let p18:=nn (fun hu=>k49 a3 hu p17)
   let p19:=fun hu=>k264 hu p18
   let p20:=nn (fun hu=>k48 p13 p19 hu)
   let p21:=fun hu=>k136 hu p20
   let p22:=nn (fun hu=>k12 hu p12 p21)
   let p23:=fun hu=>k131 p22 hu
   let p24:=fun hu=>k262 hu a1
   let p25:=nn (fun hu=>k44 p23 hu p24)
   let p26:=fun hu=>k273 hu p8
   let p27:=fun hu=>k123 hu p18
   let p28:=fun hu=>k360 hu p27 p21 p23
   let p29:=nn (fun hu=>k54 p26 hu p28)
   k255 p25 p29
  have k385:c 45 = 0 → c 41 ≠ 1 → c 46 = 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 hu a0
   let p1:=fun hu=>k253 hu a2
   let p2:=nn (fun hu=>k42 p0 hu p1)
   let p3:=fun hu=>k129 hu p2
   let p4:=fun hu=>k266 hu a0
   let p5:=fun hu=>k285 hu a0
   let p6:=nn (fun hu=>k59 p5 a1 hu)
   let p7:=fun hu=>k271 hu p6
   let p8:=nn (fun hu=>k49 a3 hu p7)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k48 p4 p9 hu)
   let p11:=fun hu=>k136 hu p10
   let p12:=nn (fun hu=>k12 hu p3 p11)
   let p13:=fun hu=>k131 p12 hu
   let p14:=fun hu=>k262 hu a2
   let p15:=nn (fun hu=>k44 p13 hu p14)
   let p16:=fun hu=>k273 hu a0
   let p17:=fun hu=>k123 hu p8
   let p18:=fun hu=>k360 hu p17 p11 p13
   let p19:=nn (fun hu=>k54 p16 hu p18)
   k255 p15 p19
  have k386:c 45 = 2 → c 38 ≠ 1 → c 31 ≠ 2 → c 34 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k278 hu a0
   let p1:=nn (fun hu=>k56 hu a1 p0)
   let p2:=fun hu=>k257 hu p1
   let p3:=nn (fun hu=>k44 p2 hu a2)
   let p4:=fun hu=>k132 hu p3
   let p5:=fun hu=>k255 p3 hu
   let p6:=fun hu=>k275 hu a0
   let p7:=nn (fun hu=>k54 hu p5 p6)
   let p8:=fun hu=>k125 hu p7
   let p9:=fun hu=>k107 hu a0
   let p10:=nn (fun hu=>k6 a4 hu p9)
   let p11:=fun hu=>k100 p10 hu
   let p12:=nn (fun hu=>k9 p8 p11 hu)
   let p13:=fun hu=>k121 p12 hu
   let p14:=nn (fun hu=>k12 hu p4 p13)
   let p15:=fun hu=>k134 p14 hu
   let p16:=fun hu=>k124 p12 hu
   let p17:=nn (fun hu=>k49 a3 hu p16)
   let p18:=fun hu=>k264 hu p17
   let p19:=fun hu=>k268 hu a0
   k48 p15 p18 p19
  have k387:c 46 = 2 → c 26 ≠ 1 → c 34 ≠ 0 → c 39 ≠ 0 → c 3 ≠ 0 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k384 hu a0 a1 a2 a3 a5
   let p1:=fun hu=>k98 hu a0
   let p2:=nn (fun hu=>k4 p0 hu p1)
   let p3:=fun hu=>k94 p2 hu
   let p4:=fun hu=>k262 hu a0
   let p5:=fun hu=>k386 hu p3 p4 a2 a4
   let p6:=nn (fun hu=>k64 hu a5 p5)
   let p7:=nn (fun hu=>k385 p6 hu a0 a2)
   let p8:=fun hu=>k280 hu p7
   let p9:=fun hu=>k111 hu p6
   let p10:=fun hu=>k88 p2 hu
   let p11:=nn (fun hu=>k7 p9 p10 hu)
   let p12:=fun hu=>k110 p11 hu
   k57 a3 p8 p12
  have k388:c 43 = 0 → c 46 ≠ 0 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k158 hu a0
   let p1:=fun hu=>k383 hu p0 a2
   let p2:=nn (fun hu=>k364 hu a0 a2)
   let p3:=fun hu=>k180 p2 hu
   let p4:=fun hu=>k282 hu a0
   let p5:=fun hu=>k102 hu a0
   let p6:=fun hu=>k382 hu a2
   let p7:=fun hu=>k387 hu p1 p3 p4 p5 p6
   let p8:=nn (fun hu=>k66 a1 hu p7)
   let p9:=fun hu=>k97 hu p8
   let p10:=fun hu=>k296 p8 hu
   let p11:=fun hu=>k372 hu a2
   let p12:=nn (fun hu=>k68 hu p10 p11)
   let p13:=fun hu=>k237 hu p12
   let p14:=nn (fun hu=>k34 p13 p1 hu)
   let p15:=fun hu=>k92 hu p14
   let p16:=nn (fun hu=>k4 hu p9 p15)
   let p17:=fun hu=>k87 p16 hu
   let p18:=fun hu=>k236 p14 hu
   let p19:=nn (fun hu=>k57 p4 hu p18)
   let p20:=fun hu=>k109 hu p19
   let p21:=fun hu=>k292 hu p12
   let p22:=nn (fun hu=>k64 p21 p6 hu)
   let p23:=fun hu=>k113 hu p22
   k7 p17 p20 p23
  have k389:c 43 ≠ 2 → c 43 ≠ 0 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k62 a1 hu a0)
   k361 p0 a0 a2
  have k390:c 39 = 1 → c 26 ≠ 0 → c 2 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k109 hu a0
   let p1:=nn (fun hu=>k7 hu p0 a3)
   let p2:=fun hu=>k87 hu p1
   let p3:=fun hu=>k235 hu a0
   let p4:=nn (fun hu=>k34 a1 p3 hu)
   let p5:=fun hu=>k92 hu p4
   k4 p2 a2 p5
  have k391:c 46 = 1 → c 45 = 2 → c 34 ≠ 2 → c 39 ≠ 2 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k261 hu a0
   let p1:=fun hu=>k252 hu a0
   let p2:=fun hu=>k250 hu a1
   let p3:=nn (fun hu=>k42 hu p1 p2)
   let p4:=fun hu=>k128 hu p3
   let p5:=fun hu=>k296 a0 hu
   let p6:=nn (fun hu=>k68 hu p5 a4)
   let p7:=fun hu=>k237 hu p6
   let p8:=fun hu=>k97 hu a0
   let p9:=fun hu=>k113 hu a1
   let p10:=fun hu=>k390 hu p7 p8 p9
   let p11:=nn (fun hu=>k57 hu p10 a3)
   let p12:=fun hu=>k279 p11 hu
   let p13:=fun hu=>k287 hu a1
   let p14:=nn (fun hu=>k59 p12 hu p13)
   let p15:=fun hu=>k270 hu p14
   let p16:=nn (fun hu=>k49 hu p15 a2)
   let p17:=fun hu=>k263 hu p16
   let p18:=fun hu=>k268 hu a1
   let p19:=nn (fun hu=>k48 p17 hu p18)
   let p20:=fun hu=>k135 hu p19
   let p21:=nn (fun hu=>k12 p4 p20 hu)
   let p22:=fun hu=>k133 p21 hu
   let p23:=nn (fun hu=>k44 hu p0 p22)
   let p24:=fun hu=>k254 p23 hu
   let p25:=fun hu=>k122 hu p16
   let p26:=fun hu=>k121 hu p21
   let p27:=nn (fun hu=>k9 p25 hu p26)
   let p28:=fun hu=>k126 p27 hu
   let p29:=fun hu=>k275 hu a1
   k54 p24 p28 p29
  have k392:c 2 ≠ 1 → c 31 ≠ 2 → c 2 ≠ 2 → c 41 ≠ 2 → c 38 ≠ 2 → c 36 ≠ 2 → c 33 ≠ 2 → c 4 ≠ 2 → c 34 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k4 hu a0 a2)
   let p1:=fun hu=>k93 p0 hu
   let p2:=nn (fun hu=>k56 p1 hu a4)
   let p3:=fun hu=>k258 hu p2
   let p4:=nn (fun hu=>k44 hu p3 a1)
   let p5:=fun hu=>k131 hu p4
   let p6:=fun hu=>k90 p0 hu
   let p7:=fun hu=>k390 hu p6 a0 a7
   let p8:=nn (fun hu=>k57 hu p7 a9)
   let p9:=fun hu=>k279 p8 hu
   let p10:=nn (fun hu=>k59 p9 hu a3)
   let p11:=fun hu=>k270 hu p10
   let p12:=nn (fun hu=>k49 hu p11 a8)
   let p13:=fun hu=>k263 hu p12
   let p14:=nn (fun hu=>k48 p13 hu a6)
   let p15:=fun hu=>k135 hu p14
   let p16:=fun hu=>k122 hu p12
   let p17:=fun hu=>k254 p4 hu
   let p18:=nn (fun hu=>k54 p17 hu a5)
   let p19:=fun hu=>k126 hu p18
   let p20:=nn (fun hu=>k9 p16 p19 hu)
   let p21:=fun hu=>k121 p20 hu
   k12 p5 p15 p21
  have k393:c 31 ≠ 2 → c 2 ≠ 2 → c 39 ≠ 2 → c 41 ≠ 2 → c 38 ≠ 2 → c 36 ≠ 2 → c 33 ≠ 2 → c 4 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k392 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p1:=fun hu=>k88 p0 hu
   let p2:=nn (fun hu=>k7 hu p1 a7)
   let p3:=fun hu=>k108 p2 hu
   let p4:=nn (fun hu=>k57 p3 hu a2)
   let p5:=fun hu=>k280 p4 hu
   let p6:=nn (fun hu=>k59 hu p5 a3)
   let p7:=fun hu=>k269 hu p6
   let p8:=nn (fun hu=>k49 p7 hu a8)
   let p9:=fun hu=>k264 hu p8
   let p10:=nn (fun hu=>k48 hu p9 a6)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k94 p0 hu
   let p13:=nn (fun hu=>k56 hu p12 a4)
   let p14:=fun hu=>k257 hu p13
   let p15:=nn (fun hu=>k44 p14 hu a0)
   let p16:=fun hu=>k132 hu p15
   let p17:=fun hu=>k255 p15 hu
   let p18:=nn (fun hu=>k54 hu p17 a5)
   let p19:=fun hu=>k125 hu p18
   let p20:=fun hu=>k123 hu p8
   let p21:=nn (fun hu=>k9 p19 p20 hu)
   let p22:=fun hu=>k121 p21 hu
   k12 p11 p16 p22
  have k394:c 45 = 2 → c 34 ≠ 2 → c 39 ≠ 2 → c 46 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k391 hu a0 a1 a2 a4
   let p1:=nn (fun hu=>k66 a3 p0 hu)
   let p2:=fun hu=>k262 hu p1
   let p3:=fun hu=>k98 hu p1
   let p4:=fun hu=>k287 hu a0
   let p5:=fun hu=>k278 hu a0
   let p6:=fun hu=>k275 hu a0
   let p7:=fun hu=>k268 hu a0
   let p8:=fun hu=>k113 hu a0
   k393 p2 p3 a2 p4 p5 p6 p7 p8 a1
  have k395:c 7 = 2 → c 6 ≠ 1 → c 33 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k121 hu a0
   let p1:=nn (fun hu=>k9 hu a1 p0)
   let p2:=fun hu=>k122 p1 hu
   let p3:=fun hu=>k136 a0 hu
   let p4:=nn (fun hu=>k48 a2 hu p3)
   let p5:=fun hu=>k264 p4 hu
   k49 p2 p5 a3
  have k396:c 46 ≠ 0 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k382 hu a1
   let p1:=fun hu=>k388 hu a0 a1
   let p2:=nn (fun hu=>k389 hu p1 a1)
   let p3:=nn (fun hu=>k378 hu p2 a1)
   let p4:=fun hu=>k182 p3 hu
   let p5:=fun hu=>k284 hu p2
   let p6:=fun hu=>k372 hu a1
   let p7:=fun hu=>k394 hu p4 p5 a0 p6
   let p8:=nn (fun hu=>k64 hu p0 p7)
   let p9:=fun hu=>k248 hu p8
   let p10:=fun hu=>k292 p8 hu
   let p11:=nn (fun hu=>k68 p10 hu p6)
   let p12:=fun hu=>k296 hu p11
   let p13:=nn (fun hu=>k66 a0 p12 hu)
   let p14:=fun hu=>k253 hu p13
   let p15:=nn (fun hu=>k42 p9 hu p14)
   let p16:=fun hu=>k129 hu p15
   let p17:=fun hu=>k105 hu p8
   let p18:=fun hu=>k104 hu p2
   let p19:=nn (fun hu=>k6 p17 hu p18)
   let p20:=fun hu=>k100 p19 hu
   let p21:=fun hu=>k266 hu p8
   let p22:=fun hu=>k395 hu p20 p21 p4
   let p23:=nn (fun hu=>k12 hu p16 p22)
   let p24:=fun hu=>k131 p23 hu
   let p25:=fun hu=>k262 hu p13
   let p26:=nn (fun hu=>k44 p24 hu p25)
   let p27:=fun hu=>k273 hu p8
   let p28:=fun hu=>k360 hu p20 p22 p24
   let p29:=nn (fun hu=>k54 p27 hu p28)
   k255 p26 p29
  have k397:c 45 = 0 → c 43 = 2 → c 34 ≠ 2 → c 46 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k260 hu a3
   let p1:=fun hu=>k273 hu a0
   let p2:=fun hu=>k105 hu a0
   let p3:=fun hu=>k104 hu a1
   let p4:=nn (fun hu=>k6 p2 hu p3)
   let p5:=fun hu=>k100 p4 hu
   let p6:=fun hu=>k266 hu a0
   let p7:=fun hu=>k395 hu p5 p6 a2
   let p8:=fun hu=>k360 hu p5 p7 p0
   let p9:=nn (fun hu=>k54 p1 hu p8)
   let p10:=fun hu=>k255 hu p9
   let p11:=fun hu=>k276 hu a0
   let p12:=fun hu=>k96 hu a3
   let p13:=nn (fun hu=>k371 a0 a1 p0 hu)
   let p14:=fun hu=>k92 hu p13
   let p15:=nn (fun hu=>k4 p12 hu p14)
   let p16:=fun hu=>k94 p15 hu
   let p17:=nn (fun hu=>k56 p11 p16 hu)
   let p18:=fun hu=>k259 hu p17
   k44 p0 p10 p18
  have k398:c 39 = 0 → c 4 ≠ 2 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 hu a0
   let p1:=nn (fun hu=>k396 hu a2)
   let p2:=fun hu=>k295 p1 hu
   let p3:=fun hu=>k372 hu a2
   let p4:=nn (fun hu=>k68 p2 hu p3)
   let p5:=fun hu=>k238 hu p4
   let p6:=fun hu=>k96 hu p1
   let p7:=fun hu=>k108 hu a0
   let p8:=nn (fun hu=>k7 p7 hu a1)
   let p9:=fun hu=>k88 hu p8
   let p10:=nn (fun hu=>k4 p6 p9 hu)
   let p11:=fun hu=>k92 p10 hu
   k34 p0 p5 p11
  have k399:c 12 = 2 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k19 hu a0
   let p1:=fun hu=>k364 p0 hu a1
   let p2:=nn (fun hu=>k389 hu p1 a1)
   let p3:=fun hu=>k182 a0 hu
   let p4:=nn (fun hu=>k396 hu a1)
   let p5:=fun hu=>k397 hu p2 p3 p4
   let p6:=fun hu=>k382 hu a1
   let p7:=nn (fun hu=>k64 p5 p6 hu)
   let p8:=fun hu=>k260 hu p4
   let p9:=fun hu=>k113 hu p7
   let p10:=fun hu=>k398 hu p9 a1
   let p11:=fun hu=>k284 hu p2
   let p12:=nn (fun hu=>k57 p10 hu p11)
   let p13:=fun hu=>k280 p12 hu
   let p14:=fun hu=>k287 hu p7
   let p15:=nn (fun hu=>k59 hu p13 p14)
   let p16:=fun hu=>k269 hu p15
   let p17:=nn (fun hu=>k49 p16 hu p3)
   let p18:=fun hu=>k264 hu p17
   let p19:=fun hu=>k268 hu p7
   let p20:=nn (fun hu=>k48 hu p18 p19)
   let p21:=fun hu=>k134 hu p20
   let p22:=fun hu=>k251 hu p4
   let p23:=fun hu=>k250 hu p7
   let p24:=nn (fun hu=>k42 p22 hu p23)
   let p25:=fun hu=>k129 hu p24
   let p26:=nn (fun hu=>k12 p21 p25 hu)
   let p27:=fun hu=>k133 p26 hu
   let p28:=nn (fun hu=>k44 p8 hu p27)
   let p29:=fun hu=>k258 p28 hu
   let p30:=fun hu=>k123 hu p17
   let p31:=fun hu=>k121 hu p26
   let p32:=nn (fun hu=>k9 hu p30 p31)
   let p33:=fun hu=>k99 hu p32
   k386 p7 p29 p27 p16 p33
  have k400:c 31 ≠ 2 → c 45 = 2 → c 48 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k399 hu a2
   let p1:=fun hu=>k378 p0 hu a2
   let p2:=nn (fun hu=>k389 p1 hu a2)
   let p3:=nn (fun hu=>k364 hu p2 a2)
   let p4:=nn (fun hu=>k396 hu a2)
   let p5:=fun hu=>k260 hu p4
   let p6:=nn (fun hu=>k44 p5 hu a0)
   let p7:=fun hu=>k258 p6 hu
   let p8:=fun hu=>k102 hu p2
   let p9:=nn (fun hu=>k386 a1 p7 a0 hu p8)
   k180 p3 p9
  have k401:c 45 = 2 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k399 hu a1
   let p1:=fun hu=>k378 p0 hu a1
   let p2:=nn (fun hu=>k389 p1 hu a1)
   let p3:=nn (fun hu=>k364 hu p2 a1)
   let p4:=fun hu=>k180 p3 hu
   let p5:=nn (fun hu=>k396 hu a1)
   let p6:=fun hu=>k251 hu p5
   let p7:=fun hu=>k250 hu a0
   let p8:=nn (fun hu=>k42 p6 hu p7)
   let p9:=fun hu=>k129 hu p8
   let p10:=nn (fun hu=>k400 hu a0 a1)
   let p11:=fun hu=>k133 hu p10
   let p12:=nn (fun hu=>k12 hu p9 p11)
   let p13:=fun hu=>k134 p12 hu
   let p14:=fun hu=>k268 hu a0
   let p15:=nn (fun hu=>k48 p13 hu p14)
   let p16:=fun hu=>k264 p15 hu
   let p17:=fun hu=>k119 hu p12
   let p18:=fun hu=>k102 hu p2
   let p19:=fun hu=>k107 hu a0
   let p20:=nn (fun hu=>k6 p18 hu p19)
   let p21:=fun hu=>k100 p20 hu
   let p22:=nn (fun hu=>k9 p17 p21 hu)
   let p23:=fun hu=>k124 p22 hu
   k49 p4 p16 p23
  have k402:c 39 = 1 → c 48 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k382 hu a1
   let p1:=fun hu=>k401 hu a1
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k273 hu p2
   let p4:=nn (fun hu=>k396 hu a1)
   let p5:=fun hu=>k260 hu p4
   let p6:=fun hu=>k276 hu p2
   let p7:=fun hu=>k96 hu p4
   let p8:=fun hu=>k111 hu p2
   let p9:=fun hu=>k109 hu a0
   let p10:=nn (fun hu=>k7 p8 p9 hu)
   let p11:=fun hu=>k89 hu p10
   let p12:=nn (fun hu=>k4 p7 hu p11)
   let p13:=fun hu=>k94 p12 hu
   let p14:=nn (fun hu=>k56 p6 p13 hu)
   let p15:=fun hu=>k259 hu p14
   let p16:=nn (fun hu=>k44 p5 hu p15)
   let p17:=fun hu=>k255 p16 hu
   let p18:=fun hu=>k399 hu a1
   let p19:=fun hu=>k378 p18 hu a1
   let p20:=nn (fun hu=>k389 p19 hu a1)
   let p21:=nn (fun hu=>k364 hu p20 a1)
   let p22:=fun hu=>k180 p21 hu
   let p23:=fun hu=>k285 hu p2
   let p24:=fun hu=>k280 a0 hu
   let p25:=nn (fun hu=>k59 p23 p24 hu)
   let p26:=fun hu=>k271 hu p25
   let p27:=nn (fun hu=>k49 p22 hu p26)
   let p28:=fun hu=>k123 hu p27
   let p29:=fun hu=>k266 hu p2
   let p30:=fun hu=>k395 hu p28 p29 p26
   let p31:=fun hu=>k360 hu p28 p30 p5
   k54 p3 p17 p31
  have k403:c 48 = 1 → False :=fun a0=>
   let p0:=fun hu=>k399 hu a0
   let p1:=fun hu=>k378 p0 hu a0
   let p2:=fun hu=>k382 hu a0
   let p3:=fun hu=>k401 hu a0
   let p4:=nn (fun hu=>k64 hu p2 p3)
   let p5:=fun hu=>k285 hu p4
   let p6:=fun hu=>k111 hu p4
   let p7:=nn (fun hu=>k389 p1 hu a0)
   let p8:=fun hu=>k282 hu p7
   let p9:=fun hu=>k402 hu a0
   let p10:=nn (fun hu=>k57 p8 p9 hu)
   let p11:=fun hu=>k110 hu p10
   let p12:=nn (fun hu=>k7 p6 hu p11)
   let p13:=fun hu=>k88 hu p12
   let p14:=fun hu=>k236 hu p10
   let p15:=nn (fun hu=>k358 hu p1 a0 p5 p6 p13 p14)
   let p16:=fun hu=>k273 hu p4
   let p17:=fun hu=>k266 hu p4
   let p18:=fun hu=>k276 hu p4
   let p19:=nn (fun hu=>k396 hu a0)
   let p20:=fun hu=>k96 hu p19
   let p21:=nn (fun hu=>k4 p20 p13 hu)
   let p22:=fun hu=>k95 p21 hu
   let p23:=nn (fun hu=>k56 p18 hu p22)
   let p24:=fun hu=>k258 hu p23
   let p25:=nn (fun hu=>k352 p15 hu p16 p17 p24)
   let p26:=fun hu=>k260 hu p19
   let p27:=nn (fun hu=>k44 p26 p24 hu)
   k133 p25 p27
  have k404:c 48 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k403 hu
   let p1:=fun hu=>k320 hu
   k70 a0 p0 p1
  have k405:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k288 a0 hu
   k404 p0
  have k406:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k290 a0 hu
   k404 p0
  have k407:c 39 = 2 → c 2 ≠ 2 → c 47 ≠ 0 → c 4 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k110 hu a0
   let p1:=nn (fun hu=>k7 a3 hu p0)
   let p2:=fun hu=>k88 hu p1
   let p3:=nn (fun hu=>k4 hu p2 a1)
   let p4:=fun hu=>k90 p3 hu
   let p5:=fun hu=>k236 hu a0
   let p6:=nn (fun hu=>k34 p4 hu p5)
   let p7:=fun hu=>k238 p6 hu
   let p8:=fun hu=>k96 p3 hu
   let p9:=nn (fun hu=>k66 p8 a4 hu)
   let p10:=fun hu=>k297 p9 hu
   k68 a2 p7 p10
  have k408:c 12 = 0 → c 43 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k79 hu a0
   let p1:=fun hu=>k405 hu
   let p2:=fun hu=>k176 a0 hu
   let p3:=fun hu=>k319 hu
   let p4:=nn (fun hu=>k29 p2 hu p3)
   let p5:=fun hu=>k224 p4 hu
   let p6:=nn (fun hu=>k60 p1 p5 hu)
   let p7:=fun hu=>k86 hu p6
   let p8:=nn (fun hu=>k3 p0 hu p7)
   let p9:=fun hu=>k83 p8 hu
   let p10:=fun hu=>k222 hu a1
   let p11:=nn (fun hu=>k27 hu p9 p10)
   let p12:=fun hu=>k178 a0 hu
   let p13:=fun hu=>k325 hu
   let p14:=nn (fun hu=>k30 p12 hu p13)
   let p15:=fun hu=>k227 p14 hu
   let p16:=fun hu=>k245 hu a1
   let p17:=nn (fun hu=>k36 hu p15 p16)
   let p18:=fun hu=>k240 p17 hu
   let p19:=nn (fun hu=>k331 p6 p18 hu p15 p9)
   k217 p11 p19
  have k409:c 42 = 2 → c 29 ≠ 1 → c 27 ≠ 0 → c 1 ≠ 1 → c 12 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k86 hu a0
   let p1:=nn (fun hu=>k3 hu a3 p0)
   let p2:=fun hu=>k82 p1 hu
   let p3:=nn (fun hu=>k27 p2 hu a5)
   let p4:=fun hu=>k218 p3 hu
   let p5:=fun hu=>k61 hu a0
   let p6:=fun hu=>k333 hu a4 p4 p2 p5
   let p7:=fun hu=>k336 a0 hu a1 a2
   let p8:=fun hu=>k338 hu a1 p4 a2 p5
   k58 p6 p7 p8
  have k410:c 18 ≠ 0 → c 13 ≠ 1 → c 8 ≠ 1 → c 27 = 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k210 hu a3
   let p1:=nn (fun hu=>k24 a0 p0 hu)
   let p2:=fun hu=>k185 hu p1
   let p3:=nn (fun hu=>k20 hu a1 p2)
   let p4:=fun hu=>k186 p3 hu
   let p5:=nn (fun hu=>k335 a3 a0 hu)
   let p6:=fun hu=>k215 p5 hu
   let p7:=nn (fun hu=>k58 p4 p6 hu)
   let p8:=fun hu=>k142 hu p7
   let p9:=nn (fun hu=>k14 hu a2 p8)
   let p10:=fun hu=>k137 p9 hu
   let p11:=fun hu=>k201 hu p5
   let p12:=fun hu=>k318 hu
   let p13:=nn (fun hu=>k23 hu p11 p12)
   let p14:=fun hu=>k202 p13 hu
   let p15:=fun hu=>k231 hu p7
   let p16:=nn (fun hu=>k32 p14 hu p15)
   let p17:=fun hu=>k218 hu p16
   k27 p10 p17 a4
  have k411:c 43 = 2 → c 12 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k406 hu
   let p1:=fun hu=>k408 hu a0
   let p2:=nn (fun hu=>k18 p1 hu a1)
   let p3:=fun hu=>k179 p2 hu
   let p4:=fun hu=>k325 hu
   let p5:=nn (fun hu=>k30 hu p3 p4)
   let p6:=fun hu=>k226 p5 hu
   let p7:=fun hu=>k245 hu a0
   let p8:=nn (fun hu=>k36 p6 hu p7)
   let p9:=fun hu=>k241 p8 hu
   let p10:=fun hu=>k405 hu
   let p11:=fun hu=>k80 hu p2
   let p12:=fun hu=>k222 hu a0
   let p13:=fun hu=>k409 hu p9 p6 p11 p1 p12
   let p14:=nn (fun hu=>k60 p10 hu p13)
   let p15:=fun hu=>k190 hu p14
   let p16:=fun hu=>k144 hu p14
   let p17:=nn (fun hu=>k410 hu p15 p16 p8 p12)
   let p18:=fun hu=>k146 hu p17
   let p19:=fun hu=>k153 hu p14
   let p20:=nn (fun hu=>k15 p18 p19 hu)
   let p21:=fun hu=>k151 p20 hu
   let p22:=nn (fun hu=>k39 hu p9 p21)
   let p23:=fun hu=>k167 hu p22
   let p24:=fun hu=>k172 hu a0
   let p25:=nn (fun hu=>k17 p23 hu p24)
   let p26:=fun hu=>k174 p25 hu
   let p27:=fun hu=>k71 hu p22
   let p28:=fun hu=>k74 hu p14
   let p29:=nn (fun hu=>k2 p27 p28 hu)
   let p30:=fun hu=>k78 p29 hu
   k63 p0 p26 p30
  have k412:c 31 = 1 → c 45 ≠ 1 → c 3 ≠ 0 → c 34 = 2 → c 34 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=fun hu=>k386 hu p0 a5 a4 a2
   let p2:=nn (fun hu=>k64 hu a1 p1)
   let p3:=fun hu=>k285 hu p2
   let p4:=fun hu=>k271 a3 hu
   let p5:=nn (fun hu=>k59 p3 hu p4)
   let p6:=fun hu=>k280 hu p5
   let p7:=fun hu=>k276 hu p2
   let p8:=nn (fun hu=>k56 p7 p0 hu)
   let p9:=fun hu=>k95 hu p8
   let p10:=fun hu=>k292 p2 hu
   let p11:=fun hu=>k111 hu p2
   let p12:=fun hu=>k261 a0 hu
   let p13:=fun hu=>k407 hu p9 p10 p11 p12
   let p14:=nn (fun hu=>k57 hu p6 p13)
   let p15:=fun hu=>k234 hu p14
   let p16:=fun hu=>k161 hu p2
   let p17:=fun hu=>k282 p14 hu
   let p18:=fun hu=>k182 hu a3
   let p19:=fun hu=>k411 hu p18
   let p20:=nn (fun hu=>k62 p17 hu p19)
   let p21:=fun hu=>k159 hu p20
   let p22:=nn (fun hu=>k16 p16 p21 hu)
   let p23:=fun hu=>k157 p22 hu
   let p24:=nn (fun hu=>k34 p15 hu p23)
   let p25:=fun hu=>k91 hu p24
   let p26:=nn (fun hu=>k4 hu p25 p9)
   let p27:=fun hu=>k96 p26 hu
   let p28:=fun hu=>k238 p24 hu
   let p29:=nn (fun hu=>k68 p10 p28 hu)
   let p30:=fun hu=>k297 hu p29
   k66 p27 p12 p30
  have k413:c 43 = 1 → c 46 ≠ 0 → c 45 ≠ 1 → c 3 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k283 hu a0
   let p1:=fun hu=>k103 hu a0
   let p2:=nn (fun hu=>k6 a3 p1 hu)
   let p3:=fun hu=>k107 p2 hu
   let p4:=nn (fun hu=>k64 hu a2 p3)
   let p5:=fun hu=>k248 hu p4
   let p6:=nn (fun hu=>k42 p5 hu a4)
   let p7:=fun hu=>k252 p6 hu
   let p8:=nn (fun hu=>k66 a1 p7 hu)
   let p9:=fun hu=>k98 hu p8
   let p10:=fun hu=>k292 p4 hu
   let p11:=fun hu=>k111 hu p4
   let p12:=fun hu=>k407 hu p9 p10 p11 p7
   let p13:=nn (fun hu=>k57 hu p0 p12)
   let p14:=fun hu=>k234 hu p13
   let p15:=fun hu=>k297 p8 hu
   let p16:=nn (fun hu=>k68 p10 hu p15)
   let p17:=fun hu=>k238 hu p16
   let p18:=fun hu=>k161 hu p4
   let p19:=fun hu=>k159 hu a0
   let p20:=nn (fun hu=>k16 p18 p19 hu)
   let p21:=fun hu=>k157 p20 hu
   k34 p14 p17 p21
  have k414:c 39 = 1 → c 39 ≠ 0 → c 46 ≠ 0 → c 45 ≠ 1 → c 3 ≠ 0 → c 41 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k235 hu a0
   let p1:=fun hu=>k387 hu p0 a6 a1 a4 a3
   let p2:=nn (fun hu=>k66 a2 hu p1)
   let p3:=fun hu=>k97 hu p2
   let p4:=fun hu=>k280 a0 hu
   let p5:=nn (fun hu=>k59 hu p4 a5)
   let p6:=fun hu=>k285 p5 hu
   let p7:=nn (fun hu=>k64 p6 a3 hu)
   let p8:=fun hu=>k113 hu p7
   let p9:=nn (fun hu=>k390 a0 hu p3 p8)
   let p10:=fun hu=>k296 p2 hu
   let p11:=fun hu=>k294 p7 hu
   let p12:=nn (fun hu=>k68 hu p10 p11)
   k237 p9 p12
  have k415:c 45 = 2 → c 26 ≠ 2 → c 39 ≠ 0 → c 10 ≠ 0 → c 46 ≠ 0 → c 45 ≠ 1 → c 3 ≠ 0 → c 34 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k163 hu a0
   let p1:=nn (fun hu=>k16 a3 hu p0)
   let p2:=fun hu=>k156 p1 hu
   let p3:=nn (fun hu=>k34 hu p2 a1)
   let p4:=fun hu=>k237 p3 hu
   let p5:=fun hu=>k387 hu p2 a7 a2 a6 a5
   let p6:=nn (fun hu=>k66 a4 hu p5)
   let p7:=fun hu=>k296 p6 hu
   let p8:=fun hu=>k294 a0 hu
   k68 p4 p7 p8
  have k416:c 45 ≠ 1 → c 3 ≠ 0 → c 34 = 2 → c 34 ≠ 0 → c 7 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k133 a4 hu
   let p1:=fun hu=>k412 hu a0 a1 a2 a3 p0
   let p2:=nn (fun hu=>k44 hu p1 p0)
   let p3:=fun hu=>k260 p2 hu
   let p4:=fun hu=>k130 a4 hu
   let p5:=fun hu=>k413 hu p3 a0 a1 p4
   let p6:=fun hu=>k182 hu a2
   let p7:=fun hu=>k411 hu p6
   let p8:=nn (fun hu=>k62 hu p5 p7)
   let p9:=fun hu=>k282 hu p8
   let p10:=fun hu=>k271 a2 hu
   let p11:=fun hu=>k414 hu p9 p3 a0 a1 p10 a3
   let p12:=nn (fun hu=>k57 p9 p11 hu)
   let p13:=fun hu=>k236 hu p12
   let p14:=fun hu=>k158 hu p8
   let p15:=fun hu=>k415 hu p13 p9 p14 p3 a0 a1 a3
   let p16:=nn (fun hu=>k64 hu a0 p15)
   let p17:=fun hu=>k292 p16 hu
   let p18:=fun hu=>k111 hu p16
   let p19:=fun hu=>k248 hu p16
   let p20:=nn (fun hu=>k42 p19 hu p4)
   let p21:=fun hu=>k252 p20 hu
   let p22:=nn (fun hu=>k407 p12 hu p17 p18 p21)
   let p23:=nn (fun hu=>k66 p3 p21 hu)
   k98 p22 p23
  have k417:c 46 = 2 → c 2 ≠ 0 → c 26 ≠ 2 → c 47 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k297 a0 hu
   let p1:=nn (fun hu=>k68 hu a3 p0)
   let p2:=fun hu=>k237 hu p1
   let p3:=fun hu=>k98 hu a0
   let p4:=nn (fun hu=>k4 a1 hu p3)
   let p5:=fun hu=>k91 p4 hu
   k34 p2 p5 a2
  have k418:c 26 ≠ 2 → c 39 ≠ 0 → c 46 ≠ 0 → c 47 ≠ 1 → c 38 ≠ 1 → c 4 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k340 hu a1 a5 a0
   let p1:=fun hu=>k417 hu p0 a0 a3
   let p2:=nn (fun hu=>k66 a2 hu p1)
   let p3:=fun hu=>k261 hu p2
   let p4:=nn (fun hu=>k44 hu p3 a6)
   let p5:=fun hu=>k257 p4 hu
   let p6:=fun hu=>k97 hu p2
   let p7:=nn (fun hu=>k4 p0 p6 hu)
   let p8:=fun hu=>k95 p7 hu
   k56 p5 a4 p8
  have k419:c 45 = 1 → c 34 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k162 hu a0
   let p1:=fun hu=>k286 hu a0
   let p2:=fun hu=>k271 a1 hu
   let p3:=nn (fun hu=>k59 hu p1 p2)
   let p4:=fun hu=>k279 hu p3
   let p5:=fun hu=>k369 a0 a1 hu
   let p6:=fun hu=>k293 a0 hu
   let p7:=fun hu=>k277 hu a0
   let p8:=fun hu=>k112 hu a0
   let p9:=nn (fun hu=>k418 hu p4 p5 p6 p7 p8 a2)
   let p10:=fun hu=>k157 hu p9
   let p11:=nn (fun hu=>k16 hu p0 p10)
   let p12:=fun hu=>k158 p11 hu
   let p13:=fun hu=>k236 p9 hu
   let p14:=nn (fun hu=>k57 p4 hu p13)
   let p15:=fun hu=>k283 p14 hu
   let p16:=fun hu=>k182 hu a1
   let p17:=fun hu=>k411 hu p16
   k62 p12 p15 p17
  have k420:c 26 ≠ 2 → c 2 ≠ 0 → c 46 ≠ 1 → c 26 ≠ 0 → c 47 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k34 a3 hu a0)
   let p1:=fun hu=>k238 p0 hu
   let p2:=fun hu=>k417 hu a1 a0 p1
   let p3:=nn (fun hu=>k66 hu a2 p2)
   let p4:=nn (fun hu=>k68 hu p1 a4)
   k295 p3 p4
  have k421:c 34 = 2 → c 34 ≠ 0 → c 7 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k133 a2 hu
   let p1:=fun hu=>k419 hu a0 p0
   let p2:=nn (fun hu=>k416 p1 hu a0 a1 a2)
   let p3:=fun hu=>k102 p2 hu
   let p4:=fun hu=>k182 hu a0
   let p5:=fun hu=>k411 hu p4
   let p6:=nn (fun hu=>k62 p3 hu p5)
   let p7:=fun hu=>k283 hu p6
   let p8:=fun hu=>k99 p2 hu
   let p9:=fun hu=>k121 hu a2
   let p10:=nn (fun hu=>k9 p8 hu p9)
   let p11:=fun hu=>k126 p10 hu
   let p12:=fun hu=>k105 p2 hu
   let p13:=nn (fun hu=>k64 p12 p1 hu)
   let p14:=fun hu=>k275 hu p13
   let p15:=nn (fun hu=>k54 hu p11 p14)
   let p16:=fun hu=>k254 hu p15
   let p17:=nn (fun hu=>k44 p16 hu p0)
   let p18:=fun hu=>k258 p17 hu
   let p19:=fun hu=>k278 hu p13
   let p20:=nn (fun hu=>k56 hu p18 p19)
   let p21:=fun hu=>k93 hu p20
   let p22:=fun hu=>k261 p17 hu
   let p23:=fun hu=>k159 hu p6
   let p24:=fun hu=>k163 hu p13
   let p25:=nn (fun hu=>k16 hu p23 p24)
   let p26:=fun hu=>k155 p25 hu
   let p27:=fun hu=>k294 p13 hu
   let p28:=nn (fun hu=>k420 hu p21 p22 p26 p27)
   let p29:=fun hu=>k236 p28 hu
   let p30:=nn (fun hu=>k57 hu p7 p29)
   let p31:=fun hu=>k108 hu p30
   let p32:=fun hu=>k92 hu p28
   let p33:=nn (fun hu=>k4 p21 hu p32)
   let p34:=fun hu=>k88 p33 hu
   let p35:=fun hu=>k113 hu p13
   k7 p31 p34 p35
  have k422:c 42 ≠ 1 → c 43 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k405 hu
   let p1:=nn (fun hu=>k60 p0 a0 hu)
   let p2:=fun hu=>k406 hu
   let p3:=fun hu=>k332 a1 hu a0
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k77 hu p4
   let p6:=fun hu=>k75 hu p1
   let p7:=nn (fun hu=>k2 hu p5 p6)
   let p8:=fun hu=>k71 p7 hu
   let p9:=fun hu=>k205 hu p4
   let p10:=fun hu=>k318 hu
   let p11:=nn (fun hu=>k23 hu p9 p10)
   let p12:=fun hu=>k202 p11 hu
   let p13:=fun hu=>k244 hu a1
   let p14:=fun hu=>k221 hu a1
   k331 p1 p8 p12 p13 p14
  have k423:c 24 ≠ 0 → c 29 ≠ 0 → c 40 ≠ 0 → c 8 ≠ 2 → c 13 ≠ 1 → c 27 ≠ 1 → c 20 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k329 hu a3 a0 a6
   let p1:=nn (fun hu=>k58 a2 p0 hu)
   let p2:=nn (fun hu=>k330 p1 hu a0)
   let p3:=nn (fun hu=>k328 p2 hu a1 a5)
   let p4:=fun hu=>k188 hu p1
   let p5:=nn (fun hu=>k20 hu a4 p4)
   let p6:=fun hu=>k183 p5 hu
   let p7:=fun hu=>k207 hu p2
   let p8:=nn (fun hu=>k24 p6 p7 hu)
   k148 p3 p8
  have k424:c 24 = 0 → c 11 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k406 hu
   let p1:=fun hu=>k202 hu a0
   let p2:=fun hu=>k318 hu
   let p3:=nn (fun hu=>k23 p1 hu p2)
   let p4:=fun hu=>k205 p3 hu
   let p5:=fun hu=>k164 hu a0
   let p6:=nn (fun hu=>k17 p5 a1 hu)
   let p7:=fun hu=>k175 p6 hu
   k63 p0 p4 p7
  have k425:c 43 = 1 → c 12 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k422 hu a0)
   let p1:=fun hu=>k190 hu p0
   let p2:=fun hu=>k144 hu p0
   let p3:=fun hu=>k85 hu p0
   let p4:=fun hu=>k224 hu p0
   let p5:=fun hu=>k319 hu
   let p6:=nn (fun hu=>k29 hu p4 p5)
   let p7:=fun hu=>k176 hu p6
   let p8:=nn (fun hu=>k18 p7 a1 hu)
   let p9:=fun hu=>k81 hu p8
   let p10:=nn (fun hu=>k3 hu p3 p9)
   let p11:=fun hu=>k82 p10 hu
   let p12:=fun hu=>k221 hu a0
   let p13:=nn (fun hu=>k27 p11 p12 hu)
   let p14:=fun hu=>k139 hu p13
   let p15:=nn (fun hu=>k14 hu p2 p14)
   let p16:=fun hu=>k140 p15 hu
   let p17:=fun hu=>k171 hu a0
   let p18:=fun hu=>k424 hu p17
   let p19:=fun hu=>k329 hu p14 p18 p12
   let p20:=nn (fun hu=>k58 p16 p19 hu)
   let p21:=fun hu=>k188 hu p20
   let p22:=nn (fun hu=>k20 hu p1 p21)
   let p23:=fun hu=>k183 p22 hu
   let p24:=nn (fun hu=>k330 p20 hu p18)
   let p25:=fun hu=>k207 hu p24
   let p26:=fun hu=>k244 hu a0
   let p27:=nn (fun hu=>k423 p18 hu p16 p14 p1 p26 p12)
   let p28:=fun hu=>k149 hu p27
   let p29:=fun hu=>k153 hu p0
   let p30:=nn (fun hu=>k15 p28 p29 hu)
   let p31:=fun hu=>k148 p30 hu
   k24 p23 p25 p31
  have k426:c 45 = 2 → c 26 = 2 → c 34 ≠ 2 → c 7 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k133 a3 hu
   let p1:=fun hu=>k92 hu a1
   let p2:=fun hu=>k236 a1 hu
   let p3:=fun hu=>k287 hu a0
   let p4:=fun hu=>k278 hu a0
   let p5:=fun hu=>k275 hu a0
   let p6:=fun hu=>k136 a3 hu
   let p7:=fun hu=>k113 hu a0
   k393 p0 p1 p2 p3 p4 p5 p6 p7 a2
  have k427:c 26 = 2 → c 34 ≠ 0 → c 7 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k421 hu a1 a2
   let p1:=nn (fun hu=>k49 a1 hu p0)
   let p2:=fun hu=>k123 hu p1
   let p3:=nn (fun hu=>k395 a2 p2 hu p0)
   let p4:=fun hu=>k266 p3 hu
   let p5:=fun hu=>k426 hu a0 p0 a2
   let p6:=nn (fun hu=>k64 p4 hu p5)
   let p7:=fun hu=>k162 hu p6
   let p8:=fun hu=>k157 hu a0
   let p9:=nn (fun hu=>k16 hu p7 p8)
   let p10:=fun hu=>k158 p9 hu
   let p11:=fun hu=>k181 hu p1
   let p12:=fun hu=>k425 hu p11
   let p13:=fun hu=>k121 hu a2
   let p14:=nn (fun hu=>k9 hu p2 p13)
   let p15:=fun hu=>k99 hu p14
   let p16:=fun hu=>k106 hu p6
   let p17:=nn (fun hu=>k6 p15 p16 hu)
   let p18:=fun hu=>k104 p17 hu
   k62 p10 p12 p18
  have k428:c 45 = 1 → c 34 ≠ 0 → c 7 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k133 a2 hu
   let p1:=fun hu=>k419 a0 hu p0
   let p2:=nn (fun hu=>k49 a1 hu p1)
   let p3:=fun hu=>k123 hu p2
   let p4:=fun hu=>k121 hu a2
   let p5:=nn (fun hu=>k9 hu p3 p4)
   let p6:=fun hu=>k99 hu p5
   let p7:=fun hu=>k106 hu a0
   let p8:=nn (fun hu=>k6 p6 p7 hu)
   let p9:=fun hu=>k427 hu a1 a2
   let p10:=fun hu=>k249 hu a0
   let p11:=fun hu=>k130 a2 hu
   let p12:=nn (fun hu=>k42 hu p10 p11)
   let p13:=fun hu=>k251 p12 hu
   let p14:=fun hu=>k293 a0 hu
   let p15:=fun hu=>k277 hu a0
   let p16:=fun hu=>k112 hu a0
   let p17:=nn (fun hu=>k418 p9 hu p13 p14 p15 p16 p0)
   let p18:=fun hu=>k282 p17 hu
   let p19:=fun hu=>k181 hu p2
   let p20:=fun hu=>k425 hu p19
   let p21:=nn (fun hu=>k62 p18 p20 hu)
   k104 p8 p21
  have k429:c 34 ≠ 0 → c 7 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k421 hu a0 a1
   let p1:=nn (fun hu=>k49 a0 hu p0)
   let p2:=fun hu=>k123 hu p1
   let p3:=nn (fun hu=>k395 a1 p2 hu p0)
   let p4:=fun hu=>k266 p3 hu
   let p5:=fun hu=>k428 hu a0 a1
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   let p7:=fun hu=>k427 hu a0 a1
   let p8:=fun hu=>k270 p1 hu
   let p9:=fun hu=>k287 hu p6
   let p10:=nn (fun hu=>k59 hu p8 p9)
   let p11:=fun hu=>k279 hu p10
   let p12:=fun hu=>k121 hu a1
   let p13:=nn (fun hu=>k9 hu p2 p12)
   let p14:=fun hu=>k125 p13 hu
   let p15:=fun hu=>k275 hu p6
   let p16:=nn (fun hu=>k54 p14 hu p15)
   let p17:=fun hu=>k255 hu p16
   let p18:=fun hu=>k133 a1 hu
   let p19:=nn (fun hu=>k44 hu p17 p18)
   let p20:=fun hu=>k260 p19 hu
   let p21:=fun hu=>k99 hu p13
   let p22:=nn (fun hu=>k415 p6 p7 p11 hu p20 p5 p21 a0)
   let p23:=fun hu=>k158 p22 hu
   let p24:=fun hu=>k181 hu p1
   let p25:=fun hu=>k425 hu p24
   let p26:=fun hu=>k294 p6 hu
   let p27:=nn (fun hu=>k394 p6 p0 hu p20 p26)
   let p28:=fun hu=>k284 p27 hu
   k62 p23 p25 p28
  have k430:c 45 = 2 → c 26 ≠ 2 → c 7 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k429 hu a2)
   let p1:=fun hu=>k263 hu p0
   let p2:=fun hu=>k51 p0 hu
   let p3:=nn (fun hu=>k395 a2 hu p1 p2)
   let p4:=fun hu=>k100 hu p3
   let p5:=fun hu=>k107 hu a0
   let p6:=nn (fun hu=>k6 hu p4 p5)
   let p7:=fun hu=>k102 p6 hu
   let p8:=fun hu=>k126 p3 hu
   let p9:=fun hu=>k275 hu a0
   let p10:=nn (fun hu=>k54 hu p8 p9)
   let p11:=fun hu=>k254 hu p10
   let p12:=fun hu=>k133 a2 hu
   let p13:=nn (fun hu=>k44 p11 hu p12)
   let p14:=fun hu=>k258 p13 hu
   let p15:=fun hu=>k278 hu a0
   let p16:=nn (fun hu=>k56 hu p14 p15)
   let p17:=fun hu=>k93 hu p16
   let p18:=fun hu=>k261 p13 hu
   let p19:=fun hu=>k294 a0 hu
   let p20:=nn (fun hu=>k420 a1 p17 p18 hu p19)
   let p21:=fun hu=>k155 hu p20
   let p22:=fun hu=>k163 hu a0
   let p23:=nn (fun hu=>k16 p21 hu p22)
   let p24:=fun hu=>k159 p23 hu
   let p25:=fun hu=>k234 p20 hu
   let p26:=fun hu=>k269 p0 hu
   let p27:=fun hu=>k287 hu a0
   let p28:=nn (fun hu=>k59 p26 hu p27)
   let p29:=fun hu=>k280 hu p28
   let p30:=nn (fun hu=>k57 p25 p29 hu)
   let p31:=fun hu=>k284 p30 hu
   k62 p7 p24 p31
  have k431:c 24 ≠ 0 → c 24 ≠ 2 → c 8 ≠ 2 → c 20 ≠ 1 → c 0 ≠ 0 → c 18 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k405 hu
   let p1:=fun hu=>k406 hu
   let p2:=nn (fun hu=>k32 a0 hu a1)
   let p3:=fun hu=>k165 hu p2
   let p4:=nn (fun hu=>k17 a6 p3 hu)
   let p5:=fun hu=>k175 p4 hu
   let p6:=nn (fun hu=>k63 p1 hu p5)
   let p7:=fun hu=>k77 hu p6
   let p8:=nn (fun hu=>k2 a4 p7 hu)
   let p9:=fun hu=>k75 p8 hu
   let p10:=nn (fun hu=>k60 p0 hu p9)
   let p11:=fun hu=>k190 hu p10
   let p12:=fun hu=>k144 hu p10
   let p13:=nn (fun hu=>k14 hu p12 a2)
   let p14:=fun hu=>k140 p13 hu
   let p15:=fun hu=>k230 p2 hu
   let p16:=nn (fun hu=>k58 p14 p15 hu)
   let p17:=fun hu=>k188 hu p16
   let p18:=nn (fun hu=>k20 hu p11 p17)
   let p19:=fun hu=>k183 p18 hu
   let p20:=nn (fun hu=>k330 p16 hu a0)
   let p21:=fun hu=>k207 hu p20
   k24 p19 p21 a5
  have k432:c 24 = 0 → c 29 = 0 → c 43 = 0 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=fun hu=>k40 a1 hu
   let p2:=fun hu=>k240 hu a1
   let p3:=fun hu=>k217 hu a0
   let p4:=fun hu=>k71 hu a1
   let p5:=fun hu=>k406 hu
   let p6:=nn (fun hu=>k424 a0 hu)
   let p7:=fun hu=>k174 p6 hu
   let p8:=nn (fun hu=>k63 p5 p7 hu)
   let p9:=fun hu=>k78 hu p8
   let p10:=nn (fun hu=>k2 p4 hu p9)
   let p11:=fun hu=>k74 p10 hu
   let p12:=fun hu=>k337 hu a3 p1 p2 p3 p11
   let p13:=fun hu=>k33 a0 hu
   let p14:=fun hu=>k338 hu p1 p13 p2 p11
   k58 p0 p12 p14
  have k433:c 20 ≠ 1 → c 24 ≠ 0 → c 0 ≠ 0 → c 18 ≠ 2 → c 43 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k220 hu a4
   let p1:=nn (fun hu=>k27 p0 a0 hu)
   let p2:=fun hu=>k219 p1 hu
   let p3:=fun hu=>k139 hu p1
   let p4:=fun hu=>k170 hu a4
   k431 a1 p2 p3 a0 a2 a3 p4
  have k434:c 29 = 0 → c 18 ≠ 2 → c 43 = 0 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k406 hu
   let p1:=fun hu=>k167 hu a0
   let p2:=fun hu=>k432 hu a0 a2 a3
   let p3:=fun hu=>k71 hu a0
   let p4:=nn (fun hu=>k433 hu p2 p3 a1 a2)
   let p5:=fun hu=>k218 p4 hu
   let p6:=nn (fun hu=>k32 p2 p5 hu)
   let p7:=fun hu=>k166 hu p6
   let p8:=nn (fun hu=>k17 p1 hu p7)
   let p9:=fun hu=>k174 p8 hu
   let p10:=fun hu=>k405 hu
   let p11:=fun hu=>k40 a0 hu
   let p12:=fun hu=>k240 hu a0
   let p13:=fun hu=>k83 hu p4
   let p14:=fun hu=>k28 p4 hu
   let p15:=fun hu=>k409 hu p11 p12 p13 a3 p14
   let p16:=nn (fun hu=>k60 p10 hu p15)
   let p17:=fun hu=>k74 hu p16
   let p18:=nn (fun hu=>k2 p3 p17 hu)
   let p19:=fun hu=>k78 p18 hu
   k63 p0 p9 p19
  have k435:c 27 ≠ 1 → c 43 = 0 → c 12 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k405 hu
   let p1:=fun hu=>k243 hu a1
   let p2:=nn (fun hu=>k36 p1 a0 hu)
   let p3:=fun hu=>k211 hu p2
   let p4:=fun hu=>k434 hu p3 a1 a2
   let p5:=fun hu=>k242 p2 hu
   let p6:=nn (fun hu=>k39 p4 hu p5)
   let p7:=fun hu=>k168 hu p6
   let p8:=fun hu=>k424 hu p7
   let p9:=fun hu=>k170 hu a1
   let p10:=nn (fun hu=>k17 p9 p7 hu)
   let p11:=fun hu=>k166 p10 hu
   let p12:=nn (fun hu=>k32 p8 hu p11)
   let p13:=fun hu=>k218 hu p12
   let p14:=fun hu=>k331 hu p4 p8 a0 p13
   let p15:=nn (fun hu=>k60 p0 hu p14)
   let p16:=fun hu=>k144 hu p15
   let p17:=fun hu=>k220 hu a1
   let p18:=nn (fun hu=>k27 p17 p13 hu)
   let p19:=fun hu=>k139 hu p18
   let p20:=nn (fun hu=>k14 hu p16 p19)
   let p21:=fun hu=>k190 hu p15
   let p22:=nn (fun hu=>k423 p8 p4 hu p19 p21 a0 p13)
   k140 p20 p22
  have k436:c 24 = 0 → c 9 ≠ 2 → c 43 = 0 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=nn (fun hu=>k424 a0 hu)
   let p2:=fun hu=>k168 p1 hu
   let p3:=fun hu=>k243 hu a2
   let p4:=fun hu=>k217 hu a0
   let p5:=nn (fun hu=>k435 hu a2 a3)
   let p6:=fun hu=>k202 hu a0
   let p7:=fun hu=>k318 hu
   let p8:=nn (fun hu=>k23 p6 hu p7)
   let p9:=fun hu=>k201 p8 hu
   let p10:=nn (fun hu=>k335 p5 hu p9)
   let p11:=fun hu=>k146 hu p10
   let p12:=nn (fun hu=>k15 p11 hu a1)
   let p13:=fun hu=>k153 p12 hu
   let p14:=fun hu=>k337 hu a3 p2 p3 p4 p13
   let p15:=fun hu=>k206 p10 hu
   let p16:=nn (fun hu=>k26 p15 p9 hu)
   let p17:=fun hu=>k216 p16 hu
   k58 p0 p14 p17
  have k437:c 29 = 2 → c 43 = 0 → c 12 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k405 hu
   let p1:=fun hu=>k41 hu a0
   let p2:=fun hu=>k243 hu a1
   let p3:=fun hu=>k220 hu a1
   let p4:=fun hu=>k151 hu a0
   let p5:=fun hu=>k436 hu p4 a1 a2
   let p6:=fun hu=>k170 hu a1
   let p7:=fun hu=>k169 hu a0
   let p8:=nn (fun hu=>k17 p6 hu p7)
   let p9:=fun hu=>k165 p8 hu
   let p10:=nn (fun hu=>k32 p5 p9 hu)
   let p11:=fun hu=>k219 hu p10
   let p12:=nn (fun hu=>k27 p3 hu p11)
   let p13:=fun hu=>k83 hu p12
   let p14:=fun hu=>k409 hu p1 p2 p13 a2 p11
   let p15:=nn (fun hu=>k60 p0 hu p14)
   let p16:=fun hu=>k153 hu p15
   let p17:=nn (fun hu=>k15 hu p16 p4)
   let p18:=fun hu=>k190 hu p15
   let p19:=fun hu=>k138 hu p12
   let p20:=nn (fun hu=>k435 hu a1 a2)
   let p21:=nn (fun hu=>k410 hu p18 p19 p20 p11)
   k146 p17 p21
  have k438:c 43 = 0 → c 12 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k170 hu a0
   let p1:=fun hu=>k406 hu
   let p2:=nn (fun hu=>k435 hu a0 a1)
   let p3:=fun hu=>k241 p2 hu
   let p4:=fun hu=>k437 hu a0 a1
   let p5:=nn (fun hu=>k39 hu p3 p4)
   let p6:=fun hu=>k71 hu p5
   let p7:=fun hu=>k405 hu
   let p8:=fun hu=>k149 hu p5
   let p9:=nn (fun hu=>k434 p5 hu a0 a1)
   let p10:=fun hu=>k148 hu p9
   let p11:=nn (fun hu=>k15 p8 hu p10)
   let p12:=fun hu=>k153 p11 hu
   let p13:=nn (fun hu=>k60 p7 p12 hu)
   let p14:=fun hu=>k75 hu p13
   let p15:=nn (fun hu=>k2 p6 hu p14)
   let p16:=fun hu=>k77 p15 hu
   let p17:=nn (fun hu=>k63 p1 p16 hu)
   let p18:=fun hu=>k175 hu p17
   let p19:=nn (fun hu=>k17 p0 hu p18)
   let p20:=fun hu=>k165 p19 hu
   let p21:=fun hu=>k220 hu a0
   let p22:=fun hu=>k333 hu a1 p20 p21 p12
   let p23:=fun hu=>k25 hu p9
   let p24:=nn (fun hu=>k335 p2 p23 hu)
   let p25:=fun hu=>k215 p24 hu
   let p26:=fun hu=>k243 hu a0
   let p27:=fun hu=>k338 hu p3 p20 p26 p12
   k58 p22 p25 p27
  have k439:c 26 ≠ 2 → c 7 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k429 hu a1)
   let p1:=fun hu=>k180 hu p0
   let p2:=fun hu=>k438 hu p1
   let p3:=fun hu=>k121 hu a1
   let p4:=fun hu=>k13 hu a1
   let p5:=nn (fun hu=>k327 p0 p3 p4 hu)
   let p6:=fun hu=>k267 p5 hu
   let p7:=fun hu=>k430 hu a0 a1
   let p8:=nn (fun hu=>k64 hu p6 p7)
   let p9:=fun hu=>k105 hu p8
   let p10:=fun hu=>k263 hu p0
   let p11:=fun hu=>k51 p0 hu
   let p12:=nn (fun hu=>k395 a1 hu p10 p11)
   let p13:=fun hu=>k100 hu p12
   let p14:=nn (fun hu=>k6 p9 p13 hu)
   let p15:=fun hu=>k104 p14 hu
   let p16:=nn (fun hu=>k62 p2 hu p15)
   let p17:=fun hu=>k283 hu p16
   let p18:=fun hu=>k276 hu p8
   let p19:=fun hu=>k130 a1 hu
   let p20:=nn (fun hu=>k413 p16 hu p6 p9 p19)
   let p21:=fun hu=>k260 hu p20
   let p22:=fun hu=>k133 a1 hu
   let p23:=nn (fun hu=>k44 p21 hu p22)
   let p24:=fun hu=>k258 p23 hu
   let p25:=nn (fun hu=>k56 p18 p24 hu)
   let p26:=fun hu=>k95 hu p25
   let p27:=fun hu=>k292 p8 hu
   let p28:=fun hu=>k111 hu p8
   let p29:=fun hu=>k248 hu p8
   let p30:=nn (fun hu=>k42 p29 hu p19)
   let p31:=fun hu=>k252 p30 hu
   let p32:=fun hu=>k407 hu p26 p27 p28 p31
   let p33:=nn (fun hu=>k57 hu p17 p32)
   let p34:=fun hu=>k234 hu p33
   let p35:=fun hu=>k96 hu p20
   let p36:=nn (fun hu=>k4 p35 hu p26)
   let p37:=fun hu=>k91 p36 hu
   k34 p34 p37 a0
  have k440:c 7 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k429 hu a0)
   let p1:=fun hu=>k180 hu p0
   let p2:=fun hu=>k438 hu p1
   let p3:=fun hu=>k121 hu a0
   let p4:=fun hu=>k13 hu a0
   let p5:=nn (fun hu=>k327 p0 p3 p4 hu)
   let p6:=fun hu=>k267 p5 hu
   let p7:=nn (fun hu=>k439 hu a0)
   let p8:=fun hu=>k51 p0 hu
   let p9:=fun hu=>k426 hu p7 p8 a0
   let p10:=nn (fun hu=>k64 hu p6 p9)
   let p11:=fun hu=>k161 hu p10
   let p12:=fun hu=>k157 hu p7
   let p13:=nn (fun hu=>k16 p11 hu p12)
   let p14:=fun hu=>k159 p13 hu
   let p15:=fun hu=>k105 hu p10
   let p16:=fun hu=>k263 hu p0
   let p17:=nn (fun hu=>k395 a0 hu p16 p8)
   let p18:=fun hu=>k100 hu p17
   let p19:=nn (fun hu=>k6 p15 p18 hu)
   let p20:=fun hu=>k104 p19 hu
   k62 p2 p14 p20
  have k441:c 3 ≠ 0 → c 45 ≠ 2 → c 47 ≠ 2 → c 43 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k104 hu a3
   let p1:=nn (fun hu=>k6 a0 hu p0)
   let p2:=fun hu=>k106 p1 hu
   let p3:=nn (fun hu=>k64 hu p2 a1)
   let p4:=fun hu=>k248 hu p3
   let p5:=nn (fun hu=>k411 a3 hu)
   let p6:=fun hu=>k182 p5 hu
   let p7:=fun hu=>k397 p3 a3 p6 hu
   let p8:=fun hu=>k292 p3 hu
   let p9:=nn (fun hu=>k68 p8 hu a2)
   let p10:=fun hu=>k296 hu p9
   let p11:=nn (fun hu=>k66 p7 p10 hu)
   let p12:=fun hu=>k253 hu p11
   let p13:=nn (fun hu=>k42 p4 hu p12)
   let p14:=fun hu=>k129 hu p13
   let p15:=fun hu=>k440 hu
   let p16:=nn (fun hu=>k12 hu p14 p15)
   let p17:=fun hu=>k131 p16 hu
   let p18:=fun hu=>k262 hu p11
   let p19:=nn (fun hu=>k44 p17 hu p18)
   let p20:=fun hu=>k100 p1 hu
   let p21:=fun hu=>k365 hu p20 a0 a1
   let p22:=fun hu=>k360 hu p20 p15 p17
   let p23:=nn (fun hu=>k54 p21 hu p22)
   k255 p19 p23
  have k442:c 36 ≠ 0 → c 31 ≠ 1 → c 36 ≠ 1 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k54 a0 a2 hu)
   let p1:=fun hu=>k127 hu p0
   let p2:=nn (fun hu=>k9 a3 hu p1)
   let p3:=fun hu=>k440 hu
   k356 p2 p3 a0 a1
  have k443:c 45 ≠ 2 → c 26 = 2 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 a1 hu
   let p1:=nn (fun hu=>k441 hu a0 p0 a2)
   let p2:=fun hu=>k105 p1 hu
   let p3:=nn (fun hu=>k64 p2 hu a0)
   let p4:=fun hu=>k277 hu p3
   let p5:=nn (fun hu=>k411 a2 hu)
   let p6:=fun hu=>k182 p5 hu
   let p7:=fun hu=>k99 p1 hu
   let p8:=fun hu=>k293 p3 hu
   let p9:=nn (fun hu=>k68 hu p8 p0)
   let p10:=fun hu=>k295 hu p9
   let p11:=fun hu=>k267 hu p3
   let p12:=fun hu=>k249 hu p3
   let p13:=fun hu=>k379 hu p6 p7 p10 p11 p12
   let p14:=fun hu=>k274 hu p3
   let p15:=nn (fun hu=>k442 hu p13 p14 p7)
   let p16:=fun hu=>k254 hu p15
   let p17:=nn (fun hu=>k44 p16 p13 hu)
   let p18:=fun hu=>k259 p17 hu
   let p19:=nn (fun hu=>k56 hu p4 p18)
   let p20:=fun hu=>k93 hu p19
   let p21:=fun hu=>k262 p17 hu
   let p22:=nn (fun hu=>k66 p10 hu p21)
   let p23:=fun hu=>k97 hu p22
   let p24:=fun hu=>k92 hu a1
   k4 p20 p23 p24
  have k444:c 26 = 2 → c 43 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k443 hu a0 a1)
   let p1:=nn (fun hu=>k411 a1 hu)
   let p2:=fun hu=>k182 p1 hu
   let p3:=fun hu=>k236 a0 hu
   let p4:=fun hu=>k239 a0 hu
   let p5:=nn (fun hu=>k394 p0 p2 p3 hu p4)
   let p6:=fun hu=>k251 hu p5
   let p7:=fun hu=>k250 hu p0
   let p8:=nn (fun hu=>k42 p6 hu p7)
   let p9:=fun hu=>k129 hu p8
   let p10:=fun hu=>k440 hu
   let p11:=nn (fun hu=>k12 hu p9 p10)
   let p12:=fun hu=>k134 p11 hu
   let p13:=fun hu=>k268 hu p0
   let p14:=nn (fun hu=>k48 p12 hu p13)
   let p15:=fun hu=>k264 p14 hu
   let p16:=nn (fun hu=>k49 hu p15 p2)
   let p17:=fun hu=>k96 hu p5
   let p18:=fun hu=>k92 hu a0
   let p19:=nn (fun hu=>k4 p17 hu p18)
   let p20:=fun hu=>k88 p19 hu
   let p21:=fun hu=>k113 hu p0
   let p22:=nn (fun hu=>k7 hu p20 p21)
   let p23:=fun hu=>k108 p22 hu
   let p24:=nn (fun hu=>k57 p23 hu p3)
   let p25:=fun hu=>k280 p24 hu
   let p26:=fun hu=>k287 hu p0
   let p27:=nn (fun hu=>k59 hu p25 p26)
   k269 p16 p27
  have k445:c 30 = 1 → c 46 = 0 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k129 hu a0
   let p1:=fun hu=>k440 hu
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k134 p2 hu
   let p4:=fun hu=>k260 hu a1
   let p5:=fun hu=>k444 hu a2
   let p6:=fun hu=>k371 hu a2 p4 p5
   let p7:=fun hu=>k249 a0 hu
   let p8:=nn (fun hu=>k64 p6 p7 hu)
   let p9:=fun hu=>k268 hu p8
   let p10:=nn (fun hu=>k48 p3 hu p9)
   let p11:=fun hu=>k264 p10 hu
   let p12:=nn (fun hu=>k411 a2 hu)
   let p13:=fun hu=>k182 p12 hu
   let p14:=nn (fun hu=>k49 hu p11 p13)
   let p15:=fun hu=>k269 p14 hu
   let p16:=fun hu=>k96 hu a1
   let p17:=fun hu=>k67 a1 hu
   let p18:=fun hu=>k294 p8 hu
   let p19:=nn (fun hu=>k420 p5 p16 p17 hu p18)
   let p20:=fun hu=>k234 p19 hu
   let p21:=fun hu=>k284 hu a2
   let p22:=nn (fun hu=>k57 p20 hu p21)
   let p23:=fun hu=>k280 p22 hu
   let p24:=fun hu=>k287 hu p8
   k59 p15 p23 p24
  have k446:c 46 = 0 → c 43 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k260 hu a0
   let p1:=fun hu=>k444 hu a1
   let p2:=fun hu=>k371 hu a1 p0 p1
   let p3:=fun hu=>k251 hu a0
   let p4:=fun hu=>k445 hu a0 a1
   let p5:=nn (fun hu=>k42 p3 p4 hu)
   let p6:=fun hu=>k250 p5 hu
   let p7:=nn (fun hu=>k64 p2 hu p6)
   let p8:=fun hu=>k162 hu p7
   let p9:=fun hu=>k160 hu a1
   let p10:=nn (fun hu=>k16 hu p8 p9)
   let p11:=fun hu=>k155 p10 hu
   let p12:=nn (fun hu=>k34 p11 hu p1)
   let p13:=fun hu=>k235 p12 hu
   let p14:=fun hu=>k284 hu a1
   let p15:=nn (fun hu=>k57 hu p13 p14)
   let p16:=fun hu=>k108 hu p15
   let p17:=fun hu=>k112 hu p7
   let p18:=fun hu=>k96 hu a0
   let p19:=fun hu=>k91 hu p12
   let p20:=nn (fun hu=>k4 p18 p19 hu)
   let p21:=fun hu=>k89 p20 hu
   k7 p16 p17 p21
  have k447:c 39 = 0 → c 2 ≠ 0 → c 45 ≠ 2 → c 43 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 hu a0
   let p1:=fun hu=>k234 hu a0
   let p2:=fun hu=>k444 hu a3
   let p3:=nn (fun hu=>k34 p1 hu p2)
   let p4:=fun hu=>k91 hu p3
   let p5:=nn (fun hu=>k348 a3 hu p0 p4 p2)
   let p6:=fun hu=>k161 p5 hu
   let p7:=fun hu=>k446 hu a3
   let p8:=fun hu=>k238 p3 hu
   let p9:=fun hu=>k417 hu a1 p2 p8
   let p10:=nn (fun hu=>k66 p7 hu p9)
   let p11:=fun hu=>k326 a3 hu p10 p2
   k64 p6 p11 a2
  have k448:c 39 ≠ 0 → c 45 ≠ 2 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k444 hu a2
   let p1:=fun hu=>k446 hu a2
   let p2:=fun hu=>k284 hu a2
   let p3:=nn (fun hu=>k57 a0 hu p2)
   let p4:=fun hu=>k235 hu p3
   let p5:=nn (fun hu=>k34 hu p4 p0)
   let p6:=fun hu=>k155 hu p5
   let p7:=fun hu=>k160 hu a2
   let p8:=nn (fun hu=>k16 p6 hu p7)
   let p9:=fun hu=>k162 p8 hu
   let p10:=nn (fun hu=>k64 hu p9 a1)
   let p11:=fun hu=>k105 hu p10
   let p12:=nn (fun hu=>k441 p11 a1 hu a2)
   let p13:=fun hu=>k69 hu p12
   let p14:=fun hu=>k111 hu p10
   let p15:=nn (fun hu=>k348 a2 p6 p14 hu p0)
   let p16:=fun hu=>k94 p15 hu
   let p17:=fun hu=>k109 hu p3
   let p18:=nn (fun hu=>k371 p10 a2 hu p0)
   let p19:=fun hu=>k45 p18 hu
   k418 p0 a0 p1 p13 p16 p17 p19
  have k449:c 45 ≠ 2 → c 30 ≠ 1 → c 43 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k411 a2 hu)
   let p1:=fun hu=>k182 p0 hu
   let p2:=nn (fun hu=>k448 hu a0 a2)
   let p3:=fun hu=>k108 hu p2
   let p4:=nn (fun hu=>k447 p2 hu a0 a2)
   let p5:=fun hu=>k5 p4 hu
   let p6:=fun hu=>k444 hu a2
   let p7:=nn (fun hu=>k348 a2 hu p3 p5 p6)
   let p8:=fun hu=>k161 p7 hu
   let p9:=nn (fun hu=>k64 p8 hu a0)
   let p10:=fun hu=>k106 hu p9
   let p11:=fun hu=>k104 hu a2
   let p12:=nn (fun hu=>k6 hu p10 p11)
   let p13:=fun hu=>k99 p12 hu
   let p14:=fun hu=>k446 hu a2
   let p15:=fun hu=>k267 hu p9
   let p16:=fun hu=>k379 hu p1 p13 p14 p15 a1
   let p17:=fun hu=>k93 p4 hu
   let p18:=fun hu=>k277 hu p9
   let p19:=nn (fun hu=>k56 p17 p18 hu)
   let p20:=fun hu=>k259 hu p19
   let p21:=nn (fun hu=>k44 hu p16 p20)
   let p22:=fun hu=>k274 hu p9
   let p23:=nn (fun hu=>k442 hu p16 p22 p13)
   k254 p21 p23
  have k450:c 45 = 2 → c 43 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k411 a1 hu)
   let p1:=fun hu=>k182 p0 hu
   let p2:=fun hu=>k284 hu a1
   let p3:=fun hu=>k446 hu a1
   let p4:=fun hu=>k294 a0 hu
   k394 a0 p1 p2 p3 p4
  have k451:c 43 = 2 → False :=fun a0=>
   let p0:=fun hu=>k450 hu a0
   let p1:=nn (fun hu=>k449 p0 hu a0)
   let p2:=fun hu=>k249 p1 hu
   let p3:=nn (fun hu=>k64 hu p2 p0)
   let p4:=fun hu=>k161 hu p3
   let p5:=nn (fun hu=>k448 hu p0 a0)
   let p6:=fun hu=>k108 hu p5
   let p7:=nn (fun hu=>k447 p5 hu p0 a0)
   let p8:=fun hu=>k5 p7 hu
   let p9:=fun hu=>k444 hu a0
   k348 a0 p4 p6 p8 p9
  have k452:c 30 = 1 → c 45 ≠ 2 → c 46 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k249 a0 hu
   let p1:=fun hu=>k43 a0 hu
   let p2:=nn (fun hu=>k413 a3 a2 p0 hu p1)
   let p3:=nn (fun hu=>k64 hu p0 a1)
   k105 p2 p3
  have k453:c 45 ≠ 1 → c 45 ≠ 2 → c 46 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k440 hu
   let p1:=nn (fun hu=>k64 hu a0 a1)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k105 hu p1
   let p4:=nn (fun hu=>k413 a3 a2 a0 p3 hu)
   let p5:=fun hu=>k253 p4 hu
   let p6:=nn (fun hu=>k66 a2 hu p5)
   let p7:=fun hu=>k261 hu p6
   let p8:=fun hu=>k356 hu p0 p2 p7
   let p9:=fun hu=>k103 hu a3
   let p10:=nn (fun hu=>k6 p3 p9 hu)
   let p11:=fun hu=>k101 p10 hu
   let p12:=nn (fun hu=>k9 hu p8 p11)
   let p13:=nn (fun hu=>k425 a3 hu)
   let p14:=fun hu=>k181 p13 hu
   let p15:=fun hu=>k266 hu p1
   let p16:=fun hu=>k352 hu p0 p2 p15 p7
   let p17:=nn (fun hu=>k49 hu p14 p16)
   k122 p12 p17
  have k454:c 34 = 0 → c 46 = 1 → c 6 ≠ 2 → c 45 = 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k277 hu a3
   let p1:=fun hu=>k267 hu a3
   let p2:=nn (fun hu=>k327 a0 a2 hu p1)
   let p3:=fun hu=>k131 p2 hu
   let p4:=fun hu=>k261 hu a1
   let p5:=nn (fun hu=>k44 p3 p4 hu)
   let p6:=fun hu=>k259 p5 hu
   let p7:=nn (fun hu=>k56 hu p0 p6)
   let p8:=fun hu=>k93 hu p7
   let p9:=fun hu=>k97 hu a1
   let p10:=fun hu=>k269 a0 hu
   let p11:=fun hu=>k286 hu a3
   let p12:=nn (fun hu=>k59 p10 p11 hu)
   let p13:=fun hu=>k281 hu p12
   let p14:=nn (fun hu=>k57 hu a4 p13)
   let p15:=fun hu=>k108 hu p14
   let p16:=fun hu=>k112 hu a3
   let p17:=nn (fun hu=>k7 p15 p16 hu)
   let p18:=fun hu=>k89 hu p17
   k4 p8 p9 p18
  have k455:c 46 = 1 → c 6 ≠ 2 → c 45 = 1 → c 43 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k283 hu a3
   let p1:=fun hu=>k454 hu a0 a1 a2 p0
   let p2:=nn (fun hu=>k425 a3 hu)
   let p3:=fun hu=>k181 p2 hu
   let p4:=nn (fun hu=>k49 p1 p3 hu)
   let p5:=fun hu=>k440 hu
   let p6:=fun hu=>k267 hu a2
   let p7:=fun hu=>k261 hu a0
   let p8:=fun hu=>k339 hu p1 a1 p6 p7
   let p9:=fun hu=>k356 hu p5 p8 p7
   let p10:=fun hu=>k274 hu a2
   let p11:=nn (fun hu=>k363 p9 a1 p5 p10 hu)
   let p12:=fun hu=>k45 p11 hu
   k419 a2 p4 p12
  have k456:c 6 ≠ 2 → c 45 ≠ 2 → c 46 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k425 a3 hu)
   let p1:=fun hu=>k181 p0 hu
   let p2:=nn (fun hu=>k453 hu a1 a2 a3)
   let p3:=fun hu=>k455 hu a0 p2 a3
   let p4:=nn (fun hu=>k66 a2 p3 hu)
   let p5:=fun hu=>k262 hu p4
   let p6:=fun hu=>k419 p2 hu p5
   let p7:=nn (fun hu=>k49 hu p1 p6)
   let p8:=fun hu=>k452 hu a1 a2 a3
   let p9:=fun hu=>k253 hu p4
   let p10:=nn (fun hu=>k42 hu p8 p9)
   let p11:=fun hu=>k128 hu p10
   let p12:=fun hu=>k267 hu p2
   k327 p7 a0 p11 p12
  have k457:c 45 ≠ 2 → c 46 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k453 hu a0 a1 a2)
   let p1:=fun hu=>k277 hu p0
   let p2:=nn (fun hu=>k456 hu a0 a1 a2)
   let p3:=fun hu=>k124 p2 hu
   let p4:=fun hu=>k10 hu p2
   let p5:=fun hu=>k267 hu p0
   let p6:=fun hu=>k452 hu a0 a1 a2
   let p7:=fun hu=>k379 hu p3 p4 a1 p5 p6
   let p8:=fun hu=>k274 hu p0
   let p9:=nn (fun hu=>k442 hu p7 p8 p4)
   let p10:=fun hu=>k254 hu p9
   let p11:=nn (fun hu=>k44 p10 p7 hu)
   let p12:=fun hu=>k259 p11 hu
   let p13:=nn (fun hu=>k56 hu p1 p12)
   let p14:=fun hu=>k93 hu p13
   let p15:=fun hu=>k262 p11 hu
   let p16:=nn (fun hu=>k66 a1 hu p15)
   let p17:=fun hu=>k97 hu p16
   let p18:=nn (fun hu=>k4 p14 p17 hu)
   let p19:=fun hu=>k283 hu a2
   let p20:=nn (fun hu=>k425 a2 hu)
   let p21:=fun hu=>k181 p20 hu
   let p22:=nn (fun hu=>k49 hu p21 p3)
   let p23:=fun hu=>k269 p22 hu
   let p24:=fun hu=>k286 hu p0
   let p25:=nn (fun hu=>k59 p23 p24 hu)
   let p26:=fun hu=>k281 hu p25
   let p27:=nn (fun hu=>k57 hu p19 p26)
   let p28:=fun hu=>k108 hu p27
   let p29:=fun hu=>k112 hu p0
   let p30:=nn (fun hu=>k7 p28 p29 hu)
   k89 p18 p30
  have k458:c 34 ≠ 2 → c 26 ≠ 0 → c 45 = 2 → c 46 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k49 hu a4 a0)
   let p1:=fun hu=>k263 hu p0
   let p2:=fun hu=>k268 hu a2
   let p3:=nn (fun hu=>k48 p1 hu p2)
   let p4:=fun hu=>k135 hu p3
   let p5:=fun hu=>k440 hu
   let p6:=nn (fun hu=>k12 hu p4 p5)
   let p7:=fun hu=>k131 p6 hu
   let p8:=fun hu=>k128 p6 hu
   let p9:=fun hu=>k250 hu a2
   let p10:=nn (fun hu=>k42 p8 hu p9)
   let p11:=fun hu=>k252 p10 hu
   let p12:=nn (fun hu=>k66 a3 p11 hu)
   let p13:=fun hu=>k262 hu p12
   let p14:=nn (fun hu=>k44 p7 hu p13)
   let p15:=fun hu=>k294 a2 hu
   let p16:=nn (fun hu=>k394 a2 a0 hu a3 p15)
   let p17:=fun hu=>k236 hu p16
   let p18:=nn (fun hu=>k420 p17 hu p11 a1 p15)
   let p19:=fun hu=>k93 p18 hu
   let p20:=fun hu=>k278 hu a2
   let p21:=nn (fun hu=>k56 p19 hu p20)
   k258 p14 p21
  have k459:c 46 ≠ 0 → c 43 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k457 hu a0 a1)
   let p1:=fun hu=>k65 hu p0
   let p2:=fun hu=>k250 hu p0
   let p3:=nn (fun hu=>k413 a1 a0 p1 hu p2)
   let p4:=fun hu=>k99 p3 hu
   let p5:=fun hu=>k159 hu a1
   let p6:=fun hu=>k163 hu p0
   let p7:=nn (fun hu=>k16 hu p5 p6)
   let p8:=fun hu=>k155 p7 hu
   let p9:=nn (fun hu=>k425 a1 hu)
   let p10:=fun hu=>k181 p9 hu
   let p11:=nn (fun hu=>k458 hu p8 p0 a0 p10)
   let p12:=fun hu=>k124 hu p11
   let p13:=nn (fun hu=>k9 p4 hu p12)
   let p14:=fun hu=>k120 p13 hu
   let p15:=fun hu=>k440 hu
   let p16:=nn (fun hu=>k12 hu p14 p15)
   let p17:=fun hu=>k131 p16 hu
   let p18:=fun hu=>k128 p16 hu
   let p19:=nn (fun hu=>k42 p18 hu p2)
   let p20:=fun hu=>k252 p19 hu
   let p21:=nn (fun hu=>k66 a0 p20 hu)
   let p22:=fun hu=>k262 hu p21
   let p23:=nn (fun hu=>k44 p17 hu p22)
   let p24:=fun hu=>k258 p23 hu
   let p25:=fun hu=>k278 hu p0
   let p26:=nn (fun hu=>k56 hu p24 p25)
   let p27:=fun hu=>k93 hu p26
   let p28:=fun hu=>k98 hu p21
   let p29:=nn (fun hu=>k4 p27 hu p28)
   let p30:=fun hu=>k88 p29 hu
   let p31:=fun hu=>k113 hu p0
   let p32:=nn (fun hu=>k7 hu p30 p31)
   let p33:=fun hu=>k283 hu a1
   let p34:=fun hu=>k294 p0 hu
   let p35:=nn (fun hu=>k420 hu p27 p20 p8 p34)
   let p36:=fun hu=>k236 p35 hu
   let p37:=nn (fun hu=>k57 hu p33 p36)
   k108 p32 p37
  have k460:c 45 = 2 → c 43 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k283 hu a1
   let p1:=nn (fun hu=>k459 hu a1)
   let p2:=fun hu=>k96 hu p1
   let p3:=fun hu=>k67 p1 hu
   let p4:=fun hu=>k159 hu a1
   let p5:=fun hu=>k163 hu a0
   let p6:=nn (fun hu=>k16 hu p4 p5)
   let p7:=fun hu=>k155 p6 hu
   let p8:=fun hu=>k294 a0 hu
   let p9:=nn (fun hu=>k420 hu p2 p3 p7 p8)
   let p10:=fun hu=>k236 p9 hu
   let p11:=nn (fun hu=>k57 hu p0 p10)
   let p12:=fun hu=>k108 hu p11
   let p13:=fun hu=>k92 hu p9
   let p14:=nn (fun hu=>k4 p2 hu p13)
   let p15:=fun hu=>k88 p14 hu
   let p16:=fun hu=>k113 hu a0
   k7 p12 p15 p16
  have k461:c 47 ≠ 2 → c 26 ≠ 0 → c 43 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k159 hu a2
   let p1:=nn (fun hu=>k459 hu a2)
   let p2:=fun hu=>k96 hu p1
   let p3:=fun hu=>k67 p1 hu
   let p4:=nn (fun hu=>k420 hu p2 p3 a1 a0)
   let p5:=fun hu=>k157 hu p4
   let p6:=nn (fun hu=>k16 hu p0 p5)
   let p7:=fun hu=>k295 p1 hu
   let p8:=nn (fun hu=>k68 p7 hu a0)
   let p9:=fun hu=>k293 hu p8
   let p10:=fun hu=>k460 hu a2
   let p11:=nn (fun hu=>k64 hu p9 p10)
   k161 p6 p11
  have k462:c 39 = 0 → c 43 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k440 hu
   let p1:=fun hu=>k108 hu a0
   let p2:=nn (fun hu=>k459 hu a1)
   let p3:=fun hu=>k96 hu p2
   let p4:=fun hu=>k234 hu a0
   let p5:=nn (fun hu=>k461 hu p4 a1)
   let p6:=fun hu=>k239 hu p5
   let p7:=nn (fun hu=>k34 p4 hu p6)
   let p8:=fun hu=>k91 hu p7
   let p9:=nn (fun hu=>k4 p3 p8 hu)
   let p10:=fun hu=>k89 p9 hu
   let p11:=nn (fun hu=>k7 p1 hu p10)
   let p12:=fun hu=>k112 p11 hu
   let p13:=fun hu=>k460 hu a1
   let p14:=nn (fun hu=>k64 hu p12 p13)
   let p15:=fun hu=>k273 hu p14
   let p16:=fun hu=>k276 hu p14
   let p17:=fun hu=>k95 p9 hu
   let p18:=nn (fun hu=>k56 p16 hu p17)
   let p19:=fun hu=>k258 hu p18
   let p20:=fun hu=>k356 hu p0 p15 p19
   let p21:=fun hu=>k105 hu p14
   let p22:=fun hu=>k103 hu a1
   let p23:=nn (fun hu=>k6 p21 p22 hu)
   let p24:=fun hu=>k101 p23 hu
   let p25:=nn (fun hu=>k9 hu p20 p24)
   let p26:=nn (fun hu=>k425 a1 hu)
   let p27:=fun hu=>k181 p26 hu
   let p28:=fun hu=>k266 hu p14
   let p29:=fun hu=>k352 hu p0 p15 p28 p19
   let p30:=nn (fun hu=>k49 hu p27 p29)
   k122 p25 p30
  have k463:c 45 = 0 → c 38 ≠ 2 → c 43 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k440 hu
   let p1:=fun hu=>k273 hu a0
   let p2:=fun hu=>k276 hu a0
   let p3:=nn (fun hu=>k56 p2 hu a1)
   let p4:=fun hu=>k258 hu p3
   let p5:=fun hu=>k356 hu p0 p1 p4
   let p6:=fun hu=>k105 hu a0
   let p7:=fun hu=>k103 hu a2
   let p8:=nn (fun hu=>k6 p6 p7 hu)
   let p9:=fun hu=>k101 p8 hu
   let p10:=nn (fun hu=>k9 hu p5 p9)
   let p11:=nn (fun hu=>k425 a2 hu)
   let p12:=fun hu=>k181 p11 hu
   let p13:=fun hu=>k266 hu a0
   let p14:=fun hu=>k352 hu p0 p1 p13 p4
   let p15:=nn (fun hu=>k49 hu p12 p14)
   k122 p10 p15
  have k464:c 45 = 1 → c 43 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k425 a1 hu)
   let p1:=fun hu=>k181 p0 hu
   let p2:=nn (fun hu=>k459 hu a1)
   let p3:=fun hu=>k369 a0 hu p2
   let p4:=nn (fun hu=>k49 hu p1 p3)
   let p5:=fun hu=>k286 hu a0
   let p6:=fun hu=>k462 hu a1
   let p7:=fun hu=>k283 hu a1
   let p8:=nn (fun hu=>k57 p6 p7 hu)
   let p9:=fun hu=>k281 p8 hu
   let p10:=nn (fun hu=>k59 hu p5 p9)
   k269 p4 p10
  have k465:c 43 = 1 → False :=fun a0=>
   let p0:=fun hu=>k462 hu a0
   let p1:=fun hu=>k283 hu a0
   let p2:=nn (fun hu=>k57 p0 p1 hu)
   let p3:=fun hu=>k464 hu a0
   let p4:=fun hu=>k460 hu a0
   let p5:=nn (fun hu=>k64 hu p3 p4)
   let p6:=fun hu=>k292 p5 hu
   let p7:=fun hu=>k111 hu p5
   let p8:=nn (fun hu=>k459 hu a0)
   let p9:=fun hu=>k67 p8 hu
   let p10:=nn (fun hu=>k407 p2 hu p6 p7 p9)
   let p11:=nn (fun hu=>k463 p5 hu a0)
   k95 p10 p11
  have k466:c 43 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k465 hu
   let p1:=fun hu=>k451 hu
   k62 a0 p0 p1
  have k467:c 3 = 0 → False :=fun a0=>
   let p0:=fun hu=>k102 a0 hu
   k466 p0
  have k468:c 10 = 0 → False :=fun a0=>
   let p0:=fun hu=>k158 a0 hu
   k466 p0
  have k469:c 39 = 0 → False :=fun a0=>
   let p0:=fun hu=>k282 a0 hu
   k466 p0
  have k470:c 34 = 0 → False :=fun a0=>
   let p0:=fun hu=>k180 hu a0
   let p1:=fun hu=>k438 hu p0
   k466 p1
  have k471:c 46 = 0 → c 34 = 1 → c 45 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k96 hu a0
   let p1:=fun hu=>k111 hu a2
   let p2:=fun hu=>k469 hu
   let p3:=fun hu=>k285 hu a2
   let p4:=fun hu=>k270 a1 hu
   let p5:=nn (fun hu=>k59 p3 p4 hu)
   let p6:=fun hu=>k281 hu p5
   let p7:=nn (fun hu=>k57 p2 hu p6)
   let p8:=fun hu=>k109 hu p7
   let p9:=nn (fun hu=>k7 p1 p8 hu)
   let p10:=fun hu=>k89 hu p9
   let p11:=nn (fun hu=>k4 p0 hu p10)
   let p12:=fun hu=>k276 hu a2
   let p13:=fun hu=>k260 hu a0
   let p14:=fun hu=>k273 hu a2
   let p15:=fun hu=>k123 hu a1
   let p16:=fun hu=>k266 hu a2
   let p17:=fun hu=>k52 a1 hu
   let p18:=fun hu=>k395 hu p15 p16 p17
   let p19:=fun hu=>k360 hu p15 p18 p13
   let p20:=nn (fun hu=>k54 p14 hu p19)
   let p21:=fun hu=>k255 hu p20
   let p22:=nn (fun hu=>k44 p13 p21 hu)
   let p23:=fun hu=>k259 p22 hu
   let p24:=nn (fun hu=>k56 p12 hu p23)
   k94 p11 p24
  have k472:c 34 = 1 → c 45 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k469 hu
   let p1:=fun hu=>k285 hu a1
   let p2:=fun hu=>k270 a0 hu
   let p3:=nn (fun hu=>k59 p1 p2 hu)
   let p4:=fun hu=>k281 hu p3
   let p5:=nn (fun hu=>k57 p0 hu p4)
   let p6:=fun hu=>k109 hu p5
   let p7:=fun hu=>k111 hu a1
   let p8:=fun hu=>k471 hu a0 a1
   let p9:=fun hu=>k50 hu a0
   let p10:=fun hu=>k385 a1 p2 hu p9
   let p11:=nn (fun hu=>k66 p8 hu p10)
   let p12:=fun hu=>k97 hu p11
   let p13:=fun hu=>k292 a1 hu
   let p14:=fun hu=>k296 p11 hu
   let p15:=nn (fun hu=>k68 p13 p14 hu)
   let p16:=fun hu=>k239 hu p15
   k351 p6 p0 p7 p12 p16
  have k473:c 45 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k470 hu
   let p1:=nn (fun hu=>k64 hu a0 a1)
   let p2:=fun hu=>k472 hu p1
   let p3:=nn (fun hu=>k49 p0 p2 hu)
   let p4:=fun hu=>k440 hu
   let p5:=fun hu=>k273 hu p1
   let p6:=fun hu=>k266 hu p1
   let p7:=nn (fun hu=>k352 p3 p4 p5 p6 hu)
   let p8:=fun hu=>k105 hu p1
   let p9:=nn (fun hu=>k412 p7 a0 p8 p3 p0 hu)
   k46 p7 p9
  have k474:c 31 = 2 → c 45 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k274 hu a1
   let p1:=fun hu=>k256 a0 hu
   let p2:=nn (fun hu=>k54 hu p0 p1)
   let p3:=fun hu=>k470 hu
   let p4:=fun hu=>k467 hu
   let p5:=fun hu=>k106 hu a1
   let p6:=nn (fun hu=>k6 p4 p5 hu)
   let p7:=fun hu=>k101 p6 hu
   let p8:=fun hu=>k267 hu a1
   let p9:=fun hu=>k46 hu a0
   k339 p2 p3 p7 p8 p9
  have k475:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k470 hu
   let p1:=fun hu=>k474 hu a0
   let p2:=fun hu=>k419 a0 hu p1
   let p3:=nn (fun hu=>k49 p0 hu p2)
   let p4:=fun hu=>k123 hu p3
   let p5:=fun hu=>k467 hu
   let p6:=fun hu=>k106 hu a0
   let p7:=nn (fun hu=>k6 p5 p6 hu)
   let p8:=fun hu=>k101 p7 hu
   let p9:=fun hu=>k440 hu
   let p10:=fun hu=>k274 hu a0
   let p11:=fun hu=>k468 hu
   let p12:=fun hu=>k162 hu a0
   let p13:=nn (fun hu=>k16 p11 p12 hu)
   let p14:=fun hu=>k157 p13 hu
   let p15:=fun hu=>k469 hu
   let p16:=fun hu=>k293 a0 hu
   let p17:=fun hu=>k277 hu a0
   let p18:=fun hu=>k112 hu a0
   let p19:=nn (fun hu=>k418 p14 p15 hu p16 p17 p18 p1)
   let p20:=fun hu=>k260 hu p19
   k363 p4 p8 p9 p10 p20
  have k476:c 45 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k473 hu a0)
   k475 p0
  have k477:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k107 a0 hu
   let p1:=nn (fun hu=>k473 hu p0)
   k475 p1
  have k478:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=nn (fun hu=>k473 hu p0)
   k475 p1
  have k479:c 10 = 2 → False :=fun a0=>
   let p0:=fun hu=>k163 a0 hu
   let p1:=nn (fun hu=>k473 hu p0)
   k475 p1
  have k480:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k250 a0 hu
   let p1:=nn (fun hu=>k473 hu p0)
   k475 p1
  have k481:c 33 = 2 → False :=fun a0=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=nn (fun hu=>k473 hu p0)
   k475 p1
  have k482:c 47 = 2 → False :=fun a0=>
   let p0:=fun hu=>k294 hu a0
   let p1:=nn (fun hu=>k473 hu p0)
   k475 p1
  have k483:c 3 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k467 hu
   let p1:=fun hu=>k477 hu
   k6 p0 a0 p1
  have k484:c 10 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k468 hu
   let p1:=fun hu=>k479 hu
   k16 p0 a0 p1
  have k485:c 6 = 1 → False :=fun a0=>
   let p0:=fun hu=>k100 hu a0
   k483 p0
  have k486:c 26 = 1 → False :=fun a0=>
   let p0:=fun hu=>k156 hu a0
   k484 p0
  have k487:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k486 hu
   let p1:=fun hu=>k470 hu
   let p2:=fun hu=>k469 hu
   let p3:=fun hu=>k467 hu
   let p4:=fun hu=>k475 hu
   k387 a0 p0 p1 p2 p3 p4
  have k488:c 34 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k476 hu)
   let p1:=fun hu=>k469 hu
   let p2:=fun hu=>k468 hu
   let p3:=fun hu=>k470 hu
   let p4:=nn (fun hu=>k49 p3 hu a0)
   let p5:=fun hu=>k264 hu p4
   let p6:=fun hu=>k481 hu
   let p7:=nn (fun hu=>k48 hu p5 p6)
   let p8:=fun hu=>k134 hu p7
   let p9:=fun hu=>k440 hu
   let p10:=nn (fun hu=>k12 p8 hu p9)
   let p11:=fun hu=>k129 p10 hu
   let p12:=fun hu=>k480 hu
   let p13:=nn (fun hu=>k42 hu p11 p12)
   let p14:=fun hu=>k251 p13 hu
   let p15:=fun hu=>k475 hu
   let p16:=fun hu=>k467 hu
   let p17:=nn (fun hu=>k415 p0 hu p1 p2 p14 p15 p16 p3)
   let p18:=fun hu=>k482 hu
   let p19:=nn (fun hu=>k394 p0 a0 hu p14 p18)
   k236 p17 p19
  have k489:c 6 = 2 → False :=fun a0=>
   let p0:=fun hu=>k124 a0 hu
   k488 p0
  have k490:c 6 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k485 hu
   let p1:=fun hu=>k489 hu
   k9 a0 p0 p1
  have k491:c 7 = 0 → False :=fun a0=>
   let p0:=fun hu=>k119 hu a0
   k490 p0
  have k492:c 7 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k491 hu
   let p1:=fun hu=>k440 hu
   k12 p0 a0 p1
  have k493:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k129 hu a0
   k492 p0
  have k494:c 30 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k493 hu
   let p1:=fun hu=>k480 hu
   k42 a0 p0 p1
  have k495:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k251 hu a0
   k494 p0
  have k496:c 26 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k476 hu)
   let p1:=fun hu=>k469 hu
   let p2:=fun hu=>k468 hu
   let p3:=fun hu=>k495 hu
   let p4:=fun hu=>k475 hu
   let p5:=fun hu=>k467 hu
   let p6:=fun hu=>k470 hu
   k415 p0 a0 p1 p2 p3 p4 p5 p6
  have k497:c 46 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k495 hu
   let p1:=fun hu=>k487 hu
   k66 p0 a0 p1
  have k498:c 39 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k496 hu)
   let p1:=fun hu=>k35 hu p0
   let p2:=nn (fun hu=>k497 hu)
   let p3:=fun hu=>k97 hu p2
   let p4:=fun hu=>k478 hu
   k390 a0 p1 p3 p4
  have k499:c 39 = 2 → False :=fun a0=>
   let p0:=fun hu=>k236 hu a0
   k496 p0
  have k500:False :=
   let p0:=fun hu=>k469 hu
   let p1:=fun hu=>k498 hu
   let p2:=fun hu=>k499 hu
   k57 p0 p1 p2
  exact k500
