import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27781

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

end PEqualNP.Outside.L_lib_27781

open PEqualNP.Outside.L_lib_27781 in
theorem PEqualNP.Outside.L_lib_27781 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 18), (0, 21), (0, 30), (0, 34), (0, 35), (1, 16), (1, 40), (1, 42), (2, 16), (2, 29), (2, 41), (3, 9), (3, 26), (3, 44), (3, 45), (4, 27), (4, 31), (4, 37), (4, 39), (5, 21), (5, 24), (5, 25), (5, 30), (6, 7), (6, 13), (6, 26), (6, 31), (7, 14), (7, 29), (7, 41), (8, 9), (8, 42), (8, 45), (8, 46), (9, 30), (9, 35), (10, 11), (10, 12), (10, 13), (10, 18), (10, 34), (11, 22), (11, 28), (11, 38), (12, 20), (12, 28), (12, 36), (13, 14), (13, 36), (14, 18), (14, 21), (15, 16), (15, 42), (15, 46), (16, 19), (16, 24), (16, 25), (16, 37), (16, 39), (16, 43), (17, 19), (17, 28), (17, 38), (17, 43), (18, 22), (19, 32), (20, 40), (20, 42), (20, 45), (21, 29), (22, 23), (22, 35), (23, 27), (23, 38), (23, 44), (24, 29), (25, 46), (26, 33), (26, 36), (27, 32), (27, 33), (28, 40), (30, 46), (31, 33), (31, 41), (32, 37), (32, 38), (33, 44), (34, 38), (35, 44), (36, 45), (39, 41), (40, 43)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 16) (col0 37) (col0 n)
  have h : ∀ e ∈ [(0, 18), (0, 21), (0, 30), (0, 34), (0, 35), (1, 16), (1, 40), (1, 42), (2, 16), (2, 29), (2, 41), (3, 9), (3, 26), (3, 44), (3, 45), (4, 27), (4, 31), (4, 37), (4, 39), (5, 21), (5, 24), (5, 25), (5, 30), (6, 7), (6, 13), (6, 26), (6, 31), (7, 14), (7, 29), (7, 41), (8, 9), (8, 42), (8, 45), (8, 46), (9, 30), (9, 35), (10, 11), (10, 12), (10, 13), (10, 18), (10, 34), (11, 22), (11, 28), (11, 38), (12, 20), (12, 28), (12, 36), (13, 14), (13, 36), (14, 18), (14, 21), (15, 16), (15, 42), (15, 46), (16, 19), (16, 24), (16, 25), (16, 37), (16, 39), (16, 43), (17, 19), (17, 28), (17, 38), (17, 43), (18, 22), (19, 32), (20, 40), (20, 42), (20, 45), (21, 29), (22, 23), (22, 35), (23, 27), (23, 38), (23, 44), (24, 29), (25, 46), (26, 33), (26, 36), (27, 32), (27, 33), (28, 40), (30, 46), (31, 33), (31, 41), (32, 37), (32, 38), (33, 44), (34, 38), (35, 44), (36, 45), (39, 41), (40, 43)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 16) (col0 37) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 16 = 0 := perm_left (col0 16) (col0 37)
  have cv0 : c 37 = 1 := perm_right (col0 16) (col0 37) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e92 := (peel h).1
  have k0 : c 16 ≠ 0 → False := fun h => h cu0
  have k1 : c 37 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k11 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k12 : c 6 = 0 → c 6 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k13 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k14 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k15 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k16 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k17 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k19 : c 9 = 0 → c 9 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k20 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k21 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k22 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k23 : c 10 = 1 → c 10 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k24 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k25 : c 11 = 0 → c 11 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k26 : c 11 = 1 → c 11 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k27 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k28 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k30 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k31 : c 13 = 1 → c 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k33 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k35 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k36 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k37 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k38 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k39 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k40 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k41 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k42 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k43 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k44 : c 20 = 0 → c 20 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k45 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k46 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k47 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k48 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k49 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k50 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k51 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k54 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k55 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k56 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k57 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k58 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k59 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k60 : c 28 = 0 → c 28 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k62 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k63 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k64 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k65 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k66 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k67 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k68 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k69 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k70 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k71 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k72 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k73 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k74 : c 35 = 1 → c 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k75 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k76 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k77 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k78 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k79 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k80 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k81 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k82 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k83 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k84 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k85 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k86 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k87 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k88 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k90 : c 45 = 0 → c 45 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k91 : c 45 = 1 → c 45 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k92 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k93 : c 15 = 1 → c 46 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k94 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k95 : c 16 = 0 → c 25 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k96 : c 27 = 0 → c 32 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k97 : c 27 = 2 → c 32 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k98 : c 23 = 0 → c 38 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k99 : c 23 = 1 → c 38 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k100 : c 23 = 2 → c 38 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k101 : c 7 = 0 → c 29 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k102 : c 7 = 1 → c 29 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k103 : c 7 = 2 → c 29 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k104 : c 10 = 0 → c 12 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k105 : c 10 = 1 → c 12 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k106 : c 10 = 2 → c 12 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k107 : c 17 = 1 → c 19 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k108 : c 31 = 0 → c 41 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k109 : c 31 = 1 → c 41 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k110 : c 31 = 2 → c 41 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k111 : c 0 = 0 → c 21 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k112 : c 0 = 1 → c 21 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k113 : c 0 = 2 → c 21 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k114 : c 4 = 1 → c 37 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k115 : c 17 = 0 → c 28 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k116 : c 17 = 1 → c 28 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k117 : c 17 = 2 → c 28 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k118 : c 7 = 0 → c 41 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k119 : c 7 = 1 → c 41 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k120 : c 7 = 2 → c 41 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k121 : c 10 = 0 → c 13 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k122 : c 10 = 1 → c 13 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k123 : c 10 = 2 → c 13 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k124 : c 11 = 0 → c 22 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k125 : c 11 = 1 → c 22 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k126 : c 11 = 2 → c 22 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k127 : c 2 = 1 → c 29 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k128 : c 2 = 2 → c 29 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k129 : c 0 = 0 → c 30 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k130 : c 0 = 1 → c 30 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k131 : c 0 = 2 → c 30 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k132 : c 20 = 0 → c 40 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k133 : c 20 = 1 → c 40 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k134 : c 20 = 2 → c 40 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k135 : c 4 = 0 → c 27 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k136 : c 4 = 2 → c 27 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k137 : c 4 = 0 → c 31 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k138 : c 4 = 2 → c 31 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k139 : c 8 = 0 → c 9 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k140 : c 8 = 1 → c 9 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k141 : c 8 = 2 → c 9 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k142 : c 28 = 0 → c 40 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k143 : c 28 = 1 → c 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k144 : c 28 = 2 → c 40 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k145 : c 17 = 0 → c 38 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k146 : c 17 = 1 → c 38 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k147 : c 17 = 2 → c 38 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k148 : c 22 = 0 → c 23 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k149 : c 22 = 1 → c 23 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k150 : c 22 = 2 → c 23 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k151 : c 2 = 1 → c 41 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k152 : c 2 = 2 → c 41 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k153 : c 15 = 1 → c 42 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k154 : c 15 = 2 → c 42 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k155 : c 14 = 0 → c 21 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k156 : c 14 = 1 → c 21 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k157 : c 14 = 2 → c 21 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k158 : c 8 = 0 → c 42 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k159 : c 8 = 1 → c 42 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k160 : c 8 = 2 → c 42 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k161 : c 9 = 0 → c 30 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k162 : c 9 = 1 → c 30 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k163 : c 9 = 2 → c 30 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k164 : c 26 = 0 → c 33 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k165 : c 26 = 1 → c 33 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k166 : c 26 = 2 → c 33 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k167 : c 1 = 1 → c 40 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k168 : c 1 = 2 → c 40 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k169 : c 11 = 0 → c 38 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k170 : c 11 = 1 → c 38 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k171 : c 11 = 2 → c 38 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k172 : c 13 = 0 → c 36 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k173 : c 13 = 1 → c 36 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k174 : c 13 = 2 → c 36 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k175 : c 18 = 0 → c 22 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k176 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k177 : c 18 = 2 → c 22 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k178 : c 12 = 0 → c 28 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k179 : c 12 = 1 → c 28 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k180 : c 12 = 2 → c 28 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k181 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k182 : c 21 = 1 → c 29 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k183 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k184 : c 10 = 0 → c 11 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k185 : c 10 = 1 → c 11 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k186 : c 10 = 2 → c 11 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k187 : c 3 = 0 → c 9 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k188 : c 3 = 1 → c 9 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k189 : c 3 = 2 → c 9 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k190 : c 33 = 0 → c 44 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k191 : c 33 = 1 → c 44 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k192 : c 33 = 2 → c 44 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k193 : c 13 = 0 → c 14 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k194 : c 13 = 1 → c 14 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k195 : c 13 = 2 → c 14 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k196 : c 3 = 0 → c 26 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k197 : c 3 = 1 → c 26 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k198 : c 3 = 2 → c 26 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k199 : c 2 = 0 → c 16 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k200 : c 40 = 1 → c 43 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k201 : c 40 = 2 → c 43 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k202 : c 4 = 2 → c 39 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k203 : c 27 = 0 → c 33 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k204 : c 27 = 1 → c 33 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k205 : c 27 = 2 → c 33 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k206 : c 17 = 1 → c 43 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k207 : c 17 = 2 → c 43 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k208 : c 22 = 0 → c 35 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k209 : c 22 = 1 → c 35 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k210 : c 22 = 2 → c 35 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k211 : c 6 = 0 → c 31 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k212 : c 6 = 1 → c 31 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k213 : c 6 = 2 → c 31 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k214 : c 16 = 0 → c 19 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k215 : c 34 = 0 → c 38 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k216 : c 34 = 1 → c 38 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k217 : c 34 = 2 → c 38 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k218 : c 20 = 0 → c 42 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k219 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k220 : c 20 = 2 → c 42 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k221 : c 5 = 0 → c 21 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k222 : c 5 = 1 → c 21 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k223 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k224 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k225 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k226 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k227 : c 1 = 1 → c 42 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k228 : c 1 = 2 → c 42 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k229 : c 16 = 0 → c 43 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k230 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k231 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k232 : c 10 = 0 → c 18 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k233 : c 10 = 1 → c 18 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k234 : c 10 = 2 → c 18 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k235 : c 5 = 1 → c 25 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k236 : c 5 = 2 → c 25 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k237 : c 16 = 0 → c 39 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k238 : c 32 = 1 → c 37 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k239 : c 26 = 0 → c 36 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k240 : c 26 = 1 → c 36 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k241 : c 26 = 2 → c 36 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k242 : c 7 = 0 → c 14 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k243 : c 7 = 1 → c 14 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k244 : c 7 = 2 → c 14 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k245 : c 6 = 0 → c 7 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k246 : c 6 = 1 → c 7 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k247 : c 6 = 2 → c 7 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k248 : c 6 = 0 → c 26 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k249 : c 6 = 1 → c 26 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k250 : c 6 = 2 → c 26 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k251 : c 0 = 0 → c 18 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k252 : c 0 = 1 → c 18 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k253 : c 0 = 2 → c 18 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k254 : c 23 = 0 → c 27 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k255 : c 23 = 1 → c 27 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k256 : c 23 = 2 → c 27 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k257 : c 1 = 0 → c 16 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k258 : c 8 = 0 → c 45 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k259 : c 8 = 1 → c 45 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k260 : c 8 = 2 → c 45 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k261 : c 6 = 0 → c 13 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k262 : c 6 = 1 → c 13 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k263 : c 6 = 2 → c 13 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k264 : c 14 = 0 → c 18 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k265 : c 14 = 1 → c 18 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k266 : c 14 = 2 → c 18 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k267 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k268 : c 31 = 1 → c 33 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k269 : c 31 = 2 → c 33 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k270 : c 35 = 0 → c 44 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k271 : c 35 = 1 → c 44 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k272 : c 35 = 2 → c 44 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k273 : c 24 = 1 → c 29 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k274 : c 24 = 2 → c 29 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k275 : c 10 = 0 → c 34 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k276 : c 10 = 1 → c 34 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k277 : c 10 = 2 → c 34 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k278 : c 39 = 1 → c 41 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k279 : c 16 = 0 → c 24 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k280 : c 25 = 1 → c 46 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k281 : c 25 = 2 → c 46 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k282 : c 3 = 0 → c 44 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k283 : c 3 = 1 → c 44 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k284 : c 3 = 2 → c 44 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k285 : c 0 = 0 → c 35 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k286 : c 0 = 1 → c 35 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k287 : c 0 = 2 → c 35 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k288 : c 36 = 0 → c 45 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k289 : c 36 = 1 → c 45 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k290 : c 36 = 2 → c 45 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k291 : c 23 = 0 → c 44 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k292 : c 23 = 1 → c 44 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k293 : c 23 = 2 → c 44 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k294 : c 5 = 0 → c 30 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k295 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k296 : c 5 = 2 → c 30 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k297 : c 8 = 0 → c 46 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k298 : c 8 = 1 → c 46 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k299 : c 8 = 2 → c 46 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k300 : c 3 = 0 → c 45 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k301 : c 3 = 1 → c 45 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k302 : c 3 = 2 → c 45 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k303 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k304 : c 0 = 1 → c 34 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k305 : c 0 = 2 → c 34 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k306 : c 11 = 0 → c 28 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k307 : c 11 = 1 → c 28 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k308 : c 11 = 2 → c 28 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k309 : c 20 = 0 → c 45 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k310 : c 20 = 1 → c 45 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k311 : c 20 = 2 → c 45 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k312 : c 32 = 0 → c 38 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k313 : c 32 = 2 → c 38 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k314 : c 15 = 0 → c 16 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k315 : c 19 = 2 → c 32 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k316 : c 30 = 0 → c 46 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k317 : c 30 = 1 → c 46 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k318 : c 30 = 2 → c 46 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k319 : c 12 = 0 → c 20 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k320 : c 12 = 1 → c 20 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k321 : c 12 = 2 → c 20 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k322 : c 9 = 0 → c 35 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k323 : c 9 = 1 → c 35 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k324 : c 9 = 2 → c 35 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k325:c 25 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k95 p0 a0
  have k326:c 4 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k114 a0 p0
  have k327:c 2 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k199 a0 p0
  have k328:c 19 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k214 p0 a0
  have k329:c 43 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k229 p0 a0
  have k330:c 39 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k237 p0 a0
  have k331:c 32 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k238 a0 p0
  have k332:c 1 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k257 a0 p0
  have k333:c 24 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k279 p0 a0
  have k334:c 15 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k314 a0 p0
  have k335:c 33 = 1 → c 27 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k268 hu a0
   let p1:=nn (fun hu=>k66 hu p0 a2)
   let p2:=fun hu=>k137 hu p1
   let p3:=fun hu=>k326 hu
   let p4:=fun hu=>k204 hu a0
   let p5:=nn (fun hu=>k58 a1 p4 hu)
   let p6:=fun hu=>k136 hu p5
   k9 p2 p3 p6
  have k336:c 10 = 0 → c 11 ≠ 2 → c 12 ≠ 1 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k184 a0 hu
   let p1:=nn (fun hu=>k24 p0 hu a1)
   let p2:=fun hu=>k307 p1 hu
   let p3:=fun hu=>k104 a0 hu
   let p4:=nn (fun hu=>k27 p3 a2 hu)
   let p5:=fun hu=>k180 p4 hu
   k59 a3 p2 p5
  have k337:c 36 = 1 → c 10 ≠ 0 → c 6 ≠ 1 → c 26 ≠ 0 → c 34 ≠ 2 → c 7 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k240 hu a0
   let p1:=nn (fun hu=>k55 a3 p0 hu)
   let p2:=fun hu=>k250 hu p1
   let p3:=nn (fun hu=>k11 hu a2 p2)
   let p4:=fun hu=>k261 p3 hu
   let p5:=fun hu=>k173 hu a0
   let p6:=nn (fun hu=>k29 p4 p5 hu)
   let p7:=fun hu=>k123 hu p6
   let p8:=nn (fun hu=>k21 a1 hu p7)
   let p9:=fun hu=>k276 p8 hu
   let p10:=nn (fun hu=>k71 hu p9 a4)
   let p11:=fun hu=>k303 hu p10
   let p12:=fun hu=>k245 p3 hu
   let p13:=nn (fun hu=>k14 p12 hu a5)
   let p14:=fun hu=>k243 p13 hu
   let p15:=fun hu=>k195 p6 hu
   let p16:=nn (fun hu=>k32 hu p14 p15)
   let p17:=fun hu=>k264 p16 hu
   let p18:=fun hu=>k233 p8 hu
   let p19:=nn (fun hu=>k38 p17 p18 hu)
   let p20:=fun hu=>k253 hu p19
   let p21:=nn (fun hu=>k2 p11 hu p20)
   let p22:=fun hu=>k130 p21 hu
   let p23:=fun hu=>k318 hu a6
   let p24:=nn (fun hu=>k63 hu p22 p23)
   let p25:=fun hu=>k294 hu p24
   let p26:=fun hu=>k325 hu
   let p27:=fun hu=>k281 hu a6
   let p28:=nn (fun hu=>k54 p26 hu p27)
   let p29:=fun hu=>k235 hu p28
   let p30:=fun hu=>k155 p16 hu
   let p31:=fun hu=>k112 p21 hu
   let p32:=nn (fun hu=>k45 p30 p31 hu)
   let p33:=fun hu=>k223 hu p32
   k10 p25 p29 p33
  have k338:c 38 = 2 → c 41 = 2 → c 12 ≠ 1 → c 28 ≠ 0 → c 33 ≠ 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k171 hu a0
   let p1:=fun hu=>k336 hu p0 a2 a3
   let p2:=fun hu=>k331 hu
   let p3:=fun hu=>k313 hu a0
   let p4:=nn (fun hu=>k67 hu p2 p3)
   let p5:=fun hu=>k96 hu p4
   let p6:=fun hu=>k110 hu a1
   let p7:=fun hu=>k335 hu p5 p6
   let p8:=nn (fun hu=>k68 hu p7 a4)
   let p9:=fun hu=>k267 hu p8
   let p10:=nn (fun hu=>k66 p9 hu p6)
   let p11:=fun hu=>k212 hu p10
   let p12:=fun hu=>k164 hu p8
   let p13:=fun hu=>k217 hu a0
   let p14:=fun hu=>k120 hu a1
   let p15:=fun hu=>k337 hu p1 p11 p12 p13 p14 a6
   let p16:=nn (fun hu=>k75 hu p15 a5)
   let p17:=fun hu=>k224 hu p16
   let p18:=nn (fun hu=>k27 p17 a2 hu)
   let p19:=fun hu=>k106 hu p18
   let p20:=nn (fun hu=>k21 p1 hu p19)
   let p21:=fun hu=>k276 p20 hu
   let p22:=nn (fun hu=>k71 hu p21 p13)
   let p23:=fun hu=>k303 hu p22
   let p24:=fun hu=>k172 hu p16
   let p25:=fun hu=>k122 p20 hu
   let p26:=nn (fun hu=>k29 p24 p25 hu)
   let p27:=fun hu=>k263 hu p26
   let p28:=nn (fun hu=>k11 hu p11 p27)
   let p29:=fun hu=>k245 p28 hu
   let p30:=nn (fun hu=>k14 p29 hu p14)
   let p31:=fun hu=>k243 p30 hu
   let p32:=fun hu=>k195 p26 hu
   let p33:=nn (fun hu=>k32 hu p31 p32)
   let p34:=fun hu=>k264 p33 hu
   let p35:=fun hu=>k233 p20 hu
   let p36:=nn (fun hu=>k38 p34 p35 hu)
   let p37:=fun hu=>k253 hu p36
   let p38:=nn (fun hu=>k2 p23 hu p37)
   let p39:=fun hu=>k130 p38 hu
   let p40:=fun hu=>k318 hu a6
   let p41:=nn (fun hu=>k63 hu p39 p40)
   let p42:=fun hu=>k294 hu p41
   let p43:=fun hu=>k325 hu
   let p44:=fun hu=>k281 hu a6
   let p45:=nn (fun hu=>k54 p43 hu p44)
   let p46:=fun hu=>k235 hu p45
   let p47:=fun hu=>k155 p33 hu
   let p48:=fun hu=>k112 p38 hu
   let p49:=nn (fun hu=>k45 p47 p48 hu)
   let p50:=fun hu=>k223 hu p49
   k10 p42 p46 p50
  have k339:c 14 = 0 → c 22 ≠ 0 → c 18 ≠ 1 → c 35 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k264 a0 hu
   let p1:=nn (fun hu=>k38 p0 a2 hu)
   let p2:=fun hu=>k177 p1 hu
   let p3:=nn (fun hu=>k47 a1 hu p2)
   let p4:=fun hu=>k209 p3 hu
   let p5:=nn (fun hu=>k72 hu p4 a3)
   let p6:=fun hu=>k285 hu p5
   let p7:=fun hu=>k253 hu p1
   let p8:=nn (fun hu=>k2 p6 hu p7)
   let p9:=fun hu=>k130 p8 hu
   let p10:=fun hu=>k318 hu a4
   let p11:=nn (fun hu=>k63 hu p9 p10)
   let p12:=fun hu=>k294 hu p11
   let p13:=fun hu=>k325 hu
   let p14:=fun hu=>k281 hu a4
   let p15:=nn (fun hu=>k54 p13 hu p14)
   let p16:=fun hu=>k235 hu p15
   let p17:=fun hu=>k155 a0 hu
   let p18:=fun hu=>k112 p8 hu
   let p19:=nn (fun hu=>k45 p17 p18 hu)
   let p20:=fun hu=>k223 hu p19
   k10 p12 p16 p20
  have k340:c 6 = 2 → c 26 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=nn (fun hu=>k29 hu a2 p0)
   let p2:=fun hu=>k172 p1 hu
   let p3:=fun hu=>k250 a0 hu
   let p4:=nn (fun hu=>k55 a1 hu p3)
   let p5:=fun hu=>k240 p4 hu
   k75 p2 p5 a3
  have k341:c 10 = 1 → c 11 ≠ 2 → c 38 ≠ 2 → c 7 ≠ 2 → c 31 ≠ 2 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k24 hu p0 a1)
   let p2:=fun hu=>k124 p1 hu
   let p3:=fun hu=>k233 a0 hu
   let p4:=fun hu=>k272 hu a5
   let p5:=fun hu=>k339 hu p2 p3 p4 a7
   let p6:=fun hu=>k169 p1 hu
   let p7:=nn (fun hu=>k77 p6 hu a2)
   let p8:=fun hu=>k99 hu p7
   let p9:=fun hu=>k293 hu a5
   let p10:=nn (fun hu=>k50 hu p8 p9)
   let p11:=fun hu=>k254 p10 hu
   let p12:=fun hu=>k335 hu p11 a4
   let p13:=fun hu=>k192 hu a5
   let p14:=nn (fun hu=>k68 hu p12 p13)
   let p15:=fun hu=>k267 hu p14
   let p16:=nn (fun hu=>k66 p15 hu a4)
   let p17:=fun hu=>k212 hu p16
   let p18:=fun hu=>k164 hu p14
   let p19:=fun hu=>k122 a0 hu
   let p20:=fun hu=>k340 hu p18 p19 a6
   let p21:=nn (fun hu=>k11 hu p17 p20)
   let p22:=fun hu=>k245 p21 hu
   let p23:=nn (fun hu=>k14 p22 hu a3)
   let p24:=fun hu=>k243 p23 hu
   let p25:=fun hu=>k261 p21 hu
   let p26:=nn (fun hu=>k29 p25 p19 hu)
   let p27:=fun hu=>k195 p26 hu
   k32 p5 p24 p27
  have k342:c 27 = 0 → c 38 ≠ 2 → c 17 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k50 p0 hu a3)
   let p2:=fun hu=>k99 p1 hu
   let p3:=nn (fun hu=>k77 hu p2 a1)
   let p4:=fun hu=>k145 hu p3
   let p5:=fun hu=>k328 hu
   let p6:=fun hu=>k96 a0 hu
   let p7:=fun hu=>k331 hu
   let p8:=nn (fun hu=>k67 p6 p7 hu)
   let p9:=fun hu=>k315 hu p8
   let p10:=nn (fun hu=>k41 p5 hu p9)
   let p11:=fun hu=>k107 hu p10
   k36 p4 p11 a2
  have k343:c 38 = 0 → c 27 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k98 hu a0
   let p1:=nn (fun hu=>k50 p0 hu a2)
   let p2:=fun hu=>k255 p1 hu
   let p3:=fun hu=>k312 hu a0
   let p4:=fun hu=>k331 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k97 hu p5
   k58 a1 p2 p6
  have k344:c 11 ≠ 2 → c 33 = 0 → c 41 = 2 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k336 hu a0 a3 a4
   let p1:=fun hu=>k69 a1 hu
   let p2:=fun hu=>k338 hu a2 a3 a4 p1 a6 a7
   let p3:=fun hu=>k120 hu a2
   let p4:=fun hu=>k110 hu a2
   let p5:=fun hu=>k341 hu a0 p2 p3 p4 a5 a6 a7
   let p6:=nn (fun hu=>k21 p0 p5 hu)
   let p7:=fun hu=>k106 p6 hu
   let p8:=nn (fun hu=>k27 hu a3 p7)
   let p9:=fun hu=>k267 hu a1
   let p10:=nn (fun hu=>k66 p9 hu p4)
   let p11:=fun hu=>k212 hu p10
   let p12:=fun hu=>k164 hu a1
   let p13:=fun hu=>k277 p6 hu
   let p14:=fun hu=>k337 hu p0 p11 p12 p13 p3 a7
   let p15:=nn (fun hu=>k75 hu p14 a6)
   k224 p8 p15
  have k345:c 13 ≠ 1 → c 14 ≠ 0 → c 6 ≠ 1 → c 26 ≠ 0 → c 7 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k340 hu a3 a0 a5
   let p1:=nn (fun hu=>k11 hu a2 p0)
   let p2:=fun hu=>k245 p1 hu
   let p3:=nn (fun hu=>k14 p2 hu a4)
   let p4:=fun hu=>k243 p3 hu
   let p5:=fun hu=>k261 p1 hu
   let p6:=nn (fun hu=>k29 p5 a0 hu)
   let p7:=fun hu=>k195 p6 hu
   k32 a1 p4 p7
  have k346:c 41 = 2 → c 12 ≠ 1 → c 28 ≠ 0 → c 17 ≠ 2 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k192 hu a4
   let p1:=fun hu=>k338 hu a0 a1 a2 p0 a5 a6
   let p2:=fun hu=>k293 hu a4
   let p3:=fun hu=>k342 hu p1 a3 p2
   let p4:=fun hu=>k343 hu p3 p2
   let p5:=nn (fun hu=>k77 p4 hu p1)
   let p6:=fun hu=>k99 hu p5
   let p7:=nn (fun hu=>k50 hu p6 p2)
   let p8:=fun hu=>k148 hu p7
   let p9:=fun hu=>k110 hu a0
   let p10:=fun hu=>k335 hu p3 p9
   let p11:=nn (fun hu=>k68 hu p10 p0)
   let p12:=nn (fun hu=>k344 hu p11 a0 a1 a2 a4 a5 a6)
   let p13:=fun hu=>k126 p12 hu
   let p14:=nn (fun hu=>k47 p8 hu p13)
   let p15:=fun hu=>k176 hu p14
   let p16:=fun hu=>k272 hu a4
   let p17:=fun hu=>k339 hu p8 p15 p16 a6
   let p18:=fun hu=>k267 hu p11
   let p19:=nn (fun hu=>k66 p18 hu p9)
   let p20:=fun hu=>k212 hu p19
   let p21:=fun hu=>k164 hu p11
   let p22:=fun hu=>k120 hu a0
   let p23:=nn (fun hu=>k345 hu p17 p20 p21 p22 a5)
   let p24:=fun hu=>k122 hu p23
   let p25:=fun hu=>k186 hu p12
   let p26:=nn (fun hu=>k21 hu p24 p25)
   let p27:=fun hu=>k232 p26 hu
   let p28:=fun hu=>k194 p23 hu
   let p29:=nn (fun hu=>k32 p17 p28 hu)
   let p30:=fun hu=>k266 p29 hu
   k38 p27 p15 p30
  have k347:c 10 = 0 → c 14 ≠ 1 → c 38 ≠ 0 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k336 a0 hu a3 a4)
   let p1:=fun hu=>k171 p0 hu
   let p2:=nn (fun hu=>k77 a2 hu p1)
   let p3:=fun hu=>k99 hu p2
   let p4:=fun hu=>k293 hu a5
   let p5:=nn (fun hu=>k50 hu p3 p4)
   let p6:=fun hu=>k148 hu p5
   let p7:=fun hu=>k126 p0 hu
   let p8:=nn (fun hu=>k47 p6 hu p7)
   let p9:=fun hu=>k176 hu p8
   let p10:=fun hu=>k272 hu a5
   let p11:=fun hu=>k339 hu p6 p9 p10 a6
   let p12:=nn (fun hu=>k32 p11 a1 hu)
   let p13:=fun hu=>k232 a0 hu
   let p14:=nn (fun hu=>k38 p13 p9 hu)
   k266 p12 p14
  have k348:c 10 ≠ 0 → c 6 ≠ 1 → c 10 ≠ 1 → c 7 ≠ 2 → c 26 ≠ 0 → c 12 ≠ 1 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k21 a0 a2 hu)
   let p1:=fun hu=>k106 p0 hu
   let p2:=nn (fun hu=>k27 hu a5 p1)
   let p3:=fun hu=>k277 p0 hu
   let p4:=fun hu=>k337 hu a0 a1 a4 p3 a3 a7
   let p5:=nn (fun hu=>k75 hu p4 a6)
   k224 p2 p5
  have k349:c 6 ≠ 1 → c 10 ≠ 1 → c 7 ≠ 2 → c 33 = 0 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k164 hu a3
   let p1:=nn (fun hu=>k348 hu a0 a1 a2 p0 a4 a7 a8)
   let p2:=fun hu=>k203 hu a3
   let p3:=fun hu=>k293 hu a6
   let p4:=fun hu=>k343 hu p2 p3
   let p5:=nn (fun hu=>k347 p1 hu p4 a4 a5 a6 a8)
   let p6:=fun hu=>k194 hu p5
   let p7:=fun hu=>k33 hu p5
   k345 p6 p7 a0 p0 a2 a7
  have k350:c 10 ≠ 1 → c 7 ≠ 2 → c 33 = 0 → c 41 ≠ 2 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k203 hu a2
   let p1:=fun hu=>k293 hu a6
   let p2:=fun hu=>k343 hu p0 p1
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k281 hu a8
   let p5:=nn (fun hu=>k54 p3 hu p4)
   let p6:=fun hu=>k235 hu p5
   let p7:=fun hu=>k333 hu
   let p8:=nn (fun hu=>k349 hu a0 a1 a2 a4 a5 a6 a7 a8)
   let p9:=fun hu=>k246 p8 hu
   let p10:=nn (fun hu=>k14 hu p9 a1)
   let p11:=fun hu=>k101 p10 hu
   let p12:=fun hu=>k327 hu
   let p13:=fun hu=>k118 p10 hu
   let p14:=nn (fun hu=>k81 p13 hu a3)
   let p15:=fun hu=>k151 hu p14
   let p16:=nn (fun hu=>k5 p12 p15 hu)
   let p17:=fun hu=>k128 p16 hu
   let p18:=nn (fun hu=>k61 p11 hu p17)
   let p19:=fun hu=>k273 hu p18
   let p20:=nn (fun hu=>k53 p7 p19 hu)
   let p21:=fun hu=>k231 hu p20
   let p22:=nn (fun hu=>k10 hu p6 p21)
   let p23:=fun hu=>k294 p22 hu
   let p24:=fun hu=>k318 hu a8
   let p25:=nn (fun hu=>k63 p23 hu p24)
   let p26:=fun hu=>k130 hu p25
   let p27:=fun hu=>k221 p22 hu
   let p28:=fun hu=>k182 hu p18
   let p29:=nn (fun hu=>k45 p27 p28 hu)
   let p30:=fun hu=>k113 hu p29
   let p31:=nn (fun hu=>k2 hu p26 p30)
   let p32:=fun hu=>k285 p31 hu
   let p33:=fun hu=>k272 hu a6
   let p34:=nn (fun hu=>k72 p32 hu p33)
   let p35:=fun hu=>k209 hu p34
   let p36:=fun hu=>k251 p31 hu
   let p37:=fun hu=>k242 p10 hu
   let p38:=fun hu=>k157 hu p29
   let p39:=nn (fun hu=>k32 p37 hu p38)
   let p40:=fun hu=>k265 p39 hu
   let p41:=nn (fun hu=>k38 p36 p40 hu)
   let p42:=fun hu=>k177 p41 hu
   let p43:=nn (fun hu=>k47 hu p35 p42)
   let p44:=fun hu=>k148 p43 hu
   let p45:=nn (fun hu=>k50 p44 hu p1)
   let p46:=fun hu=>k99 p45 hu
   let p47:=fun hu=>k234 hu p41
   let p48:=nn (fun hu=>k21 hu a0 p47)
   let p49:=nn (fun hu=>k336 p48 hu a4 a5)
   let p50:=fun hu=>k171 p49 hu
   k77 p2 p46 p50
  have k351:c 0 = 0 → c 10 = 1 → c 38 ≠ 0 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 a0 hu
   let p1:=fun hu=>k272 hu a3
   let p2:=nn (fun hu=>k72 p0 hu p1)
   let p3:=fun hu=>k209 hu p2
   let p4:=fun hu=>k251 a0 hu
   let p5:=fun hu=>k233 a1 hu
   let p6:=nn (fun hu=>k38 p4 p5 hu)
   let p7:=fun hu=>k177 p6 hu
   let p8:=nn (fun hu=>k47 hu p3 p7)
   let p9:=fun hu=>k148 p8 hu
   let p10:=fun hu=>k303 a0 hu
   let p11:=fun hu=>k276 a1 hu
   let p12:=nn (fun hu=>k71 p10 p11 hu)
   let p13:=fun hu=>k217 p12 hu
   let p14:=nn (fun hu=>k77 a2 hu p13)
   let p15:=fun hu=>k99 hu p14
   let p16:=fun hu=>k293 hu a3
   k50 p9 p15 p16
  have k352:c 22 = 0 → c 11 ≠ 1 → c 38 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k50 p0 hu a3)
   let p2:=fun hu=>k99 p1 hu
   let p3:=fun hu=>k124 hu a0
   let p4:=nn (fun hu=>k24 p3 a1 hu)
   let p5:=fun hu=>k171 p4 hu
   k77 a2 p2 p5
  have k353:c 7 ≠ 2 → c 33 = 0 → c 41 ≠ 2 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k350 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k203 hu a1
   let p2:=fun hu=>k293 hu a5
   let p3:=fun hu=>k343 hu p1 p2
   let p4:=fun hu=>k351 hu p0 p3 a5
   let p5:=fun hu=>k325 hu
   let p6:=fun hu=>k281 hu a7
   let p7:=nn (fun hu=>k54 p5 hu p6)
   let p8:=fun hu=>k235 hu p7
   let p9:=fun hu=>k333 hu
   let p10:=fun hu=>k122 p0 hu
   let p11:=fun hu=>k185 p0 hu
   let p12:=fun hu=>k352 hu p11 p3 p2
   let p13:=fun hu=>k233 p0 hu
   let p14:=fun hu=>k272 hu a5
   let p15:=fun hu=>k339 hu p12 p13 p14 a7
   let p16:=fun hu=>k164 hu a1
   let p17:=nn (fun hu=>k345 p10 p15 hu p16 a0 a6)
   let p18:=fun hu=>k246 p17 hu
   let p19:=nn (fun hu=>k14 hu p18 a0)
   let p20:=fun hu=>k101 p19 hu
   let p21:=fun hu=>k327 hu
   let p22:=fun hu=>k118 p19 hu
   let p23:=nn (fun hu=>k81 p22 hu a2)
   let p24:=fun hu=>k151 hu p23
   let p25:=nn (fun hu=>k5 p21 p24 hu)
   let p26:=fun hu=>k128 p25 hu
   let p27:=nn (fun hu=>k61 p20 hu p26)
   let p28:=fun hu=>k273 hu p27
   let p29:=nn (fun hu=>k53 p9 p28 hu)
   let p30:=fun hu=>k231 hu p29
   let p31:=nn (fun hu=>k10 hu p8 p30)
   let p32:=fun hu=>k294 p31 hu
   let p33:=fun hu=>k318 hu a7
   let p34:=nn (fun hu=>k63 p32 hu p33)
   let p35:=fun hu=>k130 hu p34
   let p36:=fun hu=>k221 p31 hu
   let p37:=fun hu=>k182 hu p27
   let p38:=nn (fun hu=>k45 p36 p37 hu)
   let p39:=fun hu=>k113 hu p38
   k2 p4 p35 p39
  have k354:c 5 = 2 → c 21 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k45 hu a1 p0)
   let p2:=fun hu=>k181 p1 hu
   let p3:=fun hu=>k333 hu
   let p4:=fun hu=>k231 a0 hu
   let p5:=nn (fun hu=>k53 p3 hu p4)
   let p6:=fun hu=>k273 p5 hu
   k61 p2 p6 a2
  have k355:c 10 = 1 → c 14 ≠ 2 → c 29 ≠ 2 → c 38 ≠ 0 → c 44 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k351 hu a0 a3 a4
   let p1:=fun hu=>k325 hu
   let p2:=fun hu=>k281 hu a5
   let p3:=nn (fun hu=>k54 p1 hu p2)
   let p4:=fun hu=>k235 hu p3
   let p5:=fun hu=>k185 a0 hu
   let p6:=fun hu=>k293 hu a4
   let p7:=fun hu=>k352 hu p5 a3 p6
   let p8:=fun hu=>k233 a0 hu
   let p9:=fun hu=>k272 hu a4
   let p10:=fun hu=>k339 hu p7 p8 p9 a5
   let p11:=nn (fun hu=>k32 p10 hu a1)
   let p12:=fun hu=>k156 p11 hu
   let p13:=fun hu=>k354 hu p12 a2
   let p14:=nn (fun hu=>k10 hu p4 p13)
   let p15:=fun hu=>k294 p14 hu
   let p16:=fun hu=>k318 hu a5
   let p17:=nn (fun hu=>k63 p15 hu p16)
   let p18:=fun hu=>k130 hu p17
   let p19:=fun hu=>k221 p14 hu
   let p20:=nn (fun hu=>k45 p19 p12 hu)
   let p21:=fun hu=>k113 hu p20
   k2 p0 p18 p21
  have k356:c 18 = 2 → c 22 ≠ 1 → c 10 ≠ 1 → c 38 ≠ 0 → c 12 ≠ 1 → c 28 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k47 hu a1 p0)
   let p2:=nn (fun hu=>k352 p1 hu a3 a6)
   let p3:=fun hu=>k234 hu a0
   let p4:=nn (fun hu=>k21 hu a2 p3)
   let p5:=nn (fun hu=>k336 p4 hu a4 a5)
   k26 p2 p5
  have k357:c 14 ≠ 1 → c 10 ≠ 1 → c 14 ≠ 2 → c 38 ≠ 0 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k347 hu a0 a3 a4 a5 a6 a8
   let p1:=nn (fun hu=>k21 p0 a1 hu)
   let p2:=fun hu=>k106 p1 hu
   let p3:=nn (fun hu=>k27 hu a4 p2)
   let p4:=fun hu=>k224 p3 hu
   let p5:=nn (fun hu=>k32 hu a0 a2)
   let p6:=fun hu=>k193 hu p5
   let p7:=fun hu=>k123 p1 hu
   let p8:=nn (fun hu=>k29 p6 hu p7)
   let p9:=fun hu=>k173 p8 hu
   k75 p4 p9 a7
  have k358:c 33 = 0 → c 41 ≠ 2 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k325 hu
   let p1:=fun hu=>k281 hu a6
   let p2:=nn (fun hu=>k54 p0 hu p1)
   let p3:=fun hu=>k235 hu p2
   let p4:=nn (fun hu=>k353 hu a0 a1 a2 a3 a4 a5 a6)
   let p5:=fun hu=>k244 p4 hu
   let p6:=fun hu=>k103 p4 hu
   let p7:=fun hu=>k203 hu a0
   let p8:=fun hu=>k293 hu a4
   let p9:=fun hu=>k343 hu p7 p8
   let p10:=fun hu=>k355 hu p5 p6 p9 a4 a6
   let p11:=nn (fun hu=>k357 hu p10 p5 p9 a2 a3 a4 a5 a6)
   let p12:=fun hu=>k156 p11 hu
   let p13:=fun hu=>k354 hu p12 p6
   let p14:=nn (fun hu=>k10 hu p3 p13)
   let p15:=fun hu=>k294 p14 hu
   let p16:=fun hu=>k318 hu a6
   let p17:=nn (fun hu=>k63 p15 hu p16)
   let p18:=fun hu=>k130 hu p17
   let p19:=fun hu=>k221 p14 hu
   let p20:=nn (fun hu=>k45 p19 p12 hu)
   let p21:=fun hu=>k113 hu p20
   let p22:=nn (fun hu=>k2 hu p18 p21)
   let p23:=fun hu=>k251 p22 hu
   let p24:=fun hu=>k265 p11 hu
   let p25:=nn (fun hu=>k38 p23 p24 hu)
   let p26:=fun hu=>k285 p22 hu
   let p27:=fun hu=>k272 hu a4
   let p28:=nn (fun hu=>k72 p26 hu p27)
   let p29:=fun hu=>k209 hu p28
   k356 p25 p29 p10 p9 a2 a3 p8
  have k359:c 0 = 0 → c 18 ≠ 1 → c 38 ≠ 0 → c 10 ≠ 1 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k38 p0 a1 hu)
   let p2:=fun hu=>k285 a0 hu
   let p3:=fun hu=>k272 hu a6
   let p4:=nn (fun hu=>k72 p2 hu p3)
   let p5:=fun hu=>k209 hu p4
   let p6:=fun hu=>k293 hu a6
   k356 p1 p5 a3 a2 a4 a5 p6
  have k360:c 0 = 1 → c 29 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=fun hu=>k318 hu a2
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k294 hu p2
   let p4:=fun hu=>k325 hu
   let p5:=fun hu=>k281 hu a2
   let p6:=nn (fun hu=>k54 p4 hu p5)
   let p7:=fun hu=>k235 hu p6
   let p8:=fun hu=>k112 a0 hu
   let p9:=fun hu=>k354 hu p8 a1
   k10 p3 p7 p9
  have k361:c 21 ≠ 1 → c 21 ≠ 2 → c 29 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k45 hu a0 a1)
   let p1:=fun hu=>k221 hu p0
   let p2:=fun hu=>k354 hu a0 a2
   k10 p1 a3 p2
  have k362:c 18 ≠ 1 → c 38 ≠ 0 → c 10 ≠ 1 → c 0 ≠ 1 → c 29 ≠ 2 → c 31 ≠ 1 → c 41 ≠ 2 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k359 hu a0 a1 a2 a7 a8 a9
   let p1:=nn (fun hu=>k2 p0 a3 hu)
   let p2:=fun hu=>k253 p1 hu
   let p3:=nn (fun hu=>k38 hu a0 p2)
   let p4:=fun hu=>k232 hu p3
   let p5:=nn (fun hu=>k21 p4 a2 hu)
   let p6:=fun hu=>k106 p5 hu
   let p7:=nn (fun hu=>k27 hu a7 p6)
   let p8:=fun hu=>k224 p7 hu
   let p9:=nn (fun hu=>k75 p8 hu a10)
   let p10:=fun hu=>k173 hu p9
   let p11:=fun hu=>k264 hu p3
   let p12:=fun hu=>k113 p1 hu
   let p13:=nn (fun hu=>k361 hu p12 a4 a11)
   let p14:=fun hu=>k182 p13 hu
   let p15:=nn (fun hu=>k61 hu p14 a4)
   let p16:=fun hu=>k101 hu p15
   let p17:=fun hu=>k156 hu p13
   let p18:=nn (fun hu=>k32 p11 p17 hu)
   let p19:=fun hu=>k244 hu p18
   let p20:=nn (fun hu=>k14 p16 hu p19)
   let p21:=fun hu=>k246 hu p20
   let p22:=nn (fun hu=>k345 p10 p11 p21 hu p19 a10)
   let p23:=fun hu=>k248 hu p22
   let p24:=fun hu=>k119 p20 hu
   let p25:=nn (fun hu=>k81 hu p24 a6)
   let p26:=fun hu=>k108 hu p25
   let p27:=nn (fun hu=>k66 p26 a5 hu)
   let p28:=fun hu=>k213 hu p27
   k11 p23 p21 p28
  have k363:c 38 ≠ 0 → c 10 ≠ 1 → c 29 ≠ 2 → c 41 ≠ 2 → c 12 ≠ 1 → c 28 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k360 hu a2 a8
   let p1:=fun hu=>k358 hu a3 a4 a5 a6 a7 a8
   let p2:=fun hu=>k192 hu a6
   let p3:=nn (fun hu=>k68 p1 hu p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k325 hu
   let p6:=fun hu=>k281 hu a8
   let p7:=nn (fun hu=>k54 p5 hu p6)
   let p8:=fun hu=>k235 hu p7
   let p9:=nn (fun hu=>k362 hu a0 a1 p0 a2 p4 a3 a4 a5 a6 a7 p8)
   let p10:=fun hu=>k265 hu p9
   let p11:=nn (fun hu=>k357 p10 a1 hu a0 a4 a5 a6 a7 a8)
   let p12:=fun hu=>k157 p11 hu
   let p13:=nn (fun hu=>k361 hu p12 a2 p8)
   let p14:=fun hu=>k182 p13 hu
   let p15:=nn (fun hu=>k61 hu p14 a2)
   let p16:=fun hu=>k101 hu p15
   let p17:=fun hu=>k244 hu p11
   let p18:=nn (fun hu=>k14 p16 hu p17)
   let p19:=fun hu=>k119 p18 hu
   let p20:=nn (fun hu=>k81 hu p19 a3)
   let p21:=fun hu=>k108 hu p20
   let p22:=fun hu=>k347 hu p10 a0 a4 a5 a6 a8
   let p23:=nn (fun hu=>k21 p22 a1 hu)
   let p24:=fun hu=>k106 p23 hu
   let p25:=nn (fun hu=>k27 hu a4 p24)
   let p26:=fun hu=>k224 p25 hu
   let p27:=nn (fun hu=>k75 p26 hu a7)
   let p28:=fun hu=>k173 hu p27
   let p29:=fun hu=>k123 p23 hu
   let p30:=nn (fun hu=>k29 hu p28 p29)
   let p31:=fun hu=>k261 hu p30
   let p32:=fun hu=>k246 hu p18
   let p33:=nn (fun hu=>k11 p31 p32 hu)
   let p34:=fun hu=>k213 p33 hu
   k66 p21 p4 p34
  have k364:c 38 = 0 → c 17 ≠ 2 → c 23 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k78 a0 hu
   let p1:=fun hu=>k342 hu p0 a1 a2
   k343 a0 p1 a2
  have k365:c 29 ≠ 2 → c 41 ≠ 2 → c 12 ≠ 1 → c 28 ≠ 0 → c 38 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k363 a4 hu a0 a1 a2 a3 a5 a6 a7)
   let p1:=fun hu=>k351 hu p0 a4 a5
   let p2:=fun hu=>k360 hu a0 a7
   let p3:=nn (fun hu=>k2 p1 p2 hu)
   let p4:=fun hu=>k113 p3 hu
   let p5:=fun hu=>k325 hu
   let p6:=fun hu=>k281 hu a7
   let p7:=nn (fun hu=>k54 p5 hu p6)
   let p8:=fun hu=>k235 hu p7
   let p9:=nn (fun hu=>k361 hu p4 a0 p8)
   let p10:=fun hu=>k182 p9 hu
   let p11:=nn (fun hu=>k61 hu p10 a0)
   let p12:=fun hu=>k101 hu p11
   let p13:=nn (fun hu=>k355 p0 hu a0 a4 a5 a7)
   let p14:=fun hu=>k244 hu p13
   let p15:=nn (fun hu=>k14 p12 hu p14)
   let p16:=fun hu=>k119 p15 hu
   let p17:=nn (fun hu=>k81 hu p16 a1)
   let p18:=fun hu=>k108 hu p17
   let p19:=fun hu=>k358 hu a1 a2 a3 a5 a6 a7
   let p20:=fun hu=>k192 hu a5
   let p21:=nn (fun hu=>k68 p19 hu p20)
   let p22:=fun hu=>k268 hu p21
   let p23:=fun hu=>k122 p0 hu
   let p24:=fun hu=>k195 hu p13
   let p25:=nn (fun hu=>k29 hu p23 p24)
   let p26:=fun hu=>k261 hu p25
   let p27:=fun hu=>k246 hu p15
   let p28:=nn (fun hu=>k11 p26 p27 hu)
   let p29:=fun hu=>k213 p28 hu
   k66 p18 p22 p29
  have k366:c 40 = 0 → c 17 ≠ 2 → c 44 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k132 hu a0
   let p2:=fun hu=>k311 hu a3
   let p3:=nn (fun hu=>k42 p1 hu p2)
   let p4:=fun hu=>k320 hu p3
   let p5:=fun hu=>k142 hu a0
   let p6:=fun hu=>k290 hu a3
   let p7:=fun hu=>k346 hu p4 p5 a1 a2 p6 a4
   let p8:=fun hu=>k293 hu a2
   let p9:=fun hu=>k364 hu a1 p8
   let p10:=nn (fun hu=>k365 hu p7 p4 p5 p9 a2 p6 a4)
   let p11:=fun hu=>k128 hu p10
   let p12:=nn (fun hu=>k5 p0 hu p11)
   let p13:=fun hu=>k151 p12 hu
   let p14:=nn (fun hu=>k81 hu p13 p7)
   let p15:=fun hu=>k118 hu p14
   let p16:=fun hu=>k103 hu p10
   let p17:=nn (fun hu=>k14 p15 hu p16)
   let p18:=fun hu=>k243 p17 hu
   let p19:=fun hu=>k347 hu p18 p9 p4 p5 a2 a4
   let p20:=fun hu=>k246 hu p17
   let p21:=fun hu=>k108 hu p14
   let p22:=fun hu=>k358 hu p7 p4 p5 a2 p6 a4
   let p23:=fun hu=>k192 hu a2
   let p24:=nn (fun hu=>k68 p22 hu p23)
   let p25:=fun hu=>k268 hu p24
   let p26:=nn (fun hu=>k66 p21 p25 hu)
   let p27:=fun hu=>k213 hu p26
   let p28:=nn (fun hu=>k11 hu p20 p27)
   let p29:=fun hu=>k248 p28 hu
   let p30:=nn (fun hu=>k348 p19 p20 hu p16 p29 p4 p6 a4)
   let p31:=fun hu=>k122 p30 hu
   let p32:=nn (fun hu=>k345 p31 hu p20 p29 p16 p6)
   let p33:=fun hu=>k185 p30 hu
   let p34:=fun hu=>k352 hu p33 p9 p8
   let p35:=fun hu=>k233 p30 hu
   let p36:=fun hu=>k272 hu a2
   k339 p32 p34 p35 p36 a4
  have k367:c 40 = 1 → c 20 ≠ 2 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k133 hu a0
   let p1:=nn (fun hu=>k42 hu p0 a1)
   let p2:=fun hu=>k218 p1 hu
   let p3:=fun hu=>k332 hu
   let p4:=fun hu=>k167 hu a0
   let p5:=nn (fun hu=>k4 p3 p4 hu)
   let p6:=fun hu=>k228 p5 hu
   k82 p2 a2 p6
  have k368:c 41 ≠ 2 → c 28 ≠ 0 → c 14 ≠ 0 → c 10 = 1 → c 29 = 2 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k128 hu a4
   let p2:=nn (fun hu=>k5 p0 hu p1)
   let p3:=fun hu=>k151 p2 hu
   let p4:=nn (fun hu=>k81 hu p3 a0)
   let p5:=fun hu=>k118 hu p4
   let p6:=fun hu=>k103 hu a4
   let p7:=nn (fun hu=>k14 p5 hu p6)
   let p8:=fun hu=>k246 hu p7
   let p9:=fun hu=>k108 hu p4
   let p10:=fun hu=>k105 a3 hu
   let p11:=fun hu=>k358 hu a0 p10 a1 a5 a6 a7
   let p12:=fun hu=>k192 hu a5
   let p13:=nn (fun hu=>k68 p11 hu p12)
   let p14:=fun hu=>k268 hu p13
   let p15:=nn (fun hu=>k66 p9 p14 hu)
   let p16:=fun hu=>k213 hu p15
   let p17:=nn (fun hu=>k11 hu p8 p16)
   let p18:=fun hu=>k122 a3 hu
   let p19:=nn (fun hu=>k345 p18 a2 p8 hu p6 a6)
   k248 p17 p19
  have k369:c 28 ≠ 0 → c 38 ≠ 0 → c 10 = 1 → c 29 = 2 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k122 a2 hu
   let p1:=fun hu=>k185 a2 hu
   let p2:=fun hu=>k293 hu a4
   let p3:=fun hu=>k352 hu p1 a1 p2
   let p4:=fun hu=>k233 a2 hu
   let p5:=fun hu=>k272 hu a4
   let p6:=fun hu=>k339 hu p3 p4 p5 a6
   let p7:=nn (fun hu=>k368 hu a0 p6 a2 a3 a4 a5 a6)
   let p8:=fun hu=>k105 a2 hu
   let p9:=fun hu=>k192 hu a4
   let p10:=fun hu=>k338 hu p7 p8 a0 p9 a5 a6
   let p11:=nn (fun hu=>k77 a1 hu p10)
   let p12:=fun hu=>k99 hu p11
   let p13:=nn (fun hu=>k50 hu p12 p2)
   let p14:=fun hu=>k254 p13 hu
   let p15:=fun hu=>k110 hu p7
   let p16:=fun hu=>k335 hu p14 p15
   let p17:=nn (fun hu=>k68 hu p16 p9)
   let p18:=fun hu=>k164 hu p17
   let p19:=fun hu=>k103 hu a3
   let p20:=nn (fun hu=>k345 p0 p6 hu p18 p19 a5)
   let p21:=fun hu=>k267 hu p17
   let p22:=nn (fun hu=>k66 p21 hu p15)
   k212 p20 p22
  have k370:c 31 ≠ 2 → c 27 ≠ 0 → c 14 ≠ 0 → c 13 ≠ 1 → c 7 ≠ 2 → c 33 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k335 hu a1 a0
   let p1:=nn (fun hu=>k68 hu p0 a5)
   let p2:=fun hu=>k164 hu p1
   let p3:=nn (fun hu=>k345 a3 a2 hu p2 a4 a6)
   let p4:=fun hu=>k267 hu p1
   let p5:=nn (fun hu=>k66 p4 hu a0)
   k212 p3 p5
  have k371:c 38 ≠ 0 → c 10 = 1 → c 29 = 2 → c 17 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k128 hu a2
   let p2:=nn (fun hu=>k5 p0 hu p1)
   let p3:=fun hu=>k151 p2 hu
   let p4:=nn (fun hu=>k369 hu a0 a1 a2 a4 a5 a6)
   let p5:=fun hu=>k115 hu p4
   let p6:=nn (fun hu=>k36 p5 a3 hu)
   let p7:=fun hu=>k147 p6 hu
   let p8:=nn (fun hu=>k77 a0 hu p7)
   let p9:=fun hu=>k99 hu p8
   let p10:=fun hu=>k293 hu a4
   let p11:=nn (fun hu=>k50 hu p9 p10)
   let p12:=fun hu=>k254 p11 hu
   let p13:=fun hu=>k185 a1 hu
   let p14:=fun hu=>k352 hu p13 a0 p10
   let p15:=fun hu=>k233 a1 hu
   let p16:=fun hu=>k272 hu a4
   let p17:=fun hu=>k339 hu p14 p15 p16 a6
   let p18:=fun hu=>k122 a1 hu
   let p19:=fun hu=>k103 hu a2
   let p20:=fun hu=>k192 hu a4
   let p21:=nn (fun hu=>k370 hu p12 p17 p18 p19 p20 a5)
   let p22:=fun hu=>k110 p21 hu
   let p23:=nn (fun hu=>k81 hu p3 p22)
   let p24:=fun hu=>k118 hu p23
   let p25:=nn (fun hu=>k14 p24 hu p19)
   let p26:=fun hu=>k246 hu p25
   let p27:=fun hu=>k213 hu p21
   let p28:=nn (fun hu=>k11 hu p26 p27)
   let p29:=nn (fun hu=>k345 p18 p17 p26 hu p19 a5)
   k248 p28 p29
  have k372:c 10 = 1 → c 29 = 2 → c 17 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k371 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k293 hu a3
   let p2:=nn (fun hu=>k343 p0 hu p1)
   let p3:=fun hu=>k203 p2 hu
   let p4:=fun hu=>k192 hu a3
   let p5:=nn (fun hu=>k68 p3 hu p4)
   let p6:=fun hu=>k268 hu p5
   let p7:=fun hu=>k135 hu p2
   let p8:=fun hu=>k326 hu
   let p9:=nn (fun hu=>k9 p7 p8 hu)
   let p10:=fun hu=>k138 p9 hu
   let p11:=nn (fun hu=>k66 hu p6 p10)
   let p12:=fun hu=>k211 hu p11
   let p13:=fun hu=>k98 hu p0
   let p14:=nn (fun hu=>k50 p13 hu p1)
   let p15:=fun hu=>k149 hu p14
   let p16:=fun hu=>k169 hu p0
   let p17:=fun hu=>k185 a0 hu
   let p18:=nn (fun hu=>k24 p16 p17 hu)
   let p19:=fun hu=>k126 p18 hu
   let p20:=nn (fun hu=>k47 hu p15 p19)
   let p21:=fun hu=>k208 p20 hu
   let p22:=fun hu=>k272 hu a3
   let p23:=nn (fun hu=>k72 p21 hu p22)
   let p24:=fun hu=>k286 hu p23
   let p25:=fun hu=>k215 hu p0
   let p26:=fun hu=>k276 a0 hu
   let p27:=nn (fun hu=>k71 p25 p26 hu)
   let p28:=fun hu=>k305 hu p27
   let p29:=nn (fun hu=>k2 hu p24 p28)
   let p30:=fun hu=>k111 p29 hu
   let p31:=fun hu=>k183 hu a1
   let p32:=nn (fun hu=>k45 p30 hu p31)
   let p33:=fun hu=>k156 hu p32
   let p34:=fun hu=>k175 hu p20
   let p35:=fun hu=>k233 a0 hu
   let p36:=nn (fun hu=>k38 p34 p35 hu)
   let p37:=fun hu=>k266 hu p36
   let p38:=nn (fun hu=>k32 hu p33 p37)
   let p39:=fun hu=>k242 hu p38
   let p40:=fun hu=>k103 hu a1
   let p41:=nn (fun hu=>k14 p39 hu p40)
   let p42:=fun hu=>k246 hu p41
   let p43:=fun hu=>k193 hu p38
   let p44:=fun hu=>k122 a0 hu
   let p45:=nn (fun hu=>k29 p43 p44 hu)
   let p46:=fun hu=>k263 hu p45
   k11 p12 p42 p46
  have k373:c 38 = 2 → c 11 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k201 a2 hu
   let p2:=nn (fun hu=>k84 p0 hu p1)
   let p3:=fun hu=>k206 hu p2
   let p4:=fun hu=>k147 hu a0
   let p5:=nn (fun hu=>k36 hu p3 p4)
   let p6:=fun hu=>k171 hu a0
   let p7:=nn (fun hu=>k24 a1 hu p6)
   let p8:=fun hu=>k307 p7 hu
   let p9:=fun hu=>k144 hu a2
   let p10:=nn (fun hu=>k59 hu p8 p9)
   k115 p5 p10
  have k374:c 14 = 0 → c 31 ≠ 2 → c 6 ≠ 1 → c 13 ≠ 1 → c 10 ≠ 1 → c 40 = 2 → c 44 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k193 hu a0
   let p1:=nn (fun hu=>k29 p0 a3 hu)
   let p2:=fun hu=>k263 hu p1
   let p3:=nn (fun hu=>k11 hu a2 p2)
   let p4:=fun hu=>k211 p3 hu
   let p5:=nn (fun hu=>k66 p4 hu a1)
   let p6:=fun hu=>k268 p5 hu
   let p7:=fun hu=>k192 hu a6
   let p8:=nn (fun hu=>k68 hu p6 p7)
   let p9:=fun hu=>k203 hu p8
   let p10:=fun hu=>k293 hu a6
   let p11:=fun hu=>k343 hu p9 p10
   let p12:=fun hu=>k123 hu p1
   let p13:=nn (fun hu=>k21 hu a4 p12)
   let p14:=fun hu=>k184 p13 hu
   let p15:=fun hu=>k373 hu p14 a5
   let p16:=nn (fun hu=>k77 p11 hu p15)
   let p17:=fun hu=>k170 hu p16
   let p18:=fun hu=>k352 hu p17 p11 p10
   let p19:=fun hu=>k272 hu a6
   let p20:=nn (fun hu=>k339 a0 p18 hu p19 a7)
   let p21:=nn (fun hu=>k24 p14 p17 hu)
   let p22:=fun hu=>k126 p21 hu
   let p23:=nn (fun hu=>k47 p18 hu p22)
   k176 p20 p23
  have k375:c 26 = 0 → c 6 ≠ 1 → c 13 ≠ 1 → c 10 ≠ 1 → c 12 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k248 hu a0
   let p1:=nn (fun hu=>k11 p0 a1 hu)
   let p2:=fun hu=>k263 p1 hu
   let p3:=nn (fun hu=>k29 hu a2 p2)
   let p4:=fun hu=>k121 hu p3
   let p5:=fun hu=>k239 a0 hu
   let p6:=nn (fun hu=>k75 p5 hu a5)
   let p7:=fun hu=>k225 hu p6
   let p8:=nn (fun hu=>k27 a4 p7 hu)
   let p9:=fun hu=>k106 hu p8
   k21 p4 a3 p9
  have k376:c 6 ≠ 1 → c 13 ≠ 1 → c 29 = 2 → c 40 = 2 → c 12 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k201 a3 hu
   let p2:=nn (fun hu=>k84 p0 hu p1)
   let p3:=fun hu=>k206 hu p2
   let p4:=fun hu=>k372 hu a2 p3 a5 a6 a7
   let p5:=fun hu=>k375 hu a0 a1 p4 a4 a6
   let p6:=fun hu=>k103 hu a2
   let p7:=nn (fun hu=>k345 a1 hu a0 p5 p6 a6)
   let p8:=fun hu=>k326 hu
   let p9:=nn (fun hu=>k374 p7 hu a0 a1 p4 a3 a5 a7)
   let p10:=fun hu=>k138 hu p9
   let p11:=nn (fun hu=>k9 hu p8 p10)
   let p12:=fun hu=>k135 p11 hu
   let p13:=fun hu=>k293 hu a5
   let p14:=fun hu=>k343 hu p12 p13
   let p15:=fun hu=>k193 hu p7
   let p16:=nn (fun hu=>k29 p15 a1 hu)
   let p17:=fun hu=>k123 hu p16
   let p18:=nn (fun hu=>k21 hu p4 p17)
   let p19:=fun hu=>k184 p18 hu
   let p20:=fun hu=>k373 hu p19 a3
   let p21:=nn (fun hu=>k77 p14 hu p20)
   let p22:=fun hu=>k170 hu p21
   let p23:=fun hu=>k352 hu p22 p14 p13
   let p24:=fun hu=>k272 hu a5
   let p25:=nn (fun hu=>k339 p7 p23 hu p24 a7)
   let p26:=nn (fun hu=>k24 p19 p22 hu)
   let p27:=fun hu=>k126 p26 hu
   let p28:=nn (fun hu=>k47 p23 hu p27)
   k176 p25 p28
  have k377:c 10 = 0 → c 22 ≠ 1 → c 14 ≠ 0 → c 13 ≠ 1 → c 21 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=fun hu=>k121 a0 hu
   let p2:=nn (fun hu=>k29 p1 a3 hu)
   let p3:=fun hu=>k195 p2 hu
   let p4:=nn (fun hu=>k32 a2 hu p3)
   let p5:=fun hu=>k265 p4 hu
   let p6:=nn (fun hu=>k38 p0 p5 hu)
   let p7:=fun hu=>k177 p6 hu
   let p8:=nn (fun hu=>k47 hu a1 p7)
   let p9:=fun hu=>k208 p8 hu
   let p10:=fun hu=>k156 p4 hu
   let p11:=nn (fun hu=>k45 hu p10 a4)
   let p12:=fun hu=>k111 hu p11
   let p13:=fun hu=>k253 hu p6
   let p14:=nn (fun hu=>k2 p12 hu p13)
   let p15:=fun hu=>k286 p14 hu
   k72 p9 p15 a5
  have k378:c 13 ≠ 1 → c 29 = 2 → c 40 = 2 → c 12 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k376 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k246 p0 hu
   let p2:=fun hu=>k103 hu a1
   let p3:=nn (fun hu=>k14 hu p1 p2)
   let p4:=fun hu=>k118 p3 hu
   let p5:=fun hu=>k327 hu
   let p6:=fun hu=>k128 hu a1
   let p7:=nn (fun hu=>k5 p5 hu p6)
   let p8:=fun hu=>k151 p7 hu
   let p9:=nn (fun hu=>k81 p4 p8 hu)
   let p10:=fun hu=>k110 hu p9
   let p11:=fun hu=>k242 p3 hu
   let p12:=fun hu=>k192 hu a4
   let p13:=nn (fun hu=>k370 p10 hu p11 a0 p2 p12 a5)
   let p14:=fun hu=>k254 hu p13
   let p15:=fun hu=>k293 hu a4
   let p16:=nn (fun hu=>k50 p14 hu p15)
   let p17:=fun hu=>k149 hu p16
   let p18:=fun hu=>k183 hu a1
   let p19:=fun hu=>k272 hu a4
   let p20:=fun hu=>k377 hu p17 p11 a0 p18 p19
   let p21:=fun hu=>k329 hu
   let p22:=fun hu=>k201 a2 hu
   let p23:=nn (fun hu=>k84 p21 hu p22)
   let p24:=fun hu=>k206 hu p23
   let p25:=fun hu=>k372 hu a1 p24 a4 a5 a6
   let p26:=nn (fun hu=>k21 p20 p25 hu)
   let p27:=fun hu=>k123 p26 hu
   let p28:=nn (fun hu=>k29 hu a0 p27)
   let p29:=fun hu=>k172 p28 hu
   let p30:=fun hu=>k106 p26 hu
   let p31:=nn (fun hu=>k27 a3 hu p30)
   let p32:=fun hu=>k225 p31 hu
   k75 p29 p32 a5
  have k379:c 27 = 0 → c 26 ≠ 0 → c 6 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a3)
   let p2:=fun hu=>k268 hu p1
   let p3:=fun hu=>k135 hu a0
   let p4:=fun hu=>k326 hu
   let p5:=nn (fun hu=>k9 p3 p4 hu)
   let p6:=fun hu=>k138 p5 hu
   let p7:=nn (fun hu=>k66 hu p2 p6)
   let p8:=fun hu=>k211 hu p7
   let p9:=fun hu=>k165 hu p1
   let p10:=nn (fun hu=>k55 a1 p9 hu)
   let p11:=fun hu=>k250 hu p10
   k11 p8 a2 p11
  have k380:c 10 ≠ 0 → c 38 ≠ 0 → c 26 ≠ 0 → c 6 ≠ 1 → c 10 ≠ 1 → c 7 ≠ 2 → c 40 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k348 a0 a3 a4 a5 a2 hu a7 a8)
   let p1:=fun hu=>k179 p0 hu
   let p2:=fun hu=>k144 hu a6
   let p3:=nn (fun hu=>k59 hu p1 p2)
   let p4:=fun hu=>k306 hu p3
   let p5:=nn (fun hu=>k21 a0 a4 hu)
   let p6:=fun hu=>k186 p5 hu
   let p7:=nn (fun hu=>k24 p4 hu p6)
   let p8:=fun hu=>k373 hu p4 a6
   let p9:=nn (fun hu=>k77 a1 hu p8)
   k170 p7 p9
  have k381:c 22 ≠ 0 → c 22 ≠ 2 → c 18 ≠ 0 → c 14 ≠ 1 → c 35 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k47 a0 hu a1)
   let p1:=fun hu=>k176 hu p0
   let p2:=fun hu=>k339 hu a0 p1 a4 a5
   let p3:=nn (fun hu=>k32 p2 a3 hu)
   let p4:=nn (fun hu=>k38 a2 p1 hu)
   k266 p3 p4
  have k382:c 29 = 2 → c 40 = 2 → c 12 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k378 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k173 p0 hu
   let p2:=nn (fun hu=>k75 hu p1 a4)
   let p3:=fun hu=>k239 hu p2
   let p4:=fun hu=>k262 hu p0
   let p5:=fun hu=>k192 hu a3
   let p6:=fun hu=>k379 hu p3 p4 p5
   let p7:=fun hu=>k293 hu a3
   let p8:=fun hu=>k343 hu p6 p7
   let p9:=fun hu=>k122 hu p0
   let p10:=fun hu=>k103 hu a0
   let p11:=nn (fun hu=>k380 hu p8 p3 p4 p9 p10 a1 a4 a5)
   let p12:=fun hu=>k184 p11 hu
   let p13:=fun hu=>k373 hu p12 a1
   let p14:=nn (fun hu=>k77 p8 hu p13)
   let p15:=fun hu=>k170 hu p14
   let p16:=nn (fun hu=>k24 p12 p15 hu)
   let p17:=fun hu=>k352 hu p15 p8 p7
   let p18:=fun hu=>k232 p11 hu
   let p19:=fun hu=>k194 p0 hu
   let p20:=fun hu=>k272 hu a3
   let p21:=nn (fun hu=>k381 p17 hu p18 p19 p20 a5)
   k126 p16 p21
  have k383:c 10 = 0 → c 38 ≠ 0 → c 14 ≠ 1 → c 40 = 2 → c 44 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k184 a0 hu
   let p1:=fun hu=>k373 hu p0 a3
   let p2:=nn (fun hu=>k77 a1 hu p1)
   let p3:=fun hu=>k170 hu p2
   let p4:=nn (fun hu=>k24 p0 p3 hu)
   let p5:=fun hu=>k293 hu a4
   let p6:=fun hu=>k352 hu p3 a1 p5
   let p7:=fun hu=>k232 a0 hu
   let p8:=fun hu=>k272 hu a4
   let p9:=nn (fun hu=>k381 p6 hu p7 a2 p8 a5)
   k126 p4 p9
  have k384:c 13 = 1 → c 40 = 2 → c 12 ≠ 0 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a4)
   let p2:=fun hu=>k239 hu p1
   let p3:=fun hu=>k262 hu a0
   let p4:=fun hu=>k192 hu a3
   let p5:=fun hu=>k379 hu p2 p3 p4
   let p6:=fun hu=>k293 hu a3
   let p7:=fun hu=>k343 hu p5 p6
   let p8:=fun hu=>k194 a0 hu
   let p9:=fun hu=>k383 hu p7 p8 a1 a3 a5
   let p10:=fun hu=>k122 hu a0
   let p11:=nn (fun hu=>k21 p9 p10 hu)
   let p12:=fun hu=>k106 p11 hu
   let p13:=nn (fun hu=>k27 a2 hu p12)
   let p14:=fun hu=>k179 p13 hu
   let p15:=fun hu=>k144 hu a1
   let p16:=nn (fun hu=>k59 hu p14 p15)
   let p17:=fun hu=>k306 hu p16
   let p18:=fun hu=>k186 p11 hu
   let p19:=nn (fun hu=>k24 p17 hu p18)
   let p20:=fun hu=>k373 hu p17 a1
   let p21:=nn (fun hu=>k77 p7 hu p20)
   k170 p19 p21
  have k385:c 11 = 1 → c 38 ≠ 0 → c 40 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k170 a0 hu
   let p1:=fun hu=>k25 hu a0
   let p2:=fun hu=>k373 hu p1 a2
   k77 a1 p0 p2
  have k386:c 27 ≠ 0 → c 11 ≠ 2 → c 29 ≠ 2 → c 40 = 2 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k293 hu a4
   let p1:=fun hu=>k343 hu a0 p0
   let p2:=fun hu=>k385 hu p1 a3
   let p3:=nn (fun hu=>k24 hu p2 a1)
   let p4:=fun hu=>k306 p3 hu
   let p5:=fun hu=>k144 hu a3
   let p6:=nn (fun hu=>k59 p4 hu p5)
   let p7:=fun hu=>k179 hu p6
   let p8:=nn (fun hu=>k365 a2 hu p7 p4 p1 a4 a5 a6)
   let p9:=fun hu=>k344 a1 hu p8 p7 p4 a4 a5 a6
   let p10:=fun hu=>k110 hu p8
   let p11:=fun hu=>k335 hu a0 p10
   let p12:=fun hu=>k192 hu a4
   k68 p9 p11 p12
  have k387:c 10 = 2 → c 13 ≠ 1 → c 12 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=nn (fun hu=>k29 hu a1 p0)
   let p2:=fun hu=>k172 p1 hu
   let p3:=fun hu=>k106 a0 hu
   let p4:=nn (fun hu=>k27 a2 hu p3)
   let p5:=fun hu=>k225 p4 hu
   k75 p2 p5 a3
  have k388:c 27 = 0 → c 14 ≠ 0 → c 10 = 1 → c 29 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k203 a0 hu
   let p2:=fun hu=>k192 hu a4
   let p3:=nn (fun hu=>k68 p1 hu p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k135 hu a0
   let p6:=fun hu=>k326 hu
   let p7:=nn (fun hu=>k9 p5 p6 hu)
   let p8:=fun hu=>k138 p7 hu
   let p9:=nn (fun hu=>k66 hu p4 p8)
   let p10:=fun hu=>k108 p9 hu
   let p11:=fun hu=>k330 hu
   let p12:=fun hu=>k202 p7 hu
   let p13:=nn (fun hu=>k79 p11 hu p12)
   let p14:=fun hu=>k278 p13 hu
   let p15:=nn (fun hu=>k81 p10 p14 hu)
   let p16:=fun hu=>k152 hu p15
   let p17:=nn (fun hu=>k5 p0 hu p16)
   let p18:=fun hu=>k127 p17 hu
   let p19:=nn (fun hu=>k61 hu p18 a3)
   let p20:=fun hu=>k101 hu p19
   let p21:=fun hu=>k120 hu p15
   let p22:=nn (fun hu=>k14 p20 hu p21)
   let p23:=fun hu=>k254 hu a0
   let p24:=fun hu=>k293 hu a4
   let p25:=nn (fun hu=>k50 p23 hu p24)
   let p26:=fun hu=>k149 hu p25
   let p27:=fun hu=>k99 p25 hu
   let p28:=fun hu=>k96 a0 hu
   let p29:=fun hu=>k331 hu
   let p30:=nn (fun hu=>k67 p28 p29 hu)
   let p31:=fun hu=>k313 p30 hu
   let p32:=nn (fun hu=>k77 hu p27 p31)
   let p33:=fun hu=>k169 hu p32
   let p34:=fun hu=>k185 a2 hu
   let p35:=nn (fun hu=>k24 p33 p34 hu)
   let p36:=fun hu=>k126 p35 hu
   let p37:=nn (fun hu=>k47 hu p26 p36)
   let p38:=fun hu=>k175 hu p37
   let p39:=fun hu=>k233 a2 hu
   let p40:=nn (fun hu=>k38 p38 p39 hu)
   let p41:=fun hu=>k266 hu p40
   let p42:=nn (fun hu=>k32 a1 hu p41)
   k243 p22 p42
  have k389:c 13 = 0 → c 10 = 1 → c 13 ≠ 1 → c 29 ≠ 2 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=fun hu=>k388 hu p0 a1 a3 a4
   let p2:=fun hu=>k293 hu a4
   let p3:=fun hu=>k343 hu p1 p2
   let p4:=fun hu=>k351 hu a1 p3 a4
   let p5:=fun hu=>k360 hu a3 a6
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k113 p6 hu
   let p8:=fun hu=>k325 hu
   let p9:=fun hu=>k281 hu a6
   let p10:=nn (fun hu=>k54 p8 hu p9)
   let p11:=fun hu=>k235 hu p10
   let p12:=nn (fun hu=>k361 hu p7 a3 p11)
   let p13:=fun hu=>k182 p12 hu
   let p14:=nn (fun hu=>k61 hu p13 a3)
   let p15:=fun hu=>k101 hu p14
   let p16:=fun hu=>k261 hu a0
   let p17:=nn (fun hu=>k355 a1 hu a3 p3 a4 a6)
   let p18:=fun hu=>k244 hu p17
   let p19:=fun hu=>k192 hu a4
   let p20:=nn (fun hu=>k370 hu p1 p0 a2 p18 p19 a5)
   let p21:=fun hu=>k213 hu p20
   let p22:=nn (fun hu=>k11 p16 hu p21)
   let p23:=fun hu=>k246 p22 hu
   k14 p15 p23 p18
  have k390:c 10 = 1 → c 13 ≠ 1 → c 29 ≠ 2 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k389 hu a0 a1 a2 a3 a4 a5
   let p1:=nn (fun hu=>k29 p0 a1 hu)
   let p2:=fun hu=>k195 p1 hu
   let p3:=nn (fun hu=>k355 a0 p2 a2 hu a3 a5)
   let p4:=fun hu=>k293 hu a3
   let p5:=nn (fun hu=>k343 p3 hu p4)
   let p6:=nn (fun hu=>k388 p5 hu a0 a2 a3)
   let p7:=fun hu=>k242 hu p6
   let p8:=fun hu=>k203 p5 hu
   let p9:=fun hu=>k192 hu a3
   let p10:=nn (fun hu=>k68 p8 hu p9)
   let p11:=fun hu=>k268 hu p10
   let p12:=fun hu=>k135 hu p5
   let p13:=fun hu=>k326 hu
   let p14:=nn (fun hu=>k9 p12 p13 hu)
   let p15:=fun hu=>k138 p14 hu
   let p16:=nn (fun hu=>k66 hu p11 p15)
   let p17:=fun hu=>k211 hu p16
   let p18:=fun hu=>k263 hu p1
   let p19:=nn (fun hu=>k11 p17 hu p18)
   let p20:=fun hu=>k246 p19 hu
   let p21:=fun hu=>k108 p16 hu
   let p22:=fun hu=>k330 hu
   let p23:=fun hu=>k202 p14 hu
   let p24:=nn (fun hu=>k79 p22 hu p23)
   let p25:=fun hu=>k278 p24 hu
   let p26:=nn (fun hu=>k81 p21 p25 hu)
   let p27:=fun hu=>k120 hu p26
   k14 p7 p20 p27
  have k391:c 27 = 0 → c 6 ≠ 2 → c 29 ≠ 2 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a3)
   let p2:=fun hu=>k268 hu p1
   let p3:=fun hu=>k135 hu a0
   let p4:=fun hu=>k326 hu
   let p5:=nn (fun hu=>k9 p3 p4 hu)
   let p6:=fun hu=>k138 p5 hu
   let p7:=nn (fun hu=>k66 hu p2 p6)
   let p8:=fun hu=>k211 hu p7
   let p9:=nn (fun hu=>k11 p8 hu a1)
   let p10:=fun hu=>k246 p9 hu
   let p11:=fun hu=>k108 p7 hu
   let p12:=fun hu=>k330 hu
   let p13:=fun hu=>k202 p5 hu
   let p14:=nn (fun hu=>k79 p12 hu p13)
   let p15:=fun hu=>k278 p14 hu
   let p16:=nn (fun hu=>k81 p11 p15 hu)
   let p17:=fun hu=>k120 hu p16
   let p18:=nn (fun hu=>k14 hu p10 p17)
   let p19:=fun hu=>k101 p18 hu
   let p20:=fun hu=>k327 hu
   let p21:=fun hu=>k152 hu p16
   let p22:=nn (fun hu=>k5 p20 hu p21)
   let p23:=fun hu=>k127 p22 hu
   k61 p19 p23 a2
  have k392:c 20 = 0 → c 44 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 a0 hu
   let p1:=fun hu=>k44 a0 hu
   let p2:=fun hu=>k334 hu
   let p3:=fun hu=>k94 hu a3
   let p4:=nn (fun hu=>k35 p2 hu p3)
   let p5:=fun hu=>k153 p4 hu
   let p6:=fun hu=>k367 hu p1 p5
   let p7:=nn (fun hu=>k80 p0 p6 hu)
   let p8:=fun hu=>k319 hu a0
   let p9:=fun hu=>k290 hu a2
   let p10:=fun hu=>k382 hu p7 p8 a1 p9 a3
   let p11:=fun hu=>k360 hu p10 a3
   let p12:=fun hu=>k384 hu p7 p8 a1 p9 a3
   let p13:=fun hu=>k390 hu p12 p10 a1 p9 a3
   let p14:=fun hu=>k387 hu p12 p8 p9
   let p15:=nn (fun hu=>k21 hu p13 p14)
   let p16:=fun hu=>k121 p15 hu
   let p17:=nn (fun hu=>k29 p16 p12 hu)
   let p18:=fun hu=>k263 hu p17
   let p19:=fun hu=>k192 hu a1
   let p20:=fun hu=>k391 hu p18 p10 p19
   let p21:=fun hu=>k293 hu a1
   let p22:=fun hu=>k343 hu p20 p21
   let p23:=nn (fun hu=>k383 p15 p22 hu p7 a1 a3)
   let p24:=fun hu=>k156 p23 hu
   let p25:=fun hu=>k325 hu
   let p26:=fun hu=>k281 hu a3
   let p27:=nn (fun hu=>k54 p25 hu p26)
   let p28:=fun hu=>k235 hu p27
   let p29:=nn (fun hu=>k361 p24 hu p10 p28)
   let p30:=fun hu=>k113 hu p29
   let p31:=nn (fun hu=>k2 hu p11 p30)
   let p32:=fun hu=>k385 hu p22 p7
   let p33:=fun hu=>k352 hu p32 p22 p21
   let p34:=nn (fun hu=>k386 p20 hu p10 p7 a1 p9 a3)
   let p35:=fun hu=>k126 p34 hu
   let p36:=nn (fun hu=>k47 p33 hu p35)
   let p37:=fun hu=>k209 p36 hu
   let p38:=fun hu=>k272 hu a1
   let p39:=nn (fun hu=>k72 hu p37 p38)
   k285 p31 p39
  have k393:c 12 ≠ 0 → c 40 = 2 → c 12 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k382 hu a1 a0 a3 a4 a5
   let p1:=fun hu=>k360 hu p0 a5
   let p2:=fun hu=>k384 hu a1 a0 a3 a4 a5
   let p3:=fun hu=>k390 hu p2 p0 a3 a4 a5
   let p4:=nn (fun hu=>k27 a0 a2 hu)
   let p5:=fun hu=>k106 hu p4
   let p6:=nn (fun hu=>k21 hu p3 p5)
   let p7:=fun hu=>k121 p6 hu
   let p8:=nn (fun hu=>k29 p7 p2 hu)
   let p9:=fun hu=>k263 hu p8
   let p10:=fun hu=>k192 hu a3
   let p11:=fun hu=>k391 hu p9 p0 p10
   let p12:=fun hu=>k293 hu a3
   let p13:=fun hu=>k343 hu p11 p12
   let p14:=nn (fun hu=>k383 p6 p13 hu a1 a3 a5)
   let p15:=fun hu=>k156 p14 hu
   let p16:=fun hu=>k325 hu
   let p17:=fun hu=>k281 hu a5
   let p18:=nn (fun hu=>k54 p16 hu p17)
   let p19:=fun hu=>k235 hu p18
   let p20:=nn (fun hu=>k361 p15 hu p0 p19)
   let p21:=fun hu=>k113 hu p20
   let p22:=nn (fun hu=>k2 hu p1 p21)
   let p23:=fun hu=>k385 hu p13 a1
   let p24:=fun hu=>k352 hu p23 p13 p12
   let p25:=nn (fun hu=>k386 p11 hu p0 a1 a3 a4 a5)
   let p26:=fun hu=>k126 p25 hu
   let p27:=nn (fun hu=>k47 p24 hu p26)
   let p28:=fun hu=>k209 p27 hu
   let p29:=fun hu=>k272 hu a3
   let p30:=nn (fun hu=>k72 hu p28 p29)
   k285 p22 p30
  have k394:c 29 ≠ 2 → c 27 ≠ 0 → c 13 ≠ 1 → c 10 ≠ 0 → c 40 = 2 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k390 hu a2 a0 a5 a6 a7
   let p1:=nn (fun hu=>k21 a3 p0 hu)
   let p2:=nn (fun hu=>k386 a1 hu a0 a4 a5 a6 a7)
   k186 p1 p2
  have k395:c 27 ≠ 0 → c 13 ≠ 1 → c 10 ≠ 0 → c 40 = 2 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k327 hu
   let p1:=nn (fun hu=>k394 hu a0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k128 hu p1
   let p3:=nn (fun hu=>k5 p0 hu p2)
   let p4:=fun hu=>k151 p3 hu
   let p5:=fun hu=>k329 hu
   let p6:=fun hu=>k201 a3 hu
   let p7:=nn (fun hu=>k84 p5 hu p6)
   let p8:=fun hu=>k206 hu p7
   let p9:=fun hu=>k372 hu p1 p8 a4 a5 a6
   let p10:=nn (fun hu=>k21 a2 p9 hu)
   let p11:=fun hu=>k123 p10 hu
   let p12:=nn (fun hu=>k29 hu a1 p11)
   let p13:=fun hu=>k193 p12 hu
   let p14:=fun hu=>k103 hu p1
   let p15:=fun hu=>k192 hu a4
   let p16:=nn (fun hu=>k370 hu a0 p13 a1 p14 p15 a5)
   let p17:=fun hu=>k110 p16 hu
   let p18:=nn (fun hu=>k81 hu p4 p17)
   let p19:=fun hu=>k118 hu p18
   let p20:=fun hu=>k261 hu p12
   let p21:=fun hu=>k213 hu p16
   let p22:=nn (fun hu=>k11 p20 hu p21)
   let p23:=fun hu=>k246 p22 hu
   k14 p19 p23 p14
  have k396:c 40 = 2 → c 12 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k393 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k104 hu p0
   let p2:=fun hu=>k224 p0 hu
   let p3:=nn (fun hu=>k75 p2 hu a3)
   let p4:=fun hu=>k173 hu p3
   let p5:=nn (fun hu=>k395 hu p4 p1 a0 a2 a3 a4)
   let p6:=fun hu=>k254 hu p5
   let p7:=fun hu=>k293 hu a2
   let p8:=nn (fun hu=>k50 p6 hu p7)
   let p9:=fun hu=>k99 p8 hu
   let p10:=fun hu=>k96 p5 hu
   let p11:=fun hu=>k331 hu
   let p12:=nn (fun hu=>k67 p10 p11 hu)
   let p13:=fun hu=>k313 p12 hu
   let p14:=nn (fun hu=>k77 hu p9 p13)
   let p15:=fun hu=>k169 hu p14
   let p16:=fun hu=>k178 p0 hu
   let p17:=fun hu=>k144 hu a0
   let p18:=nn (fun hu=>k59 p16 hu p17)
   let p19:=fun hu=>k307 hu p18
   let p20:=nn (fun hu=>k24 p15 p19 hu)
   let p21:=fun hu=>k186 hu p20
   let p22:=nn (fun hu=>k21 p1 hu p21)
   let p23:=fun hu=>k329 hu
   let p24:=fun hu=>k201 a0 hu
   let p25:=nn (fun hu=>k84 p23 hu p24)
   let p26:=fun hu=>k206 hu p25
   let p27:=fun hu=>k372 p22 hu p26 a2 a3 a4
   k390 p22 p4 p27 a2 a3 a4
  have k397:c 10 = 1 → c 13 ≠ 1 → c 17 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k372 a0 hu a2 a3 a4 a5
   k390 a0 a1 p0 a3 a4 a5
  have k398:c 41 = 2 → c 27 ≠ 0 → c 14 ≠ 0 → c 13 ≠ 1 → c 33 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k110 hu a0
   let p1:=fun hu=>k120 hu a0
   k370 p0 a1 a2 a3 p1 a4 a5
  have k399:c 12 = 0 → c 11 ≠ 1 → c 38 ≠ 2 → c 17 ≠ 1 → c 28 ≠ 0 → c 12 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k104 hu a0
   let p2:=fun hu=>k224 a0 hu
   let p3:=nn (fun hu=>k75 p2 hu a7)
   let p4:=fun hu=>k173 hu p3
   let p5:=fun hu=>k397 hu p4 a3 a6 a7 a8
   let p6:=nn (fun hu=>k21 p1 p5 hu)
   let p7:=fun hu=>k186 p6 hu
   let p8:=nn (fun hu=>k24 hu a1 p7)
   let p9:=fun hu=>k169 p8 hu
   let p10:=nn (fun hu=>k77 p9 hu a2)
   let p11:=fun hu=>k99 hu p10
   let p12:=fun hu=>k293 hu a6
   let p13:=nn (fun hu=>k50 hu p11 p12)
   let p14:=fun hu=>k254 p13 hu
   let p15:=fun hu=>k123 p6 hu
   let p16:=nn (fun hu=>k29 hu p4 p15)
   let p17:=fun hu=>k193 p16 hu
   let p18:=fun hu=>k192 hu a6
   let p19:=fun hu=>k398 hu p14 p17 p4 p18 a7
   let p20:=nn (fun hu=>k365 hu p19 a5 a4 p9 a6 a7 a8)
   let p21:=fun hu=>k128 hu p20
   let p22:=nn (fun hu=>k5 p0 hu p21)
   let p23:=fun hu=>k151 p22 hu
   let p24:=nn (fun hu=>k81 hu p23 p19)
   let p25:=fun hu=>k118 hu p24
   let p26:=fun hu=>k261 hu p16
   let p27:=fun hu=>k358 hu p19 a5 a4 a6 a7 a8
   let p28:=nn (fun hu=>k68 p27 hu p18)
   let p29:=nn (fun hu=>k335 p28 p14 hu)
   let p30:=fun hu=>k213 hu p29
   let p31:=nn (fun hu=>k11 p26 hu p30)
   let p32:=fun hu=>k246 p31 hu
   let p33:=fun hu=>k103 hu p20
   k14 p25 p32 p33
  have k400:c 27 ≠ 0 → c 13 ≠ 1 → c 41 ≠ 1 → c 10 = 0 → c 7 ≠ 2 → c 28 ≠ 0 → c 12 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k293 hu a7
   let p1:=fun hu=>k343 hu a0 p0
   let p2:=nn (fun hu=>k347 a3 hu p1 a6 a5 a7 a9)
   let p3:=fun hu=>k243 hu p2
   let p4:=nn (fun hu=>k14 hu p3 a4)
   let p5:=fun hu=>k33 hu p2
   let p6:=fun hu=>k192 hu a7
   let p7:=fun hu=>k398 hu a0 p5 a1 p6 a8
   let p8:=nn (fun hu=>k81 hu a2 p7)
   k118 p4 p8
  have k401:c 13 ≠ 1 → c 41 ≠ 1 → c 10 = 0 → c 21 ≠ 2 → c 7 ≠ 2 → c 28 ≠ 0 → c 12 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k400 hu a0 a1 a2 a4 a5 a6 a7 a8 a9)
   let p1:=fun hu=>k203 p0 hu
   let p2:=fun hu=>k192 hu a7
   let p3:=nn (fun hu=>k68 p1 hu p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k135 hu p0
   let p6:=fun hu=>k326 hu
   let p7:=nn (fun hu=>k9 p5 p6 hu)
   let p8:=fun hu=>k138 p7 hu
   let p9:=nn (fun hu=>k66 hu p4 p8)
   let p10:=fun hu=>k211 hu p9
   let p11:=fun hu=>k121 a2 hu
   let p12:=nn (fun hu=>k29 p11 a0 hu)
   let p13:=fun hu=>k263 hu p12
   let p14:=nn (fun hu=>k11 p10 hu p13)
   let p15:=fun hu=>k254 hu p0
   let p16:=fun hu=>k293 hu a7
   let p17:=nn (fun hu=>k50 p15 hu p16)
   let p18:=fun hu=>k149 hu p17
   let p19:=fun hu=>k272 hu a7
   let p20:=nn (fun hu=>k377 a2 p18 hu a0 a3 p19)
   let p21:=fun hu=>k242 hu p20
   let p22:=nn (fun hu=>k14 p21 hu a4)
   k246 p14 p22
  have k402:c 29 = 2 → c 10 ≠ 2 → c 17 ≠ 1 → c 28 ≠ 0 → c 12 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k372 hu a0 a2 a5 a6 a7
   let p1:=nn (fun hu=>k21 hu p0 a1)
   let p2:=fun hu=>k327 hu
   let p3:=fun hu=>k128 hu a0
   let p4:=nn (fun hu=>k5 p2 hu p3)
   let p5:=fun hu=>k151 p4 hu
   let p6:=fun hu=>k183 hu a0
   let p7:=fun hu=>k103 hu a0
   let p8:=nn (fun hu=>k401 hu p5 p1 p6 p7 a3 a4 a5 a6 a7)
   let p9:=fun hu=>k194 p8 hu
   let p10:=nn (fun hu=>k347 p1 p9 hu a4 a3 a5 a7)
   let p11:=fun hu=>k293 hu a5
   let p12:=nn (fun hu=>k343 p10 hu p11)
   let p13:=fun hu=>k173 p8 hu
   let p14:=nn (fun hu=>k75 hu p13 a6)
   let p15:=fun hu=>k239 hu p14
   let p16:=fun hu=>k262 hu p8
   let p17:=fun hu=>k192 hu a5
   k379 p12 p15 p16 p17
  have k403:c 13 = 1 → c 10 ≠ 2 → c 28 ≠ 0 → c 12 ≠ 1 → c 44 = 2 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k122 hu a0
   let p1:=nn (fun hu=>k21 hu p0 a1)
   let p2:=fun hu=>k194 a0 hu
   let p3:=nn (fun hu=>k347 p1 p2 hu a3 a2 a4 a6)
   let p4:=fun hu=>k173 a0 hu
   let p5:=nn (fun hu=>k75 hu p4 a5)
   let p6:=fun hu=>k239 hu p5
   let p7:=fun hu=>k262 hu a0
   let p8:=fun hu=>k192 hu a4
   let p9:=fun hu=>k379 hu p6 p7 p8
   let p10:=fun hu=>k293 hu a4
   k343 p3 p9 p10
  have k404:c 44 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k392 hu a0 a1 a2
   let p1:=fun hu=>k311 hu a1
   let p2:=nn (fun hu=>k42 p0 hu p1)
   let p3:=fun hu=>k133 p2 hu
   let p4:=fun hu=>k320 hu p2
   let p5:=fun hu=>k290 hu a1
   let p6:=fun hu=>k396 hu p4 a0 p5 a2
   let p7:=nn (fun hu=>k80 hu p3 p6)
   let p8:=fun hu=>k142 hu p7
   let p9:=nn (fun hu=>k366 p7 hu a0 a1 a2)
   let p10:=fun hu=>k117 p9 hu
   let p11:=nn (fun hu=>k59 p8 hu p10)
   let p12:=fun hu=>k307 hu p11
   let p13:=fun hu=>k147 p9 hu
   let p14:=fun hu=>k37 hu p9
   let p15:=fun hu=>k399 hu p12 p13 p14 p8 p4 a0 p5 a2
   let p16:=nn (fun hu=>k27 p15 p4 hu)
   let p17:=fun hu=>k106 hu p16
   let p18:=fun hu=>k402 hu p17 p14 p8 p4 a0 p5 a2
   let p19:=fun hu=>k403 hu p17 p8 p4 a0 p5 a2
   let p20:=fun hu=>k390 hu p19 p18 a0 p5 a2
   let p21:=nn (fun hu=>k21 hu p20 p17)
   let p22:=fun hu=>k121 p21 hu
   let p23:=nn (fun hu=>k29 p22 p19 hu)
   let p24:=fun hu=>k263 hu p23
   let p25:=fun hu=>k192 hu a0
   let p26:=fun hu=>k391 hu p24 p18 p25
   let p27:=fun hu=>k293 hu a0
   let p28:=fun hu=>k343 hu p26 p27
   let p29:=nn (fun hu=>k365 p18 hu p4 p8 p28 a0 p5 a2)
   let p30:=nn (fun hu=>k398 p29 p26 hu p19 p25 p5)
   let p31:=nn (fun hu=>k347 p21 hu p28 p4 p8 a0 a2)
   k33 p30 p31
  have k405:c 0 = 0 → c 9 ≠ 0 → c 35 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k63 p0 hu a3)
   let p2:=fun hu=>k162 hu p1
   let p3:=fun hu=>k285 a0 hu
   let p4:=nn (fun hu=>k72 p3 a2 hu)
   let p5:=fun hu=>k324 hu p4
   k18 a1 p2 p5
  have k406:c 14 = 1 → c 29 = 2 → c 33 ≠ 2 → c 27 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k243 hu a0
   let p1:=fun hu=>k103 hu a1
   let p2:=nn (fun hu=>k14 hu p0 p1)
   let p3:=fun hu=>k118 p2 hu
   let p4:=fun hu=>k327 hu
   let p5:=fun hu=>k128 hu a1
   let p6:=nn (fun hu=>k5 p4 hu p5)
   let p7:=fun hu=>k151 p6 hu
   let p8:=fun hu=>k33 hu a0
   let p9:=fun hu=>k398 hu a3 p8 a4 a2 a5
   k81 p3 p7 p9
  have k407:c 0 = 1 → c 14 ≠ 2 → c 33 ≠ 2 → c 27 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k360 a0 hu a6)
   let p1:=fun hu=>k406 hu p0 a2 a3 a4 a5
   let p2:=nn (fun hu=>k32 hu p1 a1)
   let p3:=fun hu=>k155 p2 hu
   let p4:=fun hu=>k112 a0 hu
   let p5:=fun hu=>k183 hu p0
   k45 p3 p4 p5
  have k408:c 22 = 1 → c 0 = 0 → c 33 ≠ 2 → c 27 ≠ 0 → c 44 ≠ 2 → c 3 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=nn (fun hu=>k405 a1 hu p0 a6)
   let p2:=fun hu=>k187 hu p1
   let p3:=nn (fun hu=>k6 p2 hu a5)
   let p4:=fun hu=>k283 p3 hu
   let p5:=nn (fun hu=>k85 hu p4 a4)
   let p6:=fun hu=>k190 hu p5
   let p7:=nn (fun hu=>k68 p6 hu a2)
   let p8:=fun hu=>k204 hu p7
   let p9:=fun hu=>k291 hu p5
   let p10:=fun hu=>k149 a0 hu
   let p11:=nn (fun hu=>k50 p9 p10 hu)
   let p12:=fun hu=>k256 p11 hu
   k58 a3 p8 p12
  have k409:c 23 ≠ 2 → c 22 = 0 → c 11 ≠ 1 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k343 hu a3 a0
   k352 a1 a2 p0 a0
  have k410:c 0 = 0 → c 11 = 2 → c 33 ≠ 2 → c 27 ≠ 0 → c 44 ≠ 2 → c 3 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k408 hu a0 a2 a3 a4 a5 a6
   let p1:=fun hu=>k126 a1 hu
   let p2:=nn (fun hu=>k47 hu p0 p1)
   let p3:=fun hu=>k26 hu a1
   let p4:=nn (fun hu=>k409 hu p2 p3 a3)
   let p5:=fun hu=>k256 p4 hu
   let p6:=nn (fun hu=>k58 a3 hu p5)
   let p7:=fun hu=>k204 p6 hu
   let p8:=nn (fun hu=>k68 hu p7 a2)
   let p9:=fun hu=>k190 p8 hu
   let p10:=nn (fun hu=>k85 p9 hu a4)
   let p11:=fun hu=>k283 hu p10
   let p12:=nn (fun hu=>k6 hu p11 a5)
   let p13:=fun hu=>k271 hu p10
   let p14:=nn (fun hu=>k405 a0 hu p13 a6)
   k187 p12 p14
  have k411:c 22 = 0 → c 35 ≠ 2 → c 11 ≠ 1 → c 33 ≠ 2 → c 27 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=nn (fun hu=>k72 p0 hu a1)
   let p2:=fun hu=>k271 p1 hu
   let p3:=nn (fun hu=>k85 hu p2 a5)
   let p4:=fun hu=>k190 hu p3
   let p5:=nn (fun hu=>k409 hu a0 a2 a4)
   let p6:=fun hu=>k256 p5 hu
   let p7:=nn (fun hu=>k58 a4 hu p6)
   let p8:=fun hu=>k204 p7 hu
   k68 p4 p8 a3
  have k412:c 10 = 0 → c 33 ≠ 2 → c 28 ≠ 0 → c 12 ≠ 1 → c 27 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k232 a0 hu
   let p1:=nn (fun hu=>k336 a0 hu a3 a2)
   let p2:=fun hu=>k404 hu a6 a7
   let p3:=fun hu=>k302 hu a6
   let p4:=fun hu=>k318 hu a7
   let p5:=fun hu=>k410 hu p1 a1 a4 p2 p3 p4
   let p6:=fun hu=>k121 a0 hu
   let p7:=nn (fun hu=>k29 p6 a5 hu)
   let p8:=fun hu=>k195 p7 hu
   let p9:=fun hu=>k290 hu a6
   let p10:=fun hu=>k407 hu p8 a1 a4 a5 p9 a7
   let p11:=nn (fun hu=>k2 p5 p10 hu)
   let p12:=fun hu=>k253 p11 hu
   let p13:=nn (fun hu=>k38 p0 hu p12)
   let p14:=fun hu=>k287 p11 hu
   let p15:=fun hu=>k26 hu p1
   let p16:=fun hu=>k411 hu p14 p15 a1 a4 p2
   let p17:=fun hu=>k126 p1 hu
   let p18:=nn (fun hu=>k47 p16 hu p17)
   k176 p13 p18
  have k413:c 14 = 1 → c 21 ≠ 2 → c 33 ≠ 2 → c 27 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k156 a0 hu
   let p1:=nn (fun hu=>k361 p0 a1 hu a6)
   k406 a0 p1 a2 a3 a4 a5
  have k414:c 0 = 1 → c 33 ≠ 2 → c 27 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k327 hu
   let p1:=nn (fun hu=>k360 a0 hu a5)
   let p2:=fun hu=>k128 hu p1
   let p3:=nn (fun hu=>k5 p0 hu p2)
   let p4:=fun hu=>k151 p3 hu
   let p5:=nn (fun hu=>k407 a0 hu a1 a2 a3 a4 a5)
   let p6:=fun hu=>k34 hu p5
   let p7:=fun hu=>k398 hu a2 p6 a3 a1 a4
   let p8:=nn (fun hu=>k81 hu p4 p7)
   let p9:=fun hu=>k118 hu p8
   let p10:=fun hu=>k195 hu p5
   let p11:=nn (fun hu=>k29 hu a3 p10)
   let p12:=fun hu=>k261 hu p11
   let p13:=fun hu=>k103 hu p1
   let p14:=nn (fun hu=>k370 hu a2 p6 a3 p13 a1 a4)
   let p15:=fun hu=>k213 hu p14
   let p16:=nn (fun hu=>k11 p12 hu p15)
   let p17:=fun hu=>k246 p16 hu
   k14 p9 p17 p13
  have k415:c 14 ≠ 0 → c 21 ≠ 2 → c 33 ≠ 2 → c 27 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k413 hu a1 a2 a3 a4 a5 a6
   let p2:=nn (fun hu=>k32 a0 p1 hu)
   let p3:=fun hu=>k195 hu p2
   let p4:=nn (fun hu=>k29 hu a4 p3)
   let p5:=fun hu=>k261 hu p4
   let p6:=fun hu=>k244 hu p2
   let p7:=nn (fun hu=>k370 hu a3 a0 a4 p6 a2 a5)
   let p8:=fun hu=>k213 hu p7
   let p9:=nn (fun hu=>k11 p5 hu p8)
   let p10:=fun hu=>k246 p9 hu
   let p11:=nn (fun hu=>k14 hu p10 p6)
   let p12:=fun hu=>k118 p11 hu
   let p13:=fun hu=>k398 hu a3 a0 a4 a2 a5
   let p14:=nn (fun hu=>k81 p12 hu p13)
   let p15:=fun hu=>k151 hu p14
   let p16:=nn (fun hu=>k5 p0 p15 hu)
   let p17:=fun hu=>k128 p16 hu
   let p18:=nn (fun hu=>k361 hu a1 p17 a6)
   let p19:=fun hu=>k101 p11 hu
   let p20:=nn (fun hu=>k61 p19 hu p17)
   k182 p18 p20
  have k416:c 0 = 2 → c 22 ≠ 0 → c 10 ≠ 0 → c 33 ≠ 2 → c 27 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=fun hu=>k325 hu
   let p2:=fun hu=>k281 hu a7
   let p3:=nn (fun hu=>k54 p1 hu p2)
   let p4:=fun hu=>k235 hu p3
   let p5:=nn (fun hu=>k415 hu p0 a3 a4 a5 a6 p4)
   let p6:=fun hu=>k287 a0 hu
   let p7:=nn (fun hu=>k339 p5 a1 hu p6 a7)
   let p8:=fun hu=>k233 hu p7
   let p9:=fun hu=>k193 hu p5
   let p10:=nn (fun hu=>k29 p9 a5 hu)
   let p11:=fun hu=>k123 hu p10
   k21 a2 p8 p11
  have k417:c 18 = 1 → c 10 ≠ 0 → c 33 ≠ 2 → c 27 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k233 hu a0
   let p1:=nn (fun hu=>k21 a1 p0 hu)
   let p2:=fun hu=>k123 p1 hu
   let p3:=nn (fun hu=>k29 hu a4 p2)
   let p4:=fun hu=>k193 p3 hu
   let p5:=fun hu=>k265 hu a0
   let p6:=nn (fun hu=>k32 p4 p5 hu)
   let p7:=nn (fun hu=>k415 p4 hu a2 a3 a4 a5 a6)
   k157 p6 p7
  have k418:c 0 = 0 → c 18 ≠ 1 → c 10 ≠ 0 → c 33 ≠ 2 → c 27 ≠ 0 → c 44 ≠ 2 → c 3 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k408 hu a0 a3 a4 a5 a6 a7
   let p1:=fun hu=>k251 a0 hu
   let p2:=nn (fun hu=>k38 p1 a1 hu)
   let p3:=fun hu=>k177 p2 hu
   let p4:=nn (fun hu=>k47 hu p0 p3)
   let p5:=fun hu=>k124 hu p4
   let p6:=fun hu=>k234 hu p2
   let p7:=nn (fun hu=>k21 a2 hu p6)
   let p8:=fun hu=>k185 p7 hu
   let p9:=fun hu=>k410 a0 hu a3 a4 a5 a6 a7
   k24 p5 p8 p9
  have k419:c 33 ≠ 2 → c 28 ≠ 0 → c 12 ≠ 1 → c 27 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k412 hu a0 a1 a2 a3 a4 a5 a6
   let p1:=fun hu=>k290 hu a5
   let p2:=fun hu=>k325 hu
   let p3:=fun hu=>k281 hu a6
   let p4:=nn (fun hu=>k54 p2 hu p3)
   let p5:=fun hu=>k235 hu p4
   let p6:=fun hu=>k417 hu p0 a0 a3 a4 p1 p5
   let p7:=fun hu=>k404 hu a5 a6
   let p8:=fun hu=>k302 hu a5
   let p9:=fun hu=>k318 hu a6
   let p10:=fun hu=>k418 hu p6 p0 a0 a3 p7 p8 p9
   let p11:=fun hu=>k414 hu a0 a3 a4 p1 a6
   let p12:=nn (fun hu=>k2 p10 p11 hu)
   let p13:=fun hu=>k253 p12 hu
   let p14:=nn (fun hu=>k38 hu p6 p13)
   let p15:=nn (fun hu=>k416 p12 hu p0 a0 a3 a4 p1 a6)
   k175 p14 p15
  have k420:c 7 = 2 → c 21 ≠ 2 → c 14 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=nn (fun hu=>k32 a2 hu p0)
   let p2:=fun hu=>k103 a0 hu
   let p3:=nn (fun hu=>k361 hu a1 p2 a3)
   k156 p1 p3
  have k421:c 44 = 0 → c 35 ≠ 2 → c 22 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k72 p0 hu a1)
   let p2:=fun hu=>k209 hu p1
   let p3:=fun hu=>k291 hu a0
   let p4:=nn (fun hu=>k50 p3 a3 hu)
   let p5:=fun hu=>k150 hu p4
   k47 a2 p2 p5
  have k422:c 0 = 2 → c 18 = 0 → c 23 ≠ 1 → c 26 ≠ 2 → c 13 ≠ 1 → c 44 ≠ 2 → c 3 ≠ 2 → c 36 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k264 hu a1
   let p1:=fun hu=>k287 a0 hu
   let p2:=fun hu=>k175 a1 hu
   let p3:=fun hu=>k421 hu p1 p2 a2
   let p4:=nn (fun hu=>k85 p3 hu a5)
   let p5:=fun hu=>k283 hu p4
   let p6:=nn (fun hu=>k6 hu p5 a6)
   let p7:=fun hu=>k196 p6 hu
   let p8:=fun hu=>k113 a0 hu
   let p9:=fun hu=>k420 hu p8 p0 a8
   let p10:=nn (fun hu=>k345 a4 p0 hu p7 p9 a7)
   let p11:=nn (fun hu=>k55 p7 hu a3)
   k249 p10 p11
  have k423:c 26 ≠ 0 → c 7 ≠ 2 → c 14 ≠ 0 → c 26 ≠ 2 → c 13 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k55 a0 hu a3)
   let p1:=fun hu=>k249 hu p0
   k345 a4 a2 p1 a0 a1 a5
  have k424:c 18 = 0 → c 23 ≠ 1 → c 26 ≠ 2 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k251 hu a0
   let p1:=fun hu=>k404 hu a4 a5
   let p2:=fun hu=>k302 hu a4
   let p3:=fun hu=>k290 hu a4
   let p4:=fun hu=>k325 hu
   let p5:=fun hu=>k281 hu a5
   let p6:=nn (fun hu=>k54 p4 hu p5)
   let p7:=fun hu=>k235 hu p6
   let p8:=fun hu=>k422 hu a0 a1 a2 a3 p1 p2 p3 p7
   let p9:=nn (fun hu=>k2 p0 hu p8)
   let p10:=nn (fun hu=>k360 p9 hu a5)
   let p11:=fun hu=>k103 hu p10
   let p12:=fun hu=>k264 hu a0
   let p13:=nn (fun hu=>k423 hu p11 p12 a2 a3 p3)
   let p14:=fun hu=>k196 hu p13
   let p15:=nn (fun hu=>k6 p14 hu p2)
   let p16:=fun hu=>k283 p15 hu
   let p17:=nn (fun hu=>k85 hu p16 p1)
   let p18:=fun hu=>k130 p9 hu
   let p19:=fun hu=>k318 hu a5
   let p20:=nn (fun hu=>k63 hu p18 p19)
   let p21:=fun hu=>k161 hu p20
   let p22:=fun hu=>k188 p15 hu
   let p23:=nn (fun hu=>k18 p21 p22 hu)
   let p24:=fun hu=>k324 p23 hu
   let p25:=fun hu=>k175 a0 hu
   k421 p17 p24 p25 a1
  have k425:c 0 = 1 → c 35 ≠ 0 → c 9 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k63 hu p0 a3)
   let p2:=fun hu=>k161 hu p1
   let p3:=fun hu=>k286 a0 hu
   let p4:=nn (fun hu=>k72 a1 p3 hu)
   let p5:=fun hu=>k324 hu p4
   k18 p2 a2 p5
  have k426:c 41 = 1 → c 31 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k109 hu a0
   let p1:=nn (fun hu=>k66 hu p0 a1)
   let p2:=fun hu=>k137 hu p1
   let p3:=fun hu=>k326 hu
   let p4:=fun hu=>k330 hu
   let p5:=fun hu=>k278 hu a0
   let p6:=nn (fun hu=>k79 p4 p5 hu)
   let p7:=fun hu=>k202 hu p6
   k9 p2 p3 p7
  have k427:c 41 = 0 → c 7 ≠ 1 → c 0 ≠ 2 → c 33 = 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k118 hu a0
   let p1:=nn (fun hu=>k14 p0 a1 hu)
   let p2:=fun hu=>k103 p1 hu
   let p3:=fun hu=>k360 hu p2 a5
   let p4:=nn (fun hu=>k2 hu p3 a2)
   let p5:=fun hu=>k108 hu a0
   let p6:=fun hu=>k269 hu a3
   let p7:=nn (fun hu=>k66 p5 hu p6)
   let p8:=fun hu=>k212 hu p7
   let p9:=fun hu=>k247 hu p1
   let p10:=nn (fun hu=>k11 hu p8 p9)
   let p11:=fun hu=>k248 p10 hu
   let p12:=fun hu=>k166 hu a3
   let p13:=nn (fun hu=>k55 p11 hu p12)
   let p14:=fun hu=>k197 hu p13
   let p15:=fun hu=>k302 hu a4
   let p16:=nn (fun hu=>k6 hu p14 p15)
   let p17:=fun hu=>k187 p16 hu
   let p18:=fun hu=>k318 hu a5
   let p19:=nn (fun hu=>k405 p4 p17 hu p18)
   let p20:=fun hu=>k282 p16 hu
   let p21:=fun hu=>k192 a3 hu
   let p22:=nn (fun hu=>k85 p20 hu p21)
   k271 p19 p22
  have k428:c 14 ≠ 0 → c 18 = 2 → c 33 = 2 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k266 hu a1
   let p1:=nn (fun hu=>k32 a0 hu p0)
   let p2:=fun hu=>k156 p1 hu
   let p3:=fun hu=>k243 hu p1
   let p4:=fun hu=>k253 hu a1
   let p5:=fun hu=>k427 hu p3 p4 a2 a4 a5
   let p6:=fun hu=>k269 hu a2
   let p7:=fun hu=>k426 hu p6
   let p8:=nn (fun hu=>k81 p5 p7 hu)
   let p9:=fun hu=>k120 hu p8
   let p10:=nn (fun hu=>k14 hu p3 p9)
   let p11:=fun hu=>k101 p10 hu
   let p12:=fun hu=>k327 hu
   let p13:=fun hu=>k152 hu p8
   let p14:=nn (fun hu=>k5 p12 hu p13)
   let p15:=fun hu=>k127 p14 hu
   let p16:=nn (fun hu=>k61 p11 p15 hu)
   let p17:=fun hu=>k183 hu p16
   let p18:=nn (fun hu=>k45 hu p2 p17)
   let p19:=fun hu=>k111 hu p18
   let p20:=fun hu=>k166 hu a2
   let p21:=fun hu=>k290 hu a4
   let p22:=nn (fun hu=>k423 hu p9 a0 p20 a3 p21)
   let p23:=fun hu=>k196 hu p22
   let p24:=fun hu=>k302 hu a4
   let p25:=nn (fun hu=>k6 p23 hu p24)
   let p26:=fun hu=>k283 p25 hu
   let p27:=fun hu=>k192 a2 hu
   let p28:=nn (fun hu=>k85 hu p26 p27)
   let p29:=fun hu=>k270 hu p28
   let p30:=fun hu=>k188 p25 hu
   let p31:=fun hu=>k318 hu a5
   let p32:=fun hu=>k425 hu p29 p30 p31
   k2 p19 p32 p4
  have k429:c 0 = 1 → c 21 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k112 a0 hu
   let p1:=nn (fun hu=>k45 a1 p0 hu)
   let p2:=nn (fun hu=>k360 a0 hu a2)
   k183 p1 p2
  have k430:c 3 = 0 → c 0 = 0 → c 44 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=nn (fun hu=>k405 a1 p0 hu a3)
   let p2:=fun hu=>k282 a0 hu
   let p3:=nn (fun hu=>k85 p2 hu a2)
   k271 p1 p3
  have k431:c 18 = 2 → c 33 = 2 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k428 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k242 hu p0
   let p2:=fun hu=>k155 p0 hu
   let p3:=fun hu=>k429 hu p2 a4
   let p4:=fun hu=>k253 hu a0
   let p5:=nn (fun hu=>k2 hu p3 p4)
   let p6:=fun hu=>k192 a1 hu
   let p7:=fun hu=>k318 hu a4
   let p8:=fun hu=>k430 hu p5 p6 p7
   let p9:=fun hu=>k302 hu a3
   let p10:=nn (fun hu=>k6 p8 hu p9)
   let p11:=fun hu=>k197 p10 hu
   let p12:=fun hu=>k166 hu a1
   let p13:=nn (fun hu=>k55 hu p11 p12)
   let p14:=fun hu=>k248 hu p13
   let p15:=fun hu=>k193 hu p0
   let p16:=nn (fun hu=>k29 p15 a2 hu)
   let p17:=fun hu=>k263 hu p16
   let p18:=nn (fun hu=>k11 p14 hu p17)
   let p19:=fun hu=>k246 p18 hu
   let p20:=nn (fun hu=>k14 p1 p19 hu)
   let p21:=fun hu=>k427 hu p19 p4 a1 a3 a4
   let p22:=fun hu=>k269 hu a1
   let p23:=fun hu=>k426 hu p22
   let p24:=nn (fun hu=>k81 p21 p23 hu)
   k120 p20 p24
  have k432:c 14 = 0 → c 6 ≠ 0 → c 0 ≠ 2 → c 33 = 2 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k242 hu a0
   let p1:=fun hu=>k193 hu a0
   let p2:=nn (fun hu=>k29 p1 a4 hu)
   let p3:=fun hu=>k263 hu p2
   let p4:=nn (fun hu=>k11 a1 hu p3)
   let p5:=fun hu=>k246 p4 hu
   let p6:=nn (fun hu=>k14 p0 p5 hu)
   let p7:=fun hu=>k427 hu p5 a2 a3 a5 a6
   let p8:=fun hu=>k269 hu a3
   let p9:=fun hu=>k426 hu p8
   let p10:=nn (fun hu=>k81 p7 p9 hu)
   k120 p6 p10
  have k433:c 0 ≠ 2 → c 23 ≠ 1 → c 33 = 2 → c 28 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k166 hu a2
   let p2:=fun hu=>k424 hu a1 p1 a4 a5 a6
   let p3:=fun hu=>k431 hu a2 a4 a5 a6
   let p4:=nn (fun hu=>k38 p2 hu p3)
   let p5:=fun hu=>k176 p4 hu
   let p6:=fun hu=>k252 hu p4
   let p7:=nn (fun hu=>k2 hu p6 a0)
   let p8:=fun hu=>k192 a2 hu
   let p9:=fun hu=>k318 hu a6
   let p10:=fun hu=>k430 hu p7 p8 p9
   let p11:=fun hu=>k302 hu a5
   let p12:=nn (fun hu=>k6 p10 hu p11)
   let p13:=fun hu=>k283 p12 hu
   let p14:=nn (fun hu=>k85 hu p13 p8)
   let p15:=fun hu=>k291 hu p14
   let p16:=nn (fun hu=>k50 p15 a1 hu)
   let p17:=fun hu=>k150 hu p16
   let p18:=nn (fun hu=>k47 hu p5 p17)
   let p19:=fun hu=>k124 hu p18
   let p20:=fun hu=>k197 p12 hu
   let p21:=nn (fun hu=>k55 hu p20 p1)
   let p22:=fun hu=>k248 hu p21
   let p23:=fun hu=>k432 hu p22 a0 a2 a4 a5 a6
   let p24:=fun hu=>k265 hu p4
   let p25:=nn (fun hu=>k32 p23 p24 hu)
   let p26:=fun hu=>k195 hu p25
   let p27:=nn (fun hu=>k29 hu a4 p26)
   let p28:=fun hu=>k121 hu p27
   let p29:=fun hu=>k233 hu p4
   let p30:=nn (fun hu=>k21 p28 p29 hu)
   let p31:=fun hu=>k186 p30 hu
   let p32:=nn (fun hu=>k24 p19 hu p31)
   let p33:=fun hu=>k170 p32 hu
   let p34:=fun hu=>k100 p16 hu
   let p35:=nn (fun hu=>k77 hu p33 p34)
   let p36:=fun hu=>k145 hu p35
   let p37:=fun hu=>k307 p32 hu
   let p38:=nn (fun hu=>k59 a3 p37 hu)
   let p39:=fun hu=>k117 hu p38
   let p40:=nn (fun hu=>k36 p36 hu p39)
   let p41:=fun hu=>k107 p40 hu
   let p42:=fun hu=>k312 hu p35
   let p43:=fun hu=>k331 hu
   let p44:=nn (fun hu=>k67 p42 p43 hu)
   let p45:=fun hu=>k315 hu p44
   k41 p0 p41 p45
  have k434:c 14 ≠ 0 → c 35 ≠ 2 → c 21 ≠ 2 → c 10 ≠ 1 → c 22 ≠ 1 → c 23 ≠ 1 → c 26 ≠ 2 → c 28 ≠ 0 → c 13 ≠ 1 → c 44 ≠ 2 → c 3 ≠ 2 → c 36 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k328 hu
   let p1:=fun hu=>k420 hu a2 a0 a12
   let p2:=nn (fun hu=>k423 hu p1 a0 a6 a8 a11)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k6 p3 hu a10)
   let p5:=fun hu=>k283 p4 hu
   let p6:=nn (fun hu=>k85 hu p5 a9)
   let p7:=nn (fun hu=>k421 p6 a1 hu a5)
   let p8:=fun hu=>k124 hu p7
   let p9:=fun hu=>k377 hu a4 a0 a8 a2 a1
   let p10:=nn (fun hu=>k21 p9 a3 hu)
   let p11:=fun hu=>k186 p10 hu
   let p12:=nn (fun hu=>k24 p8 hu p11)
   let p13:=fun hu=>k170 p12 hu
   let p14:=fun hu=>k291 hu p6
   let p15:=nn (fun hu=>k50 p14 a5 hu)
   let p16:=fun hu=>k100 p15 hu
   let p17:=nn (fun hu=>k77 hu p13 p16)
   let p18:=fun hu=>k145 hu p17
   let p19:=fun hu=>k307 p12 hu
   let p20:=nn (fun hu=>k59 a7 p19 hu)
   let p21:=fun hu=>k117 hu p20
   let p22:=nn (fun hu=>k36 p18 hu p21)
   let p23:=fun hu=>k107 p22 hu
   let p24:=fun hu=>k312 hu p17
   let p25:=fun hu=>k331 hu
   let p26:=nn (fun hu=>k67 p24 p25 hu)
   let p27:=fun hu=>k315 hu p26
   k41 p0 p23 p27
  have k435:c 28 ≠ 0 → c 12 ≠ 1 → c 27 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k419 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k205 hu p0
   let p2:=nn (fun hu=>k58 a2 hu p1)
   let p3:=fun hu=>k255 hu p2
   let p4:=fun hu=>k166 hu p0
   let p5:=fun hu=>k424 hu p3 p4 a3 a4 a5
   let p6:=fun hu=>k431 hu p0 a3 a4 a5
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k233 hu p7
   let p9:=nn (fun hu=>k433 hu p3 p0 a0 a3 a4 a5)
   let p10:=fun hu=>k287 p9 hu
   let p11:=fun hu=>k113 p9 hu
   let p12:=fun hu=>k176 p7 hu
   let p13:=fun hu=>k404 hu a4 a5
   let p14:=fun hu=>k302 hu a4
   let p15:=fun hu=>k290 hu a4
   let p16:=fun hu=>k325 hu
   let p17:=fun hu=>k281 hu a5
   let p18:=nn (fun hu=>k54 p16 hu p17)
   let p19:=fun hu=>k235 hu p18
   let p20:=nn (fun hu=>k434 hu p10 p11 p8 p12 p3 p4 a0 a3 p13 p14 p15 p19)
   let p21:=fun hu=>k193 hu p20
   let p22:=nn (fun hu=>k29 p21 a3 hu)
   let p23:=fun hu=>k123 hu p22
   let p24:=nn (fun hu=>k21 hu p8 p23)
   let p25:=nn (fun hu=>k336 p24 hu a1 a0)
   let p26:=fun hu=>k126 p25 hu
   let p27:=fun hu=>k265 hu p7
   let p28:=nn (fun hu=>k381 hu p26 p5 p27 p10 a5)
   let p29:=fun hu=>k208 p28 hu
   let p30:=nn (fun hu=>k72 p29 hu p10)
   let p31:=fun hu=>k271 p30 hu
   let p32:=nn (fun hu=>k85 hu p31 p13)
   let p33:=fun hu=>k282 hu p32
   let p34:=nn (fun hu=>k6 p33 hu p14)
   let p35:=fun hu=>k197 p34 hu
   let p36:=nn (fun hu=>k55 hu p35 p4)
   let p37:=fun hu=>k104 p24 hu
   let p38:=nn (fun hu=>k375 p36 hu a3 p8 p37 p15)
   let p39:=fun hu=>k212 p38 hu
   let p40:=fun hu=>k269 hu p0
   let p41:=nn (fun hu=>k66 hu p39 p40)
   let p42:=fun hu=>k108 p41 hu
   let p43:=fun hu=>k426 hu p40
   let p44:=fun hu=>k242 hu p20
   let p45:=fun hu=>k246 p38 hu
   let p46:=nn (fun hu=>k14 p44 p45 hu)
   let p47:=fun hu=>k120 p46 hu
   k81 p42 p43 p47
  have k436:c 14 = 0 → c 0 = 2 → c 38 ≠ 2 → c 12 ≠ 0 → c 27 ≠ 0 → c 13 ≠ 1 → c 44 ≠ 2 → c 3 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k264 a0 hu
   let p1:=fun hu=>k253 a1 hu
   let p2:=nn (fun hu=>k38 p0 hu p1)
   let p3:=fun hu=>k176 p2 hu
   let p4:=fun hu=>k233 hu p2
   let p5:=fun hu=>k387 hu a5 a3 a8
   let p6:=nn (fun hu=>k21 hu p4 p5)
   let p7:=fun hu=>k275 p6 hu
   let p8:=fun hu=>k305 a1 hu
   let p9:=nn (fun hu=>k71 p7 hu p8)
   let p10:=fun hu=>k216 p9 hu
   let p11:=nn (fun hu=>k77 hu p10 a2)
   let p12:=nn (fun hu=>k343 p11 a4 hu)
   let p13:=fun hu=>k150 hu p12
   let p14:=nn (fun hu=>k47 hu p3 p13)
   let p15:=fun hu=>k208 p14 hu
   let p16:=fun hu=>k287 a1 hu
   let p17:=nn (fun hu=>k72 p15 hu p16)
   let p18:=fun hu=>k271 p17 hu
   let p19:=nn (fun hu=>k85 hu p18 a6)
   let p20:=fun hu=>k282 hu p19
   let p21:=nn (fun hu=>k6 p20 hu a7)
   let p22:=fun hu=>k197 p21 hu
   let p23:=fun hu=>k190 hu p19
   let p24:=fun hu=>k312 hu p11
   let p25:=fun hu=>k331 hu
   let p26:=nn (fun hu=>k67 p24 p25 hu)
   let p27:=fun hu=>k97 hu p26
   let p28:=nn (fun hu=>k58 a4 hu p27)
   let p29:=fun hu=>k204 p28 hu
   let p30:=nn (fun hu=>k68 p23 p29 hu)
   let p31:=fun hu=>k166 hu p30
   let p32:=nn (fun hu=>k55 hu p22 p31)
   let p33:=nn (fun hu=>k375 p32 hu a5 p4 a3 a8)
   let p34:=fun hu=>k212 p33 hu
   let p35:=fun hu=>k269 hu p30
   let p36:=nn (fun hu=>k66 hu p34 p35)
   let p37:=fun hu=>k108 p36 hu
   let p38:=fun hu=>k426 hu p35
   let p39:=fun hu=>k242 hu a0
   let p40:=fun hu=>k246 p33 hu
   let p41:=nn (fun hu=>k14 p39 p40 hu)
   let p42:=fun hu=>k120 p41 hu
   k81 p37 p38 p42
  have k437:c 0 = 2 → c 28 = 0 → c 27 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k306 hu a1
   let p1:=fun hu=>k142 a1 hu
   let p2:=fun hu=>k311 hu a4
   let p3:=fun hu=>k334 hu
   let p4:=fun hu=>k94 hu a5
   let p5:=nn (fun hu=>k35 p3 hu p4)
   let p6:=fun hu=>k153 p5 hu
   let p7:=fun hu=>k367 hu p2 p6
   let p8:=nn (fun hu=>k80 p1 p7 hu)
   let p9:=fun hu=>k373 hu p0 p8
   let p10:=fun hu=>k178 hu a1
   let p11:=fun hu=>k404 hu a4 a5
   let p12:=fun hu=>k302 hu a4
   let p13:=fun hu=>k290 hu a4
   let p14:=fun hu=>k436 hu a0 p9 p10 a2 a3 p11 p12 p13
   let p15:=fun hu=>k113 a0 hu
   let p16:=fun hu=>k325 hu
   let p17:=fun hu=>k281 hu a5
   let p18:=nn (fun hu=>k54 p16 hu p17)
   let p19:=fun hu=>k235 hu p18
   let p20:=nn (fun hu=>k415 p14 p15 hu a2 a3 p13 p19)
   let p21:=fun hu=>k205 hu p20
   let p22:=nn (fun hu=>k58 a2 hu p21)
   let p23:=fun hu=>k255 hu p22
   let p24:=fun hu=>k166 hu p20
   let p25:=fun hu=>k422 a0 hu p23 p24 a3 p11 p12 p13 p19
   let p26:=fun hu=>k253 a0 hu
   let p27:=nn (fun hu=>k38 p25 hu p26)
   let p28:=fun hu=>k176 p27 hu
   let p29:=fun hu=>k287 a0 hu
   let p30:=fun hu=>k377 hu p28 p14 a3 p15 p29
   let p31:=fun hu=>k233 hu p27
   let p32:=fun hu=>k387 hu a3 p10 p13
   k21 p30 p31 p32
  have k438:c 18 = 1 → c 14 ≠ 0 → c 10 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k233 hu a0
   let p1:=nn (fun hu=>k21 hu p0 a2)
   let p2:=fun hu=>k121 p1 hu
   let p3:=fun hu=>k265 hu a0
   let p4:=nn (fun hu=>k32 a1 p3 hu)
   let p5:=fun hu=>k195 hu p4
   k29 p2 a3 p5
  have k439:c 33 ≠ 2 → c 28 = 0 → c 27 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k290 hu a4
   let p1:=fun hu=>k414 hu a0 a2 a3 p0 a5
   let p2:=fun hu=>k437 hu a1 a2 a3 a4 a5
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k404 hu a4 a5
   let p5:=fun hu=>k318 hu a5
   let p6:=fun hu=>k430 hu p3 p4 p5
   let p7:=fun hu=>k302 hu a4
   let p8:=nn (fun hu=>k6 p6 hu p7)
   let p9:=fun hu=>k283 p8 hu
   let p10:=nn (fun hu=>k85 hu p9 p4)
   let p11:=fun hu=>k190 hu p10
   let p12:=nn (fun hu=>k68 p11 hu a0)
   let p13:=fun hu=>k204 hu p12
   let p14:=fun hu=>k306 hu a1
   let p15:=fun hu=>k410 p3 hu a0 a2 p4 p7 p5
   let p16:=nn (fun hu=>k24 p14 hu p15)
   let p17:=fun hu=>k142 a1 hu
   let p18:=fun hu=>k311 hu a4
   let p19:=fun hu=>k334 hu
   let p20:=fun hu=>k94 hu a5
   let p21:=nn (fun hu=>k35 p19 hu p20)
   let p22:=fun hu=>k153 p21 hu
   let p23:=fun hu=>k367 hu p18 p22
   let p24:=nn (fun hu=>k80 p17 p23 hu)
   let p25:=nn (fun hu=>k385 p16 hu p24)
   let p26:=fun hu=>k312 hu p25
   let p27:=fun hu=>k331 hu
   let p28:=nn (fun hu=>k67 p26 p27 hu)
   let p29:=fun hu=>k97 hu p28
   k58 a2 p13 p29
  have k440:c 28 = 0 → c 27 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k439 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k205 hu p0
   let p2:=nn (fun hu=>k58 a1 hu p1)
   let p3:=fun hu=>k255 hu p2
   let p4:=fun hu=>k166 hu p0
   let p5:=fun hu=>k424 hu p3 p4 a2 a3 a4
   let p6:=fun hu=>k431 hu p0 a2 a3 a4
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k178 hu a0
   let p9:=fun hu=>k290 hu a3
   let p10:=fun hu=>k387 hu a2 p8 p9
   let p11:=nn (fun hu=>k438 p7 hu p10 a2)
   let p12:=fun hu=>k437 hu a0 a1 a2 a3 a4
   let p13:=nn (fun hu=>k432 p11 hu p12 p0 a2 a3 a4)
   let p14:=fun hu=>k248 p13 hu
   let p15:=fun hu=>k252 hu p7
   let p16:=nn (fun hu=>k2 hu p15 p12)
   let p17:=fun hu=>k404 hu a3 a4
   let p18:=fun hu=>k318 hu a4
   let p19:=fun hu=>k430 hu p16 p17 p18
   let p20:=fun hu=>k302 hu a3
   let p21:=nn (fun hu=>k6 p19 hu p20)
   let p22:=fun hu=>k197 p21 hu
   k55 p14 p22 p4
  have k441:c 27 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k440 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k435 p0 hu a0 a1 a2 a3)
   let p2:=fun hu=>k320 p1 hu
   let p3:=fun hu=>k311 hu a2
   let p4:=nn (fun hu=>k42 hu p2 p3)
   let p5:=fun hu=>k132 p4 hu
   let p6:=fun hu=>k334 hu
   let p7:=fun hu=>k94 hu a3
   let p8:=nn (fun hu=>k35 p6 hu p7)
   let p9:=fun hu=>k153 p8 hu
   let p10:=fun hu=>k367 hu p3 p9
   let p11:=fun hu=>k179 p1 hu
   let p12:=nn (fun hu=>k59 p0 p11 hu)
   let p13:=fun hu=>k144 p12 hu
   k80 p5 p10 p13
  have k442:c 12 = 1 → c 28 ≠ 0 → c 40 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k320 a0 hu
   let p1:=nn (fun hu=>k42 hu p0 a3)
   let p2:=fun hu=>k132 p1 hu
   let p3:=fun hu=>k179 a0 hu
   let p4:=nn (fun hu=>k59 a1 p3 hu)
   let p5:=fun hu=>k144 p4 hu
   k80 p2 a2 p5
  have k443:c 26 = 2 → c 21 ≠ 0 → c 33 ≠ 2 → c 14 ≠ 2 → c 27 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k56 hu a0
   let p1:=nn (fun hu=>k379 a4 p0 hu a2)
   let p2:=fun hu=>k246 p1 hu
   let p3:=fun hu=>k250 hu a0
   let p4:=nn (fun hu=>k391 a4 p3 hu a2)
   let p5:=fun hu=>k103 hu p4
   let p6:=nn (fun hu=>k14 hu p2 p5)
   let p7:=fun hu=>k242 p6 hu
   let p8:=fun hu=>k183 hu p4
   let p9:=nn (fun hu=>k45 a1 hu p8)
   let p10:=fun hu=>k156 hu p9
   k32 p7 p10 a3
  have k444:c 14 = 1 → c 21 ≠ 0 → c 29 ≠ 1 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k243 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a3)
   let p2:=fun hu=>k101 p1 hu
   let p3:=fun hu=>k156 a0 hu
   let p4:=nn (fun hu=>k45 a1 p3 hu)
   let p5:=fun hu=>k183 p4 hu
   k61 p2 a2 p5
  have k445:c 18 = 2 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k441 hu a1 a2 a3)
   let p1:=fun hu=>k203 p0 hu
   let p2:=fun hu=>k431 a0 hu a1 a2 a3
   let p3:=nn (fun hu=>k68 p1 hu p2)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k135 hu p0
   let p6:=fun hu=>k326 hu
   let p7:=nn (fun hu=>k9 p5 p6 hu)
   let p8:=fun hu=>k138 p7 hu
   let p9:=nn (fun hu=>k66 hu p4 p8)
   let p10:=fun hu=>k211 hu p9
   let p11:=fun hu=>k191 p3 hu
   let p12:=fun hu=>k404 hu a2 a3
   let p13:=nn (fun hu=>k85 hu p11 p12)
   let p14:=fun hu=>k270 hu p13
   let p15:=fun hu=>k282 hu p13
   let p16:=fun hu=>k302 hu a2
   let p17:=nn (fun hu=>k6 p15 hu p16)
   let p18:=fun hu=>k188 p17 hu
   let p19:=fun hu=>k318 hu a3
   let p20:=fun hu=>k425 hu p14 p18 p19
   let p21:=fun hu=>k253 hu a0
   let p22:=nn (fun hu=>k2 hu p20 p21)
   let p23:=fun hu=>k111 p22 hu
   let p24:=fun hu=>k327 hu
   let p25:=fun hu=>k108 p9 hu
   let p26:=fun hu=>k426 hu p8
   let p27:=nn (fun hu=>k81 p25 p26 hu)
   let p28:=fun hu=>k152 hu p27
   let p29:=nn (fun hu=>k5 p24 hu p28)
   let p30:=fun hu=>k127 p29 hu
   let p31:=fun hu=>k120 hu p27
   let p32:=fun hu=>k444 hu p23 p30 p31
   let p33:=fun hu=>k266 hu a0
   let p34:=nn (fun hu=>k32 hu p32 p33)
   let p35:=fun hu=>k242 hu p34
   let p36:=nn (fun hu=>k14 p35 hu p31)
   let p37:=fun hu=>k246 hu p36
   let p38:=fun hu=>k193 hu p34
   let p39:=nn (fun hu=>k29 p38 a1 hu)
   let p40:=fun hu=>k263 hu p39
   k11 p10 p37 p40
  have k446:c 6 ≠ 1 → c 12 ≠ 0 → c 26 ≠ 1 → c 10 ≠ 1 → c 27 = 0 → c 13 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k375 hu a0 a5 a3 a1 a6
   let p1:=nn (fun hu=>k55 p0 a2 hu)
   let p2:=nn (fun hu=>k379 a4 p0 a0 hu)
   k166 p1 p2
  have k447:c 14 = 0 → c 0 = 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k441 hu a2 a3 a4)
   let p1:=fun hu=>k193 hu a0
   let p2:=nn (fun hu=>k29 p1 a2 hu)
   let p3:=fun hu=>k263 hu p2
   let p4:=fun hu=>k242 hu a0
   let p5:=fun hu=>k251 a1 hu
   let p6:=fun hu=>k445 hu a2 a3 a4
   let p7:=nn (fun hu=>k38 p5 hu p6)
   let p8:=fun hu=>k233 hu p7
   let p9:=fun hu=>k123 hu p2
   let p10:=nn (fun hu=>k21 hu p8 p9)
   let p11:=fun hu=>k104 p10 hu
   let p12:=fun hu=>k404 hu a3 a4
   let p13:=fun hu=>k318 hu a4
   let p14:=fun hu=>k430 hu a1 p12 p13
   let p15:=fun hu=>k302 hu a3
   let p16:=nn (fun hu=>k6 p14 hu p15)
   let p17:=fun hu=>k197 p16 hu
   let p18:=fun hu=>k290 hu a3
   let p19:=nn (fun hu=>k446 hu p11 p17 p8 p0 a2 p18)
   let p20:=fun hu=>k246 p19 hu
   let p21:=nn (fun hu=>k14 p4 p20 hu)
   let p22:=fun hu=>k103 p21 hu
   let p23:=fun hu=>k12 hu p19
   let p24:=fun hu=>k3 a1 hu
   let p25:=fun hu=>k432 a0 p23 p24 hu a2 a3 a4
   k391 p0 p3 p22 p25
  have k448:c 0 = 0 → c 28 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=fun hu=>k251 a0 hu
   let p2:=fun hu=>k445 hu a2 a3 a4
   let p3:=nn (fun hu=>k38 p1 hu p2)
   let p4:=fun hu=>k447 hu a0 a2 a3 a4
   let p5:=nn (fun hu=>k438 p3 p4 hu a2)
   let p6:=fun hu=>k277 p5 hu
   let p7:=nn (fun hu=>k71 p0 hu p6)
   let p8:=fun hu=>k216 p7 hu
   let p9:=nn (fun hu=>k441 hu a2 a3 a4)
   let p10:=fun hu=>k96 p9 hu
   let p11:=fun hu=>k331 hu
   let p12:=nn (fun hu=>k67 p10 p11 hu)
   let p13:=fun hu=>k313 p12 hu
   let p14:=nn (fun hu=>k77 hu p8 p13)
   let p15:=fun hu=>k169 hu p14
   let p16:=fun hu=>k186 p5 hu
   let p17:=nn (fun hu=>k24 p15 hu p16)
   let p18:=fun hu=>k307 p17 hu
   let p19:=fun hu=>k145 hu p14
   let p20:=fun hu=>k328 hu
   let p21:=fun hu=>k315 hu p12
   let p22:=nn (fun hu=>k41 p20 hu p21)
   let p23:=fun hu=>k107 hu p22
   let p24:=nn (fun hu=>k36 p19 p23 hu)
   let p25:=fun hu=>k117 p24 hu
   k59 a1 p18 p25
  have k449:c 17 ≠ 2 → c 22 ≠ 1 → c 11 ≠ 2 → c 27 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k96 a3 hu
   let p1:=fun hu=>k331 hu
   let p2:=nn (fun hu=>k67 p0 p1 hu)
   let p3:=fun hu=>k313 p2 hu
   let p4:=nn (fun hu=>k342 a3 p3 a0 hu)
   let p5:=fun hu=>k150 hu p4
   let p6:=nn (fun hu=>k47 hu a1 p5)
   let p7:=fun hu=>k124 hu p6
   let p8:=nn (fun hu=>k24 p7 hu a2)
   let p9:=fun hu=>k328 hu
   let p10:=fun hu=>k315 hu p2
   let p11:=nn (fun hu=>k41 p9 hu p10)
   let p12:=fun hu=>k107 hu p11
   let p13:=nn (fun hu=>k36 hu p12 a0)
   let p14:=fun hu=>k145 p13 hu
   let p15:=nn (fun hu=>k77 p14 hu p3)
   k170 p8 p15
  have k450:c 22 ≠ 1 → c 11 ≠ 2 → c 28 ≠ 0 → c 27 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 hu a3
   let p1:=nn (fun hu=>k449 hu a0 a1 a3)
   let p2:=fun hu=>k117 p1 hu
   let p3:=nn (fun hu=>k59 a2 hu p2)
   let p4:=fun hu=>k307 hu p3
   let p5:=nn (fun hu=>k24 hu p4 a1)
   let p6:=fun hu=>k169 p5 hu
   let p7:=fun hu=>k147 p1 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k99 hu p8
   let p10:=fun hu=>k124 p5 hu
   let p11:=nn (fun hu=>k47 p10 a0 hu)
   let p12:=fun hu=>k150 p11 hu
   k50 p0 p9 p12
  have k451:c 22 = 1 → c 0 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k441 hu a2 a3 a4)
   let p1:=fun hu=>k203 p0 hu
   let p2:=fun hu=>k176 hu a0
   let p3:=fun hu=>k445 hu a2 a3 a4
   let p4:=nn (fun hu=>k38 hu p2 p3)
   let p5:=fun hu=>k149 a0 hu
   let p6:=nn (fun hu=>k424 p4 p5 hu a2 a3 a4)
   let p7:=fun hu=>k166 p6 hu
   let p8:=nn (fun hu=>k68 p1 hu p7)
   let p9:=fun hu=>k191 p8 hu
   let p10:=fun hu=>k404 hu a3 a4
   let p11:=nn (fun hu=>k85 hu p9 p10)
   let p12:=fun hu=>k270 hu p11
   let p13:=fun hu=>k282 hu p11
   let p14:=fun hu=>k302 hu a3
   let p15:=nn (fun hu=>k6 p13 hu p14)
   let p16:=fun hu=>k188 p15 hu
   let p17:=fun hu=>k318 hu a4
   let p18:=fun hu=>k425 hu p12 p16 p17
   let p19:=fun hu=>k48 hu a0
   let p20:=nn (fun hu=>k421 p11 hu p19 p5)
   let p21:=fun hu=>k287 hu p20
   k2 a1 p18 p21
  have k452:c 28 ≠ 0 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k448 hu a0 a1 a2 a3
   let p1:=fun hu=>k451 hu p0 a1 a2 a3
   let p2:=nn (fun hu=>k441 hu a1 a2 a3)
   let p3:=nn (fun hu=>k450 p1 hu a0 p2)
   let p4:=fun hu=>k126 p3 hu
   let p5:=nn (fun hu=>k47 hu p1 p4)
   let p6:=fun hu=>k175 hu p5
   let p7:=fun hu=>k445 hu a1 a2 a3
   let p8:=nn (fun hu=>k38 p6 hu p7)
   let p9:=fun hu=>k233 hu p8
   let p10:=fun hu=>k186 hu p3
   let p11:=nn (fun hu=>k21 hu p9 p10)
   let p12:=fun hu=>k104 p11 hu
   let p13:=fun hu=>k208 p5 hu
   let p14:=fun hu=>k252 hu p8
   let p15:=nn (fun hu=>k2 p0 p14 hu)
   let p16:=fun hu=>k287 p15 hu
   let p17:=nn (fun hu=>k72 p13 hu p16)
   let p18:=fun hu=>k271 p17 hu
   let p19:=fun hu=>k404 hu a2 a3
   let p20:=nn (fun hu=>k85 hu p18 p19)
   let p21:=fun hu=>k282 hu p20
   let p22:=fun hu=>k302 hu a2
   let p23:=nn (fun hu=>k6 p21 hu p22)
   let p24:=fun hu=>k197 p23 hu
   let p25:=fun hu=>k290 hu a2
   let p26:=nn (fun hu=>k446 hu p12 p24 p9 p2 a1 p25)
   let p27:=fun hu=>k212 p26 hu
   let p28:=fun hu=>k135 hu p2
   let p29:=fun hu=>k326 hu
   let p30:=nn (fun hu=>k9 p28 p29 hu)
   let p31:=fun hu=>k138 p30 hu
   let p32:=nn (fun hu=>k66 hu p27 p31)
   let p33:=fun hu=>k108 p32 hu
   let p34:=fun hu=>k426 hu p31
   let p35:=nn (fun hu=>k438 p8 hu p10 a1)
   let p36:=fun hu=>k242 hu p35
   let p37:=fun hu=>k246 p26 hu
   let p38:=nn (fun hu=>k14 p36 p37 hu)
   let p39:=fun hu=>k120 p38 hu
   k81 p33 p34 p39
  have k453:c 6 = 1 → c 7 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k212 a0 hu
   let p1:=nn (fun hu=>k66 hu p0 a2)
   let p2:=fun hu=>k108 p1 hu
   let p3:=fun hu=>k426 hu a2
   let p4:=fun hu=>k246 a0 hu
   let p5:=nn (fun hu=>k14 a1 p4 hu)
   let p6:=fun hu=>k120 p5 hu
   k81 p2 p3 p6
  have k454:c 18 = 1 → c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k452 hu a1 a2 a3)
   let p1:=fun hu=>k178 hu p0
   let p2:=fun hu=>k290 hu a2
   let p3:=fun hu=>k387 hu a1 p1 p2
   let p4:=nn (fun hu=>k438 a0 hu p3 a1)
   let p5:=fun hu=>k242 hu p4
   let p6:=nn (fun hu=>k441 hu a1 a2 a3)
   let p7:=fun hu=>k135 hu p6
   let p8:=fun hu=>k326 hu
   let p9:=nn (fun hu=>k9 p7 p8 hu)
   let p10:=fun hu=>k138 p9 hu
   let p11:=fun hu=>k453 hu p5 p10
   let p12:=fun hu=>k233 hu a0
   let p13:=nn (fun hu=>k446 p11 p1 hu p12 p6 a1 p2)
   let p14:=fun hu=>k197 hu p13
   let p15:=fun hu=>k302 hu a2
   let p16:=nn (fun hu=>k6 hu p14 p15)
   let p17:=fun hu=>k282 p16 hu
   let p18:=fun hu=>k404 hu a2 a3
   let p19:=nn (fun hu=>k85 p17 hu p18)
   let p20:=fun hu=>k271 hu p19
   let p21:=fun hu=>k447 p4 hu a1 a2 a3
   let p22:=fun hu=>k252 hu a0
   let p23:=nn (fun hu=>k2 p21 p22 hu)
   let p24:=fun hu=>k287 p23 hu
   let p25:=nn (fun hu=>k72 hu p20 p24)
   let p26:=fun hu=>k208 hu p25
   let p27:=fun hu=>k254 hu p6
   let p28:=fun hu=>k292 hu p19
   let p29:=nn (fun hu=>k50 p27 p28 hu)
   let p30:=fun hu=>k150 hu p29
   let p31:=fun hu=>k39 hu a0
   let p32:=fun hu=>k265 hu a0
   k381 p26 p30 p31 p32 p24 a3
  have k455:c 13 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k452 hu a0 a1 a2)
   let p1:=fun hu=>k306 hu p0
   let p2:=fun hu=>k454 hu a0 a1 a2
   let p3:=fun hu=>k445 hu a0 a1 a2
   let p4:=nn (fun hu=>k38 hu p2 p3)
   let p5:=fun hu=>k232 hu p4
   let p6:=fun hu=>k178 hu p0
   let p7:=fun hu=>k290 hu a1
   let p8:=fun hu=>k387 hu a0 p6 p7
   let p9:=nn (fun hu=>k21 p5 hu p8)
   let p10:=fun hu=>k185 p9 hu
   let p11:=fun hu=>k175 p4 hu
   let p12:=fun hu=>k251 hu p4
   let p13:=fun hu=>k451 hu p12 a0 a1 a2
   let p14:=nn (fun hu=>k47 p11 p13 hu)
   let p15:=fun hu=>k126 hu p14
   k24 p1 p10 p15
  have k456:c 22 = 2 → c 22 ≠ 0 → c 18 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k177 hu a0
   let p1:=nn (fun hu=>k38 hu a2 p0)
   let p2:=fun hu=>k232 hu p1
   let p3:=nn (fun hu=>k455 hu a3 a4)
   let p4:=fun hu=>k173 p3 hu
   let p5:=fun hu=>k290 hu a3
   let p6:=nn (fun hu=>k75 hu p4 p5)
   let p7:=fun hu=>k239 hu p6
   let p8:=fun hu=>k262 hu p3
   let p9:=fun hu=>k122 hu p3
   let p10:=fun hu=>k210 a0 hu
   let p11:=fun hu=>k339 hu a1 a2 p10 a4
   let p12:=fun hu=>k194 p3 hu
   let p13:=nn (fun hu=>k32 p11 p12 hu)
   let p14:=fun hu=>k244 hu p13
   let p15:=nn (fun hu=>k348 p2 p8 p9 p14 p7 hu p5 a4)
   let p16:=fun hu=>k311 hu a3
   let p17:=fun hu=>k334 hu
   let p18:=fun hu=>k94 hu a4
   let p19:=nn (fun hu=>k35 p17 hu p18)
   let p20:=fun hu=>k153 p19 hu
   let p21:=fun hu=>k367 hu p16 p20
   let p22:=nn (fun hu=>k442 p15 hu p21 p16)
   let p23:=fun hu=>k142 p22 hu
   let p24:=nn (fun hu=>k80 p23 p21 hu)
   let p25:=nn (fun hu=>k380 p2 hu p7 p8 p9 p14 p24 p5 a4)
   let p26:=fun hu=>k98 hu p25
   let p27:=fun hu=>k150 a0 hu
   let p28:=nn (fun hu=>k50 p26 hu p27)
   let p29:=fun hu=>k292 p28 hu
   let p30:=fun hu=>k404 hu a3 a4
   let p31:=nn (fun hu=>k85 hu p29 p30)
   let p32:=fun hu=>k282 hu p31
   let p33:=nn (fun hu=>k343 p25 hu p27)
   let p34:=nn (fun hu=>k379 p33 p7 p8 hu)
   let p35:=fun hu=>k166 hu p34
   let p36:=nn (fun hu=>k55 p7 hu p35)
   let p37:=fun hu=>k197 hu p36
   let p38:=fun hu=>k302 hu a3
   k6 p32 p37 p38
  have k457:c 0 = 0 → c 22 = 1 → c 26 ≠ 0 → c 6 ≠ 1 → c 44 ≠ 2 → c 3 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k430 hu a0 a4 a6
   let p1:=nn (fun hu=>k6 p0 hu a5)
   let p2:=fun hu=>k197 p1 hu
   let p3:=nn (fun hu=>k55 a2 p2 hu)
   let p4:=fun hu=>k166 p3 hu
   let p5:=fun hu=>k379 hu a2 a3 p4
   k408 a1 a0 p4 p5 a4 a5 a6
  have k458:c 0 = 1 → c 11 ≠ 1 → c 18 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k429 a0 hu a4)
   let p1:=fun hu=>k155 hu p0
   let p2:=nn (fun hu=>k455 hu a3 a4)
   let p3:=fun hu=>k194 p2 hu
   let p4:=nn (fun hu=>k32 p1 p3 hu)
   let p5:=fun hu=>k266 p4 hu
   let p6:=nn (fun hu=>k38 hu a2 p5)
   let p7:=fun hu=>k232 hu p6
   let p8:=fun hu=>k262 hu p2
   let p9:=fun hu=>k122 hu p2
   let p10:=nn (fun hu=>k360 a0 hu a4)
   let p11:=fun hu=>k103 hu p10
   let p12:=fun hu=>k173 p2 hu
   let p13:=fun hu=>k290 hu a3
   let p14:=nn (fun hu=>k75 hu p12 p13)
   let p15:=fun hu=>k239 hu p14
   let p16:=nn (fun hu=>k348 p7 p8 p9 p11 p15 hu p13 a4)
   let p17:=fun hu=>k311 hu a3
   let p18:=fun hu=>k334 hu
   let p19:=fun hu=>k94 hu a4
   let p20:=nn (fun hu=>k35 p18 hu p19)
   let p21:=fun hu=>k153 p20 hu
   let p22:=fun hu=>k367 hu p17 p21
   let p23:=nn (fun hu=>k442 p16 hu p22 p17)
   let p24:=fun hu=>k306 hu p23
   let p25:=nn (fun hu=>k21 p7 p9 hu)
   let p26:=fun hu=>k186 p25 hu
   k24 p24 a1 p26
  have k459:c 22 ≠ 0 → c 18 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k456 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k455 hu a2 a3)
   let p2:=fun hu=>k194 p1 hu
   let p3:=nn (fun hu=>k47 a0 hu p0)
   let p4:=fun hu=>k173 p1 hu
   let p5:=fun hu=>k290 hu a2
   let p6:=nn (fun hu=>k75 hu p4 p5)
   let p7:=fun hu=>k239 hu p6
   let p8:=fun hu=>k262 hu p1
   let p9:=fun hu=>k404 hu a2 a3
   let p10:=fun hu=>k302 hu a2
   let p11:=fun hu=>k318 hu a3
   let p12:=fun hu=>k457 hu p3 p7 p8 p9 p10 p11
   let p13:=fun hu=>k125 hu p3
   let p14:=fun hu=>k458 hu p13 a1 a2 a3
   let p15:=nn (fun hu=>k2 p12 p14 hu)
   let p16:=fun hu=>k287 p15 hu
   let p17:=nn (fun hu=>k381 a0 p0 hu p2 p16 a3)
   let p18:=fun hu=>k232 hu p17
   let p19:=fun hu=>k122 hu p1
   let p20:=fun hu=>k113 p15 hu
   let p21:=fun hu=>k339 hu a0 a1 p16 a3
   let p22:=fun hu=>k325 hu
   let p23:=fun hu=>k281 hu a3
   let p24:=nn (fun hu=>k54 p22 hu p23)
   let p25:=fun hu=>k235 hu p24
   let p26:=fun hu=>k420 hu p20 p21 p25
   let p27:=nn (fun hu=>k348 p18 p8 p19 p26 p7 hu p5 a3)
   let p28:=fun hu=>k311 hu a2
   let p29:=fun hu=>k334 hu
   let p30:=fun hu=>k94 hu a3
   let p31:=nn (fun hu=>k35 p29 hu p30)
   let p32:=fun hu=>k153 p31 hu
   let p33:=fun hu=>k367 hu p28 p32
   let p34:=nn (fun hu=>k442 p27 hu p33 p28)
   let p35:=fun hu=>k306 hu p34
   let p36:=nn (fun hu=>k21 p18 p19 hu)
   let p37:=fun hu=>k186 p36 hu
   k24 p35 p13 p37
  have k460:c 18 ≠ 1 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k455 hu a1 a2)
   let p1:=fun hu=>k122 hu p0
   let p2:=nn (fun hu=>k459 hu a0 a1 a2)
   let p3:=fun hu=>k175 hu p2
   let p4:=nn (fun hu=>k38 p3 a0 hu)
   let p5:=fun hu=>k234 hu p4
   let p6:=nn (fun hu=>k21 hu p1 p5)
   let p7:=fun hu=>k194 p0 hu
   let p8:=fun hu=>k266 hu p4
   let p9:=nn (fun hu=>k32 hu p7 p8)
   let p10:=fun hu=>k155 p9 hu
   let p11:=fun hu=>k429 hu p10 a2
   let p12:=fun hu=>k253 hu p4
   let p13:=nn (fun hu=>k2 hu p11 p12)
   let p14:=fun hu=>k173 p0 hu
   let p15:=fun hu=>k290 hu a1
   let p16:=nn (fun hu=>k75 hu p14 p15)
   let p17:=fun hu=>k239 hu p16
   let p18:=fun hu=>k404 hu a1 a2
   let p19:=fun hu=>k318 hu a2
   let p20:=fun hu=>k430 hu p13 p18 p19
   let p21:=fun hu=>k302 hu a1
   let p22:=nn (fun hu=>k6 p20 hu p21)
   let p23:=fun hu=>k197 p22 hu
   let p24:=nn (fun hu=>k55 p17 p23 hu)
   let p25:=fun hu=>k166 p24 hu
   let p26:=fun hu=>k262 hu p0
   let p27:=fun hu=>k379 hu p17 p26 p25
   let p28:=fun hu=>k410 p13 hu p25 p27 p18 p21 p19
   let p29:=fun hu=>k311 hu a1
   let p30:=fun hu=>k334 hu
   let p31:=fun hu=>k94 hu a2
   let p32:=nn (fun hu=>k35 p30 hu p31)
   let p33:=fun hu=>k153 p32 hu
   let p34:=fun hu=>k367 hu p29 p33
   let p35:=fun hu=>k124 hu p2
   let p36:=nn (fun hu=>k24 p35 hu p28)
   let p37:=fun hu=>k283 p22 hu
   let p38:=nn (fun hu=>k85 hu p37 p18)
   let p39:=fun hu=>k190 hu p38
   let p40:=nn (fun hu=>k68 p39 hu p25)
   let p41:=fun hu=>k204 hu p40
   let p42:=nn (fun hu=>k58 p27 p41 hu)
   let p43:=fun hu=>k256 hu p42
   let p44:=fun hu=>k343 hu p27 p43
   let p45:=fun hu=>k385 p36 p44 hu
   let p46:=nn (fun hu=>k80 hu p34 p45)
   let p47:=fun hu=>k142 hu p46
   let p48:=nn (fun hu=>k336 p6 p28 hu p47)
   k442 p48 p47 p34 p29
  have k461:c 28 ≠ 0 → c 11 ≠ 2 → c 12 ≠ 0 → c 10 ≠ 1 → c 40 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k442 hu a0 a4 a5
   let p1:=fun hu=>k336 hu a1 p0 a0
   let p2:=nn (fun hu=>k27 a2 p0 hu)
   let p3:=fun hu=>k106 hu p2
   k21 p1 a3 p3
  have k462:c 0 = 0 → c 26 ≠ 0 → c 12 ≠ 0 → c 6 ≠ 1 → c 10 ≠ 1 → c 44 ≠ 2 → c 40 ≠ 1 → c 20 ≠ 2 → c 3 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k430 hu a0 a5 a9
   let p1:=nn (fun hu=>k6 p0 hu a8)
   let p2:=fun hu=>k197 p1 hu
   let p3:=nn (fun hu=>k55 a1 p2 hu)
   let p4:=fun hu=>k166 p3 hu
   let p5:=fun hu=>k379 hu a1 a3 p4
   let p6:=fun hu=>k410 a0 hu p4 p5 a5 a8 a9
   let p7:=nn (fun hu=>k461 hu p6 a2 a4 a6 a7)
   let p8:=fun hu=>k306 hu p7
   let p9:=nn (fun hu=>k24 p8 hu p6)
   let p10:=fun hu=>k283 p1 hu
   let p11:=nn (fun hu=>k85 hu p10 a5)
   let p12:=fun hu=>k190 hu p11
   let p13:=nn (fun hu=>k68 p12 hu p4)
   let p14:=fun hu=>k204 hu p13
   let p15:=nn (fun hu=>k58 p5 p14 hu)
   let p16:=fun hu=>k256 hu p15
   let p17:=fun hu=>k343 hu p5 p16
   let p18:=fun hu=>k142 p7 hu
   let p19:=nn (fun hu=>k80 p18 a6 hu)
   k385 p9 p17 p19
  have k463:c 27 ≠ 0 → c 38 = 0 → c 35 ≠ 2 → c 22 ≠ 1 → c 26 ≠ 0 → c 44 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k343 a1 a0 hu)
   let p1:=fun hu=>k150 hu p0
   let p2:=nn (fun hu=>k47 hu a3 p1)
   let p3:=fun hu=>k208 p2 hu
   let p4:=nn (fun hu=>k72 p3 hu a2)
   let p5:=fun hu=>k271 p4 hu
   let p6:=nn (fun hu=>k85 hu p5 a5)
   let p7:=fun hu=>k282 hu p6
   let p8:=nn (fun hu=>k6 p7 hu a6)
   let p9:=fun hu=>k197 p8 hu
   let p10:=fun hu=>k190 hu p6
   let p11:=fun hu=>k312 hu a1
   let p12:=fun hu=>k331 hu
   let p13:=nn (fun hu=>k67 p11 p12 hu)
   let p14:=fun hu=>k97 hu p13
   let p15:=nn (fun hu=>k58 a0 hu p14)
   let p16:=fun hu=>k204 p15 hu
   let p17:=nn (fun hu=>k68 p10 p16 hu)
   let p18:=fun hu=>k166 hu p17
   k55 a4 p9 p18
  have k464:c 38 = 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k455 hu a1 a2)
   let p1:=fun hu=>k173 p0 hu
   let p2:=fun hu=>k290 hu a1
   let p3:=nn (fun hu=>k75 hu p1 p2)
   let p4:=fun hu=>k239 hu p3
   let p5:=fun hu=>k224 hu p3
   let p6:=fun hu=>k262 hu p0
   let p7:=fun hu=>k122 hu p0
   let p8:=fun hu=>k404 hu a1 a2
   let p9:=fun hu=>k311 hu a1
   let p10:=fun hu=>k334 hu
   let p11:=fun hu=>k94 hu a2
   let p12:=nn (fun hu=>k35 p10 hu p11)
   let p13:=fun hu=>k153 p12 hu
   let p14:=fun hu=>k367 hu p9 p13
   let p15:=fun hu=>k302 hu a1
   let p16:=fun hu=>k318 hu a2
   let p17:=fun hu=>k462 hu p4 p5 p6 p7 p8 p14 p9 p15 p16
   let p18:=nn (fun hu=>k460 hu a1 a2)
   let p19:=fun hu=>k252 hu p18
   let p20:=nn (fun hu=>k2 p17 p19 hu)
   let p21:=fun hu=>k287 p20 hu
   let p22:=fun hu=>k176 p18 hu
   let p23:=nn (fun hu=>k463 hu a0 p21 p22 p4 p8 p15)
   let p24:=nn (fun hu=>k379 p23 p4 p6 hu)
   let p25:=fun hu=>k166 hu p24
   let p26:=nn (fun hu=>k55 p4 hu p25)
   let p27:=fun hu=>k197 hu p26
   let p28:=nn (fun hu=>k6 hu p27 p15)
   let p29:=fun hu=>k282 p28 hu
   let p30:=nn (fun hu=>k85 p29 hu p8)
   let p31:=fun hu=>k271 hu p30
   let p32:=nn (fun hu=>k72 hu p31 p21)
   let p33:=fun hu=>k208 hu p32
   let p34:=fun hu=>k98 hu a0
   let p35:=fun hu=>k292 hu p30
   let p36:=nn (fun hu=>k50 p34 p35 hu)
   let p37:=fun hu=>k150 hu p36
   let p38:=fun hu=>k39 hu p18
   let p39:=fun hu=>k194 p0 hu
   k381 p33 p37 p38 p39 p21 a2
  have k465:c 28 = 0 → c 38 ≠ 0 → c 34 ≠ 2 → c 10 ≠ 1 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k306 hu a0
   let p1:=fun hu=>k142 a0 hu
   let p2:=nn (fun hu=>k80 p1 a4 hu)
   let p3:=fun hu=>k385 hu a1 p2
   let p4:=nn (fun hu=>k24 p0 p3 hu)
   let p5:=fun hu=>k186 hu p4
   let p6:=nn (fun hu=>k21 hu a3 p5)
   let p7:=fun hu=>k373 hu p0 p2
   let p8:=nn (fun hu=>k77 a1 hu p7)
   let p9:=fun hu=>k216 hu p8
   let p10:=nn (fun hu=>k71 hu p9 a2)
   k275 p6 p10
  have k466:c 45 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k455 hu a0 a1)
   let p1:=fun hu=>k122 hu p0
   let p2:=fun hu=>k173 p0 hu
   let p3:=fun hu=>k290 hu a0
   let p4:=nn (fun hu=>k75 hu p2 p3)
   let p5:=fun hu=>k224 hu p4
   let p6:=fun hu=>k464 hu a0 a1
   let p7:=fun hu=>k239 hu p4
   let p8:=fun hu=>k262 hu p0
   let p9:=fun hu=>k404 hu a0 a1
   let p10:=fun hu=>k311 hu a0
   let p11:=fun hu=>k334 hu
   let p12:=fun hu=>k94 hu a1
   let p13:=nn (fun hu=>k35 p11 hu p12)
   let p14:=fun hu=>k153 p13 hu
   let p15:=fun hu=>k367 hu p10 p14
   let p16:=fun hu=>k302 hu a0
   let p17:=fun hu=>k318 hu a1
   let p18:=fun hu=>k462 hu p7 p5 p8 p1 p9 p15 p10 p16 p17
   let p19:=nn (fun hu=>k460 hu a0 a1)
   let p20:=fun hu=>k252 hu p19
   let p21:=nn (fun hu=>k2 p18 p20 hu)
   let p22:=fun hu=>k305 p21 hu
   let p23:=fun hu=>k465 hu p6 p22 p1 p15
   let p24:=fun hu=>k442 hu p23 p15 p10
   let p25:=nn (fun hu=>k27 p5 p24 hu)
   let p26:=fun hu=>k106 hu p25
   let p27:=nn (fun hu=>k21 hu p1 p26)
   let p28:=fun hu=>k275 p27 hu
   let p29:=nn (fun hu=>k461 p23 hu p5 p1 p15 p10)
   let p30:=fun hu=>k171 p29 hu
   let p31:=nn (fun hu=>k77 p6 hu p30)
   let p32:=fun hu=>k216 hu p31
   k71 p28 p32 p22
  have k467:c 11 = 2 → c 10 ≠ 1 → c 34 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 hu a0
   let p1:=nn (fun hu=>k21 hu a1 p0)
   let p2:=fun hu=>k275 p1 hu
   let p3:=fun hu=>k171 a0 hu
   let p4:=nn (fun hu=>k77 a3 hu p3)
   let p5:=fun hu=>k216 hu p4
   k71 p2 p5 a2
  have k468:c 44 = 1 → c 9 ≠ 1 → c 3 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k271 hu a0
   let p1:=nn (fun hu=>k72 hu p0 a3)
   let p2:=fun hu=>k322 hu p1
   let p3:=fun hu=>k283 hu a0
   let p4:=nn (fun hu=>k6 a2 p3 hu)
   let p5:=fun hu=>k189 p4 hu
   k18 p2 a1 p5
  have k469:c 13 = 1 → c 27 ≠ 0 → c 26 ≠ 1 → c 33 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k75 a4 p0 hu)
   let p2:=fun hu=>k241 hu p1
   let p3:=nn (fun hu=>k55 hu a2 p2)
   let p4:=fun hu=>k164 p3 hu
   let p5:=nn (fun hu=>k68 p4 hu a3)
   let p6:=fun hu=>k248 hu p3
   let p7:=fun hu=>k262 hu a0
   let p8:=nn (fun hu=>k11 p6 p7 hu)
   let p9:=fun hu=>k213 p8 hu
   k335 p5 a1 p9
  have k470:c 38 ≠ 2 → c 44 ≠ 1 → c 3 ≠ 0 → c 13 ≠ 2 → c 12 = 0 → c 12 ≠ 1 → c 28 ≠ 0 → c 11 ≠ 2 → c 0 = 2 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k113 a8 hu
   let p1:=fun hu=>k327 hu
   let p2:=fun hu=>k287 a8 hu
   let p3:=nn (fun hu=>k77 a9 hu a0)
   let p4:=fun hu=>k170 hu p3
   let p5:=nn (fun hu=>k24 hu p4 a7)
   let p6:=fun hu=>k124 p5 hu
   let p7:=fun hu=>k99 hu p3
   let p8:=fun hu=>k421 hu p2 p6 p7
   let p9:=nn (fun hu=>k85 p8 a1 hu)
   let p10:=fun hu=>k284 hu p9
   let p11:=nn (fun hu=>k6 a2 hu p10)
   let p12:=fun hu=>k197 p11 hu
   let p13:=fun hu=>k146 hu p3
   let p14:=nn (fun hu=>k399 a4 p4 a0 p13 a6 a5 p9 hu a10)
   let p15:=fun hu=>k241 hu p14
   let p16:=nn (fun hu=>k55 hu p12 p15)
   let p17:=fun hu=>k248 hu p16
   let p18:=fun hu=>k164 p16 hu
   let p19:=fun hu=>k192 hu p9
   let p20:=nn (fun hu=>k68 p18 hu p19)
   let p21:=fun hu=>k293 hu p9
   let p22:=nn (fun hu=>k50 hu p7 p21)
   let p23:=fun hu=>k254 p22 hu
   let p24:=nn (fun hu=>k335 p20 p23 hu)
   let p25:=fun hu=>k213 hu p24
   let p26:=nn (fun hu=>k11 p17 hu p25)
   let p27:=fun hu=>k246 p26 hu
   let p28:=fun hu=>k224 a4 hu
   let p29:=fun hu=>k469 hu p23 p12 p19 p28
   let p30:=nn (fun hu=>k29 hu p29 a3)
   let p31:=fun hu=>k193 p30 hu
   let p32:=fun hu=>k325 hu
   let p33:=fun hu=>k281 hu a10
   let p34:=nn (fun hu=>k54 p32 hu p33)
   let p35:=fun hu=>k235 hu p34
   let p36:=fun hu=>k420 hu p0 p31 p35
   let p37:=nn (fun hu=>k14 hu p27 p36)
   let p38:=fun hu=>k118 p37 hu
   let p39:=fun hu=>k110 p24 hu
   let p40:=nn (fun hu=>k81 p38 hu p39)
   let p41:=fun hu=>k151 hu p40
   let p42:=nn (fun hu=>k5 p1 p41 hu)
   let p43:=fun hu=>k128 p42 hu
   let p44:=nn (fun hu=>k361 hu p0 p43 p35)
   let p45:=fun hu=>k101 p37 hu
   let p46:=nn (fun hu=>k61 p45 hu p43)
   k182 p44 p46
  have k471:c 44 = 2 → c 27 ≠ 0 → c 3 ≠ 0 → c 13 ≠ 2 → c 36 ≠ 0 → c 21 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k284 hu a0
   let p2:=nn (fun hu=>k6 a2 hu p1)
   let p3:=fun hu=>k197 p2 hu
   let p4:=fun hu=>k192 hu a0
   let p5:=fun hu=>k469 hu a1 p3 p4 a4
   let p6:=nn (fun hu=>k29 hu p5 a3)
   let p7:=fun hu=>k261 hu p6
   let p8:=fun hu=>k193 p6 hu
   let p9:=nn (fun hu=>k415 p8 a5 p4 a1 p5 hu a6)
   let p10:=fun hu=>k241 hu p9
   let p11:=nn (fun hu=>k55 hu p3 p10)
   let p12:=fun hu=>k164 p11 hu
   let p13:=nn (fun hu=>k68 p12 hu p4)
   let p14:=nn (fun hu=>k335 p13 a1 hu)
   let p15:=fun hu=>k213 hu p14
   let p16:=nn (fun hu=>k11 p7 hu p15)
   let p17:=fun hu=>k246 p16 hu
   let p18:=fun hu=>k420 hu a5 p8 a6
   let p19:=nn (fun hu=>k14 hu p17 p18)
   let p20:=fun hu=>k118 p19 hu
   let p21:=fun hu=>k110 p14 hu
   let p22:=nn (fun hu=>k81 p20 hu p21)
   let p23:=fun hu=>k151 hu p22
   let p24:=nn (fun hu=>k5 p0 p23 hu)
   let p25:=fun hu=>k128 p24 hu
   let p26:=nn (fun hu=>k361 hu a5 p25 a6)
   let p27:=fun hu=>k101 p19 hu
   let p28:=nn (fun hu=>k61 p27 hu p25)
   k182 p26 p28
  have k472:c 20 ≠ 2 → c 40 ≠ 1 → c 28 ≠ 0 → c 10 ≠ 1 → c 0 = 2 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k113 a4 hu
   let p1:=fun hu=>k327 hu
   let p2:=fun hu=>k331 hu
   let p3:=fun hu=>k305 a4 hu
   let p4:=fun hu=>k467 hu a3 p3 a5
   let p5:=nn (fun hu=>k461 a2 p4 hu a3 a1 a0)
   let p6:=fun hu=>k319 p5 hu
   let p7:=nn (fun hu=>k42 p6 hu a0)
   let p8:=fun hu=>k310 p7 hu
   let p9:=fun hu=>k466 hu a6
   let p10:=nn (fun hu=>k89 hu p8 p9)
   let p11:=fun hu=>k258 hu p10
   let p12:=fun hu=>k299 hu a6
   let p13:=nn (fun hu=>k16 p11 hu p12)
   let p14:=fun hu=>k140 p13 hu
   let p15:=fun hu=>k300 hu p10
   let p16:=fun hu=>k287 a4 hu
   let p17:=fun hu=>k468 hu p14 p15 p16
   let p18:=fun hu=>k442 hu a2 a1 a0
   let p19:=fun hu=>k336 hu p4 p18 a2
   let p20:=nn (fun hu=>k21 p19 a3 hu)
   let p21:=fun hu=>k123 p20 hu
   let p22:=nn (fun hu=>k470 hu p17 p15 p21 p5 p18 a2 p4 a4 a5 a6)
   let p23:=fun hu=>k313 hu p22
   let p24:=nn (fun hu=>k67 hu p2 p23)
   let p25:=fun hu=>k96 hu p24
   let p26:=fun hu=>k224 p5 hu
   let p27:=fun hu=>k325 hu
   let p28:=fun hu=>k281 hu a6
   let p29:=nn (fun hu=>k54 p27 hu p28)
   let p30:=fun hu=>k235 hu p29
   let p31:=fun hu=>k471 hu p25 p15 p21 p26 p0 p30
   let p32:=nn (fun hu=>k85 hu p17 p31)
   let p33:=fun hu=>k190 hu p32
   let p34:=fun hu=>k291 hu p32
   let p35:=fun hu=>k100 hu p22
   let p36:=nn (fun hu=>k50 p34 hu p35)
   let p37:=fun hu=>k255 p36 hu
   let p38:=nn (fun hu=>k58 p25 p37 hu)
   let p39:=fun hu=>k205 p38 hu
   let p40:=nn (fun hu=>k68 p33 hu p39)
   let p41:=fun hu=>k165 hu p40
   let p42:=fun hu=>k469 hu p25 p41 p39 p26
   let p43:=nn (fun hu=>k29 hu p42 p21)
   let p44:=fun hu=>k261 hu p43
   let p45:=nn (fun hu=>k335 p40 p25 hu)
   let p46:=fun hu=>k213 hu p45
   let p47:=nn (fun hu=>k11 p44 hu p46)
   let p48:=fun hu=>k246 p47 hu
   let p49:=fun hu=>k193 p43 hu
   let p50:=fun hu=>k420 hu p0 p49 p30
   let p51:=nn (fun hu=>k14 hu p48 p50)
   let p52:=fun hu=>k118 p51 hu
   let p53:=fun hu=>k110 p45 hu
   let p54:=nn (fun hu=>k81 p52 hu p53)
   let p55:=fun hu=>k151 hu p54
   let p56:=nn (fun hu=>k5 p1 p55 hu)
   let p57:=fun hu=>k128 p56 hu
   let p58:=nn (fun hu=>k361 hu p0 p57 p30)
   let p59:=fun hu=>k101 p51 hu
   let p60:=nn (fun hu=>k61 p59 hu p57)
   k182 p58 p60
  have k473:c 29 ≠ 2 → c 29 ≠ 0 → c 21 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k61 a1 hu a0)
   let p1:=fun hu=>k182 hu p0
   k361 p1 a2 a0 a3
  have k474:c 23 ≠ 1 → c 44 = 0 → c 11 ≠ 2 → c 35 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k421 a1 a3 hu a0)
   let p1:=fun hu=>k124 hu p0
   let p2:=nn (fun hu=>k24 p1 hu a2)
   let p3:=fun hu=>k291 hu a1
   let p4:=nn (fun hu=>k50 p3 a0 hu)
   let p5:=fun hu=>k100 p4 hu
   let p6:=nn (fun hu=>k77 a4 hu p5)
   k170 p2 p6
  have k475:c 36 ≠ 2 → c 18 = 1 → c 13 ≠ 1 → c 33 ≠ 2 → c 27 ≠ 0 → c 36 ≠ 0 → c 28 ≠ 0 → c 11 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k75 a5 hu a0)
   let p1:=fun hu=>k225 hu p0
   let p2:=fun hu=>k336 hu a7 p1 a6
   k417 a1 p2 a3 a4 a2 a0 a8
  have k476:c 7 = 0 → c 41 ≠ 2 → c 21 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k118 a0 hu
   let p2:=nn (fun hu=>k81 p1 hu a1)
   let p3:=fun hu=>k151 hu p2
   let p4:=fun hu=>k101 a0 hu
   let p5:=nn (fun hu=>k473 hu p4 a2 a3)
   let p6:=fun hu=>k128 hu p5
   k5 p0 p3 p6
  have k477:c 36 ≠ 2 → c 13 ≠ 1 → c 33 ≠ 2 → c 27 ≠ 0 → c 36 ≠ 0 → c 28 ≠ 0 → c 11 ≠ 2 → c 0 = 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k113 a7 hu
   let p1:=nn (fun hu=>k415 hu p0 a2 a3 a1 a0 a8)
   let p2:=nn (fun hu=>k75 a4 hu a0)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k336 hu a6 p3 a5
   let p5:=fun hu=>k417 hu p4 a2 a3 a1 a0 a8
   let p6:=fun hu=>k253 a7 hu
   let p7:=nn (fun hu=>k38 hu p5 p6)
   k264 p1 p7
  have k478:c 13 = 0 → c 31 = 2 → c 21 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k261 hu a0
   let p1:=fun hu=>k213 hu a1
   let p2:=nn (fun hu=>k11 p0 hu p1)
   let p3:=fun hu=>k110 a1 hu
   let p4:=fun hu=>k476 hu p3 a2 a3
   let p5:=fun hu=>k193 a0 hu
   let p6:=fun hu=>k420 hu a2 p5 a3
   let p7:=nn (fun hu=>k14 p4 hu p6)
   k246 p2 p7
  have k479:c 44 = 0 → c 36 ≠ 0 → c 28 ≠ 0 → c 11 ≠ 2 → c 0 = 2 → c 38 ≠ 0 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k190 hu a0
   let p1:=fun hu=>k287 a4 hu
   let p2:=nn (fun hu=>k474 hu a0 a3 p1 a5)
   let p3:=fun hu=>k149 hu p2
   let p4:=fun hu=>k450 p3 a3 a2 hu
   let p5:=fun hu=>k255 p2 hu
   let p6:=nn (fun hu=>k58 p4 p5 hu)
   let p7:=fun hu=>k205 p6 hu
   let p8:=nn (fun hu=>k68 p0 hu p7)
   let p9:=nn (fun hu=>k335 p8 p4 hu)
   let p10:=fun hu=>k113 a4 hu
   let p11:=fun hu=>k478 hu p9 p10 a6
   let p12:=fun hu=>k165 hu p8
   let p13:=fun hu=>k469 hu p4 p12 p7 a1
   let p14:=nn (fun hu=>k29 p11 p13 hu)
   let p15:=nn (fun hu=>k477 hu p13 p7 p4 a1 a2 a3 a4 a6)
   k174 p14 p15
  have k480:c 27 ≠ 0 → c 13 ≠ 1 → c 44 = 2 → c 3 ≠ 0 → c 36 ≠ 0 → c 28 ≠ 0 → c 11 ≠ 2 → c 0 = 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k113 a7 hu
   let p1:=nn (fun hu=>k471 a2 a0 a3 hu a4 p0 a8)
   let p2:=fun hu=>k192 hu a2
   let p3:=nn (fun hu=>k477 hu a1 p2 a0 a4 a5 a6 a7 a8)
   k174 p1 p3
  have k481:c 27 = 0 → c 23 ≠ 2 → c 28 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k450 hu a3 a2 a0)
   let p1:=fun hu=>k254 hu a0
   let p2:=nn (fun hu=>k50 p1 hu a1)
   k149 p0 p2
  have k482:c 8 = 1 → c 28 ≠ 0 → c 11 ≠ 2 → c 0 = 2 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=fun hu=>k466 hu a5
   let p2:=nn (fun hu=>k89 hu p0 p1)
   let p3:=fun hu=>k288 hu p2
   let p4:=fun hu=>k325 hu
   let p5:=fun hu=>k281 hu a5
   let p6:=nn (fun hu=>k54 p4 hu p5)
   let p7:=fun hu=>k235 hu p6
   let p8:=fun hu=>k479 hu p3 a1 a2 a3 a4 p7
   let p9:=fun hu=>k140 a0 hu
   let p10:=fun hu=>k300 hu p2
   let p11:=fun hu=>k287 a3 hu
   let p12:=fun hu=>k468 hu p9 p10 p11
   let p13:=nn (fun hu=>k85 p8 p12 hu)
   let p14:=fun hu=>k293 hu p13
   let p15:=fun hu=>k481 hu p14 a1 a2
   let p16:=fun hu=>k284 hu p13
   let p17:=nn (fun hu=>k6 p10 hu p16)
   let p18:=fun hu=>k197 p17 hu
   let p19:=fun hu=>k192 hu p13
   let p20:=fun hu=>k469 hu p15 p18 p19 p3
   k480 p15 p20 p13 p10 p3 a1 a2 a3 p7
  have k483:c 28 ≠ 0 → c 10 ≠ 1 → c 0 = 2 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k305 a2 hu
   let p1:=fun hu=>k467 hu a1 p0 a3
   let p2:=fun hu=>k482 hu a0 p1 a2 a3 a4
   let p3:=fun hu=>k299 hu a4
   let p4:=nn (fun hu=>k16 hu p2 p3)
   let p5:=fun hu=>k158 p4 hu
   let p6:=fun hu=>k334 hu
   let p7:=fun hu=>k94 hu a4
   let p8:=nn (fun hu=>k35 p6 hu p7)
   let p9:=fun hu=>k153 p8 hu
   let p10:=nn (fun hu=>k82 p5 p9 hu)
   let p11:=fun hu=>k220 hu p10
   let p12:=fun hu=>k367 hu p11 p9
   k472 p11 p12 a0 a1 a2 a3 a4
  have k484:c 10 ≠ 1 → c 0 = 2 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k94 hu a3
   let p2:=nn (fun hu=>k35 p0 hu p1)
   let p3:=fun hu=>k153 p2 hu
   let p4:=nn (fun hu=>k483 hu a0 a1 a2 a3)
   let p5:=fun hu=>k305 a1 hu
   let p6:=nn (fun hu=>k465 p4 a2 p5 a0 hu)
   let p7:=nn (fun hu=>k367 p6 hu p3)
   let p8:=fun hu=>k220 p7 hu
   let p9:=nn (fun hu=>k82 hu p3 p8)
   let p10:=fun hu=>k158 hu p9
   let p11:=fun hu=>k299 hu a3
   let p12:=nn (fun hu=>k16 p10 hu p11)
   let p13:=fun hu=>k140 p12 hu
   let p14:=fun hu=>k259 p12 hu
   let p15:=fun hu=>k466 hu a3
   let p16:=nn (fun hu=>k89 hu p14 p15)
   let p17:=fun hu=>k300 hu p16
   let p18:=fun hu=>k287 a1 hu
   let p19:=fun hu=>k468 hu p13 p17 p18
   let p20:=fun hu=>k306 hu p4
   let p21:=fun hu=>k467 hu a0 p5 a2
   let p22:=nn (fun hu=>k24 p20 hu p21)
   let p23:=fun hu=>k170 p22 hu
   let p24:=nn (fun hu=>k77 a2 p23 hu)
   let p25:=fun hu=>k147 hu p24
   let p26:=fun hu=>k125 p22 hu
   let p27:=fun hu=>k449 p25 p26 p21 hu
   let p28:=fun hu=>k288 hu p16
   let p29:=fun hu=>k178 hu p4
   let p30:=fun hu=>k321 hu p7
   let p31:=nn (fun hu=>k27 p29 hu p30)
   let p32:=fun hu=>k225 p31 hu
   let p33:=nn (fun hu=>k75 p28 p32 hu)
   let p34:=fun hu=>k174 hu p33
   let p35:=fun hu=>k113 a1 hu
   let p36:=fun hu=>k325 hu
   let p37:=fun hu=>k281 hu a3
   let p38:=nn (fun hu=>k54 p36 hu p37)
   let p39:=fun hu=>k235 hu p38
   let p40:=fun hu=>k471 hu p27 p17 p34 p28 p35 p39
   let p41:=nn (fun hu=>k85 hu p19 p40)
   let p42:=fun hu=>k190 hu p41
   let p43:=nn (fun hu=>k474 hu p41 p21 p18 a2)
   let p44:=fun hu=>k255 p43 hu
   let p45:=nn (fun hu=>k58 p27 p44 hu)
   let p46:=fun hu=>k205 p45 hu
   let p47:=nn (fun hu=>k68 p42 hu p46)
   let p48:=nn (fun hu=>k335 p47 p27 hu)
   let p49:=fun hu=>k478 hu p48 p35 p39
   let p50:=fun hu=>k165 hu p47
   let p51:=fun hu=>k469 hu p27 p50 p46 p28
   k29 p49 p51 p34
  have k485:c 8 = 0 → c 14 ≠ 0 → c 22 ≠ 0 → c 13 ≠ 1 → c 12 ≠ 1 → c 10 ≠ 0 → c 0 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k113 a6 hu
   let p1:=fun hu=>k258 a0 hu
   let p2:=fun hu=>k466 hu a7
   let p3:=nn (fun hu=>k89 p1 hu p2)
   let p4:=fun hu=>k289 hu p3
   let p5:=fun hu=>k310 hu p3
   let p6:=fun hu=>k158 a0 hu
   let p7:=fun hu=>k334 hu
   let p8:=fun hu=>k94 hu a7
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k153 p9 hu
   let p11:=nn (fun hu=>k82 p6 p10 hu)
   let p12:=fun hu=>k220 hu p11
   let p13:=nn (fun hu=>k42 hu p5 p12)
   let p14:=fun hu=>k319 hu p13
   let p15:=nn (fun hu=>k27 p14 a4 hu)
   let p16:=fun hu=>k226 p15 hu
   let p17:=nn (fun hu=>k75 hu p4 p16)
   let p18:=fun hu=>k239 hu p17
   let p19:=fun hu=>k325 hu
   let p20:=fun hu=>k281 hu a7
   let p21:=nn (fun hu=>k54 p19 hu p20)
   let p22:=fun hu=>k235 hu p21
   let p23:=fun hu=>k420 hu p0 a1 p22
   let p24:=nn (fun hu=>k423 p18 p23 a1 hu a3 p16)
   let p25:=fun hu=>k166 p24 hu
   let p26:=nn (fun hu=>k415 a1 p0 p25 hu a3 p16 p22)
   let p27:=fun hu=>k203 p26 hu
   let p28:=nn (fun hu=>k68 p27 hu p25)
   let p29:=fun hu=>k301 hu p3
   let p30:=fun hu=>k198 hu p24
   let p31:=nn (fun hu=>k6 hu p29 p30)
   let p32:=fun hu=>k282 p31 hu
   let p33:=fun hu=>k132 p13 hu
   let p34:=fun hu=>k367 hu p12 p10
   let p35:=nn (fun hu=>k80 p33 p34 hu)
   let p36:=fun hu=>k396 p35 a4 hu p16 a7
   let p37:=nn (fun hu=>k85 p32 hu p36)
   k191 p28 p37
  have k486:c 27 = 0 → c 44 ≠ 1 → c 22 ≠ 0 → c 35 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k254 hu a0
   let p1:=fun hu=>k96 a0 hu
   let p2:=fun hu=>k331 hu
   let p3:=nn (fun hu=>k67 p1 p2 hu)
   let p4:=fun hu=>k313 p3 hu
   let p5:=nn (fun hu=>k77 a4 hu p4)
   let p6:=fun hu=>k99 hu p5
   let p7:=nn (fun hu=>k50 p0 p6 hu)
   let p8:=fun hu=>k421 hu a3 a2 p6
   let p9:=nn (fun hu=>k85 p8 a1 hu)
   k293 p7 p9
  have k487:c 11 ≠ 2 → c 0 = 2 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k484 hu a1 a2 a3)
   let p1:=fun hu=>k233 p0 hu
   let p2:=fun hu=>k253 a1 hu
   let p3:=nn (fun hu=>k38 hu p1 p2)
   let p4:=fun hu=>k264 hu p3
   let p5:=fun hu=>k185 p0 hu
   let p6:=nn (fun hu=>k24 hu p5 a0)
   let p7:=fun hu=>k124 p6 hu
   let p8:=fun hu=>k122 p0 hu
   let p9:=fun hu=>k105 p0 hu
   let p10:=fun hu=>k22 hu p0
   let p11:=fun hu=>k485 hu p4 p7 p8 p9 p10 a1 a3
   let p12:=fun hu=>k306 p6 hu
   let p13:=fun hu=>k482 hu p12 a0 a1 a2 a3
   let p14:=fun hu=>k299 hu a3
   k16 p11 p13 p14
  have k488:c 0 = 2 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k287 a0 hu
   let p1:=nn (fun hu=>k484 hu a0 a1 a2)
   let p2:=fun hu=>k233 p1 hu
   let p3:=fun hu=>k253 a0 hu
   let p4:=nn (fun hu=>k38 hu p2 p3)
   let p5:=fun hu=>k175 p4 hu
   let p6:=nn (fun hu=>k487 hu a0 a1 a2)
   let p7:=fun hu=>k171 p6 hu
   let p8:=nn (fun hu=>k77 a1 hu p7)
   let p9:=fun hu=>k99 hu p8
   let p10:=fun hu=>k421 hu p0 p5 p9
   let p11:=fun hu=>k264 hu p4
   let p12:=fun hu=>k122 p1 hu
   let p13:=fun hu=>k105 p1 hu
   let p14:=fun hu=>k22 hu p1
   let p15:=fun hu=>k485 hu p11 p5 p12 p13 p14 a0 a2
   let p16:=fun hu=>k299 hu a2
   let p17:=nn (fun hu=>k16 p15 hu p16)
   let p18:=fun hu=>k140 p17 hu
   let p19:=fun hu=>k259 p17 hu
   let p20:=fun hu=>k466 hu a2
   let p21:=nn (fun hu=>k89 hu p19 p20)
   let p22:=fun hu=>k300 hu p21
   let p23:=fun hu=>k468 hu p18 p22 p0
   let p24:=nn (fun hu=>k85 p10 p23 hu)
   let p25:=fun hu=>k486 hu p23 p5 p0 a1
   let p26:=fun hu=>k288 hu p21
   let p27:=fun hu=>k113 a0 hu
   let p28:=fun hu=>k325 hu
   let p29:=fun hu=>k281 hu a2
   let p30:=nn (fun hu=>k54 p28 hu p29)
   let p31:=fun hu=>k235 hu p30
   let p32:=nn (fun hu=>k471 p24 p25 p22 hu p26 p27 p31)
   let p33:=fun hu=>k146 hu p8
   let p34:=nn (fun hu=>k397 p1 p12 p33 p24 hu a2)
   k174 p32 p34
  have k489:c 44 = 2 → c 27 ≠ 0 → c 22 ≠ 2 → c 45 = 0 → c 11 ≠ 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k300 hu a3
   let p1:=fun hu=>k293 hu a0
   let p2:=fun hu=>k352 hu a4 a5 p1
   let p3:=nn (fun hu=>k47 p2 hu a2)
   let p4:=fun hu=>k209 p3 hu
   let p5:=fun hu=>k272 hu a0
   let p6:=nn (fun hu=>k72 hu p4 p5)
   let p7:=fun hu=>k285 hu p6
   let p8:=fun hu=>k488 hu a5 a6
   let p9:=nn (fun hu=>k2 p7 hu p8)
   let p10:=fun hu=>k192 hu a0
   let p11:=fun hu=>k284 hu a0
   let p12:=nn (fun hu=>k6 p0 hu p11)
   let p13:=fun hu=>k197 p12 hu
   let p14:=fun hu=>k288 hu a3
   let p15:=fun hu=>k469 hu a1 p13 p10 p14
   let p16:=nn (fun hu=>k414 p9 p10 a1 p15 hu a6)
   let p17:=fun hu=>k174 hu p16
   let p18:=nn (fun hu=>k429 p9 hu a6)
   let p19:=fun hu=>k46 p18 hu
   let p20:=fun hu=>k325 hu
   let p21:=fun hu=>k281 hu a6
   let p22:=nn (fun hu=>k54 p20 hu p21)
   let p23:=fun hu=>k235 hu p22
   k471 a0 a1 p0 p17 p14 p19 p23
  have k490:c 35 ≠ 2 → c 22 ≠ 0 → c 44 ≠ 2 → c 3 ≠ 0 → c 9 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k421 hu a0 a1 a5
   let p1:=fun hu=>k468 hu a4 a3 a0
   k85 p0 p1 a2
  have k491:c 6 = 2 → c 14 = 1 → c 21 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k247 a0 hu
   let p2:=nn (fun hu=>k444 a1 a2 hu p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=nn (fun hu=>k5 p0 p3 hu)
   let p5:=fun hu=>k243 hu a1
   let p6:=nn (fun hu=>k14 hu p5 p1)
   let p7:=fun hu=>k118 p6 hu
   let p8:=fun hu=>k213 a0 hu
   let p9:=fun hu=>k426 hu p8
   let p10:=nn (fun hu=>k81 p7 p9 hu)
   k152 p4 p10
  have k492:c 13 = 0 → c 26 ≠ 2 → c 33 ≠ 1 → c 14 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k193 a0 hu
   let p2:=nn (fun hu=>k32 p1 hu a3)
   let p3:=fun hu=>k261 hu a0
   let p4:=fun hu=>k491 hu p2 a4
   let p5:=nn (fun hu=>k11 p3 hu p4)
   let p6:=fun hu=>k249 p5 hu
   let p7:=nn (fun hu=>k55 hu p6 a1)
   let p8:=fun hu=>k164 p7 hu
   let p9:=nn (fun hu=>k68 p8 a2 hu)
   let p10:=fun hu=>k269 hu p9
   let p11:=nn (fun hu=>k453 p5 hu p10)
   let p12:=fun hu=>k15 p11 hu
   let p13:=nn (fun hu=>k444 p2 a4 hu p12)
   let p14:=fun hu=>k127 hu p13
   let p15:=fun hu=>k212 p5 hu
   let p16:=nn (fun hu=>k66 hu p15 p10)
   let p17:=fun hu=>k108 p16 hu
   let p18:=fun hu=>k426 hu p10
   let p19:=nn (fun hu=>k81 p17 p18 hu)
   let p20:=fun hu=>k152 hu p19
   k5 p0 p14 p20
  have k493:c 13 = 2 → c 26 ≠ 2 → c 33 ≠ 1 → c 14 ≠ 2 → c 21 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k327 hu
   let p1:=fun hu=>k174 a0 hu
   let p2:=nn (fun hu=>k75 a5 hu p1)
   let p3:=fun hu=>k240 hu p2
   let p4:=nn (fun hu=>k55 hu p3 a1)
   let p5:=fun hu=>k248 hu p4
   let p6:=fun hu=>k263 hu a0
   let p7:=nn (fun hu=>k11 p5 hu p6)
   let p8:=fun hu=>k212 p7 hu
   let p9:=fun hu=>k164 p4 hu
   let p10:=nn (fun hu=>k68 p9 a2 hu)
   let p11:=fun hu=>k269 hu p10
   let p12:=nn (fun hu=>k66 hu p8 p11)
   let p13:=fun hu=>k108 p12 hu
   let p14:=fun hu=>k426 hu p11
   let p15:=nn (fun hu=>k81 p13 p14 hu)
   let p16:=fun hu=>k152 hu p15
   let p17:=nn (fun hu=>k5 p0 hu p16)
   let p18:=nn (fun hu=>k453 p7 hu p11)
   let p19:=fun hu=>k242 p18 hu
   let p20:=nn (fun hu=>k32 p19 hu a3)
   let p21:=fun hu=>k15 p18 hu
   let p22:=nn (fun hu=>k444 p20 a4 hu p21)
   k127 p17 p22
  have k494:c 12 = 1 → c 28 ≠ 2 → c 20 ≠ 0 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k179 a0 hu
   let p2:=nn (fun hu=>k59 hu p1 a1)
   let p3:=fun hu=>k142 p2 hu
   let p4:=fun hu=>k320 a0 hu
   let p5:=nn (fun hu=>k42 a2 p4 hu)
   let p6:=fun hu=>k134 p5 hu
   let p7:=nn (fun hu=>k80 p3 hu p6)
   let p8:=fun hu=>k200 p7 hu
   let p9:=fun hu=>k115 hu p2
   let p10:=nn (fun hu=>k36 p9 a3 hu)
   let p11:=fun hu=>k207 p10 hu
   k84 p0 p8 p11
  have k495:c 33 = 1 → c 44 ≠ 2 → c 27 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k191 a0 hu
   let p1:=nn (fun hu=>k85 hu p0 a1)
   let p2:=fun hu=>k291 hu p1
   let p3:=fun hu=>k204 hu a0
   let p4:=nn (fun hu=>k58 a2 p3 hu)
   let p5:=fun hu=>k256 hu p4
   k50 p2 a3 p5
  have k496:c 26 = 2 → c 0 = 0 → c 44 ≠ 2 → c 27 ≠ 0 → c 11 = 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k166 a0 hu
   let p1:=fun hu=>k198 hu a0
   k410 a1 a4 p0 a3 a2 p1 a5
  have k497:c 13 = 1 → c 12 ≠ 1 → c 10 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k122 hu a0
   let p1:=nn (fun hu=>k21 hu p0 a2)
   let p2:=fun hu=>k104 p1 hu
   let p3:=fun hu=>k173 a0 hu
   let p4:=nn (fun hu=>k75 a3 p3 hu)
   let p5:=fun hu=>k226 hu p4
   k27 p2 a1 p5
  have k498:c 35 = 0 → c 44 ≠ 2 → c 3 ≠ 0 → c 9 ≠ 1 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k73 a0 hu
   let p1:=fun hu=>k208 hu a0
   k490 p0 p1 a1 a2 a3 a4
  have k499:c 13 = 0 → c 26 ≠ 2 → c 18 ≠ 0 → c 21 ≠ 0 → c 33 ≠ 1 → c 13 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k492 a0 a1 a4 hu a3)
   let p1:=fun hu=>k193 a0 hu
   let p2:=fun hu=>k438 hu p1 a6 a5
   let p3:=nn (fun hu=>k38 a2 p2 hu)
   k266 p0 p3
  have k500:c 27 ≠ 0 → c 11 = 2 → c 8 = 1 → c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k126 a1 hu
   let p1:=fun hu=>k259 a2 hu
   let p2:=fun hu=>k466 hu a5
   let p3:=nn (fun hu=>k89 hu p1 p2)
   let p4:=fun hu=>k26 hu a1
   let p5:=fun hu=>k489 hu a0 p0 p3 p4 a4 a5
   let p6:=fun hu=>k300 hu p3
   let p7:=fun hu=>k140 a2 hu
   let p8:=fun hu=>k99 hu a3
   let p9:=fun hu=>k498 hu p5 p6 p7 p8
   let p10:=fun hu=>k318 hu a5
   let p11:=fun hu=>k425 hu p9 p7 p10
   let p12:=fun hu=>k488 hu a4 a5
   let p13:=nn (fun hu=>k2 hu p11 p12)
   let p14:=fun hu=>k496 hu p13 p5 a0 a1 p10
   let p15:=fun hu=>k251 p13 hu
   let p16:=fun hu=>k111 p13 hu
   let p17:=fun hu=>k495 hu p5 a0 p8
   let p18:=fun hu=>k308 a1 hu
   let p19:=fun hu=>k309 hu p3
   let p20:=fun hu=>k146 hu a3
   let p21:=fun hu=>k494 hu p18 p19 p20
   let p22:=fun hu=>k186 hu a1
   let p23:=fun hu=>k288 hu p3
   let p24:=fun hu=>k497 hu p21 p22 p23
   let p25:=fun hu=>k499 hu p14 p15 p16 p17 p24 p22
   let p26:=nn (fun hu=>k29 p25 p24 hu)
   let p27:=fun hu=>k195 p26 hu
   k493 p26 p14 p17 p27 p16 p23
  have k501:c 26 ≠ 2 → c 13 = 2 → c 21 ≠ 0 → c 27 = 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k195 a1 hu
   let p1:=nn (fun hu=>k493 a1 a0 hu p0 a2 a4)
   let p2:=fun hu=>k268 hu p1
   let p3:=fun hu=>k135 hu a3
   let p4:=fun hu=>k326 hu
   let p5:=nn (fun hu=>k9 p3 p4 hu)
   let p6:=fun hu=>k138 p5 hu
   let p7:=nn (fun hu=>k66 hu p2 p6)
   let p8:=fun hu=>k211 hu p7
   let p9:=fun hu=>k263 hu a1
   let p10:=nn (fun hu=>k11 p8 hu p9)
   let p11:=fun hu=>k70 p1 hu
   let p12:=nn (fun hu=>k391 a3 p9 hu p11)
   let p13:=fun hu=>k62 hu p12
   let p14:=fun hu=>k103 hu p12
   let p15:=fun hu=>k444 hu a2 p13 p14
   let p16:=nn (fun hu=>k32 hu p15 p0)
   let p17:=fun hu=>k242 hu p16
   k453 p10 p17 p6
  have k502:c 13 = 2 → c 21 ≠ 0 → c 27 = 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k501 hu a0 a1 a2 a3)
   let p1:=fun hu=>k166 p0 hu
   let p2:=fun hu=>k195 a0 hu
   k443 p0 a1 p1 p2 a2
  have k503:c 11 = 2 → c 8 = 1 → c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k308 a0 hu
   let p1:=fun hu=>k259 a1 hu
   let p2:=fun hu=>k466 hu a4
   let p3:=nn (fun hu=>k89 hu p1 p2)
   let p4:=fun hu=>k309 hu p3
   let p5:=fun hu=>k146 hu a2
   let p6:=fun hu=>k494 hu p0 p4 p5
   let p7:=fun hu=>k186 hu a0
   let p8:=fun hu=>k288 hu p3
   let p9:=fun hu=>k497 hu p6 p7 p8
   let p10:=nn (fun hu=>k500 hu a0 a1 a2 a3 a4)
   let p11:=fun hu=>k254 hu p10
   let p12:=fun hu=>k99 hu a2
   let p13:=nn (fun hu=>k50 p11 p12 hu)
   let p14:=fun hu=>k293 p13 hu
   let p15:=fun hu=>k300 hu p3
   let p16:=fun hu=>k140 a1 hu
   let p17:=fun hu=>k498 hu p14 p15 p16 p12
   let p18:=fun hu=>k318 hu a4
   let p19:=fun hu=>k425 hu p17 p16 p18
   let p20:=fun hu=>k488 hu a3 a4
   let p21:=nn (fun hu=>k2 hu p19 p20)
   let p22:=fun hu=>k111 p21 hu
   let p23:=fun hu=>k502 hu p22 p10 p8
   let p24:=nn (fun hu=>k29 hu p9 p23)
   let p25:=fun hu=>k193 p24 hu
   let p26:=fun hu=>k251 p21 hu
   let p27:=fun hu=>k438 hu p25 p7 p9
   let p28:=nn (fun hu=>k38 p26 p27 hu)
   let p29:=fun hu=>k266 hu p28
   let p30:=nn (fun hu=>k32 p25 hu p29)
   let p31:=fun hu=>k491 hu p30 p22
   let p32:=fun hu=>k156 p30 hu
   let p33:=nn (fun hu=>k45 p22 p32 hu)
   let p34:=fun hu=>k183 p33 hu
   let p35:=nn (fun hu=>k391 p10 p31 p34 hu)
   let p36:=fun hu=>k166 hu p35
   let p37:=fun hu=>k70 hu p35
   k492 p24 p36 p37 p29 p22
  have k504:c 27 = 0 → c 28 ≠ 0 → c 10 ≠ 0 → c 11 ≠ 2 → c 3 ≠ 0 → c 36 ≠ 0 → c 9 ≠ 1 → c 23 ≠ 1 → c 0 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k481 a0 hu a1 a3)
   let p1:=fun hu=>k293 p0 hu
   let p2:=fun hu=>k498 hu p1 a4 a6 a7
   let p3:=fun hu=>k425 hu p2 a6 a9
   let p4:=nn (fun hu=>k2 hu p3 a8)
   let p5:=fun hu=>k251 p4 hu
   let p6:=nn (fun hu=>k450 hu a3 a1 a0)
   let p7:=fun hu=>k176 hu p6
   let p8:=nn (fun hu=>k38 p5 p7 hu)
   let p9:=fun hu=>k234 hu p8
   let p10:=nn (fun hu=>k21 a2 hu p9)
   let p11:=fun hu=>k122 p10 hu
   let p12:=fun hu=>k111 p4 hu
   let p13:=fun hu=>k502 hu p12 a0 a5
   let p14:=nn (fun hu=>k29 hu p11 p13)
   let p15:=fun hu=>k193 p14 hu
   let p16:=fun hu=>k266 hu p8
   let p17:=nn (fun hu=>k32 p15 hu p16)
   let p18:=fun hu=>k491 hu p17 p12
   let p19:=fun hu=>k156 p17 hu
   let p20:=nn (fun hu=>k45 p12 p19 hu)
   let p21:=fun hu=>k183 p20 hu
   let p22:=nn (fun hu=>k391 a0 p18 p21 hu)
   let p23:=fun hu=>k166 hu p22
   let p24:=fun hu=>k70 hu p22
   k492 p14 p23 p24 p16 p12
  have k505:c 21 ≠ 0 → c 26 ≠ 2 → c 13 ≠ 2 → c 8 = 1 → c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k429 hu a0 a6
   let p1:=fun hu=>k488 hu a5 a6
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k251 p2 hu
   let p4:=fun hu=>k170 hu a4
   let p5:=fun hu=>k503 hu a3 a4 a5 a6
   let p6:=nn (fun hu=>k24 hu p4 p5)
   let p7:=fun hu=>k184 hu p6
   let p8:=fun hu=>k303 p2 hu
   let p9:=fun hu=>k216 hu a4
   let p10:=nn (fun hu=>k71 p8 p9 hu)
   let p11:=fun hu=>k277 hu p10
   let p12:=nn (fun hu=>k21 p7 hu p11)
   let p13:=fun hu=>k351 p2 p12 a5 hu
   let p14:=fun hu=>k306 p6 hu
   let p15:=fun hu=>k259 a3 hu
   let p16:=fun hu=>k466 hu a6
   let p17:=nn (fun hu=>k89 hu p15 p16)
   let p18:=fun hu=>k300 hu p17
   let p19:=fun hu=>k288 hu p17
   let p20:=fun hu=>k140 a3 hu
   let p21:=fun hu=>k99 hu a4
   let p22:=fun hu=>k318 hu a6
   let p23:=fun hu=>k504 hu p14 p7 p5 p18 p19 p20 p21 p1 p22
   let p24:=fun hu=>k495 hu p13 p23 p21
   let p25:=fun hu=>k122 p12 hu
   let p26:=fun hu=>k499 hu a1 p3 a0 p24 p25 p11
   k29 p26 p25 a2
  have k506:c 21 = 0 → c 13 ≠ 2 → c 27 ≠ 0 → c 3 ≠ 0 → c 36 ≠ 0 → c 9 ≠ 1 → c 23 ≠ 1 → c 0 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k111 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a7)
   let p2:=fun hu=>k318 hu a8
   let p3:=nn (fun hu=>k425 p1 hu a5 p2)
   let p4:=fun hu=>k46 a0 hu
   let p5:=fun hu=>k325 hu
   let p6:=fun hu=>k281 hu a8
   let p7:=nn (fun hu=>k54 p5 hu p6)
   let p8:=fun hu=>k235 hu p7
   let p9:=fun hu=>k471 hu a2 a3 a1 a4 p4 p8
   k498 p3 p9 a3 a5 a6
  have k507:c 13 ≠ 2 → c 8 = 1 → c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k170 hu a2
   let p1:=fun hu=>k503 hu a1 a2 a3 a4
   let p2:=nn (fun hu=>k24 hu p0 p1)
   let p3:=fun hu=>k306 p2 hu
   let p4:=fun hu=>k184 hu p2
   let p5:=fun hu=>k259 a1 hu
   let p6:=fun hu=>k466 hu a4
   let p7:=nn (fun hu=>k89 hu p5 p6)
   let p8:=fun hu=>k300 hu p7
   let p9:=fun hu=>k288 hu p7
   let p10:=fun hu=>k140 a1 hu
   let p11:=fun hu=>k99 hu a2
   let p12:=fun hu=>k488 hu a3 a4
   let p13:=fun hu=>k318 hu a4
   let p14:=fun hu=>k504 hu p3 p4 p1 p8 p9 p10 p11 p12 p13
   let p15:=fun hu=>k506 hu a0 p14 p8 p9 p10 p11 p12 a4
   let p16:=fun hu=>k429 hu p15 a4
   let p17:=nn (fun hu=>k2 hu p16 p12)
   let p18:=nn (fun hu=>k505 p15 hu a0 a1 a2 a3 a4)
   let p19:=fun hu=>k241 p18 hu
   let p20:=fun hu=>k57 hu p18
   let p21:=fun hu=>k166 p18 hu
   let p22:=fun hu=>k469 hu p14 p20 p21 p9
   let p23:=fun hu=>k325 hu
   let p24:=fun hu=>k281 hu a4
   let p25:=nn (fun hu=>k54 p23 hu p24)
   let p26:=fun hu=>k235 hu p25
   let p27:=fun hu=>k475 p19 hu p22 p21 p14 p9 p3 p1 p26
   let p28:=fun hu=>k198 hu p18
   let p29:=nn (fun hu=>k418 p17 p27 p4 p21 p14 hu p28 p13)
   let p30:=fun hu=>k251 p17 hu
   let p31:=nn (fun hu=>k38 p30 p27 hu)
   let p32:=fun hu=>k177 p31 hu
   k489 p29 p14 p32 p7 p0 a3 a4
  have k508:c 8 = 1 → c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k170 hu a1
   let p1:=fun hu=>k503 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k24 hu p0 p1)
   let p3:=fun hu=>k124 p2 hu
   let p4:=fun hu=>k184 hu p2
   let p5:=nn (fun hu=>k507 hu a0 a1 a2 a3)
   let p6:=fun hu=>k123 hu p5
   let p7:=nn (fun hu=>k21 p4 hu p6)
   let p8:=fun hu=>k31 hu p5
   let p9:=fun hu=>k146 hu a1
   let p10:=fun hu=>k174 p5 hu
   let p11:=fun hu=>k397 p7 p8 p9 hu p10 a3
   let p12:=fun hu=>k259 a0 hu
   let p13:=fun hu=>k466 hu a3
   let p14:=nn (fun hu=>k89 hu p12 p13)
   let p15:=fun hu=>k300 hu p14
   let p16:=fun hu=>k140 a0 hu
   let p17:=fun hu=>k99 hu a1
   let p18:=nn (fun hu=>k490 hu p3 p11 p15 p16 p17)
   let p19:=fun hu=>k210 hu p18
   let p20:=nn (fun hu=>k47 p3 hu p19)
   let p21:=fun hu=>k498 hu p11 p15 p16 p17
   let p22:=fun hu=>k318 hu a3
   let p23:=fun hu=>k425 hu p21 p16 p22
   let p24:=fun hu=>k488 hu a2 a3
   let p25:=nn (fun hu=>k2 hu p23 p24)
   let p26:=fun hu=>k306 p2 hu
   let p27:=fun hu=>k288 hu p14
   let p28:=fun hu=>k504 hu p26 p4 p1 p15 p27 p16 p17 p24 p22
   let p29:=fun hu=>k495 hu p11 p28 p17
   let p30:=fun hu=>k195 p5 hu
   let p31:=fun hu=>k111 p25 hu
   let p32:=nn (fun hu=>k493 p5 hu p29 p30 p31 p27)
   let p33:=fun hu=>k166 p32 hu
   let p34:=fun hu=>k198 hu p32
   k408 p20 p25 p33 p28 p11 p34 p22
  have k509:c 26 = 2 → c 13 = 2 → c 27 ≠ 0 → c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k508 hu a3 a4 a5
   let p1:=fun hu=>k299 hu a5
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k466 hu a5
   let p5:=nn (fun hu=>k89 p3 hu p4)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k158 p2 hu
   let p8:=fun hu=>k334 hu
   let p9:=fun hu=>k94 hu a5
   let p10:=nn (fun hu=>k35 p8 hu p9)
   let p11:=fun hu=>k153 p10 hu
   let p12:=nn (fun hu=>k82 p7 p11 hu)
   let p13:=fun hu=>k220 hu p12
   let p14:=nn (fun hu=>k42 hu p6 p13)
   let p15:=fun hu=>k132 p14 hu
   let p16:=fun hu=>k367 hu p13 p11
   let p17:=nn (fun hu=>k80 p15 p16 hu)
   let p18:=fun hu=>k289 hu p5
   let p19:=fun hu=>k174 a1 hu
   let p20:=nn (fun hu=>k75 hu p18 p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k301 hu p5
   let p23:=fun hu=>k198 hu a0
   let p24:=nn (fun hu=>k6 hu p22 p23)
   let p25:=fun hu=>k166 a0 hu
   let p26:=fun hu=>k31 hu a1
   let p27:=fun hu=>k414 hu p25 a2 p26 p19 a5
   let p28:=fun hu=>k488 hu a4 a5
   let p29:=nn (fun hu=>k2 hu p27 p28)
   let p30:=fun hu=>k318 hu a5
   let p31:=nn (fun hu=>k430 p24 p29 hu p30)
   let p32:=fun hu=>k382 hu p17 p21 p31 p19 a5
   let p33:=nn (fun hu=>k386 a2 hu p32 p17 p31 p19 a5)
   let p34:=fun hu=>k170 hu a3
   let p35:=fun hu=>k293 hu p31
   let p36:=fun hu=>k352 hu p34 a4 p35
   let p37:=fun hu=>k139 p2 hu
   let p38:=nn (fun hu=>k405 p29 p37 hu p30)
   let p39:=fun hu=>k209 hu p38
   let p40:=nn (fun hu=>k47 p36 p39 hu)
   k126 p33 p40
  have k510:c 0 = 0 → c 36 ≠ 2 → c 27 ≠ 0 → c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k508 hu a3 a4 a5
   let p1:=fun hu=>k299 hu a5
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k466 hu a5
   let p5:=nn (fun hu=>k89 p3 hu p4)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k158 p2 hu
   let p8:=fun hu=>k334 hu
   let p9:=fun hu=>k94 hu a5
   let p10:=nn (fun hu=>k35 p8 hu p9)
   let p11:=fun hu=>k153 p10 hu
   let p12:=nn (fun hu=>k82 p7 p11 hu)
   let p13:=fun hu=>k220 hu p12
   let p14:=nn (fun hu=>k42 hu p6 p13)
   let p15:=fun hu=>k132 p14 hu
   let p16:=fun hu=>k367 hu p13 p11
   let p17:=nn (fun hu=>k80 p15 p16 hu)
   let p18:=fun hu=>k289 hu p5
   let p19:=nn (fun hu=>k75 hu p18 a1)
   let p20:=fun hu=>k224 hu p19
   let p21:=fun hu=>k301 hu p5
   let p22:=fun hu=>k139 p2 hu
   let p23:=fun hu=>k129 a0 hu
   let p24:=fun hu=>k318 hu a5
   let p25:=nn (fun hu=>k63 p23 hu p24)
   let p26:=fun hu=>k162 hu p25
   let p27:=nn (fun hu=>k18 p22 p26 hu)
   let p28:=fun hu=>k189 hu p27
   let p29:=nn (fun hu=>k6 hu p21 p28)
   let p30:=nn (fun hu=>k430 p29 a0 hu p24)
   let p31:=fun hu=>k382 hu p17 p20 p30 a1 a5
   let p32:=nn (fun hu=>k386 a2 hu p31 p17 p30 a1 a5)
   let p33:=fun hu=>k170 hu a3
   let p34:=fun hu=>k293 hu p30
   let p35:=fun hu=>k352 hu p33 a4 p34
   let p36:=nn (fun hu=>k405 a0 p22 hu p24)
   let p37:=fun hu=>k209 hu p36
   let p38:=nn (fun hu=>k47 p35 p37 hu)
   k126 p32 p38
  have k511:c 13 = 2 → c 27 ≠ 0 → c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k510 hu p0 a1 a2 a3 a4
   let p2:=fun hu=>k488 hu a3 a4
   let p3:=nn (fun hu=>k2 p1 hu p2)
   let p4:=nn (fun hu=>k360 p3 hu a4)
   let p5:=fun hu=>k103 hu p4
   let p6:=nn (fun hu=>k429 p3 hu a4)
   let p7:=fun hu=>k155 hu p6
   let p8:=fun hu=>k509 hu a0 a1 a2 a3 a4
   let p9:=fun hu=>k31 hu a0
   let p10:=nn (fun hu=>k423 hu p5 p7 p8 p9 p0)
   let p11:=fun hu=>k508 hu a2 a3 a4
   let p12:=fun hu=>k299 hu a4
   let p13:=nn (fun hu=>k16 hu p11 p12)
   let p14:=fun hu=>k258 p13 hu
   let p15:=fun hu=>k466 hu a4
   let p16:=nn (fun hu=>k89 p14 hu p15)
   let p17:=fun hu=>k289 hu p16
   let p18:=nn (fun hu=>k75 hu p17 p0)
   k239 p10 p18
  have k512:c 36 ≠ 2 → c 0 = 1 → c 13 ≠ 2 → c 8 = 0 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k258 a3 hu
   let p1:=fun hu=>k466 hu a5
   let p2:=nn (fun hu=>k89 p0 hu p1)
   let p3:=fun hu=>k289 hu p2
   let p4:=nn (fun hu=>k75 hu p3 a0)
   let p5:=fun hu=>k239 hu p4
   let p6:=fun hu=>k172 hu p4
   let p7:=nn (fun hu=>k29 p6 hu a2)
   let p8:=fun hu=>k262 hu p7
   let p9:=fun hu=>k122 hu p7
   let p10:=nn (fun hu=>k360 a1 hu a5)
   let p11:=fun hu=>k103 hu p10
   let p12:=fun hu=>k310 hu p2
   let p13:=fun hu=>k158 a3 hu
   let p14:=fun hu=>k334 hu
   let p15:=fun hu=>k94 hu a5
   let p16:=nn (fun hu=>k35 p14 hu p15)
   let p17:=fun hu=>k153 p16 hu
   let p18:=nn (fun hu=>k82 p13 p17 hu)
   let p19:=fun hu=>k220 hu p18
   let p20:=nn (fun hu=>k42 hu p12 p19)
   let p21:=fun hu=>k132 p20 hu
   let p22:=fun hu=>k367 hu p19 p17
   let p23:=nn (fun hu=>k80 p21 p22 hu)
   let p24:=nn (fun hu=>k380 hu a4 p5 p8 p9 p11 p23 a0 a5)
   let p25:=fun hu=>k252 a1 hu
   let p26:=nn (fun hu=>k429 a1 hu a5)
   let p27:=fun hu=>k155 hu p26
   let p28:=fun hu=>k194 p7 hu
   let p29:=nn (fun hu=>k32 p27 p28 hu)
   let p30:=fun hu=>k266 p29 hu
   let p31:=nn (fun hu=>k38 hu p25 p30)
   k232 p24 p31
  have k513:c 0 = 1 → c 13 ≠ 2 → c 8 = 0 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k429 a0 hu a4)
   let p1:=fun hu=>k155 hu p0
   let p2:=fun hu=>k258 a2 hu
   let p3:=fun hu=>k466 hu a4
   let p4:=nn (fun hu=>k89 p2 hu p3)
   let p5:=fun hu=>k310 hu p4
   let p6:=fun hu=>k158 a2 hu
   let p7:=fun hu=>k334 hu
   let p8:=fun hu=>k94 hu a4
   let p9:=nn (fun hu=>k35 p7 hu p8)
   let p10:=fun hu=>k153 p9 hu
   let p11:=nn (fun hu=>k82 p6 p10 hu)
   let p12:=fun hu=>k220 hu p11
   let p13:=nn (fun hu=>k42 hu p5 p12)
   let p14:=fun hu=>k319 hu p13
   let p15:=nn (fun hu=>k512 hu a0 a1 a2 a3 a4)
   let p16:=fun hu=>k226 hu p15
   let p17:=nn (fun hu=>k27 p14 hu p16)
   let p18:=fun hu=>k105 hu p17
   let p19:=fun hu=>k367 hu p12 p10
   let p20:=nn (fun hu=>k442 p17 hu p19 p12)
   let p21:=nn (fun hu=>k465 p20 a3 hu p18 p19)
   let p22:=fun hu=>k277 hu p21
   let p23:=nn (fun hu=>k21 hu p18 p22)
   let p24:=fun hu=>k121 p23 hu
   let p25:=nn (fun hu=>k29 p24 hu a1)
   let p26:=fun hu=>k194 p25 hu
   let p27:=fun hu=>k232 p23 hu
   let p28:=fun hu=>k252 a0 hu
   let p29:=nn (fun hu=>k38 p27 p28 hu)
   let p30:=fun hu=>k266 hu p29
   k32 p1 p26 p30
  have k514:c 27 ≠ 0 → c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k170 hu a1
   let p1:=fun hu=>k508 hu a1 a2 a3
   let p2:=fun hu=>k299 hu a3
   let p3:=nn (fun hu=>k16 hu p1 p2)
   let p4:=fun hu=>k258 p3 hu
   let p5:=fun hu=>k466 hu a3
   let p6:=nn (fun hu=>k89 p4 hu p5)
   let p7:=fun hu=>k301 hu p6
   let p8:=fun hu=>k139 p3 hu
   let p9:=fun hu=>k511 hu a0 a1 a2 a3
   let p10:=fun hu=>k513 hu p9 p3 a2 a3
   let p11:=fun hu=>k488 hu a2 a3
   let p12:=nn (fun hu=>k2 hu p10 p11)
   let p13:=fun hu=>k129 p12 hu
   let p14:=fun hu=>k318 hu a3
   let p15:=nn (fun hu=>k63 p13 hu p14)
   let p16:=fun hu=>k162 hu p15
   let p17:=nn (fun hu=>k18 p8 p16 hu)
   let p18:=fun hu=>k189 hu p17
   let p19:=nn (fun hu=>k6 hu p7 p18)
   let p20:=nn (fun hu=>k430 p19 p12 hu p14)
   let p21:=fun hu=>k293 hu p20
   let p22:=fun hu=>k352 hu p0 a2 p21
   let p23:=fun hu=>k310 hu p6
   let p24:=fun hu=>k158 p3 hu
   let p25:=fun hu=>k334 hu
   let p26:=fun hu=>k94 hu a3
   let p27:=nn (fun hu=>k35 p25 hu p26)
   let p28:=fun hu=>k153 p27 hu
   let p29:=nn (fun hu=>k82 p24 p28 hu)
   let p30:=fun hu=>k220 hu p29
   let p31:=nn (fun hu=>k42 hu p23 p30)
   let p32:=fun hu=>k319 hu p31
   let p33:=nn (fun hu=>k510 p12 hu a0 a1 a2 a3)
   let p34:=fun hu=>k226 hu p33
   let p35:=nn (fun hu=>k27 p32 hu p34)
   let p36:=fun hu=>k105 hu p35
   let p37:=fun hu=>k303 p12 hu
   let p38:=fun hu=>k216 hu a1
   let p39:=nn (fun hu=>k71 p37 p38 hu)
   let p40:=fun hu=>k277 hu p39
   let p41:=nn (fun hu=>k21 hu p36 p40)
   let p42:=fun hu=>k184 p41 hu
   let p43:=nn (fun hu=>k24 p42 p0 hu)
   let p44:=fun hu=>k126 p43 hu
   let p45:=fun hu=>k251 p12 hu
   let p46:=fun hu=>k121 p41 hu
   let p47:=nn (fun hu=>k29 p46 hu p9)
   let p48:=fun hu=>k194 p47 hu
   let p49:=nn (fun hu=>k405 p12 p8 hu p14)
   let p50:=fun hu=>k74 p49 hu
   k381 p22 p44 p45 p48 p50 a3
  have k515:c 0 = 0 → c 44 ≠ 2 → c 3 ≠ 1 → c 9 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=nn (fun hu=>k63 p0 hu a4)
   let p2:=fun hu=>k162 hu p1
   let p3:=fun hu=>k430 hu a0 a1 a4
   let p4:=nn (fun hu=>k6 p3 a2 hu)
   let p5:=fun hu=>k189 p4 hu
   k18 a3 p2 p5
  have k516:c 38 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k508 hu a0 a1 a2
   let p1:=fun hu=>k299 hu a2
   let p2:=nn (fun hu=>k16 hu p0 p1)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k466 hu a2
   let p5:=nn (fun hu=>k89 p3 hu p4)
   let p6:=fun hu=>k301 hu p5
   let p7:=fun hu=>k289 hu p5
   let p8:=nn (fun hu=>k514 hu a0 a1 a2)
   let p9:=fun hu=>k254 hu p8
   let p10:=fun hu=>k99 hu a0
   let p11:=nn (fun hu=>k50 p9 p10 hu)
   let p12:=fun hu=>k293 p11 hu
   let p13:=fun hu=>k139 p2 hu
   let p14:=fun hu=>k318 hu a2
   let p15:=fun hu=>k515 hu p12 p6 p13 p14
   let p16:=fun hu=>k488 hu a1 a2
   let p17:=nn (fun hu=>k2 p15 hu p16)
   let p18:=nn (fun hu=>k513 p17 hu p2 a1 a2)
   let p19:=fun hu=>k174 p18 hu
   let p20:=nn (fun hu=>k75 hu p7 p19)
   let p21:=fun hu=>k239 hu p20
   let p22:=nn (fun hu=>k360 p17 hu a2)
   let p23:=fun hu=>k103 hu p22
   let p24:=nn (fun hu=>k429 p17 hu a2)
   let p25:=fun hu=>k155 hu p24
   let p26:=fun hu=>k31 hu p18
   let p27:=nn (fun hu=>k423 p21 p23 p25 hu p26 p19)
   let p28:=fun hu=>k198 hu p27
   let p29:=nn (fun hu=>k6 hu p6 p28)
   let p30:=fun hu=>k282 p29 hu
   let p31:=fun hu=>k203 p8 hu
   let p32:=fun hu=>k166 p27 hu
   let p33:=nn (fun hu=>k68 p31 hu p32)
   let p34:=fun hu=>k191 p33 hu
   k85 p30 p34 p12
  have k517:c 8 = 0 → c 0 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k258 a0 hu
   let p1:=fun hu=>k466 hu a3
   let p2:=nn (fun hu=>k89 p0 hu p1)
   let p3:=fun hu=>k289 hu p2
   let p4:=nn (fun hu=>k513 a1 hu a0 a2 a3)
   let p5:=fun hu=>k174 p4 hu
   let p6:=nn (fun hu=>k75 hu p3 p5)
   let p7:=fun hu=>k239 hu p6
   let p8:=nn (fun hu=>k360 a1 hu a3)
   let p9:=fun hu=>k103 hu p8
   let p10:=nn (fun hu=>k429 a1 hu a3)
   let p11:=fun hu=>k155 hu p10
   let p12:=fun hu=>k31 hu p4
   let p13:=nn (fun hu=>k423 p7 p9 p11 hu p12 p5)
   let p14:=fun hu=>k195 p4 hu
   let p15:=nn (fun hu=>k32 p11 hu p14)
   let p16:=fun hu=>k331 hu
   let p17:=fun hu=>k516 hu a2 a3
   let p18:=nn (fun hu=>k77 a2 p17 hu)
   let p19:=fun hu=>k313 hu p18
   let p20:=nn (fun hu=>k67 hu p16 p19)
   let p21:=fun hu=>k96 hu p20
   let p22:=nn (fun hu=>k406 p15 p8 hu p21 p12 p5)
   k166 p13 p22
  have k518:c 0 = 1 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k517 hu a0 a1 a2
   let p1:=fun hu=>k299 hu a2
   let p2:=nn (fun hu=>k16 p0 hu p1)
   let p3:=fun hu=>k140 p2 hu
   let p4:=fun hu=>k318 hu a2
   let p5:=nn (fun hu=>k425 a0 hu p3 p4)
   let p6:=fun hu=>k270 p5 hu
   let p7:=fun hu=>k259 p2 hu
   let p8:=fun hu=>k466 hu a2
   let p9:=nn (fun hu=>k89 hu p7 p8)
   let p10:=fun hu=>k300 hu p9
   let p11:=fun hu=>k73 p5 hu
   let p12:=fun hu=>k468 hu p3 p10 p11
   let p13:=nn (fun hu=>k85 p6 p12 hu)
   let p14:=fun hu=>k192 hu p13
   let p15:=fun hu=>k331 hu
   let p16:=fun hu=>k516 hu a1 a2
   let p17:=nn (fun hu=>k77 a1 p16 hu)
   let p18:=fun hu=>k313 hu p17
   let p19:=nn (fun hu=>k67 hu p15 p18)
   let p20:=fun hu=>k96 hu p19
   let p21:=fun hu=>k130 a0 hu
   let p22:=nn (fun hu=>k63 hu p21 p4)
   let p23:=fun hu=>k161 hu p22
   let p24:=nn (fun hu=>k18 p23 p3 hu)
   let p25:=fun hu=>k189 hu p24
   let p26:=nn (fun hu=>k6 p10 hu p25)
   let p27:=fun hu=>k197 p26 hu
   let p28:=fun hu=>k288 hu p9
   let p29:=fun hu=>k469 hu p20 p27 p14 p28
   let p30:=nn (fun hu=>k429 a0 hu a2)
   let p31:=fun hu=>k46 p30 hu
   let p32:=fun hu=>k325 hu
   let p33:=fun hu=>k281 hu a2
   let p34:=nn (fun hu=>k54 p32 hu p33)
   let p35:=fun hu=>k235 hu p34
   let p36:=nn (fun hu=>k471 p13 p20 p10 hu p28 p31 p35)
   let p37:=fun hu=>k174 p36 hu
   k414 a0 p14 p20 p29 p37 a2
  have k519:c 13 = 2 → c 36 ≠ 0 → c 10 ≠ 1 → c 34 ≠ 2 → c 11 ≠ 2 → c 38 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k123 hu a0
   let p1:=nn (fun hu=>k21 hu a2 p0)
   let p2:=fun hu=>k174 a0 hu
   let p3:=nn (fun hu=>k75 a1 hu p2)
   let p4:=fun hu=>k225 hu p3
   let p5:=nn (fun hu=>k336 p1 a4 p4 hu)
   let p6:=nn (fun hu=>k465 p5 a5 a3 a2 hu)
   let p7:=fun hu=>k104 p1 hu
   let p8:=nn (fun hu=>k27 p7 p4 hu)
   let p9:=fun hu=>k321 p8 hu
   k367 p6 p9 a6
  have k520:c 23 ≠ 1 → c 44 ≠ 2 → c 22 ≠ 1 → c 3 ≠ 0 → c 9 ≠ 1 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k50 hu a0 a5)
   let p1:=fun hu=>k148 hu p0
   let p2:=nn (fun hu=>k47 p1 a2 hu)
   let p3:=nn (fun hu=>k490 hu p1 a1 a3 a4 a0)
   k210 p2 p3
  have k521:c 13 = 0 → c 18 = 1 → c 13 ≠ 2 → c 3 ≠ 0 → c 36 ≠ 0 → c 9 ≠ 1 → c 27 ≠ 0 → c 23 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=fun hu=>k265 hu a1
   let p2:=nn (fun hu=>k32 p0 p1 hu)
   let p3:=fun hu=>k157 p2 hu
   let p4:=fun hu=>k471 hu a6 a3 a2 a4 p3 a8
   let p5:=fun hu=>k176 a1 hu
   let p6:=nn (fun hu=>k520 hu p4 p5 a3 a5 a7)
   let p7:=fun hu=>k292 p6 hu
   let p8:=nn (fun hu=>k85 hu p7 p4)
   let p9:=fun hu=>k190 hu p8
   let p10:=fun hu=>k478 a0 hu p3 a8
   let p11:=fun hu=>k335 hu a6 p10
   let p12:=fun hu=>k255 p6 hu
   let p13:=nn (fun hu=>k58 a6 p12 hu)
   let p14:=fun hu=>k205 p13 hu
   k68 p9 p11 p14
  have k522:c 44 ≠ 2 → c 13 = 1 → c 22 ≠ 1 → c 45 = 0 → c 9 ≠ 1 → c 27 ≠ 0 → c 23 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k300 hu a3
   let p1:=nn (fun hu=>k520 hu a0 a2 p0 a4 a6)
   let p2:=fun hu=>k255 p1 hu
   let p3:=nn (fun hu=>k58 a5 p2 hu)
   let p4:=fun hu=>k205 p3 hu
   let p5:=fun hu=>k288 hu a3
   let p6:=nn (fun hu=>k469 a1 a5 hu p4 p5)
   let p7:=fun hu=>k292 p1 hu
   let p8:=nn (fun hu=>k85 hu p7 a0)
   let p9:=fun hu=>k190 hu p8
   let p10:=nn (fun hu=>k68 p9 hu p4)
   k165 p6 p10
  have k523:c 18 = 1 → c 13 ≠ 2 → c 45 = 0 → c 9 ≠ 1 → c 27 ≠ 0 → c 23 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k300 hu a2
   let p1:=fun hu=>k288 hu a2
   let p2:=fun hu=>k521 hu a0 a1 p0 p1 a3 a4 a5 a6
   let p3:=nn (fun hu=>k29 p2 hu a1)
   let p4:=fun hu=>k176 a0 hu
   let p5:=nn (fun hu=>k522 hu p3 p4 a2 a3 a4 a5)
   let p6:=fun hu=>k284 hu p5
   let p7:=nn (fun hu=>k6 p0 hu p6)
   let p8:=fun hu=>k192 hu p5
   let p9:=nn (fun hu=>k469 p3 a4 hu p8 p1)
   k197 p7 p9
  have k524:c 45 = 0 → c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k300 hu a0
   let p1:=fun hu=>k518 hu a1 a2
   let p2:=fun hu=>k488 hu a1 a2
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k303 p3 hu
   let p5:=fun hu=>k516 hu a1 a2
   let p6:=nn (fun hu=>k77 a1 p5 hu)
   let p7:=fun hu=>k217 hu p6
   let p8:=nn (fun hu=>k71 p4 hu p7)
   let p9:=fun hu=>k276 hu p8
   let p10:=fun hu=>k251 p3 hu
   let p11:=fun hu=>k288 hu a0
   let p12:=fun hu=>k171 hu p6
   let p13:=fun hu=>k334 hu
   let p14:=fun hu=>k94 hu a2
   let p15:=nn (fun hu=>k35 p13 hu p14)
   let p16:=fun hu=>k153 p15 hu
   let p17:=fun hu=>k519 hu p11 p9 p7 p12 a1 p16
   let p18:=fun hu=>k258 hu a0
   let p19:=fun hu=>k299 hu a2
   let p20:=nn (fun hu=>k16 p18 hu p19)
   let p21:=fun hu=>k140 p20 hu
   let p22:=fun hu=>k331 hu
   let p23:=fun hu=>k313 hu p6
   let p24:=nn (fun hu=>k67 hu p22 p23)
   let p25:=fun hu=>k96 hu p24
   let p26:=fun hu=>k100 hu p6
   let p27:=fun hu=>k325 hu
   let p28:=fun hu=>k281 hu a2
   let p29:=nn (fun hu=>k54 p27 hu p28)
   let p30:=fun hu=>k235 hu p29
   let p31:=fun hu=>k523 hu p17 a0 p21 p25 p26 p30
   let p32:=nn (fun hu=>k38 p10 p31 hu)
   let p33:=fun hu=>k234 hu p32
   let p34:=nn (fun hu=>k21 hu p9 p33)
   let p35:=fun hu=>k121 p34 hu
   let p36:=nn (fun hu=>k29 p35 hu p17)
   let p37:=fun hu=>k184 p34 hu
   let p38:=nn (fun hu=>k24 p37 hu p12)
   let p39:=fun hu=>k125 p38 hu
   let p40:=nn (fun hu=>k522 hu p36 p39 a0 p21 p25 p26)
   let p41:=fun hu=>k284 hu p40
   let p42:=nn (fun hu=>k6 p0 hu p41)
   let p43:=fun hu=>k192 hu p40
   let p44:=nn (fun hu=>k469 p36 p25 hu p43 p11)
   k197 p42 p44
  have k525:c 38 ≠ 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k516 hu a0 a1
   let p1:=nn (fun hu=>k77 a0 p0 hu)
   let p2:=fun hu=>k217 hu p1
   let p3:=fun hu=>k518 hu a0 a1
   let p4:=fun hu=>k488 hu a0 a1
   let p5:=nn (fun hu=>k2 hu p3 p4)
   let p6:=fun hu=>k303 p5 hu
   let p7:=nn (fun hu=>k71 p6 hu p2)
   let p8:=fun hu=>k276 hu p7
   let p9:=fun hu=>k524 hu a0 a1
   let p10:=fun hu=>k466 hu a1
   let p11:=nn (fun hu=>k89 p9 hu p10)
   let p12:=fun hu=>k259 hu p11
   let p13:=fun hu=>k299 hu a1
   let p14:=nn (fun hu=>k16 hu p12 p13)
   let p15:=fun hu=>k158 p14 hu
   let p16:=fun hu=>k334 hu
   let p17:=fun hu=>k94 hu a1
   let p18:=nn (fun hu=>k35 p16 hu p17)
   let p19:=fun hu=>k153 p18 hu
   let p20:=nn (fun hu=>k82 p15 p19 hu)
   let p21:=fun hu=>k220 hu p20
   let p22:=fun hu=>k367 hu p21 p19
   let p23:=fun hu=>k465 hu a0 p2 p8 p22
   let p24:=fun hu=>k171 hu p1
   let p25:=fun hu=>k310 hu p11
   let p26:=nn (fun hu=>k42 hu p25 p21)
   let p27:=fun hu=>k319 hu p26
   k461 p23 p24 p27 p8 p22 p21
  have k526:c 44 = 2 → c 45 = 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k310 hu a1
   let p1:=fun hu=>k259 hu a1
   let p2:=fun hu=>k299 hu a2
   let p3:=nn (fun hu=>k16 hu p1 p2)
   let p4:=fun hu=>k158 p3 hu
   let p5:=fun hu=>k334 hu
   let p6:=fun hu=>k94 hu a2
   let p7:=nn (fun hu=>k35 p5 hu p6)
   let p8:=fun hu=>k153 p7 hu
   let p9:=nn (fun hu=>k82 p4 p8 hu)
   let p10:=fun hu=>k220 hu p9
   let p11:=nn (fun hu=>k42 hu p0 p10)
   let p12:=fun hu=>k132 p11 hu
   let p13:=fun hu=>k367 hu p10 p8
   let p14:=nn (fun hu=>k525 hu a2)
   let p15:=fun hu=>k293 hu a0
   let p16:=nn (fun hu=>k343 p14 hu p15)
   let p17:=fun hu=>k301 hu a1
   let p18:=fun hu=>k284 hu a0
   let p19:=nn (fun hu=>k6 hu p17 p18)
   let p20:=fun hu=>k196 p19 hu
   let p21:=fun hu=>k192 hu a0
   let p22:=nn (fun hu=>k379 p16 p20 hu p21)
   let p23:=fun hu=>k13 p22 hu
   let p24:=nn (fun hu=>k391 p16 p23 hu p21)
   let p25:=fun hu=>k319 hu p11
   let p26:=fun hu=>k249 p22 hu
   let p27:=nn (fun hu=>k55 p20 p26 hu)
   let p28:=fun hu=>k241 p27 hu
   let p29:=fun hu=>k382 p24 hu p25 a0 p28 a2
   k80 p12 p13 p29
  have k527:c 44 = 1 → c 22 ≠ 1 → c 35 ≠ 2 → c 23 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k271 hu a0
   let p1:=nn (fun hu=>k72 hu p0 a2)
   let p2:=fun hu=>k208 hu p1
   let p3:=fun hu=>k292 hu a0
   let p4:=nn (fun hu=>k50 a3 p3 hu)
   let p5:=fun hu=>k150 hu p4
   k47 p2 a1 p5
  have k528:c 44 = 0 → c 35 ≠ 2 → c 9 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k72 p0 hu a1)
   let p2:=fun hu=>k323 hu p1
   let p3:=fun hu=>k282 hu a0
   let p4:=nn (fun hu=>k6 p3 a3 hu)
   let p5:=fun hu=>k189 p4 hu
   k18 a2 p2 p5
  have k529:c 0 = 2 → c 10 ≠ 1 → c 44 ≠ 2 → c 9 ≠ 0 → c 3 ≠ 1 → c 38 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k287 a0 hu
   let p1:=fun hu=>k528 hu p0 a3 a4
   let p2:=nn (fun hu=>k85 p1 hu a2)
   let p3:=fun hu=>k98 hu a5
   let p4:=nn (fun hu=>k527 p2 hu p0 p3)
   let p5:=fun hu=>k176 hu p4
   let p6:=fun hu=>k253 a0 hu
   let p7:=nn (fun hu=>k38 hu p5 p6)
   let p8:=fun hu=>k232 hu p7
   let p9:=fun hu=>k169 hu a5
   let p10:=fun hu=>k125 hu p4
   let p11:=nn (fun hu=>k24 p9 p10 hu)
   let p12:=fun hu=>k186 hu p11
   k21 p8 a1 p12
  have k530:c 10 ≠ 1 → c 45 = 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k301 hu a1
   let p1:=fun hu=>k289 hu a1
   let p2:=nn (fun hu=>k525 hu a2)
   let p3:=fun hu=>k215 hu p2
   let p4:=fun hu=>k526 hu a1 a2
   let p5:=fun hu=>k259 hu a1
   let p6:=fun hu=>k299 hu a2
   let p7:=nn (fun hu=>k16 hu p5 p6)
   let p8:=fun hu=>k139 p7 hu
   let p9:=fun hu=>k318 hu a2
   let p10:=fun hu=>k515 hu p4 p0 p8 p9
   let p11:=fun hu=>k529 hu a0 p4 p8 p0 p2
   let p12:=nn (fun hu=>k2 p10 hu p11)
   let p13:=fun hu=>k304 p12 hu
   let p14:=nn (fun hu=>k71 p3 p13 hu)
   let p15:=fun hu=>k277 hu p14
   let p16:=nn (fun hu=>k21 hu a0 p15)
   let p17:=fun hu=>k121 p16 hu
   let p18:=nn (fun hu=>k429 p12 hu a2)
   let p19:=fun hu=>k155 hu p18
   let p20:=fun hu=>k232 p16 hu
   let p21:=fun hu=>k252 p12 hu
   let p22:=nn (fun hu=>k38 p20 p21 hu)
   let p23:=fun hu=>k266 hu p22
   let p24:=nn (fun hu=>k32 p19 hu p23)
   let p25:=fun hu=>k194 hu p24
   let p26:=nn (fun hu=>k29 p17 p25 hu)
   let p27:=fun hu=>k174 p26 hu
   let p28:=nn (fun hu=>k75 hu p1 p27)
   let p29:=fun hu=>k239 hu p28
   let p30:=nn (fun hu=>k360 p12 hu a2)
   let p31:=fun hu=>k103 hu p30
   let p32:=nn (fun hu=>k423 p29 p31 p19 hu p25 p27)
   let p33:=fun hu=>k198 hu p32
   let p34:=nn (fun hu=>k6 hu p0 p33)
   let p35:=fun hu=>k282 p34 hu
   let p36:=fun hu=>k243 hu p24
   let p37:=nn (fun hu=>k14 hu p36 p31)
   let p38:=fun hu=>k245 hu p37
   let p39:=fun hu=>k263 hu p26
   let p40:=nn (fun hu=>k11 p38 hu p39)
   let p41:=fun hu=>k212 p40 hu
   let p42:=fun hu=>k46 p18 hu
   let p43:=fun hu=>k325 hu
   let p44:=fun hu=>k281 hu a2
   let p45:=nn (fun hu=>k54 p43 hu p44)
   let p46:=fun hu=>k235 hu p45
   let p47:=nn (fun hu=>k476 p37 hu p42 p46)
   let p48:=fun hu=>k110 hu p47
   let p49:=nn (fun hu=>k66 hu p41 p48)
   let p50:=fun hu=>k267 p49 hu
   let p51:=fun hu=>k166 p32 hu
   let p52:=nn (fun hu=>k68 p50 hu p51)
   let p53:=fun hu=>k191 p52 hu
   k85 p35 p53 p4
  have k531:c 45 = 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k526 hu a0 a1
   let p1:=fun hu=>k301 hu a0
   let p2:=fun hu=>k259 hu a0
   let p3:=fun hu=>k299 hu a1
   let p4:=nn (fun hu=>k16 hu p2 p3)
   let p5:=fun hu=>k139 p4 hu
   let p6:=fun hu=>k318 hu a1
   let p7:=fun hu=>k515 hu p0 p1 p5 p6
   let p8:=nn (fun hu=>k525 hu a1)
   let p9:=fun hu=>k215 hu p8
   let p10:=nn (fun hu=>k530 hu a0 a1)
   let p11:=fun hu=>k276 p10 hu
   let p12:=nn (fun hu=>k71 p9 p11 hu)
   let p13:=fun hu=>k305 hu p12
   let p14:=nn (fun hu=>k2 p7 hu p13)
   let p15:=fun hu=>k289 hu a0
   let p16:=fun hu=>k310 hu a0
   let p17:=fun hu=>k158 p4 hu
   let p18:=fun hu=>k334 hu
   let p19:=fun hu=>k94 hu a1
   let p20:=nn (fun hu=>k35 p18 hu p19)
   let p21:=fun hu=>k153 p20 hu
   let p22:=nn (fun hu=>k82 p17 p21 hu)
   let p23:=fun hu=>k220 hu p22
   let p24:=nn (fun hu=>k42 hu p16 p23)
   let p25:=fun hu=>k319 hu p24
   let p26:=fun hu=>k105 p10 hu
   let p27:=nn (fun hu=>k27 p25 p26 hu)
   let p28:=fun hu=>k226 p27 hu
   let p29:=nn (fun hu=>k75 hu p15 p28)
   let p30:=fun hu=>k239 hu p29
   let p31:=nn (fun hu=>k360 p14 hu a1)
   let p32:=fun hu=>k103 hu p31
   let p33:=nn (fun hu=>k429 p14 hu a1)
   let p34:=fun hu=>k155 hu p33
   let p35:=fun hu=>k122 p10 hu
   let p36:=nn (fun hu=>k423 p30 p32 p34 hu p35 p28)
   let p37:=fun hu=>k166 p36 hu
   let p38:=nn (fun hu=>k414 p14 p37 hu p35 p28 a1)
   let p39:=fun hu=>k203 p38 hu
   let p40:=nn (fun hu=>k68 p39 hu p37)
   let p41:=fun hu=>k198 hu p36
   let p42:=nn (fun hu=>k6 hu p1 p41)
   let p43:=fun hu=>k282 p42 hu
   let p44:=nn (fun hu=>k85 p43 hu p0)
   k191 p40 p44
  have k532:c 18 = 2 → c 13 ≠ 1 → c 18 ≠ 0 → c 21 ≠ 0 → c 26 ≠ 2 → c 33 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k266 hu a0
   let p1:=fun hu=>k492 hu a4 a5 p0 a3
   let p2:=fun hu=>k493 hu a4 a5 p0 a3 a6
   k29 p1 a1 p2
  have k533:c 10 ≠ 2 → c 13 ≠ 1 → c 18 ≠ 0 → c 21 ≠ 0 → c 26 ≠ 2 → c 33 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k499 hu a4 a2 a3 a5 a1 a0
   let p1:=nn (fun hu=>k29 p0 a1 hu)
   let p2:=fun hu=>k195 p1 hu
   k493 p1 a4 a5 p2 a3 a6
  have k534:c 10 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k525 hu a1)
   let p1:=fun hu=>k145 hu p0
   let p2:=fun hu=>k328 hu
   let p3:=fun hu=>k312 hu p0
   let p4:=fun hu=>k331 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k315 hu p5
   let p7:=nn (fun hu=>k41 p2 hu p6)
   let p8:=fun hu=>k107 hu p7
   let p9:=nn (fun hu=>k36 p1 p8 hu)
   let p10:=fun hu=>k117 p9 hu
   let p11:=fun hu=>k531 hu a1
   let p12:=fun hu=>k466 hu a1
   let p13:=nn (fun hu=>k89 hu p11 p12)
   let p14:=fun hu=>k309 hu p13
   let p15:=fun hu=>k494 hu p10 p14 p8
   let p16:=fun hu=>k106 a0 hu
   let p17:=nn (fun hu=>k27 hu p15 p16)
   let p18:=fun hu=>k169 hu p0
   let p19:=fun hu=>k186 a0 hu
   let p20:=nn (fun hu=>k24 p18 hu p19)
   let p21:=fun hu=>k307 p20 hu
   let p22:=nn (fun hu=>k59 hu p21 p10)
   k178 p17 p22
  have k535:c 44 = 1 → c 0 ≠ 2 → c 44 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k534 hu a3
   let p1:=nn (fun hu=>k525 hu a3)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k328 hu
   let p4:=fun hu=>k312 hu p1
   let p5:=fun hu=>k331 hu
   let p6:=nn (fun hu=>k67 p4 p5 hu)
   let p7:=fun hu=>k315 hu p6
   let p8:=nn (fun hu=>k41 p3 hu p7)
   let p9:=fun hu=>k107 hu p8
   let p10:=nn (fun hu=>k36 p2 p9 hu)
   let p11:=fun hu=>k117 p10 hu
   let p12:=fun hu=>k531 hu a3
   let p13:=fun hu=>k466 hu a3
   let p14:=nn (fun hu=>k89 hu p12 p13)
   let p15:=fun hu=>k309 hu p14
   let p16:=fun hu=>k494 hu p11 p15 p9
   let p17:=fun hu=>k288 hu p14
   let p18:=fun hu=>k497 hu p16 p0 p17
   let p19:=fun hu=>k300 hu p14
   let p20:=fun hu=>k258 hu p14
   let p21:=fun hu=>k299 hu a3
   let p22:=nn (fun hu=>k16 p20 hu p21)
   let p23:=fun hu=>k140 p22 hu
   let p24:=fun hu=>k292 hu a0
   let p25:=fun hu=>k498 hu a2 p19 p23 p24
   let p26:=fun hu=>k318 hu a3
   let p27:=fun hu=>k425 hu p25 p23 p26
   let p28:=nn (fun hu=>k2 hu p27 a1)
   let p29:=fun hu=>k251 p28 hu
   let p30:=fun hu=>k111 p28 hu
   let p31:=fun hu=>k283 hu a0
   let p32:=nn (fun hu=>k6 p19 p31 hu)
   let p33:=fun hu=>k198 p32 hu
   let p34:=fun hu=>k191 hu a0
   k533 p0 p18 p29 p30 p33 p34 p17
  have k536:c 33 = 1 → c 0 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k525 hu a2)
   let p1:=fun hu=>k145 hu p0
   let p2:=fun hu=>k328 hu
   let p3:=fun hu=>k312 hu p0
   let p4:=fun hu=>k331 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k315 hu p5
   let p7:=nn (fun hu=>k41 p2 hu p6)
   let p8:=fun hu=>k107 hu p7
   let p9:=nn (fun hu=>k36 p1 p8 hu)
   let p10:=fun hu=>k117 p9 hu
   let p11:=fun hu=>k531 hu a2
   let p12:=fun hu=>k466 hu a2
   let p13:=nn (fun hu=>k89 hu p11 p12)
   let p14:=fun hu=>k309 hu p13
   let p15:=fun hu=>k494 hu p10 p14 p8
   let p16:=fun hu=>k534 hu a2
   let p17:=fun hu=>k288 hu p13
   let p18:=fun hu=>k497 hu p15 p16 p17
   let p19:=fun hu=>k111 a1 hu
   let p20:=fun hu=>k204 hu a0
   let p21:=fun hu=>k97 hu p5
   let p22:=nn (fun hu=>k58 hu p20 p21)
   let p23:=fun hu=>k502 hu p19 p22 p17
   let p24:=nn (fun hu=>k29 hu p18 p23)
   let p25:=fun hu=>k193 p24 hu
   let p26:=fun hu=>k251 a1 hu
   let p27:=fun hu=>k438 hu p25 p16 p18
   let p28:=nn (fun hu=>k38 p26 p27 hu)
   let p29:=fun hu=>k266 hu p28
   let p30:=nn (fun hu=>k32 p25 hu p29)
   let p31:=fun hu=>k327 hu
   let p32:=fun hu=>k268 hu a0
   let p33:=fun hu=>k135 hu p22
   let p34:=fun hu=>k326 hu
   let p35:=nn (fun hu=>k9 p33 p34 hu)
   let p36:=fun hu=>k138 p35 hu
   let p37:=nn (fun hu=>k66 hu p32 p36)
   let p38:=fun hu=>k108 p37 hu
   let p39:=fun hu=>k426 hu p36
   let p40:=nn (fun hu=>k81 p38 p39 hu)
   let p41:=fun hu=>k152 hu p40
   let p42:=nn (fun hu=>k5 p31 hu p41)
   let p43:=fun hu=>k127 p42 hu
   let p44:=fun hu=>k120 hu p40
   k444 p30 p19 p43 p44
  have k537:c 0 ≠ 2 → c 44 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k534 hu a2
   let p1:=nn (fun hu=>k525 hu a2)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k328 hu
   let p4:=fun hu=>k312 hu p1
   let p5:=fun hu=>k331 hu
   let p6:=nn (fun hu=>k67 p4 p5 hu)
   let p7:=fun hu=>k315 hu p6
   let p8:=nn (fun hu=>k41 p3 hu p7)
   let p9:=fun hu=>k107 hu p8
   let p10:=nn (fun hu=>k36 p2 p9 hu)
   let p11:=fun hu=>k117 p10 hu
   let p12:=fun hu=>k531 hu a2
   let p13:=fun hu=>k466 hu a2
   let p14:=nn (fun hu=>k89 hu p12 p13)
   let p15:=fun hu=>k309 hu p14
   let p16:=fun hu=>k494 hu p11 p15 p9
   let p17:=fun hu=>k288 hu p14
   let p18:=fun hu=>k497 hu p16 p0 p17
   let p19:=fun hu=>k535 hu a0 a1 a2
   let p20:=nn (fun hu=>k85 hu p19 a1)
   let p21:=fun hu=>k270 hu p20
   let p22:=fun hu=>k258 hu p14
   let p23:=fun hu=>k299 hu a2
   let p24:=nn (fun hu=>k16 p22 hu p23)
   let p25:=fun hu=>k140 p24 hu
   let p26:=fun hu=>k318 hu a2
   let p27:=fun hu=>k425 hu p21 p25 p26
   let p28:=nn (fun hu=>k2 hu p27 a0)
   let p29:=fun hu=>k251 p28 hu
   let p30:=fun hu=>k111 p28 hu
   let p31:=fun hu=>k190 hu p20
   let p32:=fun hu=>k536 hu p28 a2
   let p33:=nn (fun hu=>k68 p31 p32 hu)
   let p34:=fun hu=>k166 hu p33
   k533 p0 p18 p29 p30 p34 p32 p17
  have k538:c 44 ≠ 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k525 hu a1)
   let p1:=fun hu=>k215 hu p0
   let p2:=nn (fun hu=>k537 hu a0 a1)
   let p3:=fun hu=>k305 p2 hu
   let p4:=nn (fun hu=>k71 p1 hu p3)
   let p5:=fun hu=>k276 hu p4
   let p6:=fun hu=>k534 hu a1
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k121 p7 hu
   let p9:=fun hu=>k145 hu p0
   let p10:=fun hu=>k328 hu
   let p11:=fun hu=>k312 hu p0
   let p12:=fun hu=>k331 hu
   let p13:=nn (fun hu=>k67 p11 p12 hu)
   let p14:=fun hu=>k315 hu p13
   let p15:=nn (fun hu=>k41 p10 hu p14)
   let p16:=fun hu=>k107 hu p15
   let p17:=nn (fun hu=>k36 p9 p16 hu)
   let p18:=fun hu=>k117 p17 hu
   let p19:=fun hu=>k531 hu a1
   let p20:=fun hu=>k466 hu a1
   let p21:=nn (fun hu=>k89 hu p19 p20)
   let p22:=fun hu=>k309 hu p21
   let p23:=fun hu=>k494 hu p18 p22 p16
   let p24:=fun hu=>k288 hu p21
   let p25:=fun hu=>k497 hu p23 p6 p24
   let p26:=nn (fun hu=>k29 p8 p25 hu)
   let p27:=fun hu=>k232 p7 hu
   let p28:=fun hu=>k253 p2 hu
   let p29:=nn (fun hu=>k38 p27 hu p28)
   let p30:=fun hu=>k176 p29 hu
   let p31:=fun hu=>k113 p2 hu
   let p32:=fun hu=>k287 p2 hu
   let p33:=nn (fun hu=>k377 p7 p30 hu p25 p31 p32)
   let p34:=fun hu=>k155 p33 hu
   let p35:=fun hu=>k502 p26 p34 hu p24
   let p36:=fun hu=>k97 hu p13
   let p37:=nn (fun hu=>k58 p35 hu p36)
   let p38:=fun hu=>k204 p37 hu
   let p39:=fun hu=>k195 p26 hu
   let p40:=nn (fun hu=>k493 p26 hu p38 p39 p34 p24)
   let p41:=fun hu=>k258 hu p21
   let p42:=fun hu=>k299 hu a1
   let p43:=nn (fun hu=>k16 p41 hu p42)
   let p44:=fun hu=>k140 p43 hu
   let p45:=fun hu=>k300 hu p21
   let p46:=fun hu=>k468 hu p44 p45 p32
   let p47:=nn (fun hu=>k85 hu p46 a0)
   let p48:=fun hu=>k190 hu p47
   let p49:=nn (fun hu=>k68 p48 p38 hu)
   k166 p40 p49
  have k539:c 21 ≠ 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k525 hu a1)
   let p1:=fun hu=>k215 hu p0
   let p2:=nn (fun hu=>k538 hu a1)
   let p3:=fun hu=>k293 hu p2
   let p4:=nn (fun hu=>k364 p0 hu p3)
   let p5:=fun hu=>k117 p4 hu
   let p6:=fun hu=>k531 hu a1
   let p7:=fun hu=>k466 hu a1
   let p8:=nn (fun hu=>k89 hu p6 p7)
   let p9:=fun hu=>k309 hu p8
   let p10:=fun hu=>k37 hu p4
   let p11:=fun hu=>k494 hu p5 p9 p10
   let p12:=fun hu=>k534 hu a1
   let p13:=fun hu=>k288 hu p8
   let p14:=fun hu=>k497 hu p11 p12 p13
   let p15:=nn (fun hu=>k343 p0 hu p3)
   let p16:=fun hu=>k502 hu a0 p15 p13
   let p17:=nn (fun hu=>k29 hu p14 p16)
   let p18:=fun hu=>k121 hu p17
   let p19:=nn (fun hu=>k21 p18 hu p12)
   let p20:=fun hu=>k276 p19 hu
   let p21:=fun hu=>k203 p15 hu
   let p22:=fun hu=>k192 hu p2
   let p23:=nn (fun hu=>k68 p21 hu p22)
   let p24:=fun hu=>k536 p23 hu a1
   let p25:=fun hu=>k429 hu a0 a1
   let p26:=nn (fun hu=>k2 p24 p25 hu)
   let p27:=fun hu=>k305 p26 hu
   k71 p1 p20 p27
  have k540:c 46 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k539 hu a0)
   let p1:=fun hu=>k111 hu p0
   let p2:=nn (fun hu=>k525 hu a0)
   let p3:=fun hu=>k215 hu p2
   let p4:=fun hu=>k98 hu p2
   let p5:=nn (fun hu=>k538 hu a0)
   let p6:=fun hu=>k293 hu p5
   let p7:=nn (fun hu=>k50 p4 hu p6)
   let p8:=fun hu=>k149 hu p7
   let p9:=fun hu=>k155 hu p0
   let p10:=nn (fun hu=>k364 p2 hu p6)
   let p11:=fun hu=>k117 p10 hu
   let p12:=fun hu=>k531 hu a0
   let p13:=fun hu=>k466 hu a0
   let p14:=nn (fun hu=>k89 hu p12 p13)
   let p15:=fun hu=>k309 hu p14
   let p16:=fun hu=>k37 hu p10
   let p17:=fun hu=>k494 hu p11 p15 p16
   let p18:=fun hu=>k534 hu a0
   let p19:=fun hu=>k288 hu p14
   let p20:=fun hu=>k497 hu p17 p18 p19
   let p21:=fun hu=>k46 p0 hu
   let p22:=fun hu=>k272 hu p5
   let p23:=fun hu=>k377 hu p8 p9 p20 p21 p22
   let p24:=nn (fun hu=>k21 p23 hu p18)
   let p25:=fun hu=>k276 p24 hu
   let p26:=nn (fun hu=>k71 p3 p25 hu)
   let p27:=fun hu=>k305 hu p26
   let p28:=nn (fun hu=>k2 p1 hu p27)
   let p29:=fun hu=>k169 hu p2
   let p30:=fun hu=>k185 p24 hu
   let p31:=nn (fun hu=>k24 p29 p30 hu)
   let p32:=fun hu=>k126 p31 hu
   let p33:=nn (fun hu=>k47 hu p8 p32)
   let p34:=fun hu=>k208 p33 hu
   let p35:=fun hu=>k258 hu p14
   let p36:=fun hu=>k299 hu a0
   let p37:=nn (fun hu=>k16 p35 hu p36)
   let p38:=fun hu=>k140 p37 hu
   let p39:=fun hu=>k318 hu a0
   k425 p28 p34 p38 p39
  have k541:c 5 = 2 → c 30 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k296 a0 hu
   let p1:=nn (fun hu=>k63 hu a1 p0)
   let p2:=fun hu=>k316 p1 hu
   let p3:=fun hu=>k325 hu
   let p4:=fun hu=>k236 a0 hu
   let p5:=nn (fun hu=>k54 p3 hu p4)
   let p6:=fun hu=>k280 p5 hu
   let p7:=fun hu=>k540 hu
   k92 p2 p6 p7
  have k542:c 31 ≠ 2 → c 6 ≠ 0 → c 29 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k426 hu a0
   let p1:=fun hu=>k327 hu
   let p2:=fun hu=>k127 hu a2
   let p3:=nn (fun hu=>k5 p1 p2 hu)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k81 hu p0 p4)
   let p6:=fun hu=>k118 hu p5
   let p7:=fun hu=>k453 hu p6 a0
   let p8:=nn (fun hu=>k11 a1 p7 hu)
   let p9:=fun hu=>k102 hu a2
   let p10:=nn (fun hu=>k14 p6 p9 hu)
   k247 p8 p10
  have k543:c 26 = 0 → c 38 ≠ 2 → c 30 = 0 → c 27 ≠ 0 → c 33 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k316 a2 hu
   let p1:=fun hu=>k540 hu
   let p2:=nn (fun hu=>k92 p0 hu p1)
   let p3:=fun hu=>k298 hu p2
   let p4:=fun hu=>k161 hu a2
   let p5:=fun hu=>k196 hu a0
   let p6:=fun hu=>k164 a0 hu
   let p7:=nn (fun hu=>k68 p6 hu a4)
   let p8:=fun hu=>k204 hu p7
   let p9:=nn (fun hu=>k58 a3 p8 hu)
   let p10:=fun hu=>k256 hu p9
   let p11:=fun hu=>k343 hu a3 p10
   let p12:=nn (fun hu=>k77 p11 hu a1)
   let p13:=fun hu=>k99 hu p12
   let p14:=nn (fun hu=>k495 p7 hu a3 p13)
   let p15:=fun hu=>k284 hu p14
   let p16:=nn (fun hu=>k6 p5 hu p15)
   let p17:=fun hu=>k188 p16 hu
   let p18:=nn (fun hu=>k18 p4 p17 hu)
   let p19:=fun hu=>k141 hu p18
   let p20:=nn (fun hu=>k16 hu p3 p19)
   let p21:=fun hu=>k158 p20 hu
   let p22:=fun hu=>k334 hu
   let p23:=fun hu=>k93 hu p2
   let p24:=nn (fun hu=>k35 p22 p23 hu)
   let p25:=fun hu=>k154 p24 hu
   let p26:=nn (fun hu=>k82 p21 hu p25)
   let p27:=fun hu=>k219 hu p26
   let p28:=fun hu=>k258 p20 hu
   let p29:=fun hu=>k301 p16 hu
   let p30:=nn (fun hu=>k89 p28 p29 hu)
   let p31:=fun hu=>k311 hu p30
   let p32:=nn (fun hu=>k42 hu p27 p31)
   let p33:=fun hu=>k132 p32 hu
   let p34:=fun hu=>k332 hu
   let p35:=fun hu=>k227 hu p26
   let p36:=nn (fun hu=>k4 p34 p35 hu)
   let p37:=fun hu=>k168 p36 hu
   let p38:=nn (fun hu=>k80 p33 hu p37)
   let p39:=fun hu=>k143 hu p38
   let p40:=fun hu=>k319 hu p32
   let p41:=nn (fun hu=>k27 p40 a5 hu)
   let p42:=fun hu=>k180 p41 hu
   let p43:=nn (fun hu=>k59 hu p39 p42)
   let p44:=fun hu=>k115 hu p43
   let p45:=fun hu=>k146 hu p12
   let p46:=fun hu=>k329 hu
   let p47:=fun hu=>k200 p38 hu
   let p48:=nn (fun hu=>k84 p46 p47 hu)
   let p49:=fun hu=>k207 hu p48
   k36 p44 p45 p49
  have k544:c 8 = 0 → c 17 ≠ 1 → c 45 ≠ 1 → c 42 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k158 a0 hu
   let p1:=nn (fun hu=>k82 p0 hu a3)
   let p2:=fun hu=>k219 hu p1
   let p3:=fun hu=>k258 a0 hu
   let p4:=nn (fun hu=>k89 p3 a2 hu)
   let p5:=fun hu=>k311 hu p4
   let p6:=nn (fun hu=>k42 hu p2 p5)
   let p7:=fun hu=>k132 p6 hu
   let p8:=fun hu=>k332 hu
   let p9:=fun hu=>k227 hu p1
   let p10:=nn (fun hu=>k4 p8 p9 hu)
   let p11:=fun hu=>k168 p10 hu
   let p12:=nn (fun hu=>k80 p7 hu p11)
   let p13:=fun hu=>k143 hu p12
   let p14:=fun hu=>k319 hu p6
   let p15:=nn (fun hu=>k27 p14 a4 hu)
   let p16:=fun hu=>k180 p15 hu
   let p17:=nn (fun hu=>k59 hu p13 p16)
   let p18:=fun hu=>k115 hu p17
   let p19:=fun hu=>k329 hu
   let p20:=fun hu=>k200 p12 hu
   let p21:=nn (fun hu=>k84 p19 p20 hu)
   let p22:=fun hu=>k207 hu p21
   k36 p18 a1 p22
  have k545:c 8 = 2 → c 45 ≠ 1 → c 3 ≠ 2 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k260 a0 hu
   let p1:=nn (fun hu=>k89 hu a1 p0)
   let p2:=fun hu=>k300 hu p1
   let p3:=fun hu=>k141 a0 hu
   let p4:=nn (fun hu=>k18 a3 hu p3)
   let p5:=fun hu=>k188 hu p4
   k6 p2 p5 a2
  have k546:c 38 ≠ 2 → c 30 = 0 → c 26 ≠ 1 → c 27 ≠ 0 → c 33 ≠ 2 → c 12 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k316 a1 hu
   let p1:=fun hu=>k540 hu
   let p2:=nn (fun hu=>k92 p0 hu p1)
   let p3:=fun hu=>k298 hu p2
   let p4:=fun hu=>k543 hu a0 a1 a3 a4 a5
   let p5:=nn (fun hu=>k55 p4 a2 hu)
   let p6:=fun hu=>k241 p5 hu
   let p7:=nn (fun hu=>k75 a6 hu p6)
   let p8:=fun hu=>k289 p7 hu
   let p9:=fun hu=>k198 hu p5
   let p10:=fun hu=>k161 hu a1
   let p11:=fun hu=>k545 hu p8 p9 p10
   let p12:=nn (fun hu=>k16 hu p3 p11)
   let p13:=fun hu=>k334 hu
   let p14:=fun hu=>k93 hu p2
   let p15:=nn (fun hu=>k35 p13 p14 hu)
   let p16:=fun hu=>k154 p15 hu
   let p17:=nn (fun hu=>k544 p12 hu p8 p16 a5)
   let p18:=fun hu=>k146 p17 hu
   let p19:=nn (fun hu=>k77 hu p18 a0)
   let p20:=fun hu=>k312 hu p19
   let p21:=fun hu=>k331 hu
   let p22:=fun hu=>k328 hu
   let p23:=fun hu=>k107 p17 hu
   let p24:=nn (fun hu=>k41 p22 p23 hu)
   let p25:=fun hu=>k315 p24 hu
   k67 p20 p21 p25
  have k547:c 8 = 0 → c 45 ≠ 1 → c 28 ≠ 0 → c 42 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k158 a0 hu
   let p1:=nn (fun hu=>k82 p0 hu a3)
   let p2:=fun hu=>k219 hu p1
   let p3:=fun hu=>k258 a0 hu
   let p4:=nn (fun hu=>k89 p3 a1 hu)
   let p5:=fun hu=>k311 hu p4
   let p6:=nn (fun hu=>k42 hu p2 p5)
   let p7:=fun hu=>k319 hu p6
   let p8:=nn (fun hu=>k544 a0 hu a1 a3 a4)
   let p9:=fun hu=>k116 p8 hu
   let p10:=nn (fun hu=>k59 a2 p9 hu)
   let p11:=fun hu=>k180 hu p10
   k27 p7 a4 p11
  have k548:c 3 = 2 → c 22 ≠ 0 → c 9 ≠ 0 → c 26 ≠ 1 → c 27 ≠ 0 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k55 hu a3 p0)
   let p2:=fun hu=>k164 p1 hu
   let p3:=nn (fun hu=>k68 p2 hu a5)
   let p4:=fun hu=>k284 a0 hu
   let p5:=nn (fun hu=>k495 p3 p4 a4 hu)
   let p6:=fun hu=>k149 hu p5
   let p7:=nn (fun hu=>k47 a1 p6 hu)
   let p8:=fun hu=>k191 p3 hu
   let p9:=nn (fun hu=>k85 hu p8 p4)
   let p10:=fun hu=>k8 hu a0
   let p11:=nn (fun hu=>k528 p9 hu a2 p10)
   k210 p7 p11
  have k549:c 45 ≠ 1 → c 3 ≠ 2 → c 28 ≠ 0 → c 42 ≠ 2 → c 8 ≠ 1 → c 9 ≠ 0 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k547 hu a0 a2 a3 a6
   let p1:=fun hu=>k545 hu a0 a1 a5
   k16 p0 a4 p1
  have k550:c 30 = 0 → c 26 ≠ 1 → c 27 ≠ 0 → c 33 ≠ 2 → c 11 ≠ 1 → c 12 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k546 hu a0 a1 a2 a3 a5 a6)
   let p1:=fun hu=>k78 hu p0
   let p2:=fun hu=>k100 hu p0
   let p3:=fun hu=>k352 hu a4 p1 p2
   let p4:=fun hu=>k161 hu a0
   let p5:=fun hu=>k548 hu p3 p4 a1 a2 a3
   let p6:=fun hu=>k171 hu p0
   let p7:=nn (fun hu=>k24 hu a4 p6)
   let p8:=fun hu=>k306 p7 hu
   let p9:=fun hu=>k334 hu
   let p10:=fun hu=>k316 a0 hu
   let p11:=fun hu=>k540 hu
   let p12:=nn (fun hu=>k92 p10 hu p11)
   let p13:=fun hu=>k93 hu p12
   let p14:=nn (fun hu=>k35 p9 p13 hu)
   let p15:=fun hu=>k154 p14 hu
   let p16:=fun hu=>k298 hu p12
   let p17:=nn (fun hu=>k549 hu p5 p8 p15 p16 p4 a5)
   let p18:=fun hu=>k301 hu p17
   let p19:=nn (fun hu=>k6 hu p18 p5)
   let p20:=fun hu=>k196 p19 hu
   let p21:=fun hu=>k289 hu p17
   let p22:=nn (fun hu=>k75 a6 p21 hu)
   let p23:=fun hu=>k241 hu p22
   k55 p20 a1 p23
  have k551:c 45 = 1 → c 26 ≠ 1 → c 27 ≠ 0 → c 33 ≠ 2 → c 11 ≠ 1 → c 35 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k75 a6 p0 hu)
   let p2:=fun hu=>k241 hu p1
   let p3:=nn (fun hu=>k55 hu a1 p2)
   let p4:=fun hu=>k164 p3 hu
   let p5:=nn (fun hu=>k68 p4 hu a3)
   let p6:=fun hu=>k196 hu p3
   let p7:=fun hu=>k301 hu a0
   let p8:=nn (fun hu=>k6 p6 p7 hu)
   let p9:=fun hu=>k284 p8 hu
   let p10:=nn (fun hu=>k495 p5 p9 a2 hu)
   let p11:=fun hu=>k52 p10 hu
   let p12:=fun hu=>k343 hu a2 p11
   let p13:=fun hu=>k352 hu a4 p12 p11
   let p14:=fun hu=>k149 hu p10
   let p15:=nn (fun hu=>k47 p13 p14 hu)
   let p16:=fun hu=>k191 p5 hu
   let p17:=nn (fun hu=>k85 hu p16 p9)
   let p18:=fun hu=>k270 hu p17
   let p19:=nn (fun hu=>k72 p18 a5 hu)
   k210 p15 p19
  have k552:c 3 = 2 → c 26 ≠ 1 → c 27 ≠ 0 → c 33 ≠ 2 → c 11 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k198 a0 hu
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k164 p1 hu
   let p3:=nn (fun hu=>k68 p2 hu a3)
   let p4:=fun hu=>k284 a0 hu
   let p5:=nn (fun hu=>k495 p3 p4 a2 hu)
   let p6:=fun hu=>k52 p5 hu
   let p7:=fun hu=>k343 hu a2 p6
   let p8:=fun hu=>k352 hu a4 p7 p6
   let p9:=fun hu=>k149 hu p5
   let p10:=nn (fun hu=>k47 p8 p9 hu)
   let p11:=fun hu=>k191 p3 hu
   let p12:=nn (fun hu=>k85 hu p11 p4)
   let p13:=fun hu=>k270 hu p12
   let p14:=nn (fun hu=>k72 p13 a5 hu)
   k210 p10 p14
  have k553:c 26 = 0 → c 22 ≠ 0 → c 3 ≠ 2 → c 9 ≠ 2 → c 27 ≠ 0 → c 33 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a2)
   let p2:=fun hu=>k188 p1 hu
   let p3:=nn (fun hu=>k18 hu p2 a3)
   let p4:=fun hu=>k322 p3 hu
   let p5:=nn (fun hu=>k72 p4 a6 hu)
   let p6:=fun hu=>k210 hu p5
   let p7:=nn (fun hu=>k47 a1 hu p6)
   let p8:=fun hu=>k164 a0 hu
   let p9:=nn (fun hu=>k68 p8 hu a5)
   let p10:=fun hu=>k272 p5 hu
   let p11:=nn (fun hu=>k495 p9 p10 a4 hu)
   k149 p7 p11
  have k554:c 44 ≠ 2 → c 33 = 1 → c 22 ≠ 0 → c 27 ≠ 0 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k495 a1 a0 a3 hu)
   let p1:=fun hu=>k149 hu p0
   let p2:=nn (fun hu=>k47 a2 p1 hu)
   let p3:=fun hu=>k191 a1 hu
   let p4:=nn (fun hu=>k85 hu p3 a0)
   let p5:=fun hu=>k270 hu p4
   let p6:=nn (fun hu=>k72 p5 a4 hu)
   k210 p2 p6
  have k555:c 44 = 2 → c 3 ≠ 2 → c 45 ≠ 1 → c 9 ≠ 2 → c 27 ≠ 0 → c 11 ≠ 1 → c 12 ≠ 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k72 hu a7 p0)
   let p2:=fun hu=>k322 hu p1
   let p3:=nn (fun hu=>k18 p2 hu a3)
   let p4:=fun hu=>k140 hu p3
   let p5:=fun hu=>k545 hu a2 a1 p2
   let p6:=nn (fun hu=>k16 hu p4 p5)
   let p7:=fun hu=>k334 hu
   let p8:=fun hu=>k297 p6 hu
   let p9:=fun hu=>k293 hu a0
   let p10:=fun hu=>k343 hu a4 p9
   let p11:=fun hu=>k525 p10 hu
   let p12:=nn (fun hu=>k92 p8 hu p11)
   let p13:=fun hu=>k93 hu p12
   let p14:=nn (fun hu=>k35 p7 p13 hu)
   let p15:=fun hu=>k154 p14 hu
   let p16:=nn (fun hu=>k547 p6 a2 hu p15 a6)
   let p17:=fun hu=>k306 hu p16
   let p18:=nn (fun hu=>k24 p17 a5 hu)
   let p19:=nn (fun hu=>k544 p6 hu a2 p15 a6)
   let p20:=fun hu=>k146 p19 hu
   let p21:=nn (fun hu=>k77 p10 p20 hu)
   k171 p18 p21
  have k556:c 9 ≠ 0 → c 3 ≠ 2 → c 45 ≠ 1 → c 9 ≠ 2 → c 11 ≠ 1 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k331 hu
   let p1:=fun hu=>k328 hu
   let p2:=nn (fun hu=>k18 a0 hu a3)
   let p3:=fun hu=>k140 hu p2
   let p4:=fun hu=>k545 hu a2 a1 a0
   let p5:=nn (fun hu=>k16 hu p3 p4)
   let p6:=fun hu=>k334 hu
   let p7:=fun hu=>k297 p5 hu
   let p8:=fun hu=>k540 hu
   let p9:=nn (fun hu=>k92 p7 hu p8)
   let p10:=fun hu=>k93 hu p9
   let p11:=nn (fun hu=>k35 p6 p10 hu)
   let p12:=fun hu=>k154 p11 hu
   let p13:=nn (fun hu=>k544 p5 hu a2 p12 a5)
   let p14:=fun hu=>k107 p13 hu
   let p15:=nn (fun hu=>k41 p1 p14 hu)
   let p16:=fun hu=>k315 p15 hu
   let p17:=nn (fun hu=>k67 hu p0 p16)
   let p18:=fun hu=>k146 p13 hu
   let p19:=nn (fun hu=>k547 p5 a2 hu p12 a5)
   let p20:=fun hu=>k306 hu p19
   let p21:=nn (fun hu=>k24 p20 a4 hu)
   let p22:=fun hu=>k171 p21 hu
   let p23:=nn (fun hu=>k77 hu p18 p22)
   k312 p17 p23
  have k557:c 13 = 0 → c 29 = 1 → c 29 ≠ 2 → c 35 ≠ 1 → c 30 ≠ 1 → c 10 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k261 hu a0
   let p1:=nn (fun hu=>k542 hu p0 a1)
   let p2:=fun hu=>k213 hu p1
   let p3:=nn (fun hu=>k11 p0 hu p2)
   let p4:=fun hu=>k249 p3 hu
   let p5:=fun hu=>k269 p1 hu
   let p6:=fun hu=>k391 hu p2 a2 p5
   let p7:=fun hu=>k121 hu a0
   let p8:=nn (fun hu=>k21 p7 hu a5)
   let p9:=fun hu=>k185 p8 hu
   let p10:=fun hu=>k552 hu p4 p6 p5 p9 a3
   let p11:=fun hu=>k551 hu p4 p6 p5 p9 a3 a6
   let p12:=fun hu=>k105 p8 hu
   let p13:=fun hu=>k550 hu p4 p6 p5 p9 p12 a6
   let p14:=nn (fun hu=>k63 p13 a4 hu)
   let p15:=fun hu=>k163 hu p14
   let p16:=fun hu=>k555 hu p10 p11 p15 p6 p9 p12 a3
   let p17:=nn (fun hu=>k556 hu p10 p11 p15 p9 p12)
   let p18:=fun hu=>k187 hu p17
   let p19:=nn (fun hu=>k6 p18 hu p10)
   let p20:=fun hu=>k283 p19 hu
   let p21:=nn (fun hu=>k85 hu p20 p16)
   let p22:=fun hu=>k190 hu p21
   let p23:=nn (fun hu=>k68 p22 hu p5)
   let p24:=nn (fun hu=>k554 p16 p23 hu p6 a3)
   let p25:=nn (fun hu=>k495 p23 p16 p6 hu)
   let p26:=fun hu=>k52 p25 hu
   let p27:=fun hu=>k343 hu p6 p26
   k352 p24 p9 p27 p26
  have k558:c 11 ≠ 1 → c 3 ≠ 2 → c 33 ≠ 2 → c 27 ≠ 0 → c 45 ≠ 1 → c 26 ≠ 1 → c 12 ≠ 1 → c 35 ≠ 1 → c 30 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k550 hu a5 a3 a2 a0 a6 a9
   let p1:=nn (fun hu=>k63 p0 a8 hu)
   let p2:=fun hu=>k163 hu p1
   let p3:=fun hu=>k555 hu a1 a4 p2 a3 a0 a6 a7
   let p4:=nn (fun hu=>k556 hu a1 a4 p2 a0 a6)
   let p5:=fun hu=>k187 hu p4
   let p6:=nn (fun hu=>k6 p5 hu a1)
   let p7:=fun hu=>k283 p6 hu
   let p8:=nn (fun hu=>k85 hu p7 p3)
   let p9:=fun hu=>k190 hu p8
   let p10:=nn (fun hu=>k68 p9 hu a2)
   let p11:=nn (fun hu=>k554 p3 p10 hu a3 a7)
   let p12:=nn (fun hu=>k495 p10 p3 a3 hu)
   let p13:=fun hu=>k52 p12 hu
   let p14:=fun hu=>k343 hu a3 p13
   k352 p11 a0 p14 p13
  have k559:c 3 ≠ 2 → c 33 ≠ 2 → c 27 ≠ 0 → c 0 = 1 → c 10 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k334 hu
   let p1:=fun hu=>k181 a5 hu
   let p2:=fun hu=>k333 hu
   let p3:=fun hu=>k221 hu a5
   let p4:=fun hu=>k130 a3 hu
   let p5:=fun hu=>k541 hu p4
   let p6:=nn (fun hu=>k10 p3 hu p5)
   let p7:=fun hu=>k230 p6 hu
   let p8:=nn (fun hu=>k53 p2 p7 hu)
   let p9:=fun hu=>k274 p8 hu
   let p10:=nn (fun hu=>k61 p1 hu p9)
   let p11:=fun hu=>k286 a3 hu
   let p12:=fun hu=>k557 hu p10 p9 p11 p4 a4 a7
   let p13:=nn (fun hu=>k29 p12 a6 hu)
   let p14:=fun hu=>k174 p13 hu
   let p15:=nn (fun hu=>k75 a7 hu p14)
   let p16:=fun hu=>k289 p15 hu
   let p17:=fun hu=>k240 hu p15
   let p18:=fun hu=>k225 hu p15
   let p19:=nn (fun hu=>k558 hu a0 a1 a2 p16 p17 p18 p11 p4 a7)
   let p20:=fun hu=>k185 hu p19
   let p21:=nn (fun hu=>k21 hu p20 a4)
   let p22:=fun hu=>k125 p19 hu
   let p23:=fun hu=>k155 hu a5
   let p24:=fun hu=>k46 a5 hu
   let p25:=nn (fun hu=>k377 p21 p22 p23 a6 p24 hu)
   let p26:=fun hu=>k272 p25 hu
   let p27:=fun hu=>k170 p19 hu
   let p28:=fun hu=>k275 p21 hu
   let p29:=fun hu=>k304 a3 hu
   let p30:=nn (fun hu=>k71 p28 p29 hu)
   let p31:=fun hu=>k217 p30 hu
   let p32:=nn (fun hu=>k77 hu p27 p31)
   let p33:=nn (fun hu=>k343 p32 a2 hu)
   let p34:=fun hu=>k52 hu p33
   let p35:=fun hu=>k495 hu p26 a2 p34
   let p36:=nn (fun hu=>k68 hu p35 a1)
   let p37:=fun hu=>k190 p36 hu
   let p38:=nn (fun hu=>k85 p37 hu p26)
   let p39:=fun hu=>k283 hu p38
   let p40:=nn (fun hu=>k6 hu p39 a0)
   let p41:=fun hu=>k187 p40 hu
   let p42:=fun hu=>k324 hu p25
   let p43:=nn (fun hu=>k18 p41 hu p42)
   let p44:=fun hu=>k140 hu p43
   let p45:=fun hu=>k545 hu p16 a0 p41
   let p46:=nn (fun hu=>k16 hu p44 p45)
   let p47:=fun hu=>k297 p46 hu
   let p48:=fun hu=>k540 hu
   let p49:=nn (fun hu=>k92 p47 hu p48)
   let p50:=fun hu=>k93 hu p49
   let p51:=fun hu=>k328 hu
   let p52:=fun hu=>k312 hu p32
   let p53:=fun hu=>k331 hu
   let p54:=nn (fun hu=>k67 p52 p53 hu)
   let p55:=fun hu=>k315 hu p54
   let p56:=nn (fun hu=>k41 p51 hu p55)
   let p57:=fun hu=>k107 hu p56
   let p58:=nn (fun hu=>k544 p46 p57 p16 hu p18)
   let p59:=fun hu=>k154 hu p58
   k35 p0 p50 p59
  have k560:c 33 ≠ 2 → c 27 ≠ 0 → c 0 = 1 → c 10 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k181 a4 hu
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k221 hu a4
   let p3:=fun hu=>k130 a2 hu
   let p4:=fun hu=>k541 hu p3
   let p5:=nn (fun hu=>k10 p2 hu p4)
   let p6:=fun hu=>k230 p5 hu
   let p7:=nn (fun hu=>k53 p1 p6 hu)
   let p8:=fun hu=>k274 p7 hu
   let p9:=nn (fun hu=>k61 p0 hu p8)
   let p10:=fun hu=>k286 a2 hu
   let p11:=fun hu=>k557 hu p9 p8 p10 p3 a3 a6
   let p12:=nn (fun hu=>k29 p11 a5 hu)
   let p13:=fun hu=>k174 p12 hu
   let p14:=nn (fun hu=>k75 a6 hu p13)
   let p15:=fun hu=>k240 hu p14
   let p16:=nn (fun hu=>k559 hu a0 a1 a2 a3 a4 a5 a6)
   let p17:=fun hu=>k198 p16 hu
   let p18:=nn (fun hu=>k55 hu p15 p17)
   let p19:=fun hu=>k164 p18 hu
   let p20:=nn (fun hu=>k68 p19 hu a0)
   let p21:=fun hu=>k284 p16 hu
   let p22:=nn (fun hu=>k495 p20 p21 a1 hu)
   let p23:=fun hu=>k52 p22 hu
   let p24:=fun hu=>k343 hu a1 p23
   let p25:=nn (fun hu=>k552 p16 p15 a1 a0 hu p10)
   let p26:=fun hu=>k170 p25 hu
   let p27:=fun hu=>k185 hu p25
   let p28:=nn (fun hu=>k21 hu p27 a3)
   let p29:=fun hu=>k275 p28 hu
   let p30:=fun hu=>k304 a2 hu
   let p31:=nn (fun hu=>k71 p29 p30 hu)
   let p32:=fun hu=>k217 p31 hu
   k77 p24 p26 p32
  have k561:c 33 = 2 → c 26 ≠ 1 → c 29 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k269 hu a0
   let p1:=nn (fun hu=>k542 p0 hu a2)
   let p2:=fun hu=>k166 hu a0
   let p3:=nn (fun hu=>k55 hu a1 p2)
   k248 p1 p3
  have k562:c 0 = 1 → c 10 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k181 a2 hu
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k221 hu a2
   let p3:=fun hu=>k130 a0 hu
   let p4:=fun hu=>k541 hu p3
   let p5:=nn (fun hu=>k10 p2 hu p4)
   let p6:=fun hu=>k230 p5 hu
   let p7:=nn (fun hu=>k53 p1 p6 hu)
   let p8:=fun hu=>k274 p7 hu
   let p9:=nn (fun hu=>k61 p0 hu p8)
   let p10:=fun hu=>k286 a0 hu
   let p11:=fun hu=>k557 hu p9 p8 p10 p3 a1 a4
   let p12:=nn (fun hu=>k29 p11 a3 hu)
   let p13:=fun hu=>k174 p12 hu
   let p14:=nn (fun hu=>k75 a4 hu p13)
   let p15:=fun hu=>k240 hu p14
   let p16:=fun hu=>k561 hu p15 p9
   let p17:=fun hu=>k263 hu p12
   let p18:=fun hu=>k391 hu p17 p8 p16
   k560 p16 p18 a0 a1 a2 a3 a4
  have k563:c 26 ≠ 1 → c 33 ≠ 2 → c 27 ≠ 0 → c 10 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k155 hu a4
   let p1:=fun hu=>k46 a4 hu
   let p2:=fun hu=>k438 hu p0 a3 a5
   let p3:=fun hu=>k111 hu a4
   let p4:=fun hu=>k562 hu a3 a4 a5 a6
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k253 p5 hu
   let p7:=nn (fun hu=>k38 hu p2 p6)
   let p8:=fun hu=>k232 hu p7
   let p9:=nn (fun hu=>k21 p8 hu a3)
   let p10:=fun hu=>k185 p9 hu
   let p11:=fun hu=>k105 p9 hu
   let p12:=fun hu=>k550 hu a0 a2 a1 p10 p11 a6
   let p13:=fun hu=>k131 p5 hu
   let p14:=nn (fun hu=>k63 p12 hu p13)
   let p15:=fun hu=>k295 hu p14
   let p16:=nn (fun hu=>k415 p0 p1 a1 a2 a5 hu p15)
   let p17:=fun hu=>k241 hu p16
   let p18:=nn (fun hu=>k55 hu a0 p17)
   let p19:=fun hu=>k164 p18 hu
   let p20:=nn (fun hu=>k68 p19 hu a1)
   let p21:=fun hu=>k174 hu p16
   let p22:=nn (fun hu=>k29 hu a5 p21)
   let p23:=fun hu=>k478 p22 hu p1 p15
   k335 p20 a2 p23
  have k564:c 9 = 2 → c 8 ≠ 0 → c 45 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k189 hu a0
   let p1:=nn (fun hu=>k6 hu a3 p0)
   let p2:=fun hu=>k300 p1 hu
   let p3:=fun hu=>k141 hu a0
   let p4:=nn (fun hu=>k16 a1 hu p3)
   let p5:=fun hu=>k259 p4 hu
   k89 p2 p5 a2
  have k565:c 33 ≠ 2 → c 27 ≠ 0 → c 10 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k563 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k165 p0 hu
   let p2:=nn (fun hu=>k68 hu p1 a0)
   let p3:=fun hu=>k190 p2 hu
   let p4:=fun hu=>k221 hu a3
   let p5:=fun hu=>k333 hu
   let p6:=fun hu=>k181 a3 hu
   let p7:=fun hu=>k240 p0 hu
   let p8:=nn (fun hu=>k75 a5 p7 hu)
   let p9:=fun hu=>k174 hu p8
   let p10:=nn (fun hu=>k29 hu a4 p9)
   let p11:=fun hu=>k261 hu p10
   let p12:=fun hu=>k249 hu p0
   let p13:=nn (fun hu=>k11 p11 p12 hu)
   let p14:=fun hu=>k213 p13 hu
   let p15:=fun hu=>k542 p14 p11 hu
   let p16:=nn (fun hu=>k61 p6 p15 hu)
   let p17:=fun hu=>k274 hu p16
   let p18:=nn (fun hu=>k53 p5 hu p17)
   let p19:=fun hu=>k230 hu p18
   let p20:=nn (fun hu=>k10 p4 p19 hu)
   let p21:=nn (fun hu=>k541 p20 hu)
   let p22:=fun hu=>k162 hu p21
   let p23:=fun hu=>k325 hu
   let p24:=fun hu=>k236 p20 hu
   let p25:=nn (fun hu=>k54 p23 hu p24)
   let p26:=fun hu=>k280 p25 hu
   let p27:=fun hu=>k540 hu
   let p28:=nn (fun hu=>k92 hu p26 p27)
   let p29:=fun hu=>k297 hu p28
   let p30:=fun hu=>k290 p8 hu
   let p31:=fun hu=>k197 hu p0
   let p32:=fun hu=>k564 hu p29 p30 p31
   let p33:=nn (fun hu=>k18 hu p22 p32)
   let p34:=fun hu=>k187 hu p33
   let p35:=fun hu=>k111 hu a3
   let p36:=fun hu=>k562 hu a2 a3 a4 a5
   let p37:=nn (fun hu=>k2 p35 p36 hu)
   let p38:=fun hu=>k287 p37 hu
   let p39:=fun hu=>k468 hu p22 p34 p38
   let p40:=fun hu=>k46 a3 hu
   let p41:=fun hu=>k471 hu a1 p34 p9 a5 p40 p19
   k85 p3 p39 p41
  have k566:c 36 = 2 → c 9 ≠ 0 → c 3 ≠ 1 → c 31 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k221 hu a4
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k181 a4 hu
   let p3:=fun hu=>k174 hu a0
   let p4:=nn (fun hu=>k29 hu a5 p3)
   let p5:=fun hu=>k261 hu p4
   let p6:=fun hu=>k542 a3 p5 hu
   let p7:=nn (fun hu=>k61 p2 p6 hu)
   let p8:=fun hu=>k274 hu p7
   let p9:=nn (fun hu=>k53 p1 hu p8)
   let p10:=fun hu=>k230 hu p9
   let p11:=nn (fun hu=>k10 p0 p10 hu)
   let p12:=nn (fun hu=>k541 p11 hu)
   let p13:=fun hu=>k162 hu p12
   let p14:=nn (fun hu=>k18 a1 p13 hu)
   let p15:=fun hu=>k325 hu
   let p16:=fun hu=>k236 p11 hu
   let p17:=nn (fun hu=>k54 p15 hu p16)
   let p18:=fun hu=>k280 p17 hu
   let p19:=fun hu=>k540 hu
   let p20:=nn (fun hu=>k92 hu p18 p19)
   let p21:=fun hu=>k297 hu p20
   let p22:=fun hu=>k290 a0 hu
   k564 p14 p21 p22 a2
  have k567:c 27 ≠ 0 → c 10 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k221 hu a2
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k181 a2 hu
   let p3:=nn (fun hu=>k565 hu a0 a1 a2 a3 a4)
   let p4:=fun hu=>k111 hu a2
   let p5:=fun hu=>k562 hu a1 a2 a3 a4
   let p6:=nn (fun hu=>k2 p4 p5 hu)
   let p7:=fun hu=>k287 p6 hu
   let p8:=fun hu=>k155 hu a2
   let p9:=fun hu=>k438 hu p8 a1 a3
   let p10:=fun hu=>k253 p6 hu
   let p11:=nn (fun hu=>k38 hu p9 p10)
   let p12:=fun hu=>k175 p11 hu
   let p13:=fun hu=>k205 hu p3
   let p14:=nn (fun hu=>k58 a0 hu p13)
   let p15:=fun hu=>k255 hu p14
   let p16:=fun hu=>k421 hu p7 p12 p15
   let p17:=fun hu=>k192 p3 hu
   let p18:=nn (fun hu=>k85 p16 hu p17)
   let p19:=fun hu=>k271 hu p18
   let p20:=nn (fun hu=>k72 hu p19 p7)
   let p21:=fun hu=>k322 hu p20
   let p22:=fun hu=>k283 hu p18
   let p23:=fun hu=>k269 hu p3
   let p24:=fun hu=>k566 hu p21 p22 p23 a2 a3
   let p25:=nn (fun hu=>k75 a4 hu p24)
   let p26:=fun hu=>k240 hu p25
   let p27:=fun hu=>k561 p3 p26 hu
   let p28:=nn (fun hu=>k61 p2 p27 hu)
   let p29:=fun hu=>k274 hu p28
   let p30:=nn (fun hu=>k53 p1 hu p29)
   let p31:=fun hu=>k230 hu p30
   let p32:=fun hu=>k166 hu p3
   let p33:=nn (fun hu=>k55 hu p26 p32)
   let p34:=fun hu=>k196 hu p33
   let p35:=nn (fun hu=>k468 p18 hu p34 p7)
   let p36:=fun hu=>k162 p35 hu
   let p37:=fun hu=>k541 hu p36
   k10 p0 p31 p37
  have k568:c 10 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k221 hu a1
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k181 a1 hu
   let p3:=nn (fun hu=>k567 hu a0 a1 a2 a3)
   let p4:=fun hu=>k203 p3 hu
   let p5:=fun hu=>k155 hu a1
   let p6:=fun hu=>k438 hu p5 a0 a2
   let p7:=fun hu=>k111 hu a1
   let p8:=fun hu=>k562 hu a0 a1 a2 a3
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k253 p9 hu
   let p11:=nn (fun hu=>k38 hu p6 p10)
   let p12:=fun hu=>k175 p11 hu
   let p13:=fun hu=>k287 p9 hu
   let p14:=fun hu=>k232 hu p11
   let p15:=nn (fun hu=>k21 p14 hu a0)
   let p16:=fun hu=>k276 p15 hu
   let p17:=fun hu=>k305 p9 hu
   let p18:=nn (fun hu=>k71 hu p16 p17)
   let p19:=fun hu=>k215 p18 hu
   let p20:=nn (fun hu=>k486 p3 hu p12 p13 p19)
   let p21:=fun hu=>k191 hu p20
   let p22:=nn (fun hu=>k68 p4 p21 hu)
   let p23:=fun hu=>k254 hu p3
   let p24:=nn (fun hu=>k527 p20 hu p13 p23)
   let p25:=fun hu=>k209 p24 hu
   let p26:=nn (fun hu=>k72 hu p25 p13)
   let p27:=fun hu=>k322 hu p26
   let p28:=fun hu=>k283 hu p20
   let p29:=fun hu=>k135 hu p3
   let p30:=fun hu=>k326 hu
   let p31:=nn (fun hu=>k9 p29 p30 hu)
   let p32:=fun hu=>k138 p31 hu
   let p33:=fun hu=>k566 hu p27 p28 p32 a1 a2
   let p34:=nn (fun hu=>k75 a3 hu p33)
   let p35:=fun hu=>k240 hu p34
   let p36:=fun hu=>k561 p22 p35 hu
   let p37:=nn (fun hu=>k61 p2 p36 hu)
   let p38:=fun hu=>k274 hu p37
   let p39:=nn (fun hu=>k53 p1 hu p38)
   let p40:=fun hu=>k230 hu p39
   let p41:=fun hu=>k166 hu p22
   let p42:=nn (fun hu=>k55 hu p35 p41)
   let p43:=fun hu=>k196 hu p42
   let p44:=nn (fun hu=>k468 p20 hu p43 p13)
   let p45:=fun hu=>k162 p44 hu
   let p46:=fun hu=>k541 hu p45
   k10 p0 p40 p46
  have k569:c 3 ≠ 2 → c 8 ≠ 1 → c 45 ≠ 1 → c 28 ≠ 0 → c 12 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k334 hu
   let p1:=nn (fun hu=>k549 a2 a0 a3 hu a1 a5 a4)
   let p2:=fun hu=>k154 hu p1
   let p3:=nn (fun hu=>k35 p0 hu p2)
   let p4:=fun hu=>k545 hu a2 a0 a5
   let p5:=nn (fun hu=>k16 hu a1 p4)
   let p6:=fun hu=>k297 p5 hu
   let p7:=fun hu=>k540 hu
   let p8:=nn (fun hu=>k92 p6 hu p7)
   k93 p3 p8
  have k570:c 9 = 1 → c 9 ≠ 0 → c 28 ≠ 0 → c 45 ≠ 1 → c 26 ≠ 1 → c 12 ≠ 1 → c 6 ≠ 0 → c 18 ≠ 2 → c 5 ≠ 0 → c 29 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k140 hu a0
   let p1:=nn (fun hu=>k569 hu p0 a3 a2 a5 a1)
   let p2:=fun hu=>k333 hu
   let p3:=fun hu=>k162 a0 hu
   let p4:=fun hu=>k541 hu p3
   let p5:=nn (fun hu=>k10 a8 hu p4)
   let p6:=fun hu=>k230 p5 hu
   let p7:=nn (fun hu=>k53 p2 p6 hu)
   let p8:=fun hu=>k274 p7 hu
   let p9:=nn (fun hu=>k61 a9 hu p8)
   let p10:=nn (fun hu=>k542 hu a6 p9)
   let p11:=fun hu=>k213 hu p10
   let p12:=fun hu=>k561 hu a4 p9
   let p13:=fun hu=>k391 hu p11 p8 p12
   let p14:=nn (fun hu=>k548 p1 hu a1 a4 p13 p12)
   let p15:=fun hu=>k175 hu p14
   let p16:=nn (fun hu=>k38 p15 hu a7)
   let p17:=fun hu=>k252 hu p16
   let p18:=fun hu=>k198 p1 hu
   let p19:=nn (fun hu=>k55 hu a4 p18)
   let p20:=fun hu=>k164 p19 hu
   let p21:=nn (fun hu=>k68 p20 hu p12)
   let p22:=fun hu=>k191 p21 hu
   let p23:=fun hu=>k284 p1 hu
   let p24:=nn (fun hu=>k85 hu p22 p23)
   let p25:=fun hu=>k188 hu a0
   let p26:=nn (fun hu=>k528 p24 hu a1 p25)
   let p27:=fun hu=>k287 hu p26
   k2 a10 p17 p27
  have k571:c 3 ≠ 1 → c 5 ≠ 1 → c 35 ≠ 2 → c 3 ≠ 2 → c 9 ≠ 0 → c 28 ≠ 0 → c 26 ≠ 1 → c 36 ≠ 2 → c 11 ≠ 2 → c 14 ≠ 0 → c 21 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k6 hu a0 a3)
   let p1:=fun hu=>k196 p0 hu
   let p2:=fun hu=>k420 hu a10 a9 a1
   let p3:=nn (fun hu=>k423 p1 p2 a9 hu a11 a7)
   let p4:=fun hu=>k166 p3 hu
   let p5:=nn (fun hu=>k415 a9 a10 p4 hu a11 a7 a1)
   let p6:=fun hu=>k203 p5 hu
   let p7:=nn (fun hu=>k68 p6 hu p4)
   let p8:=fun hu=>k282 p0 hu
   let p9:=nn (fun hu=>k481 p5 hu a5 a8)
   let p10:=fun hu=>k293 p9 hu
   let p11:=nn (fun hu=>k85 p8 hu p10)
   k191 p7 p11
  have k572:c 27 = 0 → c 3 ≠ 0 → c 35 ≠ 2 → c 9 ≠ 1 → c 28 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k450 hu a5 a4 a0)
   let p1:=fun hu=>k48 hu p0
   let p2:=nn (fun hu=>k481 a0 hu a4 a5)
   let p3:=fun hu=>k293 p2 hu
   let p4:=fun hu=>k52 hu p2
   k490 a2 p1 p3 a1 a3 p4
  have k573:c 9 ≠ 0 → c 36 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k155 hu a2
   let p1:=nn (fun hu=>k568 hu a2 a3 a4)
   let p2:=nn (fun hu=>k387 p1 a3 hu a1)
   let p3:=fun hu=>k178 p2 hu
   let p4:=nn (fun hu=>k75 a4 hu a1)
   let p5:=fun hu=>k289 p4 hu
   let p6:=fun hu=>k240 hu p4
   let p7:=fun hu=>k225 hu p4
   let p8:=fun hu=>k123 p1 hu
   let p9:=nn (fun hu=>k29 hu a3 p8)
   let p10:=fun hu=>k261 hu p9
   let p11:=fun hu=>k234 p1 hu
   let p12:=fun hu=>k221 hu a2
   let p13:=fun hu=>k181 a2 hu
   let p14:=fun hu=>k111 hu a2
   let p15:=fun hu=>k570 hu a0 p3 p5 p6 p7 p10 p11 p12 p13 p14
   let p16:=nn (fun hu=>k18 a0 p15 hu)
   let p17:=fun hu=>k324 p16 hu
   let p18:=fun hu=>k46 a2 hu
   let p19:=fun hu=>k23 hu p1
   let p20:=fun hu=>k189 hu p16
   let p21:=nn (fun hu=>k569 p20 hu p5 p3 p7 a0)
   let p22:=fun hu=>k298 p21 hu
   let p23:=fun hu=>k540 hu
   let p24:=nn (fun hu=>k92 hu p22 p23)
   let p25:=fun hu=>k316 hu p24
   let p26:=fun hu=>k163 p16 hu
   let p27:=nn (fun hu=>k63 p25 hu p26)
   let p28:=fun hu=>k295 hu p27
   let p29:=fun hu=>k186 p1 hu
   let p30:=nn (fun hu=>k571 hu p28 p17 p20 a0 p3 p6 a1 p29 p0 p18 a3)
   let p31:=fun hu=>k283 p30 hu
   let p32:=fun hu=>k7 hu p30
   let p33:=fun hu=>k572 hu p32 p17 p15 p3 p29
   let p34:=fun hu=>k471 hu p33 p32 p8 a4 p18 p28
   let p35:=nn (fun hu=>k85 hu p31 p34)
   let p36:=fun hu=>k270 hu p35
   let p37:=nn (fun hu=>k72 p36 hu p17)
   let p38:=fun hu=>k209 hu p37
   let p39:=fun hu=>k478 p9 hu p18 p28
   let p40:=fun hu=>k420 hu p18 p0 p28
   let p41:=nn (fun hu=>k370 p39 p33 p0 a3 p40 hu a1)
   let p42:=fun hu=>k205 hu p41
   let p43:=nn (fun hu=>k58 p33 hu p42)
   let p44:=fun hu=>k255 hu p43
   let p45:=fun hu=>k166 hu p41
   k434 p0 p17 p18 p19 p38 p44 p45 p3 a3 p34 p20 a1 p28
  have k574:c 38 = 0 → c 28 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k145 hu a0
   let p1:=fun hu=>k328 hu
   let p2:=fun hu=>k312 hu a0
   let p3:=fun hu=>k331 hu
   let p4:=nn (fun hu=>k67 p2 p3 hu)
   let p5:=fun hu=>k315 hu p4
   let p6:=nn (fun hu=>k41 p1 hu p5)
   let p7:=fun hu=>k107 hu p6
   let p8:=fun hu=>k169 hu a0
   let p9:=nn (fun hu=>k24 p8 hu a2)
   let p10:=fun hu=>k307 p9 hu
   let p11:=nn (fun hu=>k59 a1 p10 hu)
   let p12:=fun hu=>k117 hu p11
   k36 p0 p7 p12
  have k575:c 5 ≠ 1 → c 35 ≠ 0 → c 3 ≠ 0 → c 9 ≠ 1 → c 28 ≠ 0 → c 11 ≠ 2 → c 13 ≠ 2 → c 5 ≠ 0 → c 0 ≠ 0 → c 21 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k10 a7 a0 hu)
   let p1:=fun hu=>k296 p0 hu
   let p2:=fun hu=>k425 hu a1 a3 p1
   let p3:=nn (fun hu=>k2 a8 p2 hu)
   let p4:=fun hu=>k574 hu a4 a5
   let p5:=fun hu=>k479 hu a10 a4 a5 p3 p4 a0
   let p6:=fun hu=>k287 p3 hu
   let p7:=fun hu=>k468 hu a3 a2 p6
   let p8:=nn (fun hu=>k85 p5 p7 hu)
   let p9:=fun hu=>k572 hu a2 p6 a3 a4 a5
   k471 p8 p9 a2 a6 a10 a9 a0
  have k576:c 11 ≠ 1 → c 30 ≠ 1 → c 36 ≠ 0 → c 27 ≠ 0 → c 33 ≠ 2 → c 26 ≠ 1 → c 12 ≠ 1 → c 35 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k552 hu a5 a3 a4 a0 a7
   k558 a0 p0 a4 a3 a8 a5 a6 a7 a1 a2
  have k577:c 36 ≠ 2 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k573 hu a0 a1 a2 a3)
   let p1:=fun hu=>k322 p0 hu
   let p2:=fun hu=>k187 hu p0
   let p3:=fun hu=>k19 p0 hu
   let p4:=nn (fun hu=>k568 hu a1 a2 a3)
   let p5:=nn (fun hu=>k387 p4 a2 hu a0)
   let p6:=fun hu=>k178 p5 hu
   let p7:=fun hu=>k186 p4 hu
   let p8:=fun hu=>k123 p4 hu
   let p9:=fun hu=>k221 hu a1
   let p10:=fun hu=>k111 hu a1
   let p11:=fun hu=>k46 a1 hu
   let p12:=nn (fun hu=>k575 hu p1 p2 p3 p6 p7 p8 p9 p10 p11 a3)
   let p13:=fun hu=>k295 p12 hu
   let p14:=nn (fun hu=>k29 hu a2 p8)
   let p15:=fun hu=>k261 hu p14
   let p16:=fun hu=>k181 a1 hu
   let p17:=fun hu=>k333 hu
   let p18:=fun hu=>k230 p12 hu
   let p19:=nn (fun hu=>k53 p17 p18 hu)
   let p20:=fun hu=>k274 p19 hu
   let p21:=nn (fun hu=>k61 p16 hu p20)
   let p22:=nn (fun hu=>k542 hu p15 p21)
   let p23:=fun hu=>k213 hu p22
   let p24:=nn (fun hu=>k75 a3 hu a0)
   let p25:=fun hu=>k240 hu p24
   let p26:=fun hu=>k561 hu p25 p21
   let p27:=fun hu=>k391 hu p23 p20 p26
   let p28:=fun hu=>k225 hu p24
   let p29:=fun hu=>k161 p0 hu
   let p30:=nn (fun hu=>k63 p29 p13 hu)
   let p31:=fun hu=>k131 hu p30
   let p32:=nn (fun hu=>k2 p10 hu p31)
   let p33:=fun hu=>k286 p32 hu
   let p34:=fun hu=>k289 p24 hu
   let p35:=nn (fun hu=>k576 hu p13 a3 p27 p26 p25 p28 p33 p34)
   let p36:=fun hu=>k252 p32 hu
   let p37:=fun hu=>k234 p4 hu
   let p38:=nn (fun hu=>k38 hu p36 p37)
   let p39:=fun hu=>k175 p38 hu
   let p40:=nn (fun hu=>k72 p1 p33 hu)
   let p41:=fun hu=>k210 hu p40
   let p42:=nn (fun hu=>k47 p39 hu p41)
   k125 p35 p42
  have k578:c 30 = 0 → c 8 ≠ 0 → c 45 ≠ 1 → c 26 ≠ 1 → c 33 ≠ 2 → c 22 ≠ 0 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k316 a0 hu
   let p1:=fun hu=>k540 hu
   let p2:=nn (fun hu=>k92 p0 hu p1)
   let p3:=fun hu=>k298 hu p2
   let p4:=fun hu=>k161 hu a0
   let p5:=fun hu=>k548 hu a5 p4 a3 a6 a4
   let p6:=fun hu=>k545 hu a2 p5 p4
   k16 a1 p3 p6
  have k579:c 30 = 2 → c 26 = 0 → c 26 ≠ 1 → c 33 ≠ 2 → c 22 ≠ 0 → c 11 ≠ 1 → c 27 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k131 hu a0
   let p1:=nn (fun hu=>k2 a7 hu p0)
   let p2:=fun hu=>k286 p1 hu
   let p3:=fun hu=>k552 hu a2 a6 a3 a5 p2
   let p4:=fun hu=>k163 hu a0
   k553 a1 a4 p3 p4 a6 a3 p2
  have k580:c 26 ≠ 1 → c 33 ≠ 2 → c 22 ≠ 0 → c 11 ≠ 1 → c 27 ≠ 0 → c 45 ≠ 2 → c 26 ≠ 2 → c 13 = 0 → c 0 ≠ 0 → c 21 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k55 hu a0 a6)
   let p1:=fun hu=>k164 p0 hu
   let p2:=nn (fun hu=>k68 p1 hu a1)
   let p3:=nn (fun hu=>k335 p2 a4 hu)
   let p4:=nn (fun hu=>k478 a7 p3 a9 hu)
   let p5:=fun hu=>k295 p4 hu
   let p6:=fun hu=>k579 hu p0 a0 a1 a2 a3 a4 a8
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k196 hu p0
   let p9:=fun hu=>k161 hu p7
   let p10:=fun hu=>k548 hu a2 p9 a0 a4 a1
   let p11:=nn (fun hu=>k6 p8 hu p10)
   let p12:=fun hu=>k301 p11 hu
   let p13:=nn (fun hu=>k578 p7 hu p12 a0 a1 a2 a4)
   let p14:=nn (fun hu=>k89 hu p12 a5)
   k258 p13 p14
  have k581:c 26 = 1 → c 28 ≠ 0 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k577 hu a2 a3 a4)
   let p1:=fun hu=>k197 hu a0
   let p2:=nn (fun hu=>k568 hu a2 a3 a4)
   let p3:=fun hu=>k123 p2 hu
   let p4:=nn (fun hu=>k29 hu a3 p3)
   let p5:=fun hu=>k261 hu p4
   let p6:=fun hu=>k249 hu a0
   let p7:=nn (fun hu=>k11 p5 p6 hu)
   let p8:=fun hu=>k213 p7 hu
   let p9:=nn (fun hu=>k566 p0 hu p1 p8 a2 a3)
   let p10:=fun hu=>k322 p9 hu
   let p11:=fun hu=>k187 hu p9
   let p12:=fun hu=>k19 p9 hu
   let p13:=fun hu=>k186 p2 hu
   let p14:=fun hu=>k221 hu a2
   let p15:=fun hu=>k111 hu a2
   let p16:=fun hu=>k46 a2 hu
   let p17:=nn (fun hu=>k575 hu p10 p11 p12 a1 p13 p3 p14 p15 p16 a4)
   let p18:=fun hu=>k333 hu
   let p19:=fun hu=>k181 a2 hu
   let p20:=fun hu=>k542 p8 p5 hu
   let p21:=nn (fun hu=>k61 p19 p20 hu)
   let p22:=fun hu=>k274 hu p21
   let p23:=nn (fun hu=>k53 p18 hu p22)
   k230 p17 p23
  have k582:c 11 ≠ 1 → c 27 ≠ 0 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k333 hu
   let p1:=fun hu=>k181 a2 hu
   let p2:=nn (fun hu=>k568 hu a2 a3 a4)
   let p3:=fun hu=>k186 p2 hu
   let p4:=nn (fun hu=>k24 hu a0 p3)
   let p5:=fun hu=>k306 p4 hu
   let p6:=fun hu=>k581 hu p5 a2 a3 a4
   let p7:=fun hu=>k124 p4 hu
   let p8:=nn (fun hu=>k577 hu a2 a3 a4)
   let p9:=fun hu=>k290 p8 hu
   let p10:=fun hu=>k241 hu p8
   let p11:=fun hu=>k123 p2 hu
   let p12:=nn (fun hu=>k29 hu a3 p11)
   let p13:=fun hu=>k111 hu a2
   let p14:=fun hu=>k46 a2 hu
   let p15:=nn (fun hu=>k580 p6 hu p7 a0 a1 p9 p10 p12 p13 p14)
   let p16:=fun hu=>k269 hu p15
   let p17:=fun hu=>k261 hu p12
   let p18:=fun hu=>k542 p16 p17 hu
   let p19:=nn (fun hu=>k61 p1 p18 hu)
   let p20:=fun hu=>k274 hu p19
   let p21:=nn (fun hu=>k53 p0 hu p20)
   let p22:=fun hu=>k230 hu p21
   let p23:=fun hu=>k192 p15 hu
   let p24:=nn (fun hu=>k55 hu p6 p10)
   let p25:=fun hu=>k196 hu p24
   let p26:=fun hu=>k221 hu a2
   let p27:=nn (fun hu=>k10 p26 p22 hu)
   let p28:=nn (fun hu=>k541 p27 hu)
   let p29:=fun hu=>k162 hu p28
   let p30:=fun hu=>k205 hu p15
   let p31:=nn (fun hu=>k58 a1 hu p30)
   let p32:=fun hu=>k255 hu p31
   let p33:=fun hu=>k498 hu p23 p25 p29 p32
   k575 p22 p33 p25 p29 p5 p3 p11 p26 p13 p14 a4
  have k583:c 3 ≠ 0 → c 5 ≠ 1 → c 23 ≠ 1 → c 44 ≠ 2 → c 11 = 1 → c 45 ≠ 2 → c 11 ≠ 2 → c 13 ≠ 2 → c 12 ≠ 2 → c 5 ≠ 0 → c 0 ≠ 0 → c 21 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k332 hu
   let p1:=nn (fun hu=>k10 a9 a1 hu)
   let p2:=nn (fun hu=>k541 p1 hu)
   let p3:=fun hu=>k162 hu p2
   let p4:=fun hu=>k498 hu a3 a0 p3 a2
   let p5:=nn (fun hu=>k575 a1 p4 a0 p3 hu a6 a7 a9 a10 a11 a12)
   let p6:=fun hu=>k142 p5 hu
   let p7:=fun hu=>k329 hu
   let p8:=fun hu=>k115 hu p5
   let p9:=fun hu=>k328 hu
   let p10:=fun hu=>k170 a4 hu
   let p11:=fun hu=>k125 a4 hu
   let p12:=nn (fun hu=>k520 a2 a3 p11 a0 p3 hu)
   let p13:=fun hu=>k100 p12 hu
   let p14:=nn (fun hu=>k77 hu p10 p13)
   let p15:=fun hu=>k312 hu p14
   let p16:=fun hu=>k331 hu
   let p17:=nn (fun hu=>k67 p15 p16 hu)
   let p18:=fun hu=>k315 hu p17
   let p19:=nn (fun hu=>k41 p9 hu p18)
   let p20:=fun hu=>k107 hu p19
   let p21:=nn (fun hu=>k36 p8 p20 hu)
   let p22:=fun hu=>k207 p21 hu
   let p23:=nn (fun hu=>k84 p7 hu p22)
   let p24:=fun hu=>k200 hu p23
   let p25:=nn (fun hu=>k80 p6 p24 hu)
   let p26:=fun hu=>k168 hu p25
   let p27:=nn (fun hu=>k4 p0 hu p26)
   let p28:=fun hu=>k178 hu p5
   let p29:=nn (fun hu=>k27 p28 hu a8)
   let p30:=fun hu=>k60 p5 hu
   let p31:=nn (fun hu=>k494 p29 p30 hu p20)
   let p32:=fun hu=>k218 p31 hu
   let p33:=fun hu=>k325 hu
   let p34:=fun hu=>k236 p1 hu
   let p35:=nn (fun hu=>k54 p33 hu p34)
   let p36:=fun hu=>k280 p35 hu
   let p37:=fun hu=>k538 a3 hu
   let p38:=nn (fun hu=>k92 hu p36 p37)
   let p39:=fun hu=>k297 hu p38
   let p40:=fun hu=>k309 p31 hu
   let p41:=nn (fun hu=>k89 p40 hu a5)
   let p42:=fun hu=>k259 hu p41
   let p43:=nn (fun hu=>k16 p39 p42 hu)
   let p44:=fun hu=>k160 p43 hu
   let p45:=nn (fun hu=>k82 p32 hu p44)
   k227 p27 p45
  have k584:c 33 = 2 → c 27 ≠ 0 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k577 hu a2 a3 a4)
   let p1:=fun hu=>k333 hu
   let p2:=fun hu=>k181 a2 hu
   let p3:=fun hu=>k269 hu a0
   let p4:=nn (fun hu=>k568 hu a2 a3 a4)
   let p5:=fun hu=>k123 p4 hu
   let p6:=nn (fun hu=>k29 hu a3 p5)
   let p7:=fun hu=>k261 hu p6
   let p8:=fun hu=>k542 p3 p7 hu
   let p9:=nn (fun hu=>k61 p2 p8 hu)
   let p10:=fun hu=>k274 hu p9
   let p11:=nn (fun hu=>k53 p1 hu p10)
   let p12:=fun hu=>k230 hu p11
   let p13:=fun hu=>k205 hu a0
   let p14:=nn (fun hu=>k58 a1 hu p13)
   let p15:=fun hu=>k255 hu p14
   let p16:=fun hu=>k192 a0 hu
   let p17:=nn (fun hu=>k582 hu a1 a2 a3 a4)
   let p18:=fun hu=>k290 p0 hu
   let p19:=fun hu=>k26 p17 hu
   let p20:=fun hu=>k106 p4 hu
   let p21:=fun hu=>k221 hu a2
   let p22:=fun hu=>k111 hu a2
   let p23:=fun hu=>k46 a2 hu
   let p24:=nn (fun hu=>k583 hu p12 p15 p16 p17 p18 p19 p5 p20 p21 p22 p23 a4)
   let p25:=fun hu=>k187 p24 hu
   let p26:=fun hu=>k7 p24 hu
   k566 p0 p25 p26 p3 a2 a3
  have k585:c 5 ≠ 1 → c 27 ≠ 0 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k568 hu a2 a3 a4)
   let p1:=fun hu=>k123 p0 hu
   let p2:=nn (fun hu=>k29 hu a3 p1)
   let p3:=fun hu=>k46 a2 hu
   let p4:=fun hu=>k478 p2 hu p3 a0
   let p5:=fun hu=>k335 hu a1 p4
   let p6:=fun hu=>k584 hu a1 a2 a3 a4
   let p7:=nn (fun hu=>k68 hu p5 p6)
   let p8:=fun hu=>k190 p7 hu
   let p9:=fun hu=>k221 hu a2
   let p10:=nn (fun hu=>k10 p9 a0 hu)
   let p11:=nn (fun hu=>k541 p10 hu)
   let p12:=fun hu=>k162 hu p11
   let p13:=nn (fun hu=>k577 hu a2 a3 a4)
   let p14:=fun hu=>k164 hu p7
   let p15:=fun hu=>k241 hu p13
   let p16:=nn (fun hu=>k55 p14 hu p15)
   let p17:=fun hu=>k197 hu p16
   let p18:=nn (fun hu=>k566 p13 hu p17 p4 a2 a3)
   let p19:=fun hu=>k187 hu p18
   let p20:=fun hu=>k111 hu a2
   let p21:=fun hu=>k130 hu p11
   let p22:=nn (fun hu=>k2 p20 p21 hu)
   let p23:=fun hu=>k287 p22 hu
   let p24:=fun hu=>k468 hu p12 p19 p23
   let p25:=fun hu=>k471 hu a1 p19 p1 a4 p3 a0
   k85 p8 p24 p25
  have k586:c 0 = 1 → c 44 ≠ 2 → c 33 = 1 → c 27 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k252 a0 hu
   let p1:=nn (fun hu=>k38 hu p0 a4)
   let p2:=fun hu=>k286 a0 hu
   let p3:=nn (fun hu=>k554 a1 a2 hu a3 p2)
   k175 p1 p3
  have k587:c 44 ≠ 2 → c 33 = 1 → c 30 ≠ 1 → c 27 ≠ 0 → c 45 ≠ 2 → c 18 ≠ 2 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k586 hu a0 a1 a3 a5
   let p1:=nn (fun hu=>k2 a6 p0 hu)
   let p2:=fun hu=>k131 p1 hu
   let p3:=nn (fun hu=>k63 hu a2 p2)
   let p4:=fun hu=>k316 p3 hu
   let p5:=fun hu=>k538 a0 hu
   let p6:=nn (fun hu=>k92 p4 hu p5)
   let p7:=fun hu=>k298 hu p6
   let p8:=fun hu=>k161 hu p3
   let p9:=fun hu=>k191 a1 hu
   let p10:=nn (fun hu=>k85 hu p9 a0)
   let p11:=fun hu=>k270 hu p10
   let p12:=fun hu=>k287 p1 hu
   let p13:=nn (fun hu=>k72 p11 hu p12)
   let p14:=fun hu=>k323 hu p13
   let p15:=nn (fun hu=>k18 p8 p14 hu)
   let p16:=fun hu=>k141 hu p15
   let p17:=nn (fun hu=>k16 hu p7 p16)
   let p18:=nn (fun hu=>k528 p10 p12 p8 hu)
   let p19:=fun hu=>k301 p18 hu
   let p20:=nn (fun hu=>k89 hu p19 a4)
   k258 p17 p20
  have k588:c 30 = 0 → c 8 ≠ 0 → c 45 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k545 hu a2 a3 p0
   let p2:=nn (fun hu=>k16 a1 hu p1)
   let p3:=fun hu=>k316 a0 hu
   let p4:=fun hu=>k540 hu
   let p5:=nn (fun hu=>k92 p3 hu p4)
   k298 p2 p5
  have k589:c 27 ≠ 0 → c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k568 hu a1 a2 a3)
   let p1:=fun hu=>k123 p0 hu
   let p2:=nn (fun hu=>k29 hu a2 p1)
   let p3:=fun hu=>k261 hu p2
   let p4:=fun hu=>k181 a1 hu
   let p5:=fun hu=>k333 hu
   let p6:=nn (fun hu=>k585 hu a0 a1 a2 a3)
   let p7:=fun hu=>k230 p6 hu
   let p8:=nn (fun hu=>k53 p5 p7 hu)
   let p9:=fun hu=>k274 p8 hu
   let p10:=nn (fun hu=>k61 p4 hu p9)
   let p11:=nn (fun hu=>k542 hu p3 p10)
   let p12:=fun hu=>k213 hu p11
   let p13:=nn (fun hu=>k11 p3 hu p12)
   let p14:=fun hu=>k249 p13 hu
   let p15:=nn (fun hu=>k577 hu a1 a2 a3)
   let p16:=fun hu=>k241 hu p15
   let p17:=nn (fun hu=>k55 hu p14 p16)
   let p18:=fun hu=>k196 hu p17
   let p19:=fun hu=>k164 p17 hu
   let p20:=fun hu=>k584 hu a0 a1 a2 a3
   let p21:=nn (fun hu=>k68 p19 hu p20)
   let p22:=fun hu=>k295 p6 hu
   let p23:=fun hu=>k290 p15 hu
   let p24:=fun hu=>k234 p0 hu
   let p25:=fun hu=>k111 hu a1
   let p26:=nn (fun hu=>k587 hu p21 p22 a0 p23 p24 p25)
   let p27:=fun hu=>k284 hu p26
   let p28:=nn (fun hu=>k6 p18 hu p27)
   let p29:=fun hu=>k188 p28 hu
   let p30:=fun hu=>k301 p28 hu
   let p31:=nn (fun hu=>k89 hu p30 p23)
   let p32:=fun hu=>k258 hu p31
   let p33:=fun hu=>k588 hu p32 p30 p27
   let p34:=nn (fun hu=>k63 p33 p22 hu)
   let p35:=fun hu=>k163 hu p34
   let p36:=nn (fun hu=>k18 hu p29 p35)
   let p37:=fun hu=>k322 p36 hu
   let p38:=fun hu=>k131 hu p34
   let p39:=nn (fun hu=>k2 p25 hu p38)
   let p40:=fun hu=>k286 p39 hu
   let p41:=fun hu=>k272 hu p26
   k72 p37 p40 p41
  have k590:c 44 = 2 → c 27 = 0 → c 45 ≠ 2 → c 26 ≠ 2 → c 11 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k293 hu a0
   let p1:=nn (fun hu=>k481 a1 p0 hu a4)
   let p2:=fun hu=>k178 hu p1
   let p3:=nn (fun hu=>k27 p2 hu a5)
   let p4:=fun hu=>k60 p1 hu
   let p5:=fun hu=>k96 a1 hu
   let p6:=fun hu=>k331 hu
   let p7:=nn (fun hu=>k67 p5 p6 hu)
   let p8:=fun hu=>k313 p7 hu
   let p9:=nn (fun hu=>k342 a1 p8 hu p0)
   let p10:=fun hu=>k37 hu p9
   let p11:=nn (fun hu=>k494 p3 p4 hu p10)
   let p12:=fun hu=>k309 p11 hu
   let p13:=fun hu=>k203 a1 hu
   let p14:=fun hu=>k192 hu a0
   let p15:=nn (fun hu=>k68 p13 hu p14)
   let p16:=fun hu=>k165 hu p15
   let p17:=nn (fun hu=>k55 hu p16 a3)
   let p18:=fun hu=>k196 hu p17
   let p19:=fun hu=>k284 hu a0
   let p20:=nn (fun hu=>k6 p18 hu p19)
   let p21:=fun hu=>k301 p20 hu
   k89 p12 p21 a2
  have k591:c 3 = 1 → c 35 ≠ 2 → c 9 ≠ 1 → c 27 = 0 → c 45 ≠ 2 → c 11 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k7 hu a0
   let p1:=nn (fun hu=>k572 a3 p0 a1 a2 hu a5)
   let p2:=fun hu=>k178 hu p1
   let p3:=nn (fun hu=>k27 p2 hu a6)
   let p4:=fun hu=>k60 p1 hu
   let p5:=fun hu=>k301 a0 hu
   let p6:=nn (fun hu=>k89 hu p5 a4)
   let p7:=fun hu=>k309 hu p6
   let p8:=fun hu=>k328 hu
   let p9:=fun hu=>k96 a3 hu
   let p10:=fun hu=>k331 hu
   let p11:=nn (fun hu=>k67 p9 p10 hu)
   let p12:=fun hu=>k315 hu p11
   let p13:=nn (fun hu=>k41 p8 hu p12)
   let p14:=fun hu=>k107 hu p13
   k494 p3 p4 p7 p14
  have k592:c 21 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k589 hu a0 a1 a2)
   let p1:=nn (fun hu=>k577 hu a0 a1 a2)
   let p2:=fun hu=>k111 hu a0
   let p3:=fun hu=>k221 hu a0
   let p4:=fun hu=>k333 hu
   let p5:=fun hu=>k181 a0 hu
   let p6:=fun hu=>k135 hu p0
   let p7:=fun hu=>k326 hu
   let p8:=nn (fun hu=>k9 p6 p7 hu)
   let p9:=fun hu=>k138 p8 hu
   let p10:=nn (fun hu=>k568 hu a0 a1 a2)
   let p11:=fun hu=>k123 p10 hu
   let p12:=nn (fun hu=>k29 hu a1 p11)
   let p13:=fun hu=>k261 hu p12
   let p14:=fun hu=>k542 p9 p13 hu
   let p15:=nn (fun hu=>k61 p5 p14 hu)
   let p16:=fun hu=>k274 hu p15
   let p17:=nn (fun hu=>k53 p4 hu p16)
   let p18:=fun hu=>k230 hu p17
   let p19:=nn (fun hu=>k10 p3 p18 hu)
   let p20:=nn (fun hu=>k541 p19 hu)
   let p21:=fun hu=>k130 hu p20
   let p22:=nn (fun hu=>k2 p2 p21 hu)
   let p23:=fun hu=>k287 p22 hu
   let p24:=fun hu=>k162 hu p20
   let p25:=fun hu=>k290 p1 hu
   let p26:=fun hu=>k186 p10 hu
   let p27:=fun hu=>k106 p10 hu
   let p28:=fun hu=>k591 hu p23 p24 p0 p25 p26 p27
   let p29:=nn (fun hu=>k566 p1 hu p28 p9 a0 a1)
   let p30:=fun hu=>k187 hu p29
   let p31:=nn (fun hu=>k572 p0 p30 p23 p24 hu p26)
   let p32:=fun hu=>k178 hu p31
   let p33:=nn (fun hu=>k27 p32 hu p27)
   let p34:=fun hu=>k60 p31 hu
   let p35:=fun hu=>k328 hu
   let p36:=fun hu=>k96 p0 hu
   let p37:=fun hu=>k331 hu
   let p38:=nn (fun hu=>k67 p36 p37 hu)
   let p39:=fun hu=>k315 hu p38
   let p40:=nn (fun hu=>k41 p35 hu p39)
   let p41:=fun hu=>k107 hu p40
   let p42:=nn (fun hu=>k494 p33 p34 hu p41)
   let p43:=fun hu=>k218 p42 hu
   let p44:=fun hu=>k332 hu
   let p45:=fun hu=>k142 p31 hu
   let p46:=fun hu=>k329 hu
   let p47:=fun hu=>k322 p29 hu
   let p48:=nn (fun hu=>k72 p47 hu p23)
   let p49:=fun hu=>k209 hu p48
   let p50:=nn (fun hu=>k449 hu p49 p26 p0)
   let p51:=fun hu=>k207 p50 hu
   let p52:=nn (fun hu=>k84 p46 hu p51)
   let p53:=fun hu=>k200 hu p52
   let p54:=nn (fun hu=>k80 p45 p53 hu)
   let p55:=fun hu=>k168 hu p54
   let p56:=nn (fun hu=>k4 p44 hu p55)
   let p57:=fun hu=>k227 p56 hu
   let p58:=fun hu=>k325 hu
   let p59:=fun hu=>k236 p19 hu
   let p60:=nn (fun hu=>k54 p58 hu p59)
   let p61:=fun hu=>k280 p60 hu
   let p62:=fun hu=>k540 hu
   let p63:=nn (fun hu=>k92 hu p61 p62)
   let p64:=fun hu=>k297 hu p63
   let p65:=fun hu=>k309 p42 hu
   let p66:=nn (fun hu=>k89 p65 hu p25)
   let p67:=fun hu=>k259 hu p66
   let p68:=nn (fun hu=>k16 p64 p67 hu)
   let p69:=fun hu=>k160 p68 hu
   k82 p43 p57 p69
  have k593:c 42 = 2 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k160 hu a0
   let p1:=nn (fun hu=>k16 hu a1 p0)
   let p2:=fun hu=>k297 p1 hu
   let p3:=fun hu=>k334 hu
   let p4:=fun hu=>k154 hu a0
   let p5:=nn (fun hu=>k35 p3 hu p4)
   let p6:=fun hu=>k93 p5 hu
   let p7:=fun hu=>k540 hu
   k92 p2 p6 p7
  have k594:c 28 = 0 → c 40 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu
   let p1:=fun hu=>k142 a0 hu
   let p2:=nn (fun hu=>k80 p1 hu a1)
   let p3:=fun hu=>k200 p2 hu
   let p4:=fun hu=>k115 hu a0
   let p5:=nn (fun hu=>k36 p4 a2 hu)
   let p6:=fun hu=>k207 p5 hu
   k84 p0 p3 p6
  have k595:c 0 = 2 → c 30 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k131 a0 hu
   let p1:=nn (fun hu=>k63 hu a1 p0)
   let p2:=fun hu=>k294 hu p1
   let p3:=fun hu=>k113 a0 hu
   let p4:=nn (fun hu=>k45 a2 hu p3)
   let p5:=fun hu=>k222 hu p4
   let p6:=fun hu=>k541 hu a1
   k10 p2 p5 p6
  have k596:c 21 = 2 → c 27 = 0 → c 13 = 0 → c 26 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=fun hu=>k157 hu a0
   let p2:=nn (fun hu=>k492 a2 a3 hu p1 a4)
   let p3:=fun hu=>k70 p2 hu
   let p4:=nn (fun hu=>k391 a1 hu p0 p3)
   let p5:=fun hu=>k193 a2 hu
   let p6:=nn (fun hu=>k32 p5 hu p1)
   k491 p4 p6 a4
  have k597:c 22 ≠ 1 → c 11 ≠ 2 → c 27 = 0 → c 42 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k450 a0 a1 hu a2)
   let p1:=fun hu=>k178 hu p0
   let p2:=nn (fun hu=>k27 p1 hu a4)
   let p3:=fun hu=>k60 p0 hu
   let p4:=nn (fun hu=>k449 hu a0 a1 a2)
   let p5:=fun hu=>k37 hu p4
   let p6:=nn (fun hu=>k494 p2 p3 hu p5)
   let p7:=fun hu=>k218 p6 hu
   let p8:=fun hu=>k332 hu
   let p9:=nn (fun hu=>k594 p0 hu p5)
   let p10:=fun hu=>k168 hu p9
   let p11:=nn (fun hu=>k4 p8 hu p10)
   let p12:=fun hu=>k227 p11 hu
   k82 p7 p12 a3
  have k598:c 10 = 2 → c 3 ≠ 0 → c 0 ≠ 1 → c 27 = 0 → c 42 ≠ 2 → c 12 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k597 hu p0 a3 a4 a5)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k234 a0 hu
   let p4:=nn (fun hu=>k38 hu p2 p3)
   let p5:=fun hu=>k251 hu p4
   let p6:=nn (fun hu=>k2 p5 a2 hu)
   let p7:=fun hu=>k287 p6 hu
   let p8:=fun hu=>k48 hu p1
   let p9:=fun hu=>k254 hu a3
   let p10:=fun hu=>k149 p1 hu
   let p11:=nn (fun hu=>k50 p9 p10 hu)
   let p12:=fun hu=>k293 p11 hu
   let p13:=nn (fun hu=>k490 p7 p8 p12 a1 hu p10)
   let p14:=nn (fun hu=>k595 p6 hu a6)
   k162 p13 p14
  have k599:c 3 ≠ 0 → c 18 ≠ 2 → c 0 ≠ 1 → c 27 = 0 → c 42 ≠ 2 → c 14 ≠ 0 → c 10 ≠ 0 → c 12 ≠ 2 → c 21 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k598 hu a0 a2 a3 a4 a7 a8
   let p1:=nn (fun hu=>k21 a6 hu p0)
   let p2:=fun hu=>k233 p1 hu
   let p3:=nn (fun hu=>k38 hu p2 a1)
   let p4:=fun hu=>k251 hu p3
   let p5:=nn (fun hu=>k2 p4 a2 hu)
   let p6:=nn (fun hu=>k595 p5 hu a8)
   let p7:=fun hu=>k162 hu p6
   let p8:=fun hu=>k287 p5 hu
   let p9:=fun hu=>k468 hu p7 a0 p8
   let p10:=fun hu=>k175 p3 hu
   let p11:=fun hu=>k276 p1 hu
   let p12:=fun hu=>k305 p5 hu
   let p13:=nn (fun hu=>k71 hu p11 p12)
   let p14:=fun hu=>k215 p13 hu
   k486 a3 p9 p10 p8 p14
  have k600:c 30 = 1 → c 9 ≠ 0 → c 45 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k162 hu a0
   let p1:=nn (fun hu=>k18 a1 p0 hu)
   let p2:=fun hu=>k317 a0 hu
   let p3:=fun hu=>k540 hu
   let p4:=nn (fun hu=>k92 hu p2 p3)
   let p5:=fun hu=>k297 hu p4
   k564 p1 p5 a2 a3
  have k601:c 27 = 0 → c 45 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k592 hu a3 a4
   let p1:=fun hu=>k289 hu a1
   let p2:=nn (fun hu=>k75 a4 p1 hu)
   let p3:=fun hu=>k174 hu p2
   let p4:=nn (fun hu=>k29 hu a3 p3)
   let p5:=fun hu=>k241 hu p2
   let p6:=fun hu=>k596 hu a0 p4 p5 p0
   let p7:=nn (fun hu=>k45 p0 hu p6)
   let p8:=fun hu=>k112 hu p7
   let p9:=fun hu=>k193 p4 hu
   let p10:=fun hu=>k156 hu p7
   let p11:=nn (fun hu=>k32 p9 p10 hu)
   let p12:=fun hu=>k266 p11 hu
   let p13:=fun hu=>k259 hu a1
   let p14:=fun hu=>k593 hu p13
   let p15:=fun hu=>k121 hu p4
   let p16:=fun hu=>k226 hu p2
   let p17:=nn (fun hu=>k599 hu p12 p8 a0 p14 p9 p15 p16 p0 a3)
   let p18:=fun hu=>k187 p17 hu
   let p19:=fun hu=>k91 a1 hu
   let p20:=fun hu=>k600 hu p18 p19 a2
   let p21:=fun hu=>k595 hu p20 p0
   let p22:=nn (fun hu=>k2 hu p8 p21)
   let p23:=fun hu=>k251 p22 hu
   let p24:=nn (fun hu=>k38 p23 hu p12)
   let p25:=fun hu=>k176 p24 hu
   let p26:=fun hu=>k196 p17 hu
   let p27:=nn (fun hu=>k55 p26 hu p5)
   let p28:=fun hu=>k165 p27 hu
   let p29:=nn (fun hu=>k499 p4 p5 p23 p0 p28 a3 hu)
   let p30:=fun hu=>k186 p29 hu
   k597 p25 p30 a0 p14 p16
  have k602:c 3 = 0 → c 30 ≠ 1 → c 45 = 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k332 hu
   let p1:=fun hu=>k592 hu a3 a4
   let p2:=fun hu=>k289 hu a2
   let p3:=nn (fun hu=>k75 a4 p2 hu)
   let p4:=fun hu=>k174 hu p3
   let p5:=nn (fun hu=>k29 hu a3 p4)
   let p6:=fun hu=>k241 hu p3
   let p7:=fun hu=>k196 a0 hu
   let p8:=nn (fun hu=>k55 p7 hu p6)
   let p9:=fun hu=>k165 p8 hu
   let p10:=nn (fun hu=>k492 p5 p6 p9 hu p1)
   let p11:=fun hu=>k157 p10 hu
   let p12:=nn (fun hu=>k45 p1 hu p11)
   let p13:=fun hu=>k112 hu p12
   let p14:=fun hu=>k595 hu a1 p1
   let p15:=nn (fun hu=>k2 hu p13 p14)
   let p16:=fun hu=>k303 p15 hu
   let p17:=fun hu=>k251 p15 hu
   let p18:=nn (fun hu=>k499 p5 p6 p17 p1 p9 a3 hu)
   let p19:=fun hu=>k277 p18 hu
   let p20:=nn (fun hu=>k71 p16 hu p19)
   let p21:=fun hu=>k216 p20 hu
   let p22:=fun hu=>k266 p10 hu
   let p23:=nn (fun hu=>k38 p17 hu p22)
   let p24:=fun hu=>k176 p23 hu
   let p25:=fun hu=>k285 p15 hu
   let p26:=fun hu=>k187 a0 hu
   let p27:=fun hu=>k129 p15 hu
   let p28:=nn (fun hu=>k63 p27 a1 hu)
   let p29:=fun hu=>k163 hu p28
   let p30:=nn (fun hu=>k18 p26 hu p29)
   let p31:=fun hu=>k323 p30 hu
   let p32:=nn (fun hu=>k72 p25 p31 hu)
   let p33:=fun hu=>k210 hu p32
   let p34:=nn (fun hu=>k47 hu p24 p33)
   let p35:=fun hu=>k148 p34 hu
   let p36:=fun hu=>k282 a0 hu
   let p37:=fun hu=>k272 p32 hu
   let p38:=nn (fun hu=>k85 p36 hu p37)
   let p39:=fun hu=>k292 hu p38
   let p40:=nn (fun hu=>k50 p35 p39 hu)
   let p41:=fun hu=>k100 p40 hu
   let p42:=nn (fun hu=>k77 hu p21 p41)
   let p43:=fun hu=>k186 p18 hu
   let p44:=nn (fun hu=>k574 p42 hu p43)
   let p45:=fun hu=>k328 hu
   let p46:=fun hu=>k312 hu p42
   let p47:=fun hu=>k331 hu
   let p48:=nn (fun hu=>k67 p46 p47 hu)
   let p49:=fun hu=>k315 hu p48
   let p50:=nn (fun hu=>k41 p45 hu p49)
   let p51:=fun hu=>k107 hu p50
   let p52:=nn (fun hu=>k594 p44 hu p51)
   let p53:=fun hu=>k168 hu p52
   let p54:=nn (fun hu=>k4 p0 hu p53)
   let p55:=fun hu=>k178 hu p44
   let p56:=fun hu=>k226 hu p3
   let p57:=nn (fun hu=>k27 p55 hu p56)
   let p58:=fun hu=>k60 p44 hu
   let p59:=nn (fun hu=>k494 p57 p58 hu p51)
   let p60:=fun hu=>k218 p59 hu
   let p61:=fun hu=>k259 hu a2
   let p62:=fun hu=>k593 hu p61
   let p63:=nn (fun hu=>k82 p60 hu p62)
   k227 p54 p63
  have k603:c 38 = 0 → c 11 ≠ 2 → c 42 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k332 hu
   let p1:=nn (fun hu=>k574 a0 hu a1)
   let p2:=fun hu=>k328 hu
   let p3:=fun hu=>k312 hu a0
   let p4:=fun hu=>k331 hu
   let p5:=nn (fun hu=>k67 p3 p4 hu)
   let p6:=fun hu=>k315 hu p5
   let p7:=nn (fun hu=>k41 p2 hu p6)
   let p8:=fun hu=>k107 hu p7
   let p9:=nn (fun hu=>k594 p1 hu p8)
   let p10:=fun hu=>k168 hu p9
   let p11:=nn (fun hu=>k4 p0 hu p10)
   let p12:=fun hu=>k178 hu p1
   let p13:=nn (fun hu=>k27 p12 hu a3)
   let p14:=fun hu=>k60 p1 hu
   let p15:=nn (fun hu=>k494 p13 p14 hu p8)
   let p16:=fun hu=>k218 p15 hu
   let p17:=nn (fun hu=>k82 p16 hu a2)
   k227 p11 p17
  have k604:c 18 = 1 → c 38 ≠ 0 → c 34 ≠ 2 → c 35 ≠ 1 → c 44 ≠ 2 → c 0 ≠ 2 → c 27 ≠ 0 → c 13 = 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=fun hu=>k252 hu a0
   let p2:=nn (fun hu=>k2 hu p1 a5)
   let p3:=fun hu=>k285 p2 hu
   let p4:=nn (fun hu=>k72 p3 a3 hu)
   let p5:=fun hu=>k210 hu p4
   let p6:=nn (fun hu=>k47 hu p0 p5)
   let p7:=fun hu=>k148 p6 hu
   let p8:=fun hu=>k303 p2 hu
   let p9:=nn (fun hu=>k71 p8 hu a2)
   let p10:=fun hu=>k216 p9 hu
   let p11:=nn (fun hu=>k77 a1 p10 hu)
   let p12:=fun hu=>k100 hu p11
   let p13:=nn (fun hu=>k50 p7 hu p12)
   let p14:=fun hu=>k292 p13 hu
   let p15:=nn (fun hu=>k85 hu p14 a4)
   let p16:=fun hu=>k190 hu p15
   let p17:=fun hu=>k193 a7 hu
   let p18:=fun hu=>k265 hu a0
   let p19:=nn (fun hu=>k32 p17 p18 hu)
   let p20:=fun hu=>k157 p19 hu
   let p21:=nn (fun hu=>k45 a8 hu p20)
   let p22:=fun hu=>k222 hu p21
   let p23:=fun hu=>k478 a7 hu p20 p22
   let p24:=fun hu=>k335 hu a6 p23
   let p25:=fun hu=>k255 p13 hu
   let p26:=nn (fun hu=>k58 a6 p25 hu)
   let p27:=fun hu=>k205 p26 hu
   k68 p16 p24 p27
  have k605:c 18 = 0 → c 35 ≠ 1 → c 44 ≠ 2 → c 0 ≠ 2 → c 27 ≠ 0 → c 13 = 0 → c 26 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k175 a0 hu
   let p1:=fun hu=>k554 a2 hu p0 a4 a1
   let p2:=nn (fun hu=>k492 a5 a6 p1 hu a7)
   let p3:=fun hu=>k251 hu a0
   let p4:=nn (fun hu=>k2 p3 hu a3)
   let p5:=fun hu=>k112 p4 hu
   let p6:=nn (fun hu=>k45 a7 p5 hu)
   k157 p2 p6
  have k606:c 18 = 2 → c 18 ≠ 0 → c 35 ≠ 1 → c 27 ≠ 0 → c 45 = 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k289 hu a4
   let p1:=nn (fun hu=>k75 a6 p0 hu)
   let p2:=fun hu=>k174 hu p1
   let p3:=nn (fun hu=>k29 hu a5 p2)
   let p4:=fun hu=>k121 hu p3
   let p5:=fun hu=>k234 hu a0
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k568 p5 hu a5 a6
   let p8:=fun hu=>k241 hu p1
   let p9:=nn (fun hu=>k532 a0 a5 a1 p7 p8 hu a6)
   let p10:=fun hu=>k165 hu p9
   let p11:=fun hu=>k70 p9 hu
   let p12:=nn (fun hu=>k551 a4 p10 a3 p11 hu a2 a6)
   k185 p6 p12
  have k607:c 35 ≠ 1 → c 44 ≠ 2 → c 0 ≠ 2 → c 27 ≠ 0 → c 45 = 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k289 hu a4
   let p1:=nn (fun hu=>k75 a6 p0 hu)
   let p2:=fun hu=>k174 hu p1
   let p3:=nn (fun hu=>k29 hu a5 p2)
   let p4:=fun hu=>k241 hu p1
   let p5:=fun hu=>k592 hu a5 a6
   let p6:=fun hu=>k605 hu a0 a1 a2 a3 p3 p4 p5
   let p7:=fun hu=>k606 hu p6 a0 a3 a4 a5 a6
   let p8:=nn (fun hu=>k38 p6 hu p7)
   let p9:=fun hu=>k193 p3 hu
   let p10:=nn (fun hu=>k438 p8 p9 hu a5)
   let p11:=fun hu=>k186 p10 hu
   let p12:=fun hu=>k259 hu a4
   let p13:=fun hu=>k593 hu p12
   let p14:=fun hu=>k226 hu p1
   let p15:=fun hu=>k603 hu p11 p13 p14
   let p16:=fun hu=>k277 p10 hu
   k604 p8 p15 p16 a0 a1 a2 a3 p3 p5
  have k608:c 18 = 1 → c 44 = 0 → c 9 ≠ 1 → c 35 ≠ 2 → c 3 ≠ 0 → c 27 ≠ 0 → c 42 ≠ 2 → c 12 ≠ 2 → c 13 ≠ 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k29 hu a9 a8)
   let p1:=fun hu=>k193 p0 hu
   let p2:=nn (fun hu=>k438 a0 p1 hu a9)
   let p3:=fun hu=>k186 p2 hu
   let p4:=fun hu=>k603 hu p3 a6 a7
   let p5:=nn (fun hu=>k474 hu a1 p3 a3 p4)
   let p6:=fun hu=>k592 hu a9 a10
   let p7:=fun hu=>k265 hu a0
   let p8:=nn (fun hu=>k32 p1 p7 hu)
   let p9:=fun hu=>k157 p8 hu
   let p10:=nn (fun hu=>k45 p6 hu p9)
   let p11:=fun hu=>k222 hu p10
   let p12:=nn (fun hu=>k521 p0 a0 a8 a4 a10 a2 a5 hu p11)
   k52 p5 p12
  have k609:c 30 ≠ 1 → c 45 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k602 hu a0 a1 a3 a4
   let p1:=nn (fun hu=>k6 p0 a2 hu)
   let p2:=fun hu=>k284 p1 hu
   let p3:=fun hu=>k592 hu a3 a4
   let p4:=fun hu=>k595 hu a0 p3
   let p5:=fun hu=>k601 hu a1 a2 a3 a4
   let p6:=nn (fun hu=>k607 hu p2 p4 p5 a1 a3 a4)
   let p7:=fun hu=>k209 hu p6
   let p8:=fun hu=>k286 hu p6
   let p9:=nn (fun hu=>k2 hu p8 p4)
   let p10:=fun hu=>k251 p9 hu
   let p11:=fun hu=>k271 p6 hu
   let p12:=nn (fun hu=>k85 hu p11 p2)
   let p13:=fun hu=>k323 hu p6
   let p14:=fun hu=>k74 p6 hu
   let p15:=fun hu=>k259 hu a1
   let p16:=fun hu=>k593 hu p15
   let p17:=fun hu=>k289 hu a1
   let p18:=nn (fun hu=>k75 a4 p17 hu)
   let p19:=fun hu=>k226 hu p18
   let p20:=fun hu=>k174 hu p18
   let p21:=fun hu=>k608 hu p12 p13 p14 p0 p5 p16 p19 p20 a3 a4
   let p22:=nn (fun hu=>k38 p10 p21 hu)
   let p23:=fun hu=>k177 p22 hu
   let p24:=nn (fun hu=>k47 hu p7 p23)
   let p25:=nn (fun hu=>k29 hu a3 p20)
   let p26:=fun hu=>k121 hu p25
   let p27:=fun hu=>k234 hu p22
   let p28:=nn (fun hu=>k21 p26 hu p27)
   let p29:=fun hu=>k185 p28 hu
   let p30:=fun hu=>k198 p1 hu
   let p31:=fun hu=>k266 hu p22
   let p32:=nn (fun hu=>k492 p25 p30 hu p31 p3)
   let p33:=nn (fun hu=>k495 p32 p2 p5 hu)
   let p34:=fun hu=>k52 p33 hu
   let p35:=fun hu=>k343 hu p5 p34
   k352 p24 p29 p35 p34
  have k610:c 18 ≠ 0 → c 11 ≠ 1 → c 10 ≠ 2 → c 35 = 1 → c 18 ≠ 1 → c 44 ≠ 2 → c 27 ≠ 0 → c 26 ≠ 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k38 a0 a4 hu)
   let p1:=fun hu=>k568 a2 hu a8 a9
   let p2:=nn (fun hu=>k532 p0 a8 a0 p1 a7 hu a9)
   let p3:=fun hu=>k209 hu a3
   let p4:=fun hu=>k177 p0 hu
   let p5:=nn (fun hu=>k47 hu p3 p4)
   let p6:=fun hu=>k74 a3 hu
   let p7:=nn (fun hu=>k411 p5 p6 a1 hu a6 a5)
   k70 p2 p7
  have k611:c 10 ≠ 2 → c 35 = 1 → c 18 ≠ 1 → c 44 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 1 → c 27 ≠ 0 → c 42 ≠ 2 → c 10 ≠ 0 → c 26 ≠ 2 → c 12 ≠ 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k271 a1 hu
   let p1:=nn (fun hu=>k85 hu p0 a3)
   let p2:=nn (fun hu=>k21 a8 hu a0)
   let p3:=fun hu=>k105 p2 hu
   let p4:=nn (fun hu=>k27 hu p3 a10)
   let p5:=fun hu=>k178 p4 hu
   let p6:=fun hu=>k185 p2 hu
   let p7:=nn (fun hu=>k610 hu p6 a0 a1 a2 a3 a6 a9 a11 a12)
   let p8:=fun hu=>k175 p7 hu
   let p9:=fun hu=>k209 hu a1
   let p10:=nn (fun hu=>k47 p8 p9 hu)
   let p11:=fun hu=>k126 hu p10
   let p12:=fun hu=>k251 hu p7
   let p13:=nn (fun hu=>k2 p12 a5 hu)
   let p14:=fun hu=>k74 a1 hu
   let p15:=nn (fun hu=>k421 p1 p14 p8 hu)
   let p16:=fun hu=>k52 p15 hu
   let p17:=fun hu=>k343 hu a6 p16
   k479 p1 a12 p5 p11 p13 p17 a4
  have k612:c 35 = 1 → c 18 ≠ 1 → c 44 ≠ 2 → c 5 ≠ 1 → c 0 ≠ 1 → c 27 ≠ 0 → c 42 ≠ 2 → c 13 = 0 → c 26 ≠ 2 → c 12 ≠ 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=nn (fun hu=>k85 hu p0 a2)
   let p2:=fun hu=>k190 hu p1
   let p3:=fun hu=>k121 hu a7
   let p4:=nn (fun hu=>k611 hu a0 a1 a2 a3 a4 a5 a6 p3 a8 a9 a10 a11)
   let p5:=fun hu=>k234 p4 hu
   let p6:=nn (fun hu=>k38 hu a1 p5)
   let p7:=fun hu=>k251 hu p6
   let p8:=nn (fun hu=>k2 p7 a4 hu)
   let p9:=fun hu=>k113 p8 hu
   let p10:=fun hu=>k478 a7 hu p9 a3
   let p11:=fun hu=>k335 hu a5 p10
   let p12:=fun hu=>k74 a0 hu
   let p13:=fun hu=>k175 p6 hu
   let p14:=nn (fun hu=>k421 p1 p12 p13 hu)
   let p15:=fun hu=>k255 p14 hu
   let p16:=nn (fun hu=>k58 a5 p15 hu)
   let p17:=fun hu=>k205 p16 hu
   k68 p2 p11 p17
  have k613:c 35 ≠ 1 → c 44 ≠ 2 → c 35 ≠ 0 → c 27 ≠ 0 → c 45 = 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k72 a2 a0 hu)
   let p1:=fun hu=>k287 hu p0
   k607 a0 a1 p1 a3 a4 a5 a6
  have k614:c 45 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k609 hu a0 a1 a2 a3)
   let p1:=fun hu=>k91 a0 hu
   let p2:=nn (fun hu=>k600 p0 hu p1 a1)
   let p3:=fun hu=>k187 hu p2
   let p4:=nn (fun hu=>k6 p3 a1 hu)
   let p5:=fun hu=>k284 p4 hu
   let p6:=fun hu=>k322 p2 hu
   let p7:=fun hu=>k601 hu a0 a1 a2 a3
   let p8:=nn (fun hu=>k613 hu p5 p6 p7 a0 a2 a3)
   let p9:=fun hu=>k295 hu p0
   let p10:=fun hu=>k130 hu p0
   let p11:=fun hu=>k259 hu a0
   let p12:=fun hu=>k593 hu p11
   let p13:=fun hu=>k289 hu a0
   let p14:=nn (fun hu=>k75 a3 p13 hu)
   let p15:=fun hu=>k174 hu p14
   let p16:=nn (fun hu=>k29 hu a2 p15)
   let p17:=fun hu=>k241 hu p14
   let p18:=fun hu=>k226 hu p14
   let p19:=nn (fun hu=>k612 p8 hu p5 p9 p10 p7 p12 p16 p17 p18 a2 a3)
   let p20:=fun hu=>k271 p8 hu
   let p21:=nn (fun hu=>k85 hu p20 p5)
   let p22:=fun hu=>k162 hu p0
   let p23:=fun hu=>k74 p8 hu
   k608 p19 p21 p22 p23 p3 p7 p12 p18 p15 a2 a3
  have k615:c 12 ≠ 2 → c 42 ≠ 2 → c 27 ≠ 0 → c 44 = 0 → c 9 ≠ 1 → c 35 ≠ 2 → c 18 = 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k233 hu a6
   let p1:=fun hu=>k282 hu a3
   let p2:=nn (fun hu=>k608 a6 a3 a4 a5 p1 a2 a1 a0 hu a7 a8)
   let p3:=fun hu=>k123 hu p2
   let p4:=nn (fun hu=>k21 hu p0 p3)
   let p5:=fun hu=>k104 p4 hu
   let p6:=fun hu=>k174 p2 hu
   let p7:=nn (fun hu=>k75 a8 hu p6)
   let p8:=fun hu=>k225 hu p7
   k27 p5 p8 a0
  have k616:c 12 = 2 → c 27 ≠ 0 → c 20 ≠ 0 → c 26 ≠ 2 → c 44 ≠ 2 → c 18 = 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k233 hu a5
   let p1:=fun hu=>k106 hu a0
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k39 hu a5
   let p4:=fun hu=>k568 p1 hu a6 a7
   let p5:=nn (fun hu=>k533 p1 a6 p3 p4 a3 hu a7)
   let p6:=nn (fun hu=>k495 p5 a4 a1 hu)
   let p7:=fun hu=>k52 p6 hu
   let p8:=fun hu=>k343 hu a1 p7
   let p9:=fun hu=>k99 p6 hu
   let p10:=nn (fun hu=>k77 p8 p9 hu)
   let p11:=fun hu=>k171 hu p10
   let p12:=fun hu=>k28 hu a0
   let p13:=nn (fun hu=>k336 p2 p11 p12 hu)
   let p14:=fun hu=>k217 hu p10
   let p15:=fun hu=>k321 a0 hu
   let p16:=nn (fun hu=>k42 a2 hu p15)
   let p17:=fun hu=>k133 p16 hu
   k465 p13 p8 p14 p0 p17
  have k617:c 27 ≠ 0 → c 45 = 0 → c 26 ≠ 2 → c 44 = 0 → c 9 ≠ 1 → c 35 ≠ 2 → c 44 ≠ 2 → c 18 = 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k309 hu a1
   let p1:=fun hu=>k616 hu a0 p0 a2 a6 a7 a8 a9
   let p2:=nn (fun hu=>k615 p1 hu a0 a3 a4 a5 a7 a8 a9)
   let p3:=fun hu=>k220 hu p2
   let p4:=nn (fun hu=>k42 p0 hu p3)
   let p5:=fun hu=>k320 hu p4
   let p6:=nn (fun hu=>k27 hu p5 p1)
   let p7:=fun hu=>k104 hu p6
   let p8:=fun hu=>k233 hu a7
   let p9:=nn (fun hu=>k21 p7 p8 hu)
   let p10:=fun hu=>k123 p9 hu
   let p11:=nn (fun hu=>k29 hu a8 p10)
   let p12:=fun hu=>k282 hu a3
   let p13:=fun hu=>k186 p9 hu
   let p14:=fun hu=>k178 p6 hu
   let p15:=fun hu=>k574 hu p14 p13
   let p16:=nn (fun hu=>k474 hu a3 p13 a5 p15)
   let p17:=fun hu=>k52 p16 hu
   let p18:=nn (fun hu=>k521 p11 a7 p10 p12 a9 a4 a0 p17 hu)
   let p19:=fun hu=>k592 hu a8 a9
   let p20:=fun hu=>k193 p11 hu
   let p21:=fun hu=>k265 hu a7
   let p22:=nn (fun hu=>k32 p20 p21 hu)
   let p23:=fun hu=>k157 p22 hu
   let p24:=nn (fun hu=>k45 p19 hu p23)
   k222 p18 p24
  have k618:c 35 = 1 → c 44 ≠ 2 → c 18 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k176 a2 hu
   let p1:=fun hu=>k592 hu a4 a5
   let p2:=fun hu=>k614 hu a3 a4 a5
   let p3:=fun hu=>k271 a0 hu
   let p4:=nn (fun hu=>k85 hu p3 a1)
   let p5:=fun hu=>k282 hu p4
   let p6:=nn (fun hu=>k6 p5 a3 hu)
   let p7:=fun hu=>k302 p6 hu
   let p8:=nn (fun hu=>k89 hu p2 p7)
   let p9:=fun hu=>k198 p6 hu
   let p10:=fun hu=>k323 hu a0
   let p11:=fun hu=>k74 a0 hu
   let p12:=nn (fun hu=>k617 hu p8 p9 p4 p10 p11 a1 a2 a4 a5)
   let p13:=fun hu=>k502 hu p1 p12 a5
   let p14:=nn (fun hu=>k29 hu a4 p13)
   let p15:=fun hu=>k193 p14 hu
   let p16:=nn (fun hu=>k438 a2 p15 hu a4)
   let p17:=fun hu=>k186 p16 hu
   let p18:=nn (fun hu=>k450 p0 p17 hu p12)
   let p19:=fun hu=>k178 hu p18
   let p20:=fun hu=>k60 p18 hu
   let p21:=fun hu=>k309 hu p8
   let p22:=fun hu=>k328 hu
   let p23:=fun hu=>k96 p12 hu
   let p24:=fun hu=>k331 hu
   let p25:=nn (fun hu=>k67 p23 p24 hu)
   let p26:=fun hu=>k315 hu p25
   let p27:=nn (fun hu=>k41 p22 hu p26)
   let p28:=fun hu=>k107 hu p27
   let p29:=fun hu=>k494 hu p20 p21 p28
   let p30:=fun hu=>k106 p16 hu
   k27 p19 p29 p30
  have k619:c 1 ≠ 1 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k4 hu a0 a1)
   k332 p0
  have k620:c 4 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k9 a0 hu a1)
   k326 p0
  have k621:c 15 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k35 hu a0 a1)
   k334 p0
  have k622:c 19 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k41 hu a0 a1)
   k328 p0
  have k623:c 24 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k53 hu a0 a1)
   k333 p0
  have k624:c 32 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k67 a0 hu a1)
   k331 p0
  have k625:c 43 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k84 hu a0 a1)
   k329 p0
  have k626:c 46 ≠ 0 → c 46 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k92 a0 a1 hu)
   k540 p0
  have k627:c 27 = 0 → c 18 = 1 → c 45 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k176 a1 hu
   let p1:=fun hu=>k592 hu a3 a4
   let p2:=fun hu=>k502 hu p1 a0 a4
   let p3:=nn (fun hu=>k29 hu a3 p2)
   let p4:=fun hu=>k193 p3 hu
   let p5:=nn (fun hu=>k438 a1 p4 hu a3)
   let p6:=fun hu=>k186 p5 hu
   let p7:=nn (fun hu=>k450 p0 p6 hu a0)
   let p8:=fun hu=>k178 hu p7
   let p9:=fun hu=>k106 p5 hu
   let p10:=nn (fun hu=>k27 p8 hu p9)
   let p11:=fun hu=>k60 p7 hu
   let p12:=fun hu=>k96 a0 hu
   let p13:=nn (fun hu=>k624 p12 hu)
   let p14:=fun hu=>k315 hu p13
   let p15:=nn (fun hu=>k622 hu p14)
   let p16:=fun hu=>k107 hu p15
   let p17:=nn (fun hu=>k494 p10 p11 hu p16)
   let p18:=nn (fun hu=>k387 p5 a3 p8 hu)
   let p19:=fun hu=>k290 p18 hu
   let p20:=nn (fun hu=>k89 hu a2 p19)
   k309 p17 p20
  have k628:c 20 = 0 → c 10 = 2 → c 45 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k319 hu a0
   let p1:=nn (fun hu=>k387 a1 a3 p0 hu)
   let p2:=fun hu=>k309 a0 hu
   let p3:=nn (fun hu=>k89 p2 a2 hu)
   k290 p1 p3
  have k629:c 45 = 2 → c 13 = 0 → c 18 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k193 a1 hu
   let p1:=fun hu=>k265 hu a2
   let p2:=nn (fun hu=>k32 p0 p1 hu)
   let p3:=fun hu=>k157 p2 hu
   let p4:=fun hu=>k302 hu a0
   let p5:=nn (fun hu=>k6 hu a3 p4)
   let p6:=fun hu=>k196 p5 hu
   let p7:=fun hu=>k244 hu p2
   let p8:=fun hu=>k290 hu a0
   let p9:=nn (fun hu=>k423 p6 p7 p0 hu a4 p8)
   let p10:=fun hu=>k166 p9 hu
   let p11:=fun hu=>k91 hu a0
   let p12:=fun hu=>k627 hu a2 p11 a4 a5
   let p13:=fun hu=>k592 hu a4 a5
   let p14:=nn (fun hu=>k45 p13 hu p3)
   let p15:=fun hu=>k222 hu p14
   k415 p0 p3 p10 p12 a4 p8 p15
  have k630:c 0 = 2 → c 45 ≠ 2 → c 35 ≠ 1 → c 3 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k595 a0 hu a4)
   let p1:=nn (fun hu=>k600 p0 hu a1 a3)
   let p2:=fun hu=>k287 a0 hu
   let p3:=nn (fun hu=>k72 hu a2 p2)
   k322 p1 p3
  have k631:c 13 = 0 → c 12 ≠ 2 → c 44 ≠ 2 → c 18 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k438 a3 p0 hu a5)
   let p2:=fun hu=>k277 p1 hu
   let p3:=fun hu=>k618 hu a2 a3 a4 a5 a6
   let p4:=fun hu=>k629 hu a0 a3 a4 a5 a6
   let p5:=fun hu=>k592 hu a5 a6
   let p6:=fun hu=>k630 hu p4 p3 a4 p5
   let p7:=fun hu=>k614 hu a4 a5 a6
   let p8:=fun hu=>k627 hu a3 p7 a5 a6
   let p9:=nn (fun hu=>k604 a3 hu p2 p3 a2 p6 p8 a0 p5)
   let p10:=fun hu=>k186 p1 hu
   let p11:=nn (fun hu=>k574 p9 hu p10)
   let p12:=fun hu=>k178 hu p11
   let p13:=nn (fun hu=>k27 p12 hu a1)
   let p14:=fun hu=>k628 hu p1 p7 a5
   let p15:=nn (fun hu=>k603 p9 p10 hu a1)
   let p16:=fun hu=>k220 hu p15
   let p17:=nn (fun hu=>k42 p14 hu p16)
   k320 p13 p17
  have k632:c 12 ≠ 2 → c 44 ≠ 2 → c 18 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k233 hu a2
   let p1:=fun hu=>k631 hu a0 a1 a2 a3 a4 a5
   let p2:=nn (fun hu=>k29 p1 a4 hu)
   let p3:=fun hu=>k123 hu p2
   let p4:=nn (fun hu=>k21 hu p0 p3)
   let p5:=fun hu=>k104 p4 hu
   let p6:=fun hu=>k174 p2 hu
   let p7:=nn (fun hu=>k75 a5 hu p6)
   let p8:=fun hu=>k225 hu p7
   k27 p5 p8 a0
  have k633:c 45 = 0 → c 44 ≠ 2 → c 18 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k632 hu a1 a2 a3 a4 a5)
   let p1:=fun hu=>k90 a0 hu
   let p2:=fun hu=>k627 hu a2 p1 a4 a5
   let p3:=fun hu=>k309 hu a0
   let p4:=fun hu=>k300 hu a0
   let p5:=nn (fun hu=>k6 p4 a3 hu)
   let p6:=fun hu=>k198 p5 hu
   k616 p0 p2 p3 p6 a1 a2 a4 a5
  have k634:c 38 = 0 → c 26 ≠ 0 → c 9 ≠ 0 → c 3 ≠ 2 → c 8 ≠ 2 → c 12 ≠ 1 → c 44 ≠ 2 → c 27 ≠ 0 → c 22 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k463 a7 a0 hu a8 a1 a6 a3)
   let p1:=fun hu=>k324 hu p0
   let p2:=nn (fun hu=>k18 a2 hu p1)
   let p3:=fun hu=>k140 hu p2
   let p4:=nn (fun hu=>k16 hu p3 a4)
   let p5:=fun hu=>k312 hu a0
   let p6:=nn (fun hu=>k624 p5 hu)
   let p7:=fun hu=>k315 hu p6
   let p8:=nn (fun hu=>k622 hu p7)
   let p9:=fun hu=>k107 hu p8
   let p10:=fun hu=>k593 hu p3
   k544 p4 p9 a9 p10 a5
  have k635:c 34 ≠ 2 → c 42 ≠ 1 → c 38 ≠ 0 → c 13 = 2 → c 10 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k467 hu a4 a0 a2
   k519 a3 a5 a4 a0 p0 a2 a1
  have k636:c 34 = 2 → c 38 ≠ 0 → c 3 = 0 → c 3 ≠ 2 → c 12 ≠ 1 → c 44 ≠ 2 → c 0 ≠ 1 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k187 a2 hu
   let p1:=fun hu=>k217 a0 hu
   let p2:=nn (fun hu=>k77 a1 hu p1)
   let p3:=fun hu=>k170 hu p2
   let p4:=nn (fun hu=>k556 p0 a3 a7 hu p3 a4)
   let p5:=fun hu=>k305 hu a0
   let p6:=nn (fun hu=>k2 hu a6 p5)
   let p7:=fun hu=>k282 a2 hu
   let p8:=nn (fun hu=>k85 p7 hu a5)
   let p9:=fun hu=>k271 hu p8
   let p10:=nn (fun hu=>k405 p6 p0 p9 hu)
   k163 p4 p10
  have k637:c 44 ≠ 2 → c 18 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k252 hu a1
   let p1:=fun hu=>k633 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k614 hu a2 a3 a4
   let p3:=nn (fun hu=>k89 p1 p2 hu)
   let p4:=fun hu=>k629 p3 hu a1 a2 a3 a4
   let p5:=nn (fun hu=>k29 p4 a3 hu)
   let p6:=fun hu=>k233 hu a1
   let p7:=fun hu=>k302 hu p3
   let p8:=nn (fun hu=>k6 hu a2 p7)
   let p9:=fun hu=>k196 p8 hu
   let p10:=fun hu=>k187 p8 hu
   let p11:=fun hu=>k260 hu p3
   let p12:=nn (fun hu=>k632 hu a0 a1 a2 a3 a4)
   let p13:=fun hu=>k28 hu p12
   let p14:=fun hu=>k627 hu a1 p2 a3 a4
   let p15:=fun hu=>k176 a1 hu
   let p16:=fun hu=>k634 hu p9 p10 p7 p11 p13 a0 p14 p15 p2
   let p17:=fun hu=>k636 hu p16 p8 p7 p13 a0 p0 p2
   let p18:=fun hu=>k467 hu p6 p17 p16
   let p19:=nn (fun hu=>k519 p5 a4 p6 p17 p18 p16 hu)
   let p20:=fun hu=>k159 hu p19
   let p21:=nn (fun hu=>k16 hu p20 p11)
   let p22:=fun hu=>k297 p21 hu
   let p23:=nn (fun hu=>k626 p22 hu)
   let p24:=fun hu=>k317 hu p23
   let p25:=fun hu=>k592 hu a3 a4
   let p26:=fun hu=>k595 hu p24 p25
   let p27:=nn (fun hu=>k2 hu p0 p26)
   let p28:=fun hu=>k618 hu a0 a1 a2 a3 a4
   let p29:=fun hu=>k282 p8 hu
   let p30:=nn (fun hu=>k85 p29 hu a0)
   let p31:=fun hu=>k292 hu p30
   let p32:=fun hu=>k106 hu p12
   let p33:=nn (fun hu=>k21 hu p6 p32)
   let p34:=fun hu=>k275 p33 hu
   let p35:=nn (fun hu=>k71 p34 hu p17)
   let p36:=fun hu=>k216 p35 hu
   let p37:=nn (fun hu=>k77 p16 p36 hu)
   let p38:=fun hu=>k100 hu p37
   let p39:=nn (fun hu=>k50 hu p31 p38)
   let p40:=fun hu=>k148 hu p39
   let p41:=nn (fun hu=>k47 p40 p15 hu)
   let p42:=fun hu=>k210 p41 hu
   let p43:=nn (fun hu=>k72 hu p28 p42)
   k285 p27 p43
  have k638:c 30 ≠ 1 → c 9 ≠ 0 → c 35 ≠ 2 → c 0 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k595 hu a0 a4
   let p1:=nn (fun hu=>k2 hu a3 p0)
   let p2:=fun hu=>k285 p1 hu
   let p3:=nn (fun hu=>k72 p2 hu a2)
   let p4:=fun hu=>k323 hu p3
   let p5:=fun hu=>k129 p1 hu
   let p6:=nn (fun hu=>k63 p5 a0 hu)
   let p7:=fun hu=>k163 hu p6
   k18 a1 p4 p7
  have k639:c 18 = 1 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k637 hu a0 a1 a2 a3)
   let p1:=fun hu=>k192 hu p0
   let p2:=fun hu=>k614 hu a1 a2 a3
   let p3:=fun hu=>k627 hu a0 p2 a2 a3
   let p4:=fun hu=>k284 hu p0
   let p5:=nn (fun hu=>k6 hu a1 p4)
   let p6:=fun hu=>k300 p5 hu
   let p7:=nn (fun hu=>k89 p6 p2 hu)
   let p8:=fun hu=>k290 hu p7
   let p9:=fun hu=>k187 p5 hu
   let p10:=fun hu=>k272 hu p0
   let p11:=fun hu=>k252 hu a0
   let p12:=fun hu=>k592 hu a2 a3
   let p13:=nn (fun hu=>k638 hu p9 p10 p11 p12)
   let p14:=fun hu=>k295 hu p13
   let p15:=nn (fun hu=>k417 a0 hu p1 p3 a2 p8 p14)
   let p16:=fun hu=>k184 p15 hu
   let p17:=fun hu=>k293 hu p0
   let p18:=fun hu=>k343 hu p3 p17
   let p19:=fun hu=>k317 p13 hu
   let p20:=nn (fun hu=>k626 hu p19)
   let p21:=fun hu=>k297 hu p20
   let p22:=fun hu=>k545 hu p2 p4 p9
   let p23:=nn (fun hu=>k16 p21 hu p22)
   let p24:=fun hu=>k159 p23 hu
   let p25:=fun hu=>k629 p7 hu a0 a1 a2 a3
   let p26:=nn (fun hu=>k29 p25 a2 hu)
   let p27:=fun hu=>k233 hu a0
   let p28:=nn (fun hu=>k635 hu p24 p18 p26 p27 a3)
   let p29:=fun hu=>k217 p28 hu
   let p30:=nn (fun hu=>k77 p18 hu p29)
   let p31:=fun hu=>k170 hu p30
   let p32:=nn (fun hu=>k24 p16 p31 hu)
   let p33:=fun hu=>k352 hu p31 p18 p17
   let p34:=fun hu=>k176 a0 hu
   let p35:=nn (fun hu=>k47 p33 p34 hu)
   k126 p32 p35
  have k640:c 10 ≠ 1 → c 13 = 2 → c 22 ≠ 1 → c 38 ≠ 0 → c 42 ≠ 1 → c 23 ≠ 2 → c 18 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k635 hu a4 a3 a1 a0 a7)
   let p1:=fun hu=>k217 p0 hu
   let p2:=nn (fun hu=>k77 a3 hu p1)
   let p3:=fun hu=>k170 hu p2
   let p4:=fun hu=>k352 hu p3 a3 a5
   let p5:=fun hu=>k123 hu a1
   let p6:=nn (fun hu=>k21 hu a0 p5)
   let p7:=fun hu=>k232 p6 hu
   let p8:=nn (fun hu=>k38 p7 a6 hu)
   let p9:=fun hu=>k177 p8 hu
   k47 p4 a2 p9
  have k641:c 0 = 2 → c 27 ≠ 0 → c 5 ≠ 1 → c 36 ≠ 2 → c 33 ≠ 2 → c 18 ≠ 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k113 a0 hu
   let p1:=nn (fun hu=>k415 hu p0 a4 a1 a6 a3 a2)
   let p2:=fun hu=>k253 a0 hu
   let p3:=nn (fun hu=>k38 hu a5 p2)
   k264 p1 p3
  have k642:c 27 ≠ 0 → c 42 ≠ 1 → c 0 ≠ 1 → c 36 ≠ 2 → c 9 ≠ 0 → c 44 = 2 → c 18 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k272 hu a5
   let p1:=fun hu=>k592 hu a7 a8
   let p2:=nn (fun hu=>k638 hu a4 p0 a2 p1)
   let p3:=fun hu=>k295 hu p2
   let p4:=fun hu=>k192 hu a5
   let p5:=fun hu=>k641 hu a0 p3 a3 p4 a6 a7
   let p6:=nn (fun hu=>k2 hu a2 p5)
   let p7:=fun hu=>k293 hu a5
   let p8:=fun hu=>k343 hu a0 p7
   let p9:=fun hu=>k351 p6 hu p8 a5
   let p10:=fun hu=>k251 p6 hu
   let p11:=nn (fun hu=>k38 p10 a6 hu)
   let p12:=fun hu=>k234 hu p11
   let p13:=nn (fun hu=>k21 hu p9 p12)
   let p14:=fun hu=>k65 p2 hu
   let p15:=nn (fun hu=>k405 p6 a4 hu p14)
   let p16:=fun hu=>k209 hu p15
   let p17:=fun hu=>k640 p9 hu p16 p8 a1 p7 a6 a8
   let p18:=nn (fun hu=>k29 hu a7 p17)
   k121 p13 p18
  have k643:c 27 = 0 → c 26 = 2 → c 36 ≠ 2 → c 23 ≠ 2 → c 33 ≠ 2 → c 18 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k592 hu a6 a7
   let p1:=fun hu=>k502 hu p0 a0 a7
   let p2:=nn (fun hu=>k29 hu a6 p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k254 hu a0
   let p5:=nn (fun hu=>k50 p4 hu a3)
   let p6:=fun hu=>k99 p5 hu
   let p7:=fun hu=>k96 a0 hu
   let p8:=nn (fun hu=>k624 p7 hu)
   let p9:=fun hu=>k313 p8 hu
   let p10:=nn (fun hu=>k77 hu p6 p9)
   let p11:=fun hu=>k169 hu p10
   let p12:=nn (fun hu=>k443 a1 p0 a4 hu a0)
   let p13:=fun hu=>k266 p12 hu
   let p14:=nn (fun hu=>k38 hu a5 p13)
   let p15:=fun hu=>k175 p14 hu
   let p16:=fun hu=>k149 hu p5
   let p17:=nn (fun hu=>k47 p15 p16 hu)
   let p18:=fun hu=>k126 hu p17
   let p19:=nn (fun hu=>k24 p11 hu p18)
   let p20:=fun hu=>k185 hu p19
   let p21:=nn (fun hu=>k450 p16 p18 hu a0)
   let p22:=fun hu=>k178 hu p21
   let p23:=fun hu=>k387 hu a6 p22 a2
   k21 p3 p20 p23
  have k644:c 0 ≠ 1 → c 0 ≠ 0 → c 27 ≠ 0 → c 36 ≠ 2 → c 9 ≠ 0 → c 35 ≠ 2 → c 33 ≠ 2 → c 18 ≠ 1 → c 21 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k2 a1 a0 hu)
   let p1:=nn (fun hu=>k641 p0 a2 hu a3 a6 a7 a9)
   let p2:=fun hu=>k113 p0 hu
   let p3:=nn (fun hu=>k45 a8 hu p2)
   k222 p1 p3
  have k645:c 18 = 0 → c 44 = 2 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k284 hu a1
   let p1:=nn (fun hu=>k6 hu a2 p0)
   let p2:=fun hu=>k187 p1 hu
   let p3:=fun hu=>k614 hu a2 a3 a4
   let p4:=fun hu=>k232 hu a0
   let p5:=fun hu=>k251 hu a0
   let p6:=fun hu=>k196 p1 hu
   let p7:=fun hu=>k300 p1 hu
   let p8:=nn (fun hu=>k89 p7 p3 hu)
   let p9:=fun hu=>k290 hu p8
   let p10:=nn (fun hu=>k75 a4 hu p9)
   let p11:=fun hu=>k240 hu p10
   let p12:=nn (fun hu=>k55 p6 p11 hu)
   let p13:=fun hu=>k293 hu a1
   let p14:=fun hu=>k192 hu a1
   let p15:=fun hu=>k39 a0 hu
   let p16:=fun hu=>k643 hu p12 p9 p13 p14 p15 a3 a4
   let p17:=fun hu=>k272 hu a1
   let p18:=fun hu=>k592 hu a3 a4
   let p19:=nn (fun hu=>k644 hu p5 p16 p9 p2 p17 p14 p15 p18 a3)
   let p20:=fun hu=>k130 p19 hu
   let p21:=fun hu=>k225 hu p10
   let p22:=fun hu=>k286 p19 hu
   let p23:=nn (fun hu=>k576 hu p20 a4 p16 p14 p11 p21 p22 p3)
   let p24:=fun hu=>k185 hu p23
   let p25:=nn (fun hu=>k21 p4 p24 hu)
   let p26:=nn (fun hu=>k387 p25 a3 hu p9)
   let p27:=fun hu=>k178 p26 hu
   let p28:=nn (fun hu=>k569 p0 hu p3 p27 p21 p2)
   let p29:=fun hu=>k140 p28 hu
   let p30:=nn (fun hu=>k18 p2 p29 hu)
   let p31:=fun hu=>k17 hu p28
   let p32:=fun hu=>k175 a0 hu
   let p33:=fun hu=>k578 hu p31 p3 p11 p14 p32 p16
   let p34:=nn (fun hu=>k63 p33 p20 hu)
   k163 p30 p34
  have k646:c 0 = 1 → c 22 ≠ 2 → c 27 ≠ 0 → c 26 ≠ 1 → c 12 ≠ 1 → c 35 ≠ 2 → c 33 ≠ 2 → c 45 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k286 a0 hu
   let p1:=nn (fun hu=>k72 hu p0 a5)
   let p2:=fun hu=>k208 hu p1
   let p3:=fun hu=>k130 a0 hu
   let p4:=nn (fun hu=>k576 hu p3 a8 a2 a6 a3 a4 p0 a7)
   let p5:=fun hu=>k125 p4 hu
   k47 p2 p5 a1
  have k647:c 44 = 2 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k6 hu a1 p0)
   let p2:=fun hu=>k196 p1 hu
   let p3:=fun hu=>k300 p1 hu
   let p4:=fun hu=>k614 hu a1 a2 a3
   let p5:=nn (fun hu=>k89 p3 p4 hu)
   let p6:=fun hu=>k290 hu p5
   let p7:=nn (fun hu=>k75 a3 hu p6)
   let p8:=fun hu=>k240 hu p7
   let p9:=nn (fun hu=>k55 p2 p8 hu)
   let p10:=fun hu=>k592 hu a2 a3
   let p11:=fun hu=>k192 hu a0
   let p12:=fun hu=>k645 hu a0 a1 a2 a3
   let p13:=fun hu=>k639 hu a1 a2 a3
   let p14:=nn (fun hu=>k38 p12 p13 hu)
   let p15:=fun hu=>k266 hu p14
   let p16:=fun hu=>k443 p9 p10 p11 p15 hu
   let p17:=fun hu=>k177 p14 hu
   let p18:=fun hu=>k225 hu p7
   let p19:=fun hu=>k272 hu a0
   let p20:=fun hu=>k646 hu p17 p16 p8 p18 p19 p11 p4 a3
   let p21:=fun hu=>k187 p1 hu
   let p22:=nn (fun hu=>k642 p16 hu p20 p6 p21 a0 p13 a2 a3)
   let p23:=fun hu=>k159 hu p22
   let p24:=fun hu=>k545 hu p4 p0 p21
   let p25:=nn (fun hu=>k16 hu p23 p24)
   let p26:=nn (fun hu=>k638 hu p21 p19 p20 p10)
   let p27:=fun hu=>k317 p26 hu
   let p28:=nn (fun hu=>k626 hu p27)
   k297 p25 p28
  have k648:c 30 = 1 → c 33 ≠ 2 → c 36 ≠ 2 → c 0 ≠ 1 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k295 hu a0
   let p1:=fun hu=>k639 hu a5 a6 a7
   let p2:=fun hu=>k641 hu a4 p0 a2 a1 p1 a6
   let p3:=nn (fun hu=>k2 hu a3 p2)
   let p4:=fun hu=>k251 p3 hu
   let p5:=nn (fun hu=>k38 p4 p1 hu)
   let p6:=fun hu=>k592 hu a6 a7
   let p7:=fun hu=>k647 hu a5 a6 a7
   let p8:=fun hu=>k65 a0 hu
   let p9:=fun hu=>k430 hu p3 p7 p8
   let p10:=nn (fun hu=>k6 p9 a5 hu)
   let p11:=fun hu=>k198 p10 hu
   let p12:=nn (fun hu=>k532 p5 a6 p4 p6 p11 hu a7)
   let p13:=nn (fun hu=>k495 p12 p7 a4 hu)
   let p14:=fun hu=>k149 hu p13
   let p15:=fun hu=>k177 p5 hu
   let p16:=nn (fun hu=>k47 hu p14 p15)
   let p17:=fun hu=>k52 p13 hu
   let p18:=fun hu=>k343 hu a4 p17
   let p19:=nn (fun hu=>k352 p16 hu p18 p17)
   let p20:=fun hu=>k185 hu p19
   let p21:=fun hu=>k234 hu p5
   let p22:=nn (fun hu=>k21 hu p20 p21)
   let p23:=fun hu=>k104 p22 hu
   let p24:=nn (fun hu=>k75 a7 hu a2)
   let p25:=fun hu=>k225 hu p24
   let p26:=nn (fun hu=>k27 p23 p25 hu)
   let p27:=fun hu=>k289 p24 hu
   let p28:=fun hu=>k302 p10 hu
   let p29:=nn (fun hu=>k89 hu p27 p28)
   let p30:=fun hu=>k309 hu p29
   let p31:=nn (fun hu=>k356 p5 p14 p20 p18 p25 hu p17)
   let p32:=fun hu=>k99 p13 hu
   let p33:=nn (fun hu=>k77 p18 p32 hu)
   let p34:=fun hu=>k217 hu p33
   let p35:=nn (fun hu=>k465 p31 p18 p34 p20 hu)
   let p36:=fun hu=>k133 hu p35
   let p37:=nn (fun hu=>k42 p30 p36 hu)
   k321 p26 p37
  have k649:c 26 ≠ 2 → c 23 ≠ 2 → c 18 ≠ 0 → c 36 = 1 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k639 hu a5 a6 a7
   let p1:=nn (fun hu=>k38 a2 p0 hu)
   let p2:=fun hu=>k592 hu a6 a7
   let p3:=nn (fun hu=>k532 p1 a6 a2 p2 a0 hu a7)
   let p4:=fun hu=>k647 hu a5 a6 a7
   let p5:=nn (fun hu=>k495 p3 p4 a4 hu)
   let p6:=fun hu=>k149 hu p5
   let p7:=fun hu=>k177 p1 hu
   let p8:=nn (fun hu=>k47 hu p6 p7)
   let p9:=fun hu=>k343 hu a4 a1
   let p10:=nn (fun hu=>k352 p8 hu p9 a1)
   let p11:=fun hu=>k185 hu p10
   let p12:=fun hu=>k234 hu p1
   let p13:=nn (fun hu=>k21 hu p11 p12)
   let p14:=fun hu=>k104 p13 hu
   let p15:=fun hu=>k225 hu a3
   let p16:=nn (fun hu=>k27 p14 p15 hu)
   let p17:=fun hu=>k289 a3 hu
   let p18:=fun hu=>k240 hu a3
   let p19:=nn (fun hu=>k55 hu p18 a0)
   let p20:=fun hu=>k196 hu p19
   let p21:=nn (fun hu=>k6 p20 a5 hu)
   let p22:=fun hu=>k302 p21 hu
   let p23:=nn (fun hu=>k89 hu p17 p22)
   let p24:=fun hu=>k309 hu p23
   let p25:=nn (fun hu=>k356 p1 p6 p11 p9 p15 hu a1)
   let p26:=fun hu=>k99 p5 hu
   let p27:=nn (fun hu=>k77 p9 p26 hu)
   let p28:=fun hu=>k217 hu p27
   let p29:=nn (fun hu=>k465 p25 p9 p28 p11 hu)
   let p30:=fun hu=>k133 hu p29
   let p31:=nn (fun hu=>k42 p24 p30 hu)
   k321 p16 p31
  have k650:c 18 ≠ 0 → c 26 ≠ 2 → c 33 ≠ 1 → c 18 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k38 a0 a3 hu)
   let p1:=fun hu=>k234 hu p0
   let p2:=nn (fun hu=>k532 p0 a4 a0 hu a1 a2 a5)
   k568 p1 p2 a4 a5
  have k651:c 26 ≠ 2 → c 23 = 2 → c 26 ≠ 1 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k293 a1 hu
   let p1:=fun hu=>k52 hu a1
   let p2:=fun hu=>k495 hu p0 a3 p1
   let p3:=fun hu=>k639 hu a4 a5 a6
   let p4:=nn (fun hu=>k650 hu a0 p2 p3 a5 a6)
   let p5:=fun hu=>k175 p4 hu
   let p6:=fun hu=>k150 hu a1
   let p7:=nn (fun hu=>k47 p5 hu p6)
   let p8:=fun hu=>k209 p7 hu
   let p9:=nn (fun hu=>k55 hu a2 a0)
   let p10:=fun hu=>k196 hu p9
   let p11:=nn (fun hu=>k6 p10 a4 hu)
   let p12:=fun hu=>k302 p11 hu
   let p13:=fun hu=>k592 hu a5 a6
   let p14:=fun hu=>k630 hu p12 p8 a4 p13
   let p15:=fun hu=>k605 p4 p8 p0 p14 a3 hu a0 p13
   let p16:=nn (fun hu=>k29 p15 a5 hu)
   let p17:=fun hu=>k251 hu p4
   let p18:=nn (fun hu=>k2 p17 hu p14)
   let p19:=fun hu=>k112 p18 hu
   let p20:=nn (fun hu=>k45 p13 p19 hu)
   let p21:=fun hu=>k157 hu p20
   k493 p16 a0 p2 p21 p13 a6
  have k652:c 30 = 1 → c 33 ≠ 2 → c 36 ≠ 2 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k130 hu a0
   k648 a0 a1 a2 p0 a3 a4 a5 a6
  have k653:c 23 = 2 → c 36 ≠ 2 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k75 a5 hu a1)
   let p1:=fun hu=>k240 hu p0
   let p2:=nn (fun hu=>k651 hu a0 p1 a2 a3 a4 a5)
   let p3:=fun hu=>k56 hu p2
   let p4:=fun hu=>k198 hu p2
   let p5:=nn (fun hu=>k6 hu a3 p4)
   let p6:=fun hu=>k187 p5 hu
   let p7:=fun hu=>k289 p0 hu
   let p8:=fun hu=>k545 hu p7 p4 p6
   let p9:=fun hu=>k225 hu p0
   let p10:=fun hu=>k293 a0 hu
   let p11:=fun hu=>k100 a0 hu
   let p12:=fun hu=>k166 p2 hu
   let p13:=fun hu=>k546 p11 hu p1 a2 p12 p9 a5
   let p14:=fun hu=>k652 hu p12 a1 a2 a3 a4 a5
   let p15:=nn (fun hu=>k63 p13 p14 hu)
   let p16:=fun hu=>k163 hu p15
   let p17:=nn (fun hu=>k556 p6 p4 p7 p16 hu p9)
   let p18:=fun hu=>k125 p17 hu
   let p19:=fun hu=>k634 hu p3 p6 p4 p8 p9 p10 a2 p18 p7
   let p20:=fun hu=>k170 p17 hu
   k77 p19 p20 p11
  have k654:c 26 = 2 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k198 hu a0
   let p1:=nn (fun hu=>k6 hu a2 p0)
   let p2:=fun hu=>k187 p1 hu
   let p3:=fun hu=>k614 hu a2 a3 a4
   let p4:=fun hu=>k639 hu a2 a3 a4
   let p5:=fun hu=>k282 p1 hu
   let p6:=fun hu=>k647 hu a2 a3 a4
   let p7:=nn (fun hu=>k85 p5 hu p6)
   let p8:=fun hu=>k292 hu p7
   let p9:=fun hu=>k241 a0 hu
   let p10:=fun hu=>k653 hu p9 a1 a2 a3 a4
   let p11:=nn (fun hu=>k50 hu p8 p10)
   let p12:=fun hu=>k148 hu p11
   let p13:=fun hu=>k166 a0 hu
   let p14:=fun hu=>k652 hu p13 p9 a1 a2 a3 a4
   let p15:=fun hu=>k57 hu a0
   let p16:=nn (fun hu=>k75 a4 hu p9)
   let p17:=fun hu=>k225 hu p16
   let p18:=fun hu=>k271 hu p7
   let p19:=nn (fun hu=>k576 hu p14 a4 a1 p13 p15 p17 p18 p3)
   let p20:=fun hu=>k125 p19 hu
   let p21:=nn (fun hu=>k47 p12 p20 hu)
   let p22:=fun hu=>k177 hu p21
   let p23:=nn (fun hu=>k38 hu p4 p22)
   let p24:=fun hu=>k232 hu p23
   let p25:=fun hu=>k185 hu p19
   let p26:=nn (fun hu=>k21 p24 p25 hu)
   let p27:=nn (fun hu=>k387 p26 a3 hu p9)
   let p28:=fun hu=>k178 p27 hu
   let p29:=nn (fun hu=>k569 p0 hu p3 p28 p17 p2)
   let p30:=fun hu=>k140 p29 hu
   let p31:=nn (fun hu=>k18 p2 p30 hu)
   let p32:=fun hu=>k17 hu p29
   let p33:=fun hu=>k578 hu p32 p3 p15 p13 p12 a1
   let p34:=nn (fun hu=>k63 p33 p14 hu)
   k163 p31 p34
  have k655:c 33 ≠ 2 → c 0 ≠ 0 → c 18 ≠ 2 → c 36 ≠ 2 → c 26 = 0 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k647 hu a6 a7 a8
   let p1:=fun hu=>k164 a4 hu
   let p2:=nn (fun hu=>k68 p1 hu a0)
   let p3:=fun hu=>k652 hu a0 a3 a5 a6 a7 a8
   let p4:=fun hu=>k196 hu a4
   let p5:=nn (fun hu=>k6 p4 a6 hu)
   let p6:=fun hu=>k302 p5 hu
   k587 p0 p2 p3 a5 p6 a2 a1
  have k656:c 36 ≠ 2 → c 26 ≠ 1 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k654 hu a2 a3 a4 a5
   let p1:=fun hu=>k653 hu a0 a2 a3 a4 a5
   let p2:=nn (fun hu=>k75 a5 hu a0)
   let p3:=nn (fun hu=>k649 p0 p1 hu p2 a2 a3 a4 a5)
   let p4:=fun hu=>k251 hu p3
   let p5:=fun hu=>k40 p3 hu
   let p6:=nn (fun hu=>k55 hu a1 p0)
   let p7:=nn (fun hu=>k655 hu p4 p5 a0 p6 a2 a3 a4 a5)
   let p8:=fun hu=>k205 hu p7
   let p9:=nn (fun hu=>k58 a2 hu p8)
   let p10:=fun hu=>k255 hu p9
   let p11:=nn (fun hu=>k50 hu p10 p1)
   let p12:=fun hu=>k291 p11 hu
   let p13:=fun hu=>k647 hu a3 a4 a5
   let p14:=nn (fun hu=>k85 p12 hu p13)
   let p15:=fun hu=>k271 hu p14
   let p16:=fun hu=>k196 hu p6
   let p17:=nn (fun hu=>k6 p16 a3 hu)
   let p18:=fun hu=>k302 p17 hu
   let p19:=fun hu=>k592 hu a4 a5
   let p20:=fun hu=>k630 hu p18 p15 a3 p19
   let p21:=fun hu=>k605 p3 p15 p13 p20 a2 hu p0 p19
   let p22:=nn (fun hu=>k29 p21 a4 hu)
   let p23:=fun hu=>k70 hu p7
   let p24:=nn (fun hu=>k2 p4 hu p20)
   let p25:=fun hu=>k112 p24 hu
   let p26:=nn (fun hu=>k45 p19 p25 hu)
   let p27:=fun hu=>k157 hu p26
   k493 p22 p0 p23 p27 p19 a5
  have k657:c 33 ≠ 1 → c 26 ≠ 1 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k654 hu a2 a3 a4 a5
   let p1:=fun hu=>k639 hu a3 a4 a5
   let p2:=nn (fun hu=>k650 hu p0 a0 p1 a4 a5)
   let p3:=fun hu=>k251 hu p2
   let p4:=fun hu=>k592 hu a4 a5
   let p5:=nn (fun hu=>k656 hu a1 a2 a3 a4 a5)
   let p6:=fun hu=>k174 hu p5
   let p7:=nn (fun hu=>k29 hu a4 p6)
   let p8:=nn (fun hu=>k492 p7 p0 a0 hu p4)
   let p9:=fun hu=>k157 p8 hu
   let p10:=nn (fun hu=>k45 p4 hu p9)
   let p11:=fun hu=>k112 hu p10
   let p12:=nn (fun hu=>k2 p3 p11 hu)
   let p13:=fun hu=>k290 p5 hu
   let p14:=nn (fun hu=>k55 hu a1 p0)
   let p15:=fun hu=>k164 p14 hu
   let p16:=nn (fun hu=>k68 p15 a0 hu)
   let p17:=fun hu=>k205 hu p16
   let p18:=nn (fun hu=>k58 a2 hu p17)
   let p19:=fun hu=>k255 hu p18
   let p20:=fun hu=>k651 p0 hu a1 a2 a3 a4 a5
   let p21:=nn (fun hu=>k50 hu p19 p20)
   let p22:=fun hu=>k291 p21 hu
   let p23:=fun hu=>k647 hu a3 a4 a5
   let p24:=nn (fun hu=>k85 p22 hu p23)
   let p25:=fun hu=>k271 hu p24
   k630 p12 p13 p25 a3 p4
  have k658:c 21 ≠ 2 → c 31 = 2 → c 13 = 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k45 a3 hu a0)
   let p1:=fun hu=>k222 hu p0
   k478 a2 a1 a0 p1
  have k659:c 0 ≠ 0 → c 30 ≠ 1 → c 0 ≠ 2 → c 33 = 1 → c 10 ≠ 0 → c 3 = 2 → c 26 ≠ 1 → c 27 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k70 a3 hu
   let p1:=nn (fun hu=>k2 a0 hu a2)
   let p2:=fun hu=>k286 p1 hu
   let p3:=nn (fun hu=>k552 a5 a6 a7 p0 hu p2)
   let p4:=fun hu=>k185 hu p3
   let p5:=nn (fun hu=>k586 p1 a8 a3 a7 hu)
   let p6:=fun hu=>k234 hu p5
   k21 a4 p4 p6
  have k660:c 0 = 0 → c 34 ≠ 2 → c 10 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=nn (fun hu=>k71 p0 hu a1)
   let p2:=fun hu=>k276 hu p1
   let p3:=fun hu=>k251 a0 hu
   let p4:=nn (fun hu=>k38 p3 a3 hu)
   let p5:=fun hu=>k234 hu p4
   k21 a2 p2 p5
  have k661:c 26 ≠ 1 → c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k654 hu a1 a2 a3 a4
   let p1:=fun hu=>k651 p0 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k343 hu a1 p1
   let p3:=nn (fun hu=>k657 hu a0 a1 a2 a3 a4)
   let p4:=fun hu=>k647 hu a2 a3 a4
   let p5:=nn (fun hu=>k495 p3 p4 a1 hu)
   let p6:=fun hu=>k99 p5 hu
   let p7:=nn (fun hu=>k77 p2 p6 hu)
   let p8:=fun hu=>k217 hu p7
   let p9:=nn (fun hu=>k656 hu a0 a1 a2 a3 a4)
   let p10:=fun hu=>k174 hu p9
   let p11:=nn (fun hu=>k29 hu a3 p10)
   let p12:=fun hu=>k121 hu p11
   let p13:=fun hu=>k639 hu a2 a3 a4
   let p14:=fun hu=>k660 hu p8 p12 p13
   let p15:=nn (fun hu=>k335 p3 a1 hu)
   let p16:=fun hu=>k592 hu a3 a4
   let p17:=nn (fun hu=>k658 hu p15 p11 p16)
   let p18:=fun hu=>k113 hu p17
   let p19:=nn (fun hu=>k2 p14 hu p18)
   let p20:=fun hu=>k130 p19 hu
   let p21:=nn (fun hu=>k55 hu a0 p0)
   let p22:=fun hu=>k196 hu p21
   let p23:=nn (fun hu=>k6 p22 a2 hu)
   k659 p14 p20 p18 p3 p12 p23 a0 a1 p4
  have k662:c 27 ≠ 0 → c 3 ≠ 1 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k654 hu a0 a1 a2 a3
   let p1:=nn (fun hu=>k661 hu a0 a1 a2 a3)
   let p2:=fun hu=>k165 p1 hu
   let p3:=fun hu=>k639 hu a1 a2 a3
   let p4:=nn (fun hu=>k650 hu p0 p2 p3 a2 a3)
   let p5:=fun hu=>k251 hu p4
   let p6:=fun hu=>k592 hu a2 a3
   let p7:=fun hu=>k240 p1 hu
   let p8:=nn (fun hu=>k75 a3 p7 hu)
   let p9:=fun hu=>k174 hu p8
   let p10:=nn (fun hu=>k29 hu a2 p9)
   let p11:=nn (fun hu=>k492 p10 p0 p2 hu p6)
   let p12:=fun hu=>k157 p11 hu
   let p13:=nn (fun hu=>k45 p6 hu p12)
   let p14:=fun hu=>k112 hu p13
   let p15:=nn (fun hu=>k2 p5 p14 hu)
   let p16:=fun hu=>k287 p15 hu
   let p17:=fun hu=>k175 p4 hu
   let p18:=fun hu=>k647 hu a1 a2 a3
   let p19:=fun hu=>k614 hu a1 a2 a3
   let p20:=fun hu=>k290 p8 hu
   let p21:=nn (fun hu=>k89 hu p19 p20)
   let p22:=fun hu=>k300 hu p21
   let p23:=nn (fun hu=>k595 p15 hu p6)
   let p24:=nn (fun hu=>k600 p23 hu p20 a1)
   let p25:=fun hu=>k19 p24 hu
   let p26:=nn (fun hu=>k490 p16 p17 p18 p22 p25 hu)
   let p27:=fun hu=>k255 p26 hu
   let p28:=nn (fun hu=>k58 a0 p27 hu)
   let p29:=nn (fun hu=>k630 p15 p20 hu a1 p6)
   let p30:=fun hu=>k271 p29 hu
   let p31:=nn (fun hu=>k85 hu p30 p18)
   let p32:=fun hu=>k190 hu p31
   let p33:=nn (fun hu=>k68 p32 p2 hu)
   k205 p28 p33
  have k663:c 36 = 2 → c 0 = 2 → c 22 ≠ 0 → c 45 ≠ 1 → c 3 ≠ 1 → c 0 ≠ 1 → c 18 ≠ 2 → c 14 ≠ 0 → c 10 ≠ 0 → c 27 = 0 → c 21 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=nn (fun hu=>k630 a1 p0 hu a4 a10)
   let p2:=fun hu=>k209 hu p1
   let p3:=nn (fun hu=>k47 a2 p2 hu)
   let p4:=fun hu=>k126 hu p3
   let p5:=nn (fun hu=>k450 p2 p4 hu a9)
   let p6:=fun hu=>k178 hu p5
   let p7:=nn (fun hu=>k89 hu a3 p0)
   let p8:=fun hu=>k309 hu p7
   let p9:=nn (fun hu=>k595 a1 hu a10)
   let p10:=nn (fun hu=>k600 p9 hu p0 a4)
   let p11:=fun hu=>k187 hu p10
   let p12:=fun hu=>k226 hu a0
   let p13:=nn (fun hu=>k599 p11 a6 a5 a9 hu a7 a8 p12 a10 a11)
   let p14:=fun hu=>k220 hu p13
   let p15:=nn (fun hu=>k42 p8 hu p14)
   let p16:=fun hu=>k320 hu p15
   k27 p6 p16 p12
  have k664:c 3 ≠ 1 → c 33 ≠ 1 → c 27 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k592 hu a3 a4
   let p1:=fun hu=>k502 hu p0 a2 a4
   let p2:=nn (fun hu=>k29 hu a3 p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k203 a2 hu
   let p5:=nn (fun hu=>k68 p4 a1 hu)
   let p6:=fun hu=>k166 hu p5
   let p7:=fun hu=>k614 hu a0 a3 a4
   let p8:=fun hu=>k627 a2 hu p7 a3 a4
   let p9:=nn (fun hu=>k650 hu p6 a1 p8 a3 a4)
   let p10:=fun hu=>k251 hu p9
   let p11:=fun hu=>k596 hu a2 p2 p6 p0
   let p12:=nn (fun hu=>k45 p0 hu p11)
   let p13:=fun hu=>k112 hu p12
   let p14:=nn (fun hu=>k2 p10 p13 hu)
   let p15:=nn (fun hu=>k595 p14 hu p0)
   let p16:=fun hu=>k162 hu p15
   let p17:=nn (fun hu=>k492 p2 p6 a1 hu p0)
   let p18:=fun hu=>k244 hu p17
   let p19:=fun hu=>k193 p2 hu
   let p20:=fun hu=>k175 p9 hu
   let p21:=fun hu=>k40 p9 hu
   let p22:=fun hu=>k663 hu p14 p20 p7 a0 p13 p21 p19 p3 a2 p0 a3
   let p23:=nn (fun hu=>k423 hu p18 p19 p6 a3 p22)
   let p24:=fun hu=>k196 hu p23
   let p25:=fun hu=>k287 p14 hu
   let p26:=fun hu=>k468 hu p16 p24 p25
   let p27:=nn (fun hu=>k486 a2 p26 p20 p25 hu)
   let p28:=fun hu=>k215 hu p27
   let p29:=fun hu=>k305 p14 hu
   let p30:=nn (fun hu=>k71 p28 hu p29)
   let p31:=fun hu=>k276 hu p30
   let p32:=nn (fun hu=>k21 p3 p31 hu)
   let p33:=fun hu=>k647 hu a0 a3 a4
   let p34:=nn (fun hu=>k490 p25 p20 p33 p24 p16 hu)
   let p35:=fun hu=>k149 hu p34
   let p36:=nn (fun hu=>k47 p20 p35 hu)
   let p37:=fun hu=>k126 hu p36
   let p38:=nn (fun hu=>k450 p35 p37 hu a2)
   let p39:=fun hu=>k178 hu p38
   k387 p32 a3 p39 p22
  have k665:c 33 ≠ 1 → c 27 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k592 hu a2 a3
   let p1:=fun hu=>k502 hu p0 a1 a3
   let p2:=nn (fun hu=>k29 hu a2 p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=nn (fun hu=>k664 hu a0 a1 a2 a3)
   let p5:=fun hu=>k283 p4 hu
   let p6:=fun hu=>k203 a1 hu
   let p7:=nn (fun hu=>k68 p6 a0 hu)
   let p8:=fun hu=>k166 hu p7
   let p9:=fun hu=>k301 p4 hu
   let p10:=fun hu=>k627 a1 hu p9 a2 a3
   let p11:=nn (fun hu=>k650 hu p8 a0 p10 a2 a3)
   let p12:=fun hu=>k175 p11 hu
   let p13:=fun hu=>k251 hu p11
   let p14:=fun hu=>k596 hu a1 p2 p8 p0
   let p15:=nn (fun hu=>k45 p0 hu p14)
   let p16:=fun hu=>k112 hu p15
   let p17:=nn (fun hu=>k2 p13 p16 hu)
   let p18:=fun hu=>k287 p17 hu
   let p19:=nn (fun hu=>k486 a1 p5 p12 p18 hu)
   let p20:=fun hu=>k215 hu p19
   let p21:=fun hu=>k305 p17 hu
   let p22:=nn (fun hu=>k71 p20 hu p21)
   let p23:=fun hu=>k276 hu p22
   let p24:=nn (fun hu=>k21 p3 p23 hu)
   let p25:=fun hu=>k192 p7 hu
   let p26:=nn (fun hu=>k85 hu p5 p25)
   let p27:=nn (fun hu=>k421 p26 p18 p12 hu)
   let p28:=fun hu=>k149 hu p27
   let p29:=nn (fun hu=>k47 p12 p28 hu)
   let p30:=fun hu=>k126 hu p29
   let p31:=nn (fun hu=>k450 p28 p30 hu a1)
   let p32:=fun hu=>k178 hu p31
   let p33:=nn (fun hu=>k387 p24 a2 p32 hu)
   let p34:=fun hu=>k188 p4 hu
   let p35:=fun hu=>k106 p24 hu
   let p36:=nn (fun hu=>k591 p4 p18 p34 a1 hu p30 p35)
   k290 p33 p36
  have k666:c 3 = 1 → c 27 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k592 hu a2 a3
   let p1:=fun hu=>k502 hu p0 a1 a3
   let p2:=nn (fun hu=>k29 hu a2 p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=fun hu=>k283 a0 hu
   let p5:=fun hu=>k301 a0 hu
   let p6:=fun hu=>k627 a1 hu p5 a2 a3
   let p7:=fun hu=>k193 p2 hu
   let p8:=fun hu=>k135 hu a1
   let p9:=nn (fun hu=>k620 p8 hu)
   let p10:=fun hu=>k138 p9 hu
   let p11:=nn (fun hu=>k665 hu a1 a2 a3)
   let p12:=fun hu=>k268 hu p11
   let p13:=nn (fun hu=>k66 hu p12 p10)
   let p14:=fun hu=>k211 hu p13
   let p15:=fun hu=>k542 p10 p14 hu
   let p16:=fun hu=>k108 p13 hu
   let p17:=fun hu=>k426 hu p10
   let p18:=nn (fun hu=>k81 p16 p17 hu)
   let p19:=fun hu=>k120 hu p18
   let p20:=fun hu=>k444 hu p0 p15 p19
   let p21:=nn (fun hu=>k32 p7 p20 hu)
   let p22:=fun hu=>k266 p21 hu
   let p23:=nn (fun hu=>k38 hu p6 p22)
   let p24:=fun hu=>k175 p23 hu
   let p25:=fun hu=>k251 hu p23
   let p26:=fun hu=>k157 p21 hu
   let p27:=nn (fun hu=>k45 p0 hu p26)
   let p28:=fun hu=>k112 hu p27
   let p29:=nn (fun hu=>k2 p25 p28 hu)
   let p30:=fun hu=>k287 p29 hu
   let p31:=nn (fun hu=>k486 a1 p4 p24 p30 hu)
   let p32:=fun hu=>k215 hu p31
   let p33:=fun hu=>k305 p29 hu
   let p34:=nn (fun hu=>k71 p32 hu p33)
   let p35:=fun hu=>k276 hu p34
   let p36:=nn (fun hu=>k21 p3 p35 hu)
   let p37:=fun hu=>k7 hu a0
   let p38:=fun hu=>k188 a0 hu
   let p39:=fun hu=>k186 p36 hu
   let p40:=nn (fun hu=>k572 a1 p37 p30 p38 hu p39)
   let p41:=fun hu=>k178 hu p40
   let p42:=fun hu=>k106 p36 hu
   let p43:=nn (fun hu=>k591 a0 p30 p38 a1 hu p39 p42)
   let p44:=fun hu=>k290 hu p43
   k387 p36 a2 p41 p44
  have k667:c 27 = 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k592 hu a1 a2
   let p1:=fun hu=>k502 hu p0 a0 a2
   let p2:=nn (fun hu=>k29 hu a1 p1)
   let p3:=fun hu=>k121 hu p2
   let p4:=nn (fun hu=>k665 hu a0 a1 a2)
   let p5:=fun hu=>k191 p4 hu
   let p6:=fun hu=>k666 hu a0 a1 a2
   let p7:=fun hu=>k614 hu p6 a1 a2
   let p8:=fun hu=>k627 a0 hu p7 a1 a2
   let p9:=fun hu=>k193 p2 hu
   let p10:=fun hu=>k135 hu a0
   let p11:=nn (fun hu=>k620 p10 hu)
   let p12:=fun hu=>k138 p11 hu
   let p13:=fun hu=>k268 hu p4
   let p14:=nn (fun hu=>k66 hu p13 p12)
   let p15:=fun hu=>k211 hu p14
   let p16:=fun hu=>k542 p12 p15 hu
   let p17:=fun hu=>k108 p14 hu
   let p18:=fun hu=>k426 hu p12
   let p19:=nn (fun hu=>k81 p17 p18 hu)
   let p20:=fun hu=>k120 hu p19
   let p21:=fun hu=>k444 hu p0 p16 p20
   let p22:=nn (fun hu=>k32 p9 p21 hu)
   let p23:=fun hu=>k266 p22 hu
   let p24:=nn (fun hu=>k38 hu p8 p23)
   let p25:=fun hu=>k175 p24 hu
   let p26:=fun hu=>k251 hu p24
   let p27:=fun hu=>k647 hu p6 a1 a2
   let p28:=nn (fun hu=>k85 hu p5 p27)
   let p29:=fun hu=>k282 hu p28
   let p30:=nn (fun hu=>k6 p29 p6 hu)
   let p31:=fun hu=>k198 p30 hu
   let p32:=fun hu=>k596 hu a0 p2 p31 p0
   let p33:=nn (fun hu=>k45 p0 hu p32)
   let p34:=fun hu=>k112 hu p33
   let p35:=nn (fun hu=>k2 p26 p34 hu)
   let p36:=fun hu=>k287 p35 hu
   let p37:=nn (fun hu=>k486 a0 p5 p25 p36 hu)
   let p38:=fun hu=>k215 hu p37
   let p39:=fun hu=>k305 p35 hu
   let p40:=nn (fun hu=>k71 p38 hu p39)
   let p41:=fun hu=>k276 hu p40
   let p42:=nn (fun hu=>k21 p3 p41 hu)
   let p43:=nn (fun hu=>k421 p28 p36 p25 hu)
   let p44:=fun hu=>k149 hu p43
   let p45:=nn (fun hu=>k47 p25 p44 hu)
   let p46:=fun hu=>k126 hu p45
   let p47:=nn (fun hu=>k450 p44 p46 hu a0)
   let p48:=fun hu=>k178 hu p47
   let p49:=fun hu=>k663 hu p35 p25 p7 p6 p34 p23 p9 p3 a0 p0 a1
   k387 p42 a1 p48 p49
  have k668:c 18 = 0 → c 0 = 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k667 hu a2 a3
   let p1:=nn (fun hu=>k662 p0 hu a2 a3)
   let p2:=fun hu=>k283 p1 hu
   let p3:=fun hu=>k7 hu p1
   let p4:=fun hu=>k264 hu a0
   let p5:=fun hu=>k592 hu a2 a3
   let p6:=fun hu=>k113 a1 hu
   let p7:=nn (fun hu=>k45 p5 hu p6)
   let p8:=fun hu=>k156 hu p7
   let p9:=nn (fun hu=>k32 p4 p8 hu)
   let p10:=fun hu=>k195 hu p9
   let p11:=fun hu=>k222 hu p7
   let p12:=fun hu=>k471 hu p0 p3 p10 a3 p6 p11
   let p13:=nn (fun hu=>k85 hu p2 p12)
   let p14:=fun hu=>k190 hu p13
   let p15:=nn (fun hu=>k29 hu a2 p10)
   let p16:=fun hu=>k478 p15 hu p6 p11
   let p17:=fun hu=>k335 hu p0 p16
   let p18:=fun hu=>k287 a1 hu
   let p19:=fun hu=>k175 a0 hu
   let p20:=nn (fun hu=>k595 a1 hu p5)
   let p21:=fun hu=>k162 hu p20
   let p22:=nn (fun hu=>k490 p18 p19 p12 p3 p21 hu)
   let p23:=fun hu=>k255 p22 hu
   let p24:=nn (fun hu=>k58 p0 p23 hu)
   let p25:=fun hu=>k205 p24 hu
   k68 p14 p17 p25
  have k669:c 44 ≠ 2 → c 33 ≠ 1 → c 22 ≠ 0 → c 35 ≠ 2 → c 44 ≠ 1 → c 9 ≠ 1 → c 3 ≠ 0 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k85 hu a4 a0)
   let p1:=nn (fun hu=>k421 p0 a3 a2 hu)
   let p2:=fun hu=>k255 p1 hu
   let p3:=fun hu=>k190 hu p0
   let p4:=nn (fun hu=>k68 p3 a1 hu)
   let p5:=fun hu=>k205 hu p4
   k58 a7 p2 p5
  have k670:c 44 = 2 → c 22 = 2 → c 0 = 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k647 a0 hu a3 a4)
   let p1:=fun hu=>k301 p0 hu
   let p2:=fun hu=>k592 hu a3 a4
   let p3:=nn (fun hu=>k595 a2 hu p2)
   let p4:=fun hu=>k317 p3 hu
   let p5:=nn (fun hu=>k626 hu p4)
   let p6:=fun hu=>k297 hu p5
   let p7:=fun hu=>k667 hu a3 a4
   let p8:=fun hu=>k7 hu p0
   let p9:=fun hu=>k113 a2 hu
   let p10:=nn (fun hu=>k45 p2 hu p9)
   let p11:=fun hu=>k222 hu p10
   let p12:=nn (fun hu=>k471 a0 p7 p8 hu a4 p9 p11)
   let p13:=fun hu=>k668 hu a2 a3 a4
   let p14:=fun hu=>k177 hu a1
   let p15:=nn (fun hu=>k38 p13 hu p14)
   let p16:=fun hu=>k233 hu p15
   let p17:=fun hu=>k305 a2 hu
   let p18:=fun hu=>k126 hu a1
   let p19:=fun hu=>k150 a1 hu
   let p20:=fun hu=>k343 hu p7 p19
   let p21:=nn (fun hu=>k519 p12 a4 p16 p17 p18 p20 hu)
   let p22:=fun hu=>k159 hu p21
   let p23:=nn (fun hu=>k16 p6 p22 hu)
   let p24:=fun hu=>k260 p23 hu
   let p25:=nn (fun hu=>k89 hu p1 p24)
   let p26:=fun hu=>k309 hu p25
   let p27:=fun hu=>k219 hu p21
   let p28:=nn (fun hu=>k480 p7 a3 a0 p8 a4 hu p18 a2 p11)
   let p29:=fun hu=>k178 hu p28
   let p30:=fun hu=>k174 p12 hu
   let p31:=nn (fun hu=>k75 a4 hu p30)
   let p32:=fun hu=>k225 hu p31
   let p33:=nn (fun hu=>k27 p29 p32 hu)
   let p34:=fun hu=>k321 p33 hu
   k42 p26 p27 p34
  have k671:c 22 ≠ 0 → c 0 = 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k668 hu a1 a2 a3
   let p1:=fun hu=>k253 a1 hu
   let p2:=nn (fun hu=>k38 p0 hu p1)
   let p3:=nn (fun hu=>k639 p2 hu a2 a3)
   let p4:=fun hu=>k283 p3 hu
   let p5:=fun hu=>k176 p2 hu
   let p6:=nn (fun hu=>k47 a0 p5 hu)
   let p7:=fun hu=>k670 hu p6 a1 a2 a3
   let p8:=nn (fun hu=>k85 hu p4 p7)
   let p9:=fun hu=>k126 hu p6
   let p10:=fun hu=>k667 hu a2 a3
   let p11:=fun hu=>k150 p6 hu
   let p12:=fun hu=>k343 hu p10 p11
   let p13:=fun hu=>k592 hu a2 a3
   let p14:=fun hu=>k113 a1 hu
   let p15:=nn (fun hu=>k45 p13 hu p14)
   let p16:=fun hu=>k222 hu p15
   let p17:=nn (fun hu=>k479 p8 a3 hu p9 a1 p12 p16)
   let p18:=fun hu=>k305 a1 hu
   let p19:=fun hu=>k233 hu p2
   let p20:=nn (fun hu=>k465 p17 p12 p18 p19 hu)
   let p21:=fun hu=>k133 hu p20
   let p22:=fun hu=>k287 a1 hu
   let p23:=nn (fun hu=>k595 a1 hu p13)
   let p24:=fun hu=>k162 hu p23
   let p25:=fun hu=>k7 hu p3
   let p26:=nn (fun hu=>k669 p7 hu a0 p22 p4 p24 p25 p10)
   let p27:=nn (fun hu=>k335 p26 p10 hu)
   let p28:=fun hu=>k478 hu p27 p14 p16
   let p29:=nn (fun hu=>k29 p28 a2 hu)
   let p30:=nn (fun hu=>k519 p29 a3 p19 p18 p9 p12 hu)
   let p31:=fun hu=>k83 p30 hu
   let p32:=nn (fun hu=>k615 hu p31 p10 p8 p24 p22 p2 a2 a3)
   let p33:=fun hu=>k321 p32 hu
   let p34:=nn (fun hu=>k42 hu p21 p33)
   let p35:=fun hu=>k301 p3 hu
   let p36:=fun hu=>k317 p23 hu
   let p37:=nn (fun hu=>k626 hu p36)
   let p38:=fun hu=>k297 hu p37
   let p39:=fun hu=>k159 hu p30
   let p40:=nn (fun hu=>k16 p38 p39 hu)
   let p41:=fun hu=>k260 p40 hu
   let p42:=nn (fun hu=>k89 hu p35 p41)
   k309 p34 p42
  have k672:c 33 = 1 → c 0 = 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k667 hu a2 a3
   let p1:=nn (fun hu=>k335 a0 p0 hu)
   let p2:=fun hu=>k113 a1 hu
   let p3:=fun hu=>k592 hu a2 a3
   let p4:=nn (fun hu=>k45 p3 hu p2)
   let p5:=fun hu=>k222 hu p4
   let p6:=fun hu=>k478 hu p1 p2 p5
   let p7:=nn (fun hu=>k29 p6 a2 hu)
   let p8:=fun hu=>k668 hu a1 a2 a3
   let p9:=fun hu=>k253 a1 hu
   let p10:=nn (fun hu=>k38 p8 hu p9)
   let p11:=fun hu=>k233 hu p10
   let p12:=fun hu=>k305 a1 hu
   let p13:=fun hu=>k204 hu a0
   let p14:=nn (fun hu=>k58 p0 p13 hu)
   let p15:=fun hu=>k256 hu p14
   let p16:=fun hu=>k343 hu p0 p15
   let p17:=fun hu=>k467 hu p11 p12 p16
   let p18:=nn (fun hu=>k519 p7 a3 p11 p12 p17 p16 hu)
   let p19:=fun hu=>k219 hu p18
   let p20:=fun hu=>k70 a0 hu
   let p21:=fun hu=>k174 p7 hu
   let p22:=nn (fun hu=>k417 p10 hu p20 p0 a2 p21 p5)
   let p23:=fun hu=>k104 p22 hu
   let p24:=nn (fun hu=>k75 a3 hu p21)
   let p25:=fun hu=>k225 hu p24
   let p26:=nn (fun hu=>k27 p23 p25 hu)
   let p27:=fun hu=>k321 p26 hu
   let p28:=nn (fun hu=>k42 hu p19 p27)
   let p29:=nn (fun hu=>k639 p10 hu a2 a3)
   let p30:=fun hu=>k301 p29 hu
   let p31:=nn (fun hu=>k595 a1 hu p3)
   let p32:=fun hu=>k317 p31 hu
   let p33:=nn (fun hu=>k626 hu p32)
   let p34:=fun hu=>k297 hu p33
   let p35:=fun hu=>k159 hu p18
   let p36:=nn (fun hu=>k16 p34 p35 hu)
   let p37:=fun hu=>k260 p36 hu
   let p38:=nn (fun hu=>k89 hu p30 p37)
   k309 p28 p38
  have k673:c 13 = 2 → c 0 = 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k668 hu a1 a2 a3
   let p1:=fun hu=>k253 a1 hu
   let p2:=nn (fun hu=>k38 p0 hu p1)
   let p3:=fun hu=>k233 hu p2
   let p4:=fun hu=>k305 a1 hu
   let p5:=fun hu=>k667 hu a2 a3
   let p6:=fun hu=>k672 hu a1 a2 a3
   let p7:=fun hu=>k195 a0 hu
   let p8:=fun hu=>k123 hu a0
   let p9:=fun hu=>k568 p8 hu a2 a3
   let p10:=nn (fun hu=>k493 a0 hu p6 p7 p9 a3)
   let p11:=fun hu=>k166 p10 hu
   let p12:=nn (fun hu=>k68 hu p6 p11)
   let p13:=fun hu=>k190 p12 hu
   let p14:=nn (fun hu=>k671 hu a1 a2 a3)
   let p15:=fun hu=>k48 p14 hu
   let p16:=fun hu=>k287 a1 hu
   let p17:=fun hu=>k148 p14 hu
   let p18:=fun hu=>k527 hu p15 p16 p17
   let p19:=nn (fun hu=>k85 p13 p18 hu)
   let p20:=fun hu=>k293 hu p19
   let p21:=fun hu=>k343 hu p5 p20
   let p22:=fun hu=>k467 hu p3 p4 p21
   let p23:=nn (fun hu=>k519 a0 a3 p3 p4 p22 p21 hu)
   let p24:=fun hu=>k219 hu p23
   let p25:=nn (fun hu=>k21 hu p3 p8)
   let p26:=fun hu=>k104 p25 hu
   let p27:=fun hu=>k174 a0 hu
   let p28:=nn (fun hu=>k75 a3 hu p27)
   let p29:=fun hu=>k225 hu p28
   let p30:=nn (fun hu=>k27 p26 p29 hu)
   let p31:=fun hu=>k321 p30 hu
   let p32:=nn (fun hu=>k42 hu p24 p31)
   let p33:=fun hu=>k309 p32 hu
   let p34:=fun hu=>k289 p28 hu
   let p35:=nn (fun hu=>k595 a1 hu p9)
   let p36:=fun hu=>k317 p35 hu
   let p37:=nn (fun hu=>k626 hu p36)
   let p38:=fun hu=>k297 hu p37
   let p39:=fun hu=>k159 hu p23
   let p40:=nn (fun hu=>k16 p38 p39 hu)
   let p41:=fun hu=>k260 p40 hu
   k89 p33 p34 p41
  have k674:c 0 = 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k668 hu a0 a1 a2
   let p1:=fun hu=>k253 a0 hu
   let p2:=nn (fun hu=>k38 p0 hu p1)
   let p3:=fun hu=>k673 hu a0 a1 a2
   let p4:=nn (fun hu=>k29 hu a1 p3)
   let p5:=fun hu=>k193 p4 hu
   let p6:=nn (fun hu=>k438 p2 p5 hu a1)
   let p7:=nn (fun hu=>k639 p2 hu a1 a2)
   let p8:=fun hu=>k7 hu p7
   let p9:=fun hu=>k592 hu a1 a2
   let p10:=nn (fun hu=>k595 a0 hu p9)
   let p11:=fun hu=>k162 hu p10
   let p12:=fun hu=>k667 hu a1 a2
   let p13:=fun hu=>k113 a0 hu
   let p14:=nn (fun hu=>k45 p9 hu p13)
   let p15:=fun hu=>k222 hu p14
   let p16:=nn (fun hu=>k521 p4 p2 p3 p8 a2 p11 p12 hu p15)
   let p17:=fun hu=>k52 hu p16
   let p18:=nn (fun hu=>k671 hu a0 a1 a2)
   let p19:=fun hu=>k48 p18 hu
   let p20:=fun hu=>k287 a0 hu
   let p21:=fun hu=>k148 p18 hu
   let p22:=fun hu=>k527 hu p19 p20 p21
   let p23:=fun hu=>k471 hu p12 p8 p3 a2 p13 p15
   let p24:=nn (fun hu=>k85 hu p22 p23)
   let p25:=fun hu=>k186 p6 hu
   let p26:=nn (fun hu=>k474 p17 p24 p25 p20 hu)
   let p27:=nn (fun hu=>k574 p26 hu p25)
   let p28:=fun hu=>k178 hu p27
   let p29:=nn (fun hu=>k387 p6 a1 p28 hu)
   let p30:=fun hu=>k190 hu p24
   let p31:=fun hu=>k672 hu a0 a1 a2
   let p32:=nn (fun hu=>k68 p30 p31 hu)
   let p33:=fun hu=>k166 hu p32
   let p34:=fun hu=>k617 p12 hu p33 p24 p11 p20 p23 p2 a1 a2
   let p35:=fun hu=>k301 p7 hu
   let p36:=nn (fun hu=>k89 p34 p35 hu)
   k290 p29 p36
  have k675:c 23 = 2 → c 13 = 0 → c 14 ≠ 2 → c 44 ≠ 1 → c 27 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=fun hu=>k52 hu a0
   let p2:=fun hu=>k495 hu p0 a4 p1
   let p3:=nn (fun hu=>k492 a1 hu p2 a2 a5)
   let p4:=nn (fun hu=>k85 hu a3 p0)
   let p5:=fun hu=>k190 hu p4
   let p6:=nn (fun hu=>k68 p5 p2 hu)
   k166 p3 p6
  have k676:c 22 = 0 → c 38 ≠ 0 → c 23 ≠ 2 → c 10 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k352 a0 hu a1 a2)
   let p1:=fun hu=>k185 hu p0
   let p2:=fun hu=>k175 hu a0
   let p3:=nn (fun hu=>k38 p2 a4 hu)
   let p4:=fun hu=>k234 hu p3
   k21 a3 p1 p4
  have k677:c 8 = 0 → c 20 ≠ 0 → c 45 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k158 a0 hu
   let p1:=fun hu=>k17 a0 hu
   let p2:=fun hu=>k593 hu p1
   let p3:=nn (fun hu=>k82 p0 hu p2)
   let p4:=fun hu=>k219 hu p3
   let p5:=fun hu=>k258 a0 hu
   let p6:=nn (fun hu=>k89 p5 a2 hu)
   let p7:=fun hu=>k311 hu p6
   k42 a1 p4 p7
  have k678:c 35 = 2 → c 22 ≠ 0 → c 23 ≠ 2 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 a0 hu
   let p1:=nn (fun hu=>k85 hu a3 p0)
   let p2:=fun hu=>k291 hu p1
   let p3:=fun hu=>k210 hu a0
   let p4:=nn (fun hu=>k47 a1 hu p3)
   let p5:=fun hu=>k149 p4 hu
   k50 p2 p5 a2
  have k679:c 13 = 0 → c 0 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k674 hu a2 a3
   let p1:=nn (fun hu=>k2 a1 hu p0)
   let p2:=fun hu=>k130 p1 hu
   let p3:=fun hu=>k286 p1 hu
   let p4:=fun hu=>k667 hu a2 a3
   let p5:=fun hu=>k592 hu a2 a3
   let p6:=fun hu=>k112 p1 hu
   let p7:=nn (fun hu=>k45 p5 p6 hu)
   let p8:=fun hu=>k157 hu p7
   let p9:=nn (fun hu=>k662 p4 hu a2 a3)
   let p10:=fun hu=>k283 p9 hu
   let p11:=fun hu=>k675 hu a0 p8 p10 p4 p5
   let p12:=fun hu=>k343 hu p4 p11
   let p13:=fun hu=>k121 hu a0
   let p14:=fun hu=>k252 p1 hu
   let p15:=fun hu=>k676 hu p12 p11 p13 p14
   let p16:=fun hu=>k678 hu p15 p11 p10
   let p17:=nn (fun hu=>k72 hu p3 p16)
   let p18:=fun hu=>k322 hu p17
   let p19:=fun hu=>k188 p9 hu
   let p20:=nn (fun hu=>k18 p18 p19 hu)
   let p21:=fun hu=>k163 p20 hu
   let p22:=nn (fun hu=>k63 hu p2 p21)
   let p23:=fun hu=>k197 p9 hu
   let p24:=fun hu=>k270 p17 hu
   let p25:=nn (fun hu=>k85 p24 p10 hu)
   let p26:=fun hu=>k192 hu p25
   let p27:=fun hu=>k301 p9 hu
   let p28:=nn (fun hu=>k578 p22 hu p27 p23 p26 p15 p4)
   let p29:=nn (fun hu=>k677 p28 hu p27)
   let p30:=fun hu=>k628 p29 hu p27 a2
   let p31:=nn (fun hu=>k21 p13 hu p30)
   let p32:=fun hu=>k185 p31 hu
   let p33:=fun hu=>k105 p31 hu
   k550 p22 p23 p4 p26 p32 p33 a3
  have k680:c 35 ≠ 2 → c 0 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k674 hu a2 a3
   let p1:=nn (fun hu=>k2 a1 hu p0)
   let p2:=fun hu=>k130 p1 hu
   let p3:=fun hu=>k667 hu a2 a3
   let p4:=fun hu=>k286 p1 hu
   let p5:=nn (fun hu=>k72 hu p4 a0)
   let p6:=fun hu=>k270 p5 hu
   let p7:=nn (fun hu=>k662 p3 hu a2 a3)
   let p8:=fun hu=>k283 p7 hu
   let p9:=nn (fun hu=>k85 p6 p8 hu)
   let p10:=fun hu=>k192 hu p9
   let p11:=fun hu=>k197 p7 hu
   let p12:=fun hu=>k679 hu a1 a2 a3
   let p13:=nn (fun hu=>k29 p12 a2 hu)
   let p14:=fun hu=>k174 p13 hu
   let p15:=nn (fun hu=>k75 a3 hu p14)
   let p16:=fun hu=>k225 hu p15
   let p17:=fun hu=>k289 p15 hu
   let p18:=nn (fun hu=>k576 hu p2 a3 p3 p10 p11 p16 p4 p17)
   let p19:=fun hu=>k185 hu p18
   let p20:=fun hu=>k123 hu p13
   let p21:=nn (fun hu=>k21 hu p19 p20)
   let p22:=fun hu=>k252 p1 hu
   let p23:=nn (fun hu=>k646 p1 hu p3 p11 p16 a0 p10 p17 a3)
   let p24:=fun hu=>k177 hu p23
   let p25:=nn (fun hu=>k38 hu p22 p24)
   k232 p21 p25
  have k681:c 33 = 2 → c 13 = 2 → c 14 ≠ 2 → c 21 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k166 hu a0
   let p1:=fun hu=>k70 hu a0
   k493 a1 p0 p1 a2 a3 a4
  have k682:c 0 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k667 hu a1 a2
   let p1:=nn (fun hu=>k662 p0 hu a1 a2)
   let p2:=fun hu=>k283 p1 hu
   let p3:=nn (fun hu=>k680 hu a0 a1 a2)
   let p4:=fun hu=>k272 p3 hu
   let p5:=nn (fun hu=>k85 hu p2 p4)
   let p6:=fun hu=>k190 hu p5
   let p7:=fun hu=>k679 hu a0 a1 a2
   let p8:=nn (fun hu=>k29 p7 a1 hu)
   let p9:=fun hu=>k195 p8 hu
   let p10:=fun hu=>k592 hu a1 a2
   let p11:=fun hu=>k681 hu p8 p9 p10 a2
   let p12:=nn (fun hu=>k68 p6 hu p11)
   let p13:=nn (fun hu=>k495 p12 p4 p0 hu)
   let p14:=fun hu=>k52 p13 hu
   let p15:=fun hu=>k343 hu p0 p14
   let p16:=fun hu=>k674 hu a1 a2
   let p17:=nn (fun hu=>k2 a0 hu p16)
   let p18:=fun hu=>k130 p17 hu
   let p19:=fun hu=>k197 p1 hu
   let p20:=fun hu=>k174 p8 hu
   let p21:=nn (fun hu=>k75 a2 hu p20)
   let p22:=fun hu=>k225 hu p21
   let p23:=fun hu=>k74 hu p3
   let p24:=fun hu=>k607 p23 p4 p16 p0 hu a1 a2
   let p25:=nn (fun hu=>k576 hu p18 a2 p0 p11 p19 p22 p23 p24)
   let p26:=fun hu=>k170 p25 hu
   let p27:=fun hu=>k185 hu p25
   let p28:=fun hu=>k123 hu p8
   let p29:=nn (fun hu=>k21 hu p27 p28)
   let p30:=fun hu=>k275 p29 hu
   let p31:=fun hu=>k304 p17 hu
   let p32:=nn (fun hu=>k71 p30 p31 hu)
   let p33:=fun hu=>k217 p32 hu
   k77 p15 p26 p33
  have k683:c 8 = 0 → c 30 ≠ 0 → c 9 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k297 a0 hu
   let p1:=nn (fun hu=>k626 p0 hu)
   let p2:=fun hu=>k317 hu p1
   let p3:=fun hu=>k139 a0 hu
   let p4:=nn (fun hu=>k18 p3 a2 hu)
   let p5:=fun hu=>k163 p4 hu
   k63 a1 p2 p5
  have k684:c 34 ≠ 2 → c 20 ≠ 0 → c 38 ≠ 0 → c 13 = 2 → c 34 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k71 a4 hu a0)
   let p1:=fun hu=>k276 hu p0
   let p2:=fun hu=>k123 hu a3
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=fun hu=>k104 p3 hu
   let p5:=fun hu=>k174 a3 hu
   let p6:=nn (fun hu=>k75 a5 hu p5)
   let p7:=fun hu=>k225 hu p6
   let p8:=nn (fun hu=>k27 p4 p7 hu)
   let p9:=fun hu=>k467 hu p1 a0 a2
   let p10:=nn (fun hu=>k519 a3 a5 p1 a0 p9 a2 hu)
   let p11:=fun hu=>k219 hu p10
   let p12:=nn (fun hu=>k42 a1 p11 hu)
   k321 p8 p12
  have k685:c 34 ≠ 2 → c 38 ≠ 0 → c 13 = 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k682 hu a3 a4)
   let p1:=fun hu=>k129 p0 hu
   let p2:=fun hu=>k667 hu a3 a4
   let p3:=nn (fun hu=>k662 p2 hu a3 a4)
   let p4:=fun hu=>k188 p3 hu
   let p5:=fun hu=>k683 hu p1 p4
   let p6:=fun hu=>k303 p0 hu
   let p7:=nn (fun hu=>k71 p6 hu a0)
   let p8:=fun hu=>k276 hu p7
   let p9:=fun hu=>k467 hu p8 a0 a1
   let p10:=nn (fun hu=>k519 a2 a4 p8 a0 p9 a1 hu)
   let p11:=fun hu=>k159 hu p10
   let p12:=nn (fun hu=>k684 a0 hu a1 a2 p6 a4)
   let p13:=fun hu=>k309 p12 hu
   let p14:=fun hu=>k174 a2 hu
   let p15:=nn (fun hu=>k75 a4 hu p14)
   let p16:=fun hu=>k289 p15 hu
   let p17:=nn (fun hu=>k89 p13 p16 hu)
   let p18:=fun hu=>k260 hu p17
   k16 p5 p11 p18
  have k686:c 33 = 1 → c 13 = 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k682 hu a2 a3)
   let p1:=fun hu=>k667 hu a2 a3
   let p2:=fun hu=>k204 hu a0
   let p3:=nn (fun hu=>k58 p1 p2 hu)
   let p4:=fun hu=>k256 hu p3
   let p5:=fun hu=>k343 hu p1 p4
   let p6:=nn (fun hu=>k685 hu p5 a1 a2 a3)
   let p7:=fun hu=>k217 p6 hu
   let p8:=nn (fun hu=>k77 p5 hu p7)
   let p9:=fun hu=>k99 hu p8
   let p10:=nn (fun hu=>k495 a0 hu p1 p9)
   let p11:=fun hu=>k351 p0 hu p5 p10
   let p12:=fun hu=>k123 hu a1
   let p13:=nn (fun hu=>k21 hu p11 p12)
   let p14:=fun hu=>k184 p13 hu
   let p15:=fun hu=>k170 hu p8
   let p16:=fun hu=>k352 hu p15 p5 p4
   let p17:=fun hu=>k285 p0 hu
   let p18:=fun hu=>k191 a0 hu
   let p19:=fun hu=>k678 hu p16 p4 p18
   let p20:=nn (fun hu=>k72 p17 hu p19)
   let p21:=fun hu=>k209 hu p20
   let p22:=nn (fun hu=>k47 p16 p21 hu)
   let p23:=fun hu=>k126 hu p22
   k24 p14 p15 p23
  have k687:c 13 = 2 → c 33 ≠ 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k682 hu a2 a3)
   let p1:=fun hu=>k667 hu a2 a3
   let p2:=fun hu=>k686 hu a0 a2 a3
   let p3:=nn (fun hu=>k68 hu p2 a1)
   let p4:=fun hu=>k190 p3 hu
   let p5:=nn (fun hu=>k662 p1 hu a2 a3)
   let p6:=fun hu=>k283 p5 hu
   let p7:=nn (fun hu=>k85 p4 p6 hu)
   let p8:=fun hu=>k293 hu p7
   let p9:=fun hu=>k343 hu p1 p8
   let p10:=fun hu=>k351 p0 hu p9 p7
   let p11:=fun hu=>k123 hu a0
   let p12:=nn (fun hu=>k21 hu p10 p11)
   let p13:=fun hu=>k184 p12 hu
   let p14:=nn (fun hu=>k685 hu p9 a0 a2 a3)
   let p15:=fun hu=>k217 p14 hu
   let p16:=nn (fun hu=>k77 p9 hu p15)
   let p17:=fun hu=>k170 hu p16
   let p18:=nn (fun hu=>k24 p13 p17 hu)
   let p19:=fun hu=>k352 hu p17 p9 p8
   let p20:=fun hu=>k285 p0 hu
   let p21:=fun hu=>k272 hu p7
   let p22:=nn (fun hu=>k72 p20 hu p21)
   let p23:=fun hu=>k209 hu p22
   let p24:=nn (fun hu=>k47 p19 p23 hu)
   k126 p18 p24
  have k688:c 14 ≠ 2 → c 13 = 0 → c 35 ≠ 0 → c 18 ≠ 0 → c 44 ≠ 1 → c 27 ≠ 0 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k675 hu a1 a0 a4 a5 a6
   let p1:=fun hu=>k343 hu a5 p0
   let p2:=fun hu=>k121 hu a1
   let p3:=fun hu=>k193 a1 hu
   let p4:=nn (fun hu=>k32 p3 hu a0)
   let p5:=fun hu=>k265 p4 hu
   let p6:=fun hu=>k676 hu p1 p0 p2 p5
   let p7:=fun hu=>k678 hu p6 p0 a4
   let p8:=nn (fun hu=>k72 a2 hu p7)
   let p9:=fun hu=>k209 hu p8
   let p10:=nn (fun hu=>k38 a3 p5 hu)
   let p11:=fun hu=>k177 p10 hu
   k47 p6 p9 p11
  have k689:c 33 ≠ 2 → c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k667 hu a1 a2
   let p1:=fun hu=>k687 hu a0 a1 a2
   let p2:=nn (fun hu=>k29 hu a1 p1)
   let p3:=nn (fun hu=>k682 hu a1 a2)
   let p4:=fun hu=>k285 p3 hu
   let p5:=fun hu=>k251 p3 hu
   let p6:=nn (fun hu=>k662 p0 hu a1 a2)
   let p7:=fun hu=>k283 p6 hu
   let p8:=fun hu=>k592 hu a1 a2
   let p9:=nn (fun hu=>k688 hu p2 p4 p5 p7 p0 p8)
   let p10:=fun hu=>k157 p9 hu
   let p11:=fun hu=>k658 p10 hu p2 p8
   let p12:=fun hu=>k335 hu p0 p11
   let p13:=nn (fun hu=>k68 hu p12 a0)
   let p14:=fun hu=>k7 hu p6
   let p15:=nn (fun hu=>k45 p8 hu p10)
   let p16:=fun hu=>k222 hu p15
   let p17:=fun hu=>k471 hu p0 p14 p1 a2 p10 p16
   let p18:=nn (fun hu=>k85 hu p7 p17)
   k190 p13 p18
  have k690:c 13 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k682 hu a0 a1)
   let p1:=fun hu=>k303 p0 hu
   let p2:=fun hu=>k251 p0 hu
   let p3:=fun hu=>k592 hu a0 a1
   let p4:=nn (fun hu=>k689 hu a0 a1)
   let p5:=fun hu=>k166 hu p4
   let p6:=fun hu=>k70 hu p4
   let p7:=nn (fun hu=>k533 hu a0 p2 p3 p5 p6 a1)
   let p8:=fun hu=>k277 p7 hu
   let p9:=nn (fun hu=>k71 p1 hu p8)
   let p10:=fun hu=>k216 p9 hu
   let p11:=fun hu=>k667 hu a0 a1
   let p12:=fun hu=>k205 hu p4
   let p13:=nn (fun hu=>k58 p11 hu p12)
   let p14:=fun hu=>k255 hu p13
   let p15:=fun hu=>k192 p4 hu
   let p16:=nn (fun hu=>k650 p2 p5 p6 hu a0 a1)
   let p17:=fun hu=>k176 p16 hu
   let p18:=nn (fun hu=>k662 p11 hu a0 a1)
   let p19:=fun hu=>k7 hu p18
   let p20:=fun hu=>k188 p18 hu
   let p21:=nn (fun hu=>k520 p14 p15 p17 p19 p20 hu)
   let p22:=fun hu=>k100 p21 hu
   let p23:=nn (fun hu=>k77 hu p10 p22)
   let p24:=fun hu=>k186 p7 hu
   let p25:=nn (fun hu=>k574 p23 hu p24)
   let p26:=fun hu=>k178 hu p25
   let p27:=fun hu=>k106 p7 hu
   let p28:=nn (fun hu=>k27 p26 hu p27)
   let p29:=fun hu=>k301 p18 hu
   let p30:=fun hu=>k628 hu p7 p29 a0
   let p31:=nn (fun hu=>k603 p23 p24 hu p27)
   let p32:=fun hu=>k220 hu p31
   let p33:=nn (fun hu=>k42 p30 hu p32)
   k320 p28 p33
  have k691:c 12 ≠ 1 → c 38 = 0 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k690 hu a2)
   let p1:=nn (fun hu=>k497 p0 a0 hu a2)
   let p2:=fun hu=>k106 p1 hu
   let p3:=nn (fun hu=>k27 hu a0 p2)
   let p4:=fun hu=>k186 p1 hu
   let p5:=nn (fun hu=>k574 a1 hu p4)
   k178 p3 p5
  have k692:c 38 = 0 → c 36 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k691 hu a0 a1)
   let p1:=fun hu=>k179 p0 hu
   let p2:=fun hu=>k145 hu a0
   let p3:=fun hu=>k312 hu a0
   let p4:=nn (fun hu=>k624 p3 hu)
   let p5:=fun hu=>k315 hu p4
   let p6:=nn (fun hu=>k622 hu p5)
   let p7:=fun hu=>k107 hu p6
   let p8:=nn (fun hu=>k36 p2 p7 hu)
   let p9:=fun hu=>k117 p8 hu
   let p10:=nn (fun hu=>k59 hu p1 p9)
   let p11:=nn (fun hu=>k594 p10 hu p7)
   let p12:=fun hu=>k168 hu p11
   let p13:=nn (fun hu=>k619 hu p12)
   let p14:=nn (fun hu=>k494 p0 p9 hu p7)
   let p15:=fun hu=>k218 p14 hu
   let p16:=fun hu=>k309 p14 hu
   let p17:=nn (fun hu=>k690 hu a1)
   let p18:=fun hu=>k173 p17 hu
   let p19:=nn (fun hu=>k75 a1 p18 hu)
   let p20:=fun hu=>k290 p19 hu
   let p21:=nn (fun hu=>k89 p16 hu p20)
   let p22:=fun hu=>k259 hu p21
   let p23:=fun hu=>k593 hu p22
   let p24:=nn (fun hu=>k82 p15 hu p23)
   k227 p13 p24
  have k693:c 11 = 0 → c 22 ≠ 2 → c 18 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k124 a0 hu
   let p1:=nn (fun hu=>k47 p0 hu a1)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k184 hu a0
   let p4:=nn (fun hu=>k21 p3 a3 hu)
   let p5:=fun hu=>k234 p4 hu
   k38 a2 p2 p5
  have k694:c 12 = 1 → c 28 ≠ 2 → c 17 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a1)
   let p2:=nn (fun hu=>k594 p1 hu a2)
   let p3:=fun hu=>k168 hu p2
   let p4:=nn (fun hu=>k619 hu p3)
   let p5:=nn (fun hu=>k494 a0 a1 hu a2)
   let p6:=fun hu=>k218 p5 hu
   let p7:=fun hu=>k309 p5 hu
   let p8:=nn (fun hu=>k89 p7 hu a3)
   let p9:=fun hu=>k259 hu p8
   let p10:=fun hu=>k593 hu p9
   let p11:=nn (fun hu=>k82 p6 hu p10)
   k227 p4 p11
  have k695:c 23 = 2 → c 18 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k690 hu a2)
   let p1:=fun hu=>k150 hu a0
   let p2:=fun hu=>k122 hu p0
   let p3:=fun hu=>k693 hu p1 a1 p2
   let p4:=fun hu=>k692 hu a2
   let p5:=fun hu=>k100 a0 hu
   let p6:=nn (fun hu=>k77 p4 hu p5)
   let p7:=fun hu=>k170 hu p6
   let p8:=nn (fun hu=>k24 p3 p7 hu)
   let p9:=fun hu=>k186 hu p8
   let p10:=nn (fun hu=>k497 p0 hu p9 a2)
   let p11:=fun hu=>k308 p8 hu
   let p12:=fun hu=>k146 hu p6
   let p13:=fun hu=>k173 p0 hu
   let p14:=nn (fun hu=>k75 a2 p13 hu)
   let p15:=fun hu=>k290 p14 hu
   k694 p10 p11 p12 p15
  have k696:c 11 = 2 → c 36 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k690 hu a1)
   let p1:=fun hu=>k173 p0 hu
   let p2:=nn (fun hu=>k75 a1 p1 hu)
   let p3:=fun hu=>k186 hu a0
   let p4:=nn (fun hu=>k497 p0 hu p3 a1)
   let p5:=fun hu=>k308 a0 hu
   let p6:=fun hu=>k692 hu a1
   let p7:=fun hu=>k171 a0 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k146 hu p8
   let p10:=nn (fun hu=>k694 p4 p5 p9 hu)
   k290 p2 p10
  have k697:c 38 = 1 → c 18 ≠ 0 → c 21 ≠ 0 → c 44 ≠ 1 → c 27 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k216 hu a0
   let p1:=fun hu=>k170 hu a0
   let p2:=fun hu=>k696 hu a5
   let p3:=nn (fun hu=>k24 hu p1 p2)
   let p4:=fun hu=>k184 hu p3
   let p5:=nn (fun hu=>k690 hu a5)
   let p6:=fun hu=>k122 hu p5
   let p7:=nn (fun hu=>k21 p4 p6 hu)
   let p8:=fun hu=>k277 p7 hu
   let p9:=nn (fun hu=>k71 hu p0 p8)
   let p10:=fun hu=>k303 hu p9
   let p11:=nn (fun hu=>k693 p3 hu a1 p6)
   let p12:=fun hu=>k177 hu p11
   let p13:=nn (fun hu=>k38 a1 hu p12)
   let p14:=fun hu=>k252 hu p13
   let p15:=nn (fun hu=>k2 p10 p14 hu)
   let p16:=nn (fun hu=>k595 p15 hu a2)
   let p17:=fun hu=>k99 hu a0
   let p18:=fun hu=>k695 hu a1 a5
   let p19:=nn (fun hu=>k50 hu p17 p18)
   let p20:=fun hu=>k291 p19 hu
   let p21:=nn (fun hu=>k85 p20 a3 hu)
   let p22:=fun hu=>k192 hu p21
   let p23:=nn (fun hu=>k469 p5 a4 hu p22 a5)
   let p24:=fun hu=>k197 hu p23
   let p25:=fun hu=>k284 hu p21
   let p26:=nn (fun hu=>k6 hu p24 p25)
   let p27:=fun hu=>k187 p26 hu
   let p28:=fun hu=>k173 p5 hu
   let p29:=nn (fun hu=>k75 a5 p28 hu)
   let p30:=fun hu=>k290 p29 hu
   k600 p16 p27 p30 p24
  have k698:c 44 = 2 → c 35 ≠ 2 → c 0 ≠ 1 → c 21 ≠ 0 → c 27 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k192 hu a0
   let p1:=nn (fun hu=>k689 p0 hu a5)
   let p2:=nn (fun hu=>k469 p1 a4 hu p0 a5)
   let p3:=fun hu=>k197 hu p2
   let p4:=fun hu=>k284 hu a0
   let p5:=nn (fun hu=>k6 hu p3 p4)
   let p6:=fun hu=>k187 p5 hu
   let p7:=fun hu=>k173 p1 hu
   let p8:=nn (fun hu=>k75 a5 p7 hu)
   let p9:=fun hu=>k290 p8 hu
   let p10:=fun hu=>k600 hu p6 p9 p3
   k638 p10 p6 a1 a2 a3
  have k699:c 22 = 2 → c 0 ≠ 1 → c 33 ≠ 1 → c 21 ≠ 0 → c 44 ≠ 1 → c 27 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k210 a0 hu
   let p1:=fun hu=>k698 hu p0 a1 a3 a5 a6
   let p2:=fun hu=>k49 hu a0
   let p3:=nn (fun hu=>k85 hu a4 p1)
   let p4:=fun hu=>k282 hu p3
   let p5:=nn (fun hu=>k669 p1 a2 p2 p0 a4 hu p4 a5)
   let p6:=fun hu=>k270 hu p3
   let p7:=nn (fun hu=>k72 p6 hu p0)
   k323 p5 p7
  have k700:c 18 = 1 → c 33 ≠ 1 → c 23 ≠ 2 → c 21 ≠ 0 → c 44 ≠ 1 → c 27 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=fun hu=>k252 hu a0
   let p2:=fun hu=>k699 hu p1 a1 a3 a4 a5 a6
   let p3:=nn (fun hu=>k47 hu p0 p2)
   let p4:=fun hu=>k148 p3 hu
   let p5:=nn (fun hu=>k50 p4 hu a2)
   let p6:=fun hu=>k255 p5 hu
   let p7:=nn (fun hu=>k58 a5 p6 hu)
   let p8:=fun hu=>k205 p7 hu
   let p9:=nn (fun hu=>k68 hu a1 p8)
   let p10:=fun hu=>k190 p9 hu
   let p11:=nn (fun hu=>k85 p10 a4 hu)
   let p12:=fun hu=>k272 hu p11
   k698 p11 p12 p1 a3 a5 a6
  have k701:c 33 ≠ 1 → c 18 ≠ 0 → c 21 ≠ 0 → c 44 ≠ 1 → c 27 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k695 hu a1 a5
   let p1:=fun hu=>k700 hu a0 p0 a2 a3 a4 a5
   let p2:=nn (fun hu=>k38 a1 p1 hu)
   let p3:=fun hu=>k177 p2 hu
   let p4:=nn (fun hu=>k690 hu a5)
   let p5:=fun hu=>k122 hu p4
   let p6:=fun hu=>k693 hu p3 a1 p5
   let p7:=fun hu=>k696 hu a5
   let p8:=nn (fun hu=>k24 p6 hu p7)
   let p9:=fun hu=>k125 p8 hu
   let p10:=nn (fun hu=>k47 hu p9 p3)
   let p11:=fun hu=>k148 p10 hu
   let p12:=nn (fun hu=>k50 p11 hu p0)
   let p13:=fun hu=>k255 p12 hu
   let p14:=nn (fun hu=>k58 a4 p13 hu)
   let p15:=fun hu=>k205 p14 hu
   let p16:=nn (fun hu=>k68 hu a0 p15)
   let p17:=fun hu=>k190 p16 hu
   let p18:=nn (fun hu=>k85 p17 a3 hu)
   let p19:=fun hu=>k272 hu p18
   let p20:=fun hu=>k234 hu p2
   let p21:=nn (fun hu=>k21 hu p5 p20)
   let p22:=fun hu=>k275 p21 hu
   let p23:=fun hu=>k692 hu a5
   let p24:=fun hu=>k697 hu a1 a2 a3 a4 a5
   let p25:=nn (fun hu=>k77 p23 p24 hu)
   let p26:=fun hu=>k217 hu p25
   let p27:=nn (fun hu=>k71 p22 hu p26)
   let p28:=fun hu=>k304 hu p27
   k698 p18 p19 p28 a2 a4 a5
  have k702:c 33 = 1 → c 27 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k70 a0 hu
   let p1:=fun hu=>k165 hu a0
   let p2:=fun hu=>k469 hu a1 p1 p0 a2
   k689 p0 p2 a2
  have k703:c 21 ≠ 0 → c 44 ≠ 1 → c 27 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k702 hu a2 a3
   let p1:=nn (fun hu=>k701 p0 hu a0 a1 a2 a3)
   let p2:=fun hu=>k251 hu p1
   let p3:=fun hu=>k264 hu p1
   let p4:=nn (fun hu=>k690 hu a3)
   let p5:=fun hu=>k194 p4 hu
   let p6:=nn (fun hu=>k32 p3 p5 hu)
   let p7:=fun hu=>k157 p6 hu
   let p8:=nn (fun hu=>k45 a0 hu p7)
   let p9:=fun hu=>k112 hu p8
   let p10:=nn (fun hu=>k2 p2 p9 hu)
   let p11:=fun hu=>k287 p10 hu
   let p12:=fun hu=>k175 p1 hu
   let p13:=fun hu=>k699 hu p9 p0 a0 a1 a2 a3
   let p14:=nn (fun hu=>k47 p12 hu p13)
   let p15:=fun hu=>k149 p14 hu
   let p16:=fun hu=>k421 hu p11 p12 p15
   let p17:=fun hu=>k698 hu p11 p9 a0 a2 a3
   k85 p16 a1 p17
  have k704:c 44 = 0 → c 23 ≠ 1 → c 21 = 0 → c 33 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k190 hu a0
   let p1:=nn (fun hu=>k68 p0 a3 hu)
   let p2:=fun hu=>k269 hu p1
   let p3:=fun hu=>k181 a2 hu
   let p4:=fun hu=>k221 hu a2
   let p5:=fun hu=>k111 hu a2
   let p6:=fun hu=>k696 hu a4
   let p7:=fun hu=>k692 hu a4
   let p8:=nn (fun hu=>k474 a1 a0 p6 hu p7)
   let p9:=fun hu=>k287 hu p8
   let p10:=nn (fun hu=>k2 p5 hu p9)
   let p11:=fun hu=>k130 p10 hu
   let p12:=fun hu=>k541 hu p11
   let p13:=nn (fun hu=>k10 p4 hu p12)
   let p14:=fun hu=>k230 p13 hu
   let p15:=nn (fun hu=>k623 p14 hu)
   let p16:=fun hu=>k274 p15 hu
   let p17:=nn (fun hu=>k61 p3 hu p16)
   let p18:=nn (fun hu=>k542 p2 hu p17)
   let p19:=fun hu=>k102 hu p17
   let p20:=fun hu=>k155 hu a2
   let p21:=nn (fun hu=>k682 p5 hu a4)
   let p22:=fun hu=>k194 p21 hu
   let p23:=nn (fun hu=>k32 p20 p22 hu)
   let p24:=fun hu=>k244 hu p23
   let p25:=nn (fun hu=>k14 hu p19 p24)
   k245 p18 p25
  have k705:c 29 = 1 → c 7 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k102 hu a0
   let p1:=nn (fun hu=>k14 hu p0 a1)
   let p2:=fun hu=>k245 hu p1
   let p3:=nn (fun hu=>k11 p2 a2 hu)
   let p4:=nn (fun hu=>k542 hu p2 a0)
   k213 p3 p4
  have k706:c 33 ≠ 2 → c 44 ≠ 1 → c 27 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k703 hu a1 a2 a3)
   let p1:=fun hu=>k221 hu p0
   let p2:=fun hu=>k181 p0 hu
   let p3:=fun hu=>k155 hu p0
   let p4:=nn (fun hu=>k689 a0 hu a3)
   let p5:=fun hu=>k194 p4 hu
   let p6:=nn (fun hu=>k32 p3 p5 hu)
   let p7:=fun hu=>k244 hu p6
   let p8:=fun hu=>k262 hu p4
   let p9:=fun hu=>k705 hu p7 p8
   let p10:=nn (fun hu=>k61 p2 p9 hu)
   let p11:=fun hu=>k274 hu p10
   let p12:=nn (fun hu=>k623 hu p11)
   let p13:=fun hu=>k230 hu p12
   let p14:=nn (fun hu=>k469 p4 a2 hu a0 a3)
   let p15:=fun hu=>k197 hu p14
   let p16:=fun hu=>k702 hu a2 a3
   let p17:=nn (fun hu=>k68 hu p16 a0)
   let p18:=fun hu=>k190 p17 hu
   let p19:=nn (fun hu=>k85 p18 a1 hu)
   let p20:=fun hu=>k284 hu p19
   let p21:=nn (fun hu=>k6 hu p15 p20)
   let p22:=fun hu=>k187 p21 hu
   let p23:=fun hu=>k173 p4 hu
   let p24:=nn (fun hu=>k75 a3 p23 hu)
   let p25:=fun hu=>k290 p24 hu
   let p26:=fun hu=>k600 hu p22 p25 p15
   let p27:=fun hu=>k541 hu p26
   k10 p1 p13 p27
  have k707:c 44 ≠ 1 → c 27 ≠ 0 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k706 hu a0 a1 a2)
   let p1:=fun hu=>k192 p0 hu
   let p2:=nn (fun hu=>k85 hu a0 p1)
   let p3:=fun hu=>k205 hu p0
   let p4:=nn (fun hu=>k58 a1 hu p3)
   let p5:=fun hu=>k255 hu p4
   let p6:=nn (fun hu=>k703 hu a0 a1 a2)
   let p7:=fun hu=>k702 hu a1 a2
   k704 p2 p5 p6 p7 a2
  have k708:c 30 = 1 → c 44 = 1 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 hu a1
   let p1:=fun hu=>k88 a1 hu
   let p2:=fun hu=>k162 hu a0
   let p3:=nn (fun hu=>k690 hu a2)
   let p4:=fun hu=>k173 p3 hu
   let p5:=nn (fun hu=>k75 a2 p4 hu)
   let p6:=fun hu=>k290 p5 hu
   let p7:=fun hu=>k283 hu a1
   let p8:=nn (fun hu=>k600 a0 hu p6 p7)
   let p9:=fun hu=>k187 hu p8
   let p10:=nn (fun hu=>k468 a1 p2 p9 hu)
   let p11:=fun hu=>k210 hu p10
   let p12:=fun hu=>k130 hu a0
   let p13:=fun hu=>k287 hu p10
   let p14:=nn (fun hu=>k2 hu p12 p13)
   let p15:=fun hu=>k251 p14 hu
   let p16:=fun hu=>k122 hu p3
   let p17:=fun hu=>k693 hu p11 p15 p16
   let p18:=fun hu=>k696 hu a2
   let p19:=nn (fun hu=>k24 p17 hu p18)
   let p20:=fun hu=>k125 p19 hu
   let p21:=fun hu=>k695 hu p15 a2
   k520 p0 p1 p20 p9 p2 p21
  have k709:c 35 = 2 → c 0 ≠ 1 → c 23 ≠ 1 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k287 hu a0
   let p1:=nn (fun hu=>k2 hu a1 p0)
   let p2:=fun hu=>k251 p1 hu
   let p3:=fun hu=>k695 hu p2 a3
   let p4:=nn (fun hu=>k50 hu a2 p3)
   let p5:=fun hu=>k148 hu p4
   let p6:=fun hu=>k210 hu a0
   let p7:=nn (fun hu=>k690 hu a3)
   let p8:=fun hu=>k122 hu p7
   let p9:=fun hu=>k693 hu p6 p2 p8
   let p10:=fun hu=>k696 hu a3
   let p11:=nn (fun hu=>k24 p9 hu p10)
   let p12:=fun hu=>k125 p11 hu
   k47 p5 p12 p6
  have k710:c 21 = 0 → c 5 ≠ 2 → c 13 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k221 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a1)
   let p2:=fun hu=>k230 p1 hu
   let p3:=nn (fun hu=>k623 p2 hu)
   let p4:=fun hu=>k181 a0 hu
   let p5:=fun hu=>k155 hu a0
   let p6:=fun hu=>k194 a2 hu
   let p7:=nn (fun hu=>k32 p5 p6 hu)
   let p8:=fun hu=>k244 hu p7
   let p9:=fun hu=>k262 hu a2
   let p10:=fun hu=>k705 hu p8 p9
   let p11:=nn (fun hu=>k61 p4 p10 hu)
   k274 p3 p11
  have k711:c 0 ≠ 1 → c 44 = 1 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k708 hu a1 a2
   let p1:=fun hu=>k271 hu a1
   let p2:=fun hu=>k292 hu a1
   let p3:=fun hu=>k709 hu a0 p2 a2
   let p4:=nn (fun hu=>k72 hu p1 p3)
   let p5:=fun hu=>k322 hu p4
   let p6:=nn (fun hu=>k638 p0 p5 p3 a0 hu)
   let p7:=fun hu=>k541 hu p0
   let p8:=nn (fun hu=>k690 hu a2)
   k710 p6 p7 p8
  have k712:c 44 = 1 → c 36 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k690 hu a1)
   let p1:=fun hu=>k194 p0 hu
   let p2:=fun hu=>k708 hu a0 a1
   let p3:=fun hu=>k541 hu p2
   let p4:=fun hu=>k710 hu p3 p0
   let p5:=nn (fun hu=>k711 hu a0 a1)
   let p6:=fun hu=>k112 p5 hu
   let p7:=nn (fun hu=>k45 p4 p6 hu)
   let p8:=fun hu=>k157 hu p7
   let p9:=nn (fun hu=>k32 hu p1 p8)
   let p10:=fun hu=>k264 p9 hu
   let p11:=fun hu=>k252 p5 hu
   let p12:=nn (fun hu=>k38 p10 p11 hu)
   let p13:=fun hu=>k177 p12 hu
   let p14:=fun hu=>k122 hu p0
   let p15:=fun hu=>k693 hu p13 p10 p14
   let p16:=fun hu=>k696 hu a1
   let p17:=nn (fun hu=>k24 p15 hu p16)
   let p18:=fun hu=>k292 hu a0
   let p19:=fun hu=>k695 hu p10 a1
   let p20:=nn (fun hu=>k50 hu p18 p19)
   let p21:=fun hu=>k148 hu p20
   let p22:=nn (fun hu=>k47 p21 hu p13)
   k125 p17 p22
  have k713:c 36 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k692 hu a0
   let p1:=fun hu=>k712 hu a0
   let p2:=nn (fun hu=>k707 p1 hu a0)
   let p3:=fun hu=>k96 p2 hu
   let p4:=nn (fun hu=>k624 p3 hu)
   let p5:=fun hu=>k313 p4 hu
   let p6:=nn (fun hu=>k77 p0 hu p5)
   let p7:=fun hu=>k170 hu p6
   let p8:=fun hu=>k696 hu a0
   let p9:=nn (fun hu=>k24 hu p7 p8)
   let p10:=fun hu=>k254 hu p2
   let p11:=fun hu=>k99 hu p6
   let p12:=nn (fun hu=>k50 p10 p11 hu)
   let p13:=fun hu=>k150 hu p12
   let p14:=nn (fun hu=>k690 hu a0)
   let p15:=fun hu=>k122 hu p14
   let p16:=nn (fun hu=>k693 p9 p13 hu p15)
   let p17:=fun hu=>k264 hu p16
   let p18:=fun hu=>k194 p14 hu
   let p19:=fun hu=>k173 p14 hu
   let p20:=nn (fun hu=>k75 a0 p19 hu)
   let p21:=fun hu=>k290 p20 hu
   let p22:=fun hu=>k241 hu p20
   let p23:=fun hu=>k226 hu p20
   let p24:=fun hu=>k590 hu p2 p21 p22 p8 p23
   let p25:=nn (fun hu=>k85 hu p1 p24)
   let p26:=nn (fun hu=>k474 p11 p25 p8 hu p0)
   let p27:=nn (fun hu=>k709 p26 hu p11 a0)
   let p28:=fun hu=>k130 p27 hu
   let p29:=fun hu=>k541 hu p28
   let p30:=fun hu=>k710 hu p29 p14
   let p31:=fun hu=>k112 p27 hu
   let p32:=nn (fun hu=>k45 p30 p31 hu)
   let p33:=fun hu=>k157 hu p32
   k32 p17 p18 p33
  have k714:c 36 = 2 → False :=fun a0=>
   let p0:=fun hu=>k76 hu a0
   k713 p0
  have k715:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k30 a0 hu
   let p1:=fun hu=>k172 a0 hu
   k690 p0 p1
  have k716:c 12 = 0 → False :=fun a0=>
   let p0:=fun hu=>k224 a0 hu
   k713 p0
  have k717:c 26 = 0 → False :=fun a0=>
   let p0:=fun hu=>k239 a0 hu
   k713 p0
  have k718:c 45 = 0 → False :=fun a0=>
   let p0:=fun hu=>k288 hu a0
   k713 p0
  have k719:c 14 = 2 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k112 a1 hu
   let p1:=fun hu=>k157 a0 hu
   let p2:=nn (fun hu=>k45 hu p0 p1)
   let p3:=fun hu=>k130 a1 hu
   let p4:=fun hu=>k541 hu p3
   let p5:=fun hu=>k715 hu
   let p6:=fun hu=>k195 hu a0
   let p7:=nn (fun hu=>k29 p5 hu p6)
   k710 p2 p4 p7
  have k720:c 11 = 0 → c 42 ≠ 2 → c 20 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k716 hu
   let p1:=fun hu=>k184 hu a0
   let p2:=nn (fun hu=>k21 p1 hu a3)
   let p3:=fun hu=>k105 p2 hu
   let p4:=nn (fun hu=>k27 p0 p3 hu)
   let p5:=fun hu=>k321 p4 hu
   let p6:=nn (fun hu=>k42 hu a2 p5)
   let p7:=fun hu=>k218 p6 hu
   let p8:=nn (fun hu=>k82 p7 hu a1)
   let p9:=fun hu=>k227 hu p8
   let p10:=fun hu=>k132 p6 hu
   let p11:=fun hu=>k306 a0 hu
   let p12:=fun hu=>k180 p4 hu
   let p13:=nn (fun hu=>k59 p11 hu p12)
   let p14:=fun hu=>k143 p13 hu
   let p15:=nn (fun hu=>k80 p10 p14 hu)
   let p16:=fun hu=>k168 hu p15
   k619 p9 p16
  have k721:c 11 ≠ 2 → c 11 ≠ 0 → c 42 ≠ 2 → c 20 ≠ 1 → c 27 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k24 a1 hu a0)
   let p1:=fun hu=>k125 p0 hu
   let p2:=nn (fun hu=>k450 p1 a0 hu a4)
   let p3:=nn (fun hu=>k449 hu p1 a0 a4)
   let p4:=fun hu=>k37 hu p3
   let p5:=nn (fun hu=>k594 p2 hu p4)
   let p6:=fun hu=>k168 hu p5
   let p7:=nn (fun hu=>k619 hu p6)
   let p8:=nn (fun hu=>k597 p1 a0 a4 a2 hu)
   let p9:=fun hu=>k321 p8 hu
   let p10:=nn (fun hu=>k42 hu a3 p9)
   let p11:=fun hu=>k218 p10 hu
   let p12:=nn (fun hu=>k82 p11 hu a2)
   k227 p7 p12
  have k722:c 21 = 0 → c 3 ≠ 0 → c 27 = 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k718 hu
   let p1:=fun hu=>k715 hu
   let p2:=fun hu=>k710 a0 a3 hu
   let p3:=nn (fun hu=>k29 p1 p2 hu)
   let p4:=fun hu=>k263 hu p3
   let p5:=fun hu=>k221 hu a0
   let p6:=nn (fun hu=>k10 p5 hu a3)
   let p7:=fun hu=>k230 p6 hu
   let p8:=nn (fun hu=>k623 p7 hu)
   let p9:=fun hu=>k274 p8 hu
   let p10:=nn (fun hu=>k391 a2 p4 p9 hu)
   let p11:=fun hu=>k181 a0 hu
   let p12:=nn (fun hu=>k61 p11 hu p9)
   let p13:=nn (fun hu=>k561 p10 hu p12)
   let p14:=fun hu=>k197 hu p13
   let p15:=nn (fun hu=>k6 a1 p14 hu)
   let p16:=fun hu=>k302 p15 hu
   let p17:=nn (fun hu=>k89 p0 hu p16)
   let p18:=fun hu=>k310 hu p17
   let p19:=fun hu=>k716 hu
   let p20:=fun hu=>k259 hu p17
   let p21:=fun hu=>k593 hu p20
   let p22:=fun hu=>k123 hu p3
   let p23:=fun hu=>k720 hu p21 p18 p22
   let p24:=nn (fun hu=>k721 hu p23 p21 p18 a2)
   let p25:=fun hu=>k308 p24 hu
   let p26:=fun hu=>k96 a2 hu
   let p27:=nn (fun hu=>k624 p26 hu)
   let p28:=fun hu=>k315 hu p27
   let p29:=nn (fun hu=>k622 hu p28)
   let p30:=fun hu=>k107 hu p29
   let p31:=fun hu=>k694 hu p25 p30 p16
   let p32:=nn (fun hu=>k27 p19 p31 hu)
   let p33:=fun hu=>k321 p32 hu
   let p34:=nn (fun hu=>k42 hu p18 p33)
   let p35:=fun hu=>k218 p34 hu
   let p36:=nn (fun hu=>k82 p35 hu p21)
   let p37:=fun hu=>k227 hu p36
   let p38:=nn (fun hu=>k619 p37 hu)
   let p39:=fun hu=>k168 p38 hu
   let p40:=fun hu=>k594 hu p39 p30
   let p41:=nn (fun hu=>k59 p40 hu p25)
   let p42:=fun hu=>k132 p34 hu
   let p43:=nn (fun hu=>k80 p42 hu p39)
   k143 p41 p43
  have k723:c 26 = 2 → c 21 ≠ 0 → c 27 = 0 → c 14 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k166 a0 hu
   k443 a0 a1 p0 a3 a2
  have k724:c 20 = 0 → c 28 ≠ 2 → c 42 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 a0 hu
   let p1:=nn (fun hu=>k82 p0 hu a2)
   let p2:=fun hu=>k227 hu p1
   let p3:=nn (fun hu=>k619 p2 hu)
   let p4:=fun hu=>k168 p3 hu
   let p5:=fun hu=>k594 hu p4 a3
   let p6:=nn (fun hu=>k59 p5 hu a1)
   let p7:=fun hu=>k132 a0 hu
   let p8:=nn (fun hu=>k80 p7 hu p4)
   k143 p6 p8
  have k725:c 28 ≠ 2 → c 45 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k718 hu
   let p1:=nn (fun hu=>k89 p0 hu a1)
   let p2:=fun hu=>k259 hu p1
   let p3:=fun hu=>k593 hu p2
   let p4:=fun hu=>k724 hu a0 p3 a2
   let p5:=fun hu=>k310 hu p1
   let p6:=fun hu=>k716 hu
   let p7:=fun hu=>k694 hu a0 a2 a1
   let p8:=nn (fun hu=>k27 p6 p7 hu)
   let p9:=fun hu=>k321 p8 hu
   k42 p4 p5 p9
  have k726:c 27 = 0 → c 23 ≠ 1 → c 44 ≠ 1 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k254 hu a0
   let p1:=nn (fun hu=>k50 p0 a1 hu)
   let p2:=fun hu=>k293 p1 hu
   let p3:=nn (fun hu=>k85 hu a2 p2)
   let p4:=fun hu=>k282 hu p3
   let p5:=fun hu=>k717 hu
   let p6:=fun hu=>k130 a3 hu
   let p7:=fun hu=>k541 hu p6
   let p8:=fun hu=>k722 hu p4 a0 p7
   let p9:=fun hu=>k719 hu a3
   let p10:=fun hu=>k723 hu p8 a0 p9
   let p11:=nn (fun hu=>k55 p5 hu p10)
   let p12:=fun hu=>k197 hu p11
   let p13:=nn (fun hu=>k6 p4 p12 hu)
   let p14:=fun hu=>k302 p13 hu
   let p15:=fun hu=>k96 a0 hu
   let p16:=nn (fun hu=>k624 p15 hu)
   let p17:=fun hu=>k315 hu p16
   let p18:=nn (fun hu=>k622 hu p17)
   let p19:=fun hu=>k107 hu p18
   let p20:=nn (fun hu=>k725 hu p14 p19)
   let p21:=fun hu=>k308 hu p20
   let p22:=fun hu=>k718 hu
   let p23:=nn (fun hu=>k89 p22 hu p14)
   let p24:=fun hu=>k259 hu p23
   let p25:=fun hu=>k593 hu p24
   let p26:=fun hu=>k310 hu p23
   let p27:=nn (fun hu=>k721 p21 hu p25 p26 a0)
   let p28:=nn (fun hu=>k720 p27 p25 p26 hu)
   let p29:=fun hu=>k716 hu
   let p30:=fun hu=>k714 hu
   let p31:=nn (fun hu=>k387 p28 hu p29 p30)
   let p32:=fun hu=>k150 hu p1
   let p33:=fun hu=>k180 hu p20
   let p34:=nn (fun hu=>k27 p29 hu p33)
   let p35:=fun hu=>k105 hu p34
   let p36:=nn (fun hu=>k693 p27 p32 hu p35)
   let p37:=fun hu=>k264 hu p36
   let p38:=nn (fun hu=>k32 p37 hu p9)
   k194 p31 p38
  have k727:c 10 = 2 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k252 a1 hu
   let p1:=fun hu=>k234 a0 hu
   let p2:=nn (fun hu=>k38 hu p0 p1)
   let p3:=fun hu=>k264 hu p2
   let p4:=fun hu=>k715 hu
   let p5:=fun hu=>k123 a0 hu
   let p6:=nn (fun hu=>k29 p4 hu p5)
   let p7:=fun hu=>k194 p6 hu
   let p8:=fun hu=>k719 hu a1
   k32 p3 p7 p8
  have k728:c 20 ≠ 1 → c 42 ≠ 2 → c 11 ≠ 2 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k727 hu a3
   let p1:=fun hu=>k720 hu a1 a0 p0
   let p2:=nn (fun hu=>k24 p1 hu a2)
   let p3:=fun hu=>k170 p2 hu
   let p4:=fun hu=>k185 hu p2
   let p5:=nn (fun hu=>k21 hu p4 p0)
   let p6:=fun hu=>k275 p5 hu
   let p7:=fun hu=>k304 a3 hu
   let p8:=nn (fun hu=>k71 p6 p7 hu)
   let p9:=fun hu=>k217 p8 hu
   let p10:=nn (fun hu=>k77 hu p3 p9)
   let p11:=nn (fun hu=>k603 p10 a2 a1 hu)
   let p12:=fun hu=>k321 p11 hu
   let p13:=nn (fun hu=>k42 hu a0 p12)
   let p14:=nn (fun hu=>k574 p10 hu a2)
   let p15:=fun hu=>k60 p14 hu
   let p16:=fun hu=>k312 hu p10
   let p17:=nn (fun hu=>k624 p16 hu)
   let p18:=fun hu=>k315 hu p17
   let p19:=nn (fun hu=>k622 hu p18)
   let p20:=fun hu=>k107 hu p19
   k724 p13 p15 a1 p20
  have k729:c 20 = 1 → c 23 ≠ 1 → c 44 ≠ 1 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k43 hu a0
   let p1:=fun hu=>k310 a0 hu
   let p2:=fun hu=>k677 hu p0 p1
   let p3:=fun hu=>k718 hu
   let p4:=nn (fun hu=>k89 p3 p1 hu)
   let p5:=fun hu=>k260 hu p4
   let p6:=nn (fun hu=>k16 p2 hu p5)
   let p7:=fun hu=>k140 p6 hu
   let p8:=fun hu=>k302 hu p4
   let p9:=fun hu=>k588 hu p2 p1 p8
   let p10:=fun hu=>k130 a3 hu
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k163 hu p11
   let p13:=nn (fun hu=>k18 hu p7 p12)
   let p14:=fun hu=>k322 p13 hu
   let p15:=fun hu=>k286 a3 hu
   let p16:=nn (fun hu=>k72 p14 p15 hu)
   let p17:=fun hu=>k272 p16 hu
   let p18:=nn (fun hu=>k85 hu a2 p17)
   let p19:=fun hu=>k190 hu p18
   let p20:=fun hu=>k726 hu a1 a2 a3
   let p21:=fun hu=>k495 hu p17 p20 a1
   let p22:=fun hu=>k717 hu
   let p23:=fun hu=>k187 hu p13
   let p24:=nn (fun hu=>k6 p23 hu p8)
   let p25:=fun hu=>k197 p24 hu
   let p26:=nn (fun hu=>k55 p22 p25 hu)
   let p27:=fun hu=>k166 p26 hu
   k68 p19 p21 p27
  have k730:c 8 = 1 → c 23 ≠ 1 → c 44 ≠ 1 → c 0 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=fun hu=>k298 a0 hu
   let p2:=nn (fun hu=>k626 hu p1)
   let p3:=fun hu=>k316 hu p2
   let p4:=fun hu=>k130 a3 hu
   let p5:=nn (fun hu=>k63 p3 p4 hu)
   let p6:=fun hu=>k163 hu p5
   let p7:=nn (fun hu=>k18 hu p0 p6)
   let p8:=fun hu=>k322 p7 hu
   let p9:=fun hu=>k286 a3 hu
   let p10:=nn (fun hu=>k72 p8 p9 hu)
   let p11:=fun hu=>k272 p10 hu
   let p12:=nn (fun hu=>k85 hu a2 p11)
   let p13:=fun hu=>k190 hu p12
   let p14:=fun hu=>k726 hu a1 a2 a3
   let p15:=fun hu=>k495 hu p11 p14 a1
   let p16:=fun hu=>k717 hu
   let p17:=fun hu=>k187 hu p7
   let p18:=fun hu=>k718 hu
   let p19:=fun hu=>k259 a0 hu
   let p20:=nn (fun hu=>k89 p18 p19 hu)
   let p21:=fun hu=>k302 hu p20
   let p22:=nn (fun hu=>k6 p17 hu p21)
   let p23:=fun hu=>k197 p22 hu
   let p24:=nn (fun hu=>k55 p16 p23 hu)
   let p25:=fun hu=>k166 p24 hu
   k68 p13 p15 p25
  have k731:c 17 = 1 → c 38 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k146 a0 hu
   let p1:=nn (fun hu=>k77 hu p0 a1)
   let p2:=fun hu=>k312 hu p1
   let p3:=fun hu=>k107 a0 hu
   let p4:=nn (fun hu=>k622 p3 hu)
   let p5:=fun hu=>k315 p4 hu
   k624 p2 p5
  have k732:c 42 ≠ 2 → c 20 ≠ 1 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k728 a1 a0 hu a2)
   let p1:=fun hu=>k308 p0 hu
   let p2:=fun hu=>k171 p0 hu
   let p3:=fun hu=>k731 hu p2
   let p4:=fun hu=>k724 hu p1 a0 p3
   let p5:=nn (fun hu=>k42 p4 a1 hu)
   let p6:=nn (fun hu=>k725 p1 hu p3)
   k311 p5 p6
  have k733:c 23 ≠ 1 → c 44 ≠ 1 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k729 hu a0 a1 a2
   let p1:=nn (fun hu=>k732 hu p0 a2)
   let p2:=fun hu=>k730 hu a0 a1 a2
   k593 p1 p2
  have k734:c 27 = 0 → c 20 = 1 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k43 hu a1
   let p1:=fun hu=>k310 a1 hu
   let p2:=fun hu=>k677 hu p0 p1
   let p3:=fun hu=>k718 hu
   let p4:=nn (fun hu=>k89 p3 p1 hu)
   let p5:=fun hu=>k260 hu p4
   let p6:=nn (fun hu=>k16 p2 hu p5)
   let p7:=fun hu=>k140 p6 hu
   let p8:=fun hu=>k302 hu p4
   let p9:=fun hu=>k588 hu p2 p1 p8
   let p10:=fun hu=>k130 a2 hu
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k163 hu p11
   let p13:=nn (fun hu=>k18 hu p7 p12)
   let p14:=fun hu=>k187 hu p13
   let p15:=nn (fun hu=>k6 p14 hu p8)
   let p16:=fun hu=>k717 hu
   let p17:=fun hu=>k541 hu p10
   let p18:=fun hu=>k722 hu p14 a0 p17
   let p19:=fun hu=>k719 hu a2
   let p20:=fun hu=>k723 hu p18 a0 p19
   let p21:=nn (fun hu=>k55 p16 hu p20)
   k197 p15 p21
  have k735:c 20 = 1 → c 44 ≠ 1 → c 0 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k43 hu a0
   let p1:=fun hu=>k310 a0 hu
   let p2:=fun hu=>k677 hu p0 p1
   let p3:=fun hu=>k718 hu
   let p4:=nn (fun hu=>k89 p3 p1 hu)
   let p5:=fun hu=>k260 hu p4
   let p6:=nn (fun hu=>k16 p2 hu p5)
   let p7:=fun hu=>k140 p6 hu
   let p8:=fun hu=>k302 hu p4
   let p9:=fun hu=>k588 hu p2 p1 p8
   let p10:=fun hu=>k130 a2 hu
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k163 hu p11
   let p13:=nn (fun hu=>k18 hu p7 p12)
   let p14:=fun hu=>k322 p13 hu
   let p15:=fun hu=>k286 a2 hu
   let p16:=fun hu=>k734 hu a0 a2
   let p17:=nn (fun hu=>k733 hu a1 a2)
   let p18:=fun hu=>k52 p17 hu
   let p19:=fun hu=>k343 hu p16 p18
   let p20:=fun hu=>k304 a2 hu
   let p21:=fun hu=>k99 p17 hu
   let p22:=nn (fun hu=>k77 p19 p21 hu)
   let p23:=fun hu=>k217 hu p22
   let p24:=nn (fun hu=>k71 hu p20 p23)
   let p25:=fun hu=>k275 hu p24
   let p26:=fun hu=>k252 a2 hu
   let p27:=fun hu=>k676 hu p19 p18 p25 p26
   let p28:=fun hu=>k678 hu p27 p18 a1
   k72 p14 p15 p28
  have k736:c 44 ≠ 1 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k717 hu
   let p1:=fun hu=>k735 hu a0 a1
   let p2:=nn (fun hu=>k732 hu p1 a1)
   let p3:=nn (fun hu=>k593 p2 hu)
   let p4:=fun hu=>k140 p3 hu
   let p5:=fun hu=>k154 hu p2
   let p6:=nn (fun hu=>k621 hu p5)
   let p7:=fun hu=>k93 p6 hu
   let p8:=nn (fun hu=>k626 hu p7)
   let p9:=fun hu=>k316 hu p8
   let p10:=fun hu=>k130 a1 hu
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k163 hu p11
   let p13:=nn (fun hu=>k18 hu p4 p12)
   let p14:=fun hu=>k187 hu p13
   let p15:=fun hu=>k718 hu
   let p16:=fun hu=>k259 p3 hu
   let p17:=nn (fun hu=>k89 p15 p16 hu)
   let p18:=fun hu=>k302 hu p17
   let p19:=nn (fun hu=>k6 p14 hu p18)
   let p20:=fun hu=>k197 p19 hu
   let p21:=nn (fun hu=>k55 p0 p20 hu)
   let p22:=fun hu=>k166 p21 hu
   let p23:=fun hu=>k719 hu a1
   let p24:=nn (fun hu=>k733 hu a0 a1)
   let p25:=fun hu=>k99 p24 hu
   let p26:=fun hu=>k322 p13 hu
   let p27:=fun hu=>k286 a1 hu
   let p28:=nn (fun hu=>k72 p26 p27 hu)
   let p29:=fun hu=>k52 p24 hu
   let p30:=nn (fun hu=>k678 p28 hu p29 a0)
   let p31:=fun hu=>k124 hu p30
   let p32:=fun hu=>k220 hu p2
   let p33:=nn (fun hu=>k42 hu p1 p32)
   let p34:=fun hu=>k132 p33 hu
   let p35:=fun hu=>k83 hu p2
   let p36:=fun hu=>k367 hu p32 p35
   let p37:=nn (fun hu=>k80 p34 p36 hu)
   let p38:=fun hu=>k373 hu p31 p37
   let p39:=nn (fun hu=>k77 hu p25 p38)
   let p40:=nn (fun hu=>k343 p39 hu p29)
   let p41:=nn (fun hu=>k443 p21 hu p22 p23 p40)
   let p42:=fun hu=>k541 hu p10
   k722 p41 p14 p40 p42
  have k737:c 8 = 1 → c 0 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k736 hu a1)
   let p1:=fun hu=>k283 hu p0
   let p2:=fun hu=>k718 hu
   let p3:=fun hu=>k259 a0 hu
   let p4:=nn (fun hu=>k89 p2 p3 hu)
   let p5:=fun hu=>k302 hu p4
   let p6:=nn (fun hu=>k6 hu p1 p5)
   let p7:=fun hu=>k187 p6 hu
   let p8:=fun hu=>k140 a0 hu
   let p9:=fun hu=>k298 a0 hu
   let p10:=nn (fun hu=>k626 hu p9)
   let p11:=fun hu=>k316 hu p10
   let p12:=fun hu=>k130 a1 hu
   let p13:=nn (fun hu=>k63 p11 p12 hu)
   let p14:=fun hu=>k163 hu p13
   k18 p7 p8 p14
  have k738:c 0 = 1 → False :=fun a0=>
   let p0:=fun hu=>k737 hu a0
   let p1:=fun hu=>k593 hu p0
   let p2:=nn (fun hu=>k732 p1 hu a0)
   let p3:=fun hu=>k43 hu p2
   let p4:=fun hu=>k310 p2 hu
   let p5:=fun hu=>k677 hu p3 p4
   let p6:=nn (fun hu=>k16 p5 p0 hu)
   let p7:=fun hu=>k718 hu
   let p8:=nn (fun hu=>k89 p7 p4 hu)
   k260 p6 p8
  have k739:c 9 ≠ 1 → c 8 = 0 → c 45 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k677 a1 hu a2)
   let p1:=fun hu=>k43 p0 hu
   let p2:=fun hu=>k715 hu
   let p3:=nn (fun hu=>k683 a1 hu a0)
   let p4:=fun hu=>k64 p3 hu
   let p5:=fun hu=>k139 a1 hu
   let p6:=nn (fun hu=>k18 p5 a0 hu)
   let p7:=fun hu=>k324 p6 hu
   let p8:=fun hu=>k738 hu
   let p9:=nn (fun hu=>k638 p4 p5 p7 p8 hu)
   let p10:=fun hu=>k541 hu p4
   let p11:=fun hu=>k710 p9 p10 hu
   let p12:=nn (fun hu=>k29 p2 p11 hu)
   let p13:=fun hu=>k123 hu p12
   let p14:=fun hu=>k720 hu a3 p1 p13
   let p15:=fun hu=>k155 hu p9
   let p16:=fun hu=>k438 hu p15 p13 p11
   let p17:=fun hu=>k129 hu p3
   let p18:=nn (fun hu=>k2 p17 p8 hu)
   let p19:=fun hu=>k253 p18 hu
   let p20:=nn (fun hu=>k38 hu p16 p19)
   let p21:=fun hu=>k232 hu p20
   let p22:=nn (fun hu=>k21 p21 hu p13)
   let p23:=fun hu=>k185 p22 hu
   let p24:=nn (fun hu=>k24 p14 p23 hu)
   let p25:=fun hu=>k105 p22 hu
   let p26:=nn (fun hu=>k544 a1 hu a2 a3 p25)
   let p27:=nn (fun hu=>k731 p26 hu)
   k171 p24 p27
  have k740:c 10 = 1 → c 9 ≠ 2 → c 9 ≠ 0 → c 3 ≠ 2 → c 45 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=fun hu=>k105 a0 hu
   k556 a2 a3 a4 a1 p0 p1
  have k741:c 10 ≠ 0 → c 10 ≠ 1 → c 44 ≠ 0 → c 30 ≠ 1 → c 9 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k21 a0 a1 hu)
   let p1:=fun hu=>k727 p0 hu
   let p2:=fun hu=>k541 hu a3
   let p3:=fun hu=>k715 hu
   let p4:=fun hu=>k123 p0 hu
   let p5:=nn (fun hu=>k29 p3 hu p4)
   let p6:=fun hu=>k710 hu p2 p5
   let p7:=nn (fun hu=>k638 a3 a4 hu p1 p6)
   let p8:=fun hu=>k210 hu p7
   let p9:=fun hu=>k595 hu a3 p6
   let p10:=nn (fun hu=>k2 hu p1 p9)
   let p11:=fun hu=>k251 p10 hu
   let p12:=fun hu=>k693 hu p8 p11 a1
   let p13:=fun hu=>k186 p0 hu
   let p14:=nn (fun hu=>k24 p12 hu p13)
   let p15:=fun hu=>k125 p14 hu
   let p16:=nn (fun hu=>k47 hu p15 p8)
   let p17:=fun hu=>k148 p16 hu
   let p18:=fun hu=>k272 p7 hu
   let p19:=nn (fun hu=>k85 a2 hu p18)
   let p20:=fun hu=>k292 hu p19
   let p21:=fun hu=>k106 p0 hu
   let p22:=fun hu=>k603 hu p13 a5 p21
   let p23:=fun hu=>k170 p14 hu
   let p24:=nn (fun hu=>k77 p22 p23 hu)
   let p25:=fun hu=>k100 hu p24
   k50 p17 p20 p25
  have k742:c 35 = 2 → c 22 ≠ 1 → c 23 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 hu a0
   let p1:=nn (fun hu=>k47 hu a1 p0)
   let p2:=fun hu=>k148 p1 hu
   let p3:=fun hu=>k272 a0 hu
   let p4:=nn (fun hu=>k85 a3 hu p3)
   let p5:=fun hu=>k292 hu p4
   k50 p2 p5 a2
  have k743:c 38 = 2 → c 10 = 0 → c 44 ≠ 0 → c 30 ≠ 1 → c 9 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k184 a1 hu
   let p1:=fun hu=>k171 hu a0
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k125 p2 hu
   let p4:=fun hu=>k100 hu a0
   let p5:=fun hu=>k742 hu p3 p4 a2
   let p6:=fun hu=>k738 hu
   let p7:=nn (fun hu=>k638 a3 a4 p5 p6 hu)
   let p8:=fun hu=>k155 hu p7
   let p9:=fun hu=>k541 hu a3
   let p10:=fun hu=>k710 p7 p9 hu
   let p11:=fun hu=>k46 p7 hu
   k377 a1 p3 p8 p10 p11 p5
  have k744:c 45 = 2 → c 8 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k260 hu a0
   let p1:=nn (fun hu=>k16 hu a1 p0)
   let p2:=fun hu=>k91 hu a0
   let p3:=nn (fun hu=>k739 hu p1 p2 a2)
   let p4:=fun hu=>k20 p3 hu
   let p5:=fun hu=>k139 p1 hu
   let p6:=fun hu=>k302 hu a0
   let p7:=fun hu=>k740 hu p4 p5 p6 p2
   let p8:=fun hu=>k188 hu p3
   let p9:=nn (fun hu=>k6 hu p8 p6)
   let p10:=fun hu=>k282 p9 hu
   let p11:=fun hu=>k162 p3 hu
   let p12:=nn (fun hu=>k741 hu p7 p10 p11 p5 a2)
   let p13:=fun hu=>k184 p12 hu
   let p14:=nn (fun hu=>k677 p1 hu p2)
   let p15:=fun hu=>k743 hu p12 p10 p11 p5
   let p16:=fun hu=>k731 hu p15
   let p17:=nn (fun hu=>k724 p14 hu a2 p16)
   let p18:=fun hu=>k308 hu p17
   let p19:=nn (fun hu=>k24 p13 hu p18)
   let p20:=fun hu=>k132 p14 hu
   let p21:=fun hu=>k158 p1 hu
   let p22:=nn (fun hu=>k82 p21 hu a2)
   let p23:=fun hu=>k227 hu p22
   let p24:=nn (fun hu=>k619 p23 hu)
   let p25:=fun hu=>k168 p24 hu
   let p26:=nn (fun hu=>k80 p20 hu p25)
   let p27:=fun hu=>k200 p26 hu
   let p28:=nn (fun hu=>k625 p27 hu)
   let p29:=fun hu=>k207 hu p28
   let p30:=nn (fun hu=>k36 hu p16 p29)
   let p31:=fun hu=>k145 p30 hu
   let p32:=nn (fun hu=>k77 p31 hu p15)
   k170 p19 p32
  have k745:c 9 ≠ 0 → c 38 ≠ 2 → c 45 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k731 hu a1
   let p1:=nn (fun hu=>k725 hu a2 p0)
   let p2:=fun hu=>k60 hu p1
   let p3:=fun hu=>k308 hu p1
   let p4:=fun hu=>k574 hu p2 p3
   let p5:=nn (fun hu=>k77 p4 hu a1)
   let p6:=fun hu=>k216 hu p5
   let p7:=fun hu=>k170 hu p5
   let p8:=nn (fun hu=>k24 hu p7 p3)
   let p9:=fun hu=>k718 hu
   let p10:=nn (fun hu=>k89 p9 hu a2)
   let p11:=fun hu=>k310 hu p10
   let p12:=nn (fun hu=>k720 p8 a3 p11 hu)
   let p13:=fun hu=>k277 p12 hu
   let p14:=nn (fun hu=>k71 hu p6 p13)
   let p15:=fun hu=>k303 hu p14
   let p16:=fun hu=>k738 hu
   let p17:=fun hu=>k184 hu p8
   let p18:=fun hu=>k716 hu
   let p19:=fun hu=>k180 hu p1
   let p20:=nn (fun hu=>k27 p18 hu p19)
   let p21:=fun hu=>k105 hu p20
   let p22:=fun hu=>k301 hu p10
   let p23:=fun hu=>k600 hu a0 a2 p22
   let p24:=nn (fun hu=>k741 p17 p21 hu p23 a0 a3)
   let p25:=fun hu=>k124 p8 hu
   let p26:=fun hu=>k99 hu p5
   let p27:=nn (fun hu=>k421 p24 hu p25 p26)
   let p28:=fun hu=>k287 hu p27
   k2 p15 p16 p28
  have k746:c 38 ≠ 2 → c 45 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k738 hu
   let p1:=fun hu=>k731 hu a0
   let p2:=nn (fun hu=>k725 hu a1 p1)
   let p3:=fun hu=>k60 hu p2
   let p4:=fun hu=>k308 hu p2
   let p5:=fun hu=>k574 hu p3 p4
   let p6:=nn (fun hu=>k77 p5 hu a0)
   let p7:=fun hu=>k170 hu p6
   let p8:=nn (fun hu=>k24 hu p7 p4)
   let p9:=fun hu=>k124 p8 hu
   let p10:=nn (fun hu=>k745 hu a0 a1 a2)
   let p11:=fun hu=>k187 hu p10
   let p12:=fun hu=>k718 hu
   let p13:=nn (fun hu=>k89 p12 hu a1)
   let p14:=fun hu=>k301 hu p13
   let p15:=nn (fun hu=>k6 p11 p14 hu)
   let p16:=fun hu=>k284 p15 hu
   let p17:=fun hu=>k19 p10 hu
   let p18:=fun hu=>k99 hu p6
   let p19:=nn (fun hu=>k490 hu p9 p16 p11 p17 p18)
   let p20:=fun hu=>k287 hu p19
   let p21:=nn (fun hu=>k2 hu p0 p20)
   let p22:=fun hu=>k210 hu p19
   let p23:=fun hu=>k716 hu
   let p24:=fun hu=>k180 hu p2
   let p25:=nn (fun hu=>k27 p23 hu p24)
   let p26:=fun hu=>k105 hu p25
   let p27:=nn (fun hu=>k693 p8 p22 hu p26)
   k251 p21 p27
  have k747:c 35 ≠ 2 → c 22 ≠ 0 → c 9 ≠ 1 → c 33 ≠ 1 → c 44 ≠ 2 → c 3 ≠ 0 → c 27 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k468 hu a2 a5 a0
   k669 a4 a3 a1 a0 p0 a2 a5 a6
  have k748:c 11 ≠ 1 → c 9 ≠ 1 → c 3 ≠ 0 → c 45 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k738 hu
   let p1:=nn (fun hu=>k746 hu a3 a4)
   let p2:=fun hu=>k78 hu p1
   let p3:=fun hu=>k100 hu p1
   let p4:=fun hu=>k352 hu a0 p2 p3
   let p5:=fun hu=>k717 hu
   let p6:=fun hu=>k718 hu
   let p7:=nn (fun hu=>k89 p6 hu a3)
   let p8:=fun hu=>k301 hu p7
   let p9:=nn (fun hu=>k6 a2 p8 hu)
   let p10:=fun hu=>k198 p9 hu
   let p11:=nn (fun hu=>k55 p5 hu p10)
   let p12:=fun hu=>k165 p11 hu
   let p13:=fun hu=>k284 p9 hu
   let p14:=fun hu=>k313 hu p1
   let p15:=nn (fun hu=>k624 hu p14)
   let p16:=fun hu=>k96 hu p15
   let p17:=nn (fun hu=>k747 hu p4 a1 p12 p13 a2 p16)
   let p18:=fun hu=>k287 hu p17
   let p19:=nn (fun hu=>k2 hu p0 p18)
   let p20:=fun hu=>k171 hu p1
   let p21:=nn (fun hu=>k24 hu a0 p20)
   let p22:=fun hu=>k210 hu p17
   let p23:=fun hu=>k310 hu p7
   let p24:=nn (fun hu=>k720 p21 a4 p23 hu)
   let p25:=fun hu=>k23 hu p24
   let p26:=nn (fun hu=>k693 p21 p22 hu p25)
   k251 p19 p26
  have k749:c 23 = 1 → c 3 = 2 → c 27 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 a0 hu
   let p1:=fun hu=>k284 a1 hu
   let p2:=nn (fun hu=>k85 hu p0 p1)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k717 hu
   let p5:=fun hu=>k198 a1 hu
   let p6:=nn (fun hu=>k55 p4 hu p5)
   let p7:=fun hu=>k165 p6 hu
   let p8:=fun hu=>k255 a0 hu
   let p9:=nn (fun hu=>k58 a2 p8 hu)
   let p10:=fun hu=>k205 p9 hu
   k68 p3 p7 p10
  have k750:c 9 ≠ 1 → c 3 ≠ 0 → c 45 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k718 hu
   let p1:=nn (fun hu=>k89 p0 hu a2)
   let p2:=fun hu=>k301 hu p1
   let p3:=nn (fun hu=>k6 a1 p2 hu)
   let p4:=fun hu=>k284 p3 hu
   let p5:=nn (fun hu=>k748 hu a0 a1 a2 a3)
   let p6:=fun hu=>k125 p5 hu
   let p7:=nn (fun hu=>k746 hu a2 a3)
   let p8:=fun hu=>k100 hu p7
   let p9:=nn (fun hu=>k520 hu p4 p6 a1 a0 p8)
   let p10:=fun hu=>k147 hu p7
   let p11:=fun hu=>k26 p5 hu
   let p12:=fun hu=>k449 p10 p6 p11 hu
   k749 p9 p3 p12
  have k751:c 10 = 1 → c 45 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k718 hu
   let p1:=nn (fun hu=>k89 p0 hu a1)
   let p2:=fun hu=>k310 hu p1
   let p3:=fun hu=>k23 a0 hu
   let p4:=fun hu=>k720 hu a2 p2 p3
   let p5:=fun hu=>k185 a0 hu
   let p6:=nn (fun hu=>k746 hu a1 a2)
   let p7:=fun hu=>k171 hu p6
   k24 p4 p5 p7
  have k752:c 9 = 0 → c 45 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k19 a0 hu
   let p1:=fun hu=>k187 hu a0
   k750 p0 p1 a1 a2
  have k753:c 11 ≠ 1 → c 45 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k746 hu a1 a2)
   let p1:=fun hu=>k171 hu p0
   let p2:=nn (fun hu=>k24 hu a0 p1)
   let p3:=fun hu=>k184 hu p2
   let p4:=fun hu=>k751 hu a1 a2
   let p5:=fun hu=>k752 hu a1 a2
   let p6:=fun hu=>k718 hu
   let p7:=nn (fun hu=>k89 p6 hu a1)
   let p8:=fun hu=>k301 hu p7
   let p9:=fun hu=>k600 hu p5 a1 p8
   let p10:=nn (fun hu=>k741 p3 p4 hu p9 p5 a2)
   let p11:=nn (fun hu=>k528 p10 hu p5 p8)
   let p12:=fun hu=>k78 hu p0
   let p13:=fun hu=>k100 hu p0
   let p14:=fun hu=>k352 hu a0 p12 p13
   let p15:=fun hu=>k86 p10 hu
   k678 p11 p14 p13 p15
  have k754:c 44 = 0 → c 27 ≠ 0 → c 23 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu a0
   let p1:=nn (fun hu=>k50 p0 hu a2)
   let p2:=fun hu=>k282 hu a0
   let p3:=nn (fun hu=>k6 p2 a3 hu)
   k749 p1 p3 a1
  have k755:c 45 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k746 hu a0 a1)
   let p1:=fun hu=>k751 hu a0 a1
   let p2:=fun hu=>k147 hu p0
   let p3:=nn (fun hu=>k753 hu a0 a1)
   let p4:=fun hu=>k125 p3 hu
   let p5:=fun hu=>k26 p3 hu
   let p6:=fun hu=>k449 p2 p4 p5 hu
   let p7:=fun hu=>k100 hu p0
   let p8:=fun hu=>k718 hu
   let p9:=nn (fun hu=>k89 p8 hu a0)
   let p10:=fun hu=>k301 hu p9
   let p11:=fun hu=>k754 hu p6 p7 p10
   let p12:=fun hu=>k752 hu a0 a1
   let p13:=fun hu=>k600 hu p12 a0 p10
   let p14:=nn (fun hu=>k741 hu p1 p11 p13 p12 a1)
   k743 p0 p14 p11 p13 p12
  have k756:c 10 = 0 → c 38 = 2 → c 38 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k171 hu a1
   let p1:=fun hu=>k104 a0 hu
   let p2:=fun hu=>k22 a0 hu
   let p3:=nn (fun hu=>k755 hu a3)
   let p4:=fun hu=>k311 hu p3
   let p5:=nn (fun hu=>k744 p3 hu a3)
   let p6:=fun hu=>k159 p5 hu
   let p7:=fun hu=>k367 hu p4 p6
   let p8:=nn (fun hu=>k461 hu p0 p1 p2 p7 p4)
   let p9:=fun hu=>k217 hu a1
   k465 p8 a2 p9 p2 p7
  have k757:c 38 = 2 → c 38 ≠ 0 → c 27 ≠ 0 → c 5 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k717 hu
   let p1:=fun hu=>k217 hu a0
   let p2:=fun hu=>k756 hu a0 a1 a4
   let p3:=fun hu=>k716 hu
   let p4:=nn (fun hu=>k755 hu a4)
   let p5:=nn (fun hu=>k744 p4 hu a4)
   let p6:=fun hu=>k159 p5 hu
   let p7:=nn (fun hu=>k82 hu p6 a4)
   let p8:=fun hu=>k218 hu p7
   let p9:=fun hu=>k311 hu p4
   let p10:=nn (fun hu=>k42 p8 hu p9)
   let p11:=fun hu=>k320 hu p10
   let p12:=nn (fun hu=>k27 p3 p11 hu)
   let p13:=fun hu=>k106 hu p12
   let p14:=nn (fun hu=>k21 p2 hu p13)
   let p15:=fun hu=>k233 p14 hu
   let p16:=fun hu=>k660 hu p1 p2 p15
   let p17:=fun hu=>k738 hu
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k113 p18 hu
   let p20:=fun hu=>k253 p18 hu
   let p21:=nn (fun hu=>k38 hu p15 p20)
   let p22:=fun hu=>k264 hu p21
   let p23:=fun hu=>k420 hu p19 p22 a3
   let p24:=fun hu=>k714 hu
   let p25:=fun hu=>k122 p14 hu
   let p26:=nn (fun hu=>k641 p18 a2 a3 p24 hu p15 p25)
   let p27:=fun hu=>k166 hu p26
   k423 p0 p23 p22 p27 p25 p24
  have k758:c 0 = 2 → c 10 = 1 → c 23 ≠ 1 → c 27 ≠ 0 → c 5 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k717 hu
   let p1:=fun hu=>k113 a0 hu
   let p2:=fun hu=>k233 a1 hu
   let p3:=fun hu=>k253 a0 hu
   let p4:=nn (fun hu=>k38 hu p2 p3)
   let p5:=fun hu=>k264 hu p4
   let p6:=fun hu=>k420 hu p1 p5 a4
   let p7:=fun hu=>k122 a1 hu
   let p8:=fun hu=>k714 hu
   let p9:=nn (fun hu=>k423 p0 p6 p5 hu p7 p8)
   let p10:=nn (fun hu=>k415 p5 p1 hu a3 p7 p8 a4)
   k166 p9 p10
  have k759:c 10 = 1 → c 23 ≠ 1 → c 38 ≠ 0 → c 27 ≠ 0 → c 5 ≠ 1 → c 30 ≠ 2 → c 3 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k6 hu a6 a7)
   let p1:=fun hu=>k738 hu
   let p2:=fun hu=>k758 hu a0 a1 a3 a4 a7
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k351 p3 a0 a2 hu
   k430 p0 p3 p4 a5
  have k760:c 27 ≠ 0 → c 23 ≠ 2 → c 3 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k738 hu
   let p1:=fun hu=>k343 hu a0 a1
   let p2:=nn (fun hu=>k755 hu a3)
   let p3:=nn (fun hu=>k744 p2 hu a3)
   let p4:=fun hu=>k17 hu p3
   let p5:=fun hu=>k91 hu p2
   let p6:=fun hu=>k302 hu p2
   let p7:=fun hu=>k588 hu p4 p5 p6
   let p8:=nn (fun hu=>k6 hu a2 p6)
   let p9:=fun hu=>k187 p8 hu
   let p10:=fun hu=>k140 p3 hu
   let p11:=nn (fun hu=>k18 p9 p10 hu)
   let p12:=fun hu=>k163 p11 hu
   let p13:=nn (fun hu=>k63 p7 hu p12)
   let p14:=fun hu=>k295 hu p13
   let p15:=fun hu=>k757 hu p1 a0 p14 a3
   let p16:=nn (fun hu=>k77 p1 hu p15)
   let p17:=fun hu=>k99 hu p16
   let p18:=fun hu=>k759 hu p17 p1 a0 p14 p12 a2 p6
   let p19:=fun hu=>k716 hu
   let p20:=fun hu=>k159 p3 hu
   let p21:=nn (fun hu=>k82 hu p20 a3)
   let p22:=fun hu=>k218 hu p21
   let p23:=fun hu=>k311 hu p2
   let p24:=nn (fun hu=>k42 p22 hu p23)
   let p25:=fun hu=>k320 hu p24
   let p26:=nn (fun hu=>k27 p19 p25 hu)
   let p27:=fun hu=>k106 hu p26
   let p28:=nn (fun hu=>k21 hu p18 p27)
   let p29:=fun hu=>k275 p28 hu
   let p30:=fun hu=>k216 hu p16
   let p31:=nn (fun hu=>k71 p29 p30 hu)
   let p32:=fun hu=>k305 hu p31
   let p33:=nn (fun hu=>k2 hu p0 p32)
   let p34:=fun hu=>k170 hu p16
   let p35:=fun hu=>k352 hu p34 p1 a1
   let p36:=fun hu=>k184 p28 hu
   let p37:=nn (fun hu=>k24 p36 p34 hu)
   let p38:=fun hu=>k126 p37 hu
   let p39:=nn (fun hu=>k47 p35 hu p38)
   let p40:=fun hu=>k209 p39 hu
   k405 p33 p9 p40 p12
  have k761:c 23 ≠ 2 → c 3 ≠ 1 → c 44 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k717 hu
   let p1:=nn (fun hu=>k760 hu a0 a1 a3)
   let p2:=fun hu=>k254 hu p1
   let p3:=nn (fun hu=>k50 p2 hu a0)
   let p4:=fun hu=>k292 p3 hu
   let p5:=nn (fun hu=>k85 a2 p4 hu)
   let p6:=fun hu=>k192 hu p5
   let p7:=nn (fun hu=>k379 p1 p0 hu p6)
   let p8:=fun hu=>k135 hu p1
   let p9:=nn (fun hu=>k620 p8 hu)
   let p10:=fun hu=>k138 p9 hu
   let p11:=nn (fun hu=>k453 p7 hu p10)
   let p12:=fun hu=>k15 p11 hu
   let p13:=fun hu=>k242 p11 hu
   let p14:=fun hu=>k262 p7 hu
   let p15:=fun hu=>k714 hu
   let p16:=nn (fun hu=>k423 p0 p12 p13 hu p14 p15)
   let p17:=fun hu=>k715 hu
   let p18:=nn (fun hu=>k29 p17 p14 hu)
   let p19:=fun hu=>k195 p18 hu
   let p20:=nn (fun hu=>k443 p16 hu p6 p19 p1)
   let p21:=fun hu=>k111 hu p20
   let p22:=fun hu=>k738 hu
   let p23:=nn (fun hu=>k2 p21 p22 hu)
   let p24:=fun hu=>k99 p3 hu
   let p25:=fun hu=>k96 p1 hu
   let p26:=nn (fun hu=>k624 p25 hu)
   let p27:=fun hu=>k313 p26 hu
   let p28:=nn (fun hu=>k77 hu p24 p27)
   let p29:=fun hu=>k215 hu p28
   let p30:=fun hu=>k149 hu p3
   let p31:=fun hu=>k13 p7 hu
   let p32:=nn (fun hu=>k391 p1 p31 hu p6)
   let p33:=fun hu=>k183 hu p32
   let p34:=fun hu=>k742 hu p30 a0 a2
   let p35:=fun hu=>k377 hu p30 p13 p14 p33 p34
   let p36:=fun hu=>k716 hu
   let p37:=nn (fun hu=>k342 p1 p27 hu a0)
   let p38:=fun hu=>k117 p37 hu
   let p39:=nn (fun hu=>k755 hu a3)
   let p40:=nn (fun hu=>k744 p39 hu a3)
   let p41:=fun hu=>k159 p40 hu
   let p42:=nn (fun hu=>k82 hu p41 a3)
   let p43:=fun hu=>k218 hu p42
   let p44:=fun hu=>k731 hu p27
   let p45:=fun hu=>k494 hu p38 p43 p44
   let p46:=nn (fun hu=>k27 p36 p45 hu)
   let p47:=fun hu=>k106 hu p46
   let p48:=nn (fun hu=>k21 p35 hu p47)
   let p49:=fun hu=>k276 p48 hu
   let p50:=nn (fun hu=>k71 p29 p49 hu)
   k305 p23 p50
  have k762:c 3 ≠ 1 → c 44 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k755 hu a2)
   let p1:=fun hu=>k302 hu p0
   let p2:=nn (fun hu=>k6 hu a0 p1)
   let p3:=fun hu=>k187 p2 hu
   let p4:=nn (fun hu=>k761 hu a0 a1 a2)
   let p5:=fun hu=>k293 p4 hu
   let p6:=nn (fun hu=>k85 a1 hu p5)
   let p7:=fun hu=>k271 hu p6
   let p8:=nn (fun hu=>k744 p0 hu a2)
   let p9:=fun hu=>k140 p8 hu
   let p10:=nn (fun hu=>k18 p3 p9 hu)
   let p11:=fun hu=>k163 p10 hu
   let p12:=fun hu=>k405 hu p3 p7 p11
   let p13:=fun hu=>k738 hu
   let p14:=nn (fun hu=>k2 p12 p13 hu)
   let p15:=fun hu=>k324 p10 hu
   let p16:=fun hu=>k51 hu p4
   let p17:=nn (fun hu=>k527 p6 hu p15 p16)
   let p18:=fun hu=>k176 hu p17
   let p19:=fun hu=>k253 p14 hu
   let p20:=nn (fun hu=>k38 hu p18 p19)
   let p21:=fun hu=>k232 hu p20
   let p22:=fun hu=>k716 hu
   let p23:=fun hu=>k159 p8 hu
   let p24:=nn (fun hu=>k82 hu p23 a2)
   let p25:=fun hu=>k218 hu p24
   let p26:=fun hu=>k311 hu p0
   let p27:=nn (fun hu=>k42 p25 hu p26)
   let p28:=fun hu=>k320 hu p27
   let p29:=nn (fun hu=>k27 p22 p28 hu)
   let p30:=fun hu=>k106 hu p29
   let p31:=nn (fun hu=>k21 p21 hu p30)
   let p32:=fun hu=>k52 hu p4
   let p33:=fun hu=>k17 hu p8
   let p34:=fun hu=>k91 hu p0
   let p35:=fun hu=>k588 hu p33 p34 p1
   let p36:=nn (fun hu=>k63 p35 hu p11)
   let p37:=fun hu=>k295 hu p36
   let p38:=nn (fun hu=>k758 p14 p31 p32 hu p37 p1)
   let p39:=fun hu=>k203 p38 hu
   let p40:=fun hu=>k191 hu p6
   let p41:=fun hu=>k122 p31 hu
   let p42:=fun hu=>k714 hu
   let p43:=nn (fun hu=>k422 p14 p20 p32 hu p41 p5 p1 p42 p37)
   let p44:=fun hu=>k166 p43 hu
   k68 p39 p40 p44
  have k763:c 27 = 0 → c 23 ≠ 2 → c 35 ≠ 2 → c 26 = 2 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k166 a3 hu
   let p1:=fun hu=>k715 hu
   let p2:=fun hu=>k56 hu a3
   let p3:=nn (fun hu=>k379 a0 p2 hu p0)
   let p4:=fun hu=>k262 p3 hu
   let p5:=nn (fun hu=>k29 p1 p4 hu)
   let p6:=fun hu=>k195 p5 hu
   let p7:=nn (fun hu=>k443 a3 hu p0 p6 a0)
   let p8:=fun hu=>k111 hu p7
   let p9:=fun hu=>k738 hu
   let p10:=nn (fun hu=>k2 p8 p9 hu)
   let p11:=fun hu=>k254 hu a0
   let p12:=nn (fun hu=>k50 p11 hu a1)
   let p13:=fun hu=>k99 p12 hu
   let p14:=fun hu=>k96 a0 hu
   let p15:=nn (fun hu=>k624 p14 hu)
   let p16:=fun hu=>k313 p15 hu
   let p17:=nn (fun hu=>k77 hu p13 p16)
   let p18:=fun hu=>k215 hu p17
   let p19:=fun hu=>k149 hu p12
   let p20:=fun hu=>k135 hu a0
   let p21:=nn (fun hu=>k620 p20 hu)
   let p22:=fun hu=>k138 p21 hu
   let p23:=nn (fun hu=>k453 p3 hu p22)
   let p24:=fun hu=>k242 p23 hu
   let p25:=fun hu=>k250 hu a3
   let p26:=nn (fun hu=>k391 a0 p25 hu p0)
   let p27:=fun hu=>k183 hu p26
   let p28:=fun hu=>k377 hu p19 p24 p4 p27 a2
   let p29:=nn (fun hu=>k21 p28 hu a4)
   let p30:=fun hu=>k276 p29 hu
   let p31:=nn (fun hu=>k71 p18 p30 hu)
   k305 p10 p31
  have k764:c 10 = 1 → c 27 ≠ 0 → c 33 ≠ 2 → c 44 = 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k293 hu a3
   let p1:=fun hu=>k343 hu a1 p0
   let p2:=fun hu=>k351 hu a0 p1 a3
   let p3:=fun hu=>k88 hu a3
   let p4:=fun hu=>k736 p3 hu
   let p5:=nn (fun hu=>k2 p2 p4 hu)
   let p6:=fun hu=>k714 hu
   let p7:=fun hu=>k233 a0 hu
   let p8:=fun hu=>k122 a0 hu
   let p9:=nn (fun hu=>k641 p5 a1 hu p6 a2 p7 p8)
   let p10:=fun hu=>k131 p5 hu
   let p11:=nn (fun hu=>k63 a4 hu p10)
   k295 p9 p11
  have k765:c 44 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k738 hu
   let p1:=nn (fun hu=>k762 hu a0 a1)
   let p2:=fun hu=>k283 p1 hu
   let p3:=nn (fun hu=>k85 a0 p2 hu)
   let p4:=fun hu=>k293 hu p3
   let p5:=fun hu=>k272 hu p3
   let p6:=fun hu=>k717 hu
   let p7:=fun hu=>k197 p1 hu
   let p8:=nn (fun hu=>k55 p6 p7 hu)
   let p9:=fun hu=>k716 hu
   let p10:=nn (fun hu=>k755 hu a1)
   let p11:=nn (fun hu=>k744 p10 hu a1)
   let p12:=fun hu=>k159 p11 hu
   let p13:=nn (fun hu=>k82 hu p12 a1)
   let p14:=fun hu=>k218 hu p13
   let p15:=fun hu=>k311 hu p10
   let p16:=nn (fun hu=>k42 p14 hu p15)
   let p17:=fun hu=>k320 hu p16
   let p18:=nn (fun hu=>k27 p9 p17 hu)
   let p19:=fun hu=>k106 hu p18
   let p20:=fun hu=>k763 hu p4 p5 p8 p19
   let p21:=fun hu=>k166 p8 hu
   let p22:=fun hu=>k188 p1 hu
   let p23:=fun hu=>k91 hu p10
   let p24:=fun hu=>k739 p22 hu p23 a1
   let p25:=fun hu=>k8 p1 hu
   let p26:=fun hu=>k588 hu p24 p23 p25
   let p27:=fun hu=>k764 hu p20 p21 p3 p26
   let p28:=nn (fun hu=>k21 hu p27 p19)
   let p29:=fun hu=>k275 p28 hu
   let p30:=fun hu=>k343 hu p20 p4
   let p31:=fun hu=>k756 p28 hu p30 a1
   let p32:=nn (fun hu=>k77 p30 hu p31)
   let p33:=fun hu=>k216 hu p32
   let p34:=nn (fun hu=>k71 p29 p33 hu)
   let p35:=fun hu=>k305 hu p34
   let p36:=nn (fun hu=>k2 hu p0 p35)
   let p37:=fun hu=>k285 p36 hu
   let p38:=fun hu=>k170 hu p32
   let p39:=fun hu=>k352 hu p38 p30 p4
   let p40:=fun hu=>k184 p28 hu
   let p41:=nn (fun hu=>k24 p40 p38 hu)
   let p42:=fun hu=>k126 p41 hu
   let p43:=nn (fun hu=>k47 p39 hu p42)
   let p44:=fun hu=>k209 p43 hu
   k72 p37 p44 p5
  have k766:c 27 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k765 hu a1)
   let p1:=fun hu=>k190 hu p0
   let p2:=fun hu=>k717 hu
   let p3:=fun hu=>k282 hu p0
   let p4:=nn (fun hu=>k755 hu a1)
   let p5:=fun hu=>k302 hu p4
   let p6:=nn (fun hu=>k6 p3 hu p5)
   let p7:=fun hu=>k197 p6 hu
   let p8:=nn (fun hu=>k55 p2 p7 hu)
   let p9:=fun hu=>k166 p8 hu
   let p10:=nn (fun hu=>k68 p1 hu p9)
   let p11:=fun hu=>k87 p0 hu
   let p12:=nn (fun hu=>k495 p10 p11 a0 hu)
   let p13:=fun hu=>k52 p12 hu
   let p14:=fun hu=>k343 hu a0 p13
   let p15:=fun hu=>k99 p12 hu
   let p16:=nn (fun hu=>k77 p14 p15 hu)
   let p17:=fun hu=>k217 hu p16
   let p18:=fun hu=>k756 hu p16 p14 a1
   let p19:=fun hu=>k716 hu
   let p20:=nn (fun hu=>k744 p4 hu a1)
   let p21:=fun hu=>k159 p20 hu
   let p22:=nn (fun hu=>k82 hu p21 a1)
   let p23:=fun hu=>k218 hu p22
   let p24:=fun hu=>k311 hu p4
   let p25:=nn (fun hu=>k42 p23 hu p24)
   let p26:=fun hu=>k320 hu p25
   let p27:=nn (fun hu=>k27 p19 p26 hu)
   let p28:=fun hu=>k106 hu p27
   let p29:=nn (fun hu=>k21 p18 hu p28)
   let p30:=fun hu=>k233 p29 hu
   let p31:=fun hu=>k660 hu p17 p18 p30
   let p32:=fun hu=>k738 hu
   let p33:=nn (fun hu=>k2 p31 p32 hu)
   let p34:=fun hu=>k17 hu p20
   let p35:=fun hu=>k91 hu p4
   let p36:=fun hu=>k588 hu p34 p35 p5
   let p37:=nn (fun hu=>k757 p16 p14 a0 hu a1)
   let p38:=fun hu=>k295 p37 hu
   let p39:=nn (fun hu=>k63 p36 p38 hu)
   k131 p33 p39
  have k767:c 42 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k765 hu a0)
   let p1:=fun hu=>k717 hu
   let p2:=fun hu=>k282 hu p0
   let p3:=nn (fun hu=>k755 hu a0)
   let p4:=fun hu=>k302 hu p3
   let p5:=nn (fun hu=>k6 p2 hu p4)
   let p6:=fun hu=>k197 p5 hu
   let p7:=nn (fun hu=>k55 p1 p6 hu)
   let p8:=fun hu=>k166 p7 hu
   let p9:=fun hu=>k715 hu
   let p10:=nn (fun hu=>k766 hu a0)
   let p11:=nn (fun hu=>k379 p10 p1 hu p8)
   let p12:=fun hu=>k262 p11 hu
   let p13:=nn (fun hu=>k29 p9 p12 hu)
   let p14:=fun hu=>k195 p13 hu
   let p15:=nn (fun hu=>k443 p7 hu p8 p14 p10)
   let p16:=fun hu=>k111 hu p15
   let p17:=fun hu=>k738 hu
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k287 p18 hu
   let p20:=fun hu=>k135 hu p10
   let p21:=nn (fun hu=>k620 p20 hu)
   let p22:=fun hu=>k138 p21 hu
   let p23:=nn (fun hu=>k453 p11 hu p22)
   let p24:=fun hu=>k242 p23 hu
   let p25:=fun hu=>k716 hu
   let p26:=fun hu=>k714 hu
   let p27:=fun hu=>k387 hu p12 p25 p26
   let p28:=fun hu=>k438 hu p24 p27 p12
   let p29:=fun hu=>k253 p18 hu
   let p30:=nn (fun hu=>k38 hu p28 p29)
   let p31:=fun hu=>k175 p30 hu
   let p32:=nn (fun hu=>k763 p10 hu p19 p7 p27)
   let p33:=fun hu=>k52 hu p32
   k421 p0 p19 p31 p33
  have k768:c 20 = 2 → False :=fun a0=>
   let p0:=fun hu=>k311 a0 hu
   let p1:=fun hu=>k220 a0 hu
   k755 p0 p1
  have k769:c 1 = 2 → False :=fun a0=>
   let p0:=fun hu=>k228 a0 hu
   k767 p0
  have k770:c 40 = 1 → False :=fun a0=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k619 p0 hu)
   k769 p1
  have k771:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k140 hu a0
   let p1:=fun hu=>k593 hu p0
   let p2:=fun hu=>k744 hu p0 p1
   k755 p2 p1
  have k772:c 45 = 1 → False :=fun a0=>
   let p0:=fun hu=>k91 a0 hu
   let p1:=fun hu=>k259 hu a0
   let p2:=fun hu=>k593 hu p1
   k755 p0 p2
  have k773:c 46 = 1 → False :=fun a0=>
   let p0:=fun hu=>k298 hu a0
   let p1:=fun hu=>k593 hu p0
   let p2:=fun hu=>k744 hu p0 p1
   k755 p2 p1
  have k774:c 45 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k718 hu
   let p1:=fun hu=>k772 hu
   k89 p0 p1 a0
  have k775:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k302 a0 hu
   k774 p0
  have k776:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k316 a0 hu
   let p1:=nn (fun hu=>k626 p0 hu)
   k773 p1
  have k777:c 0 = 2 → c 10 = 1 → c 27 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k203 a2 hu
   let p1:=fun hu=>k233 a1 hu
   let p2:=fun hu=>k253 a0 hu
   let p3:=nn (fun hu=>k38 hu p1 p2)
   let p4:=fun hu=>k175 p3 hu
   let p5:=fun hu=>k287 a0 hu
   let p6:=fun hu=>k276 a1 hu
   let p7:=fun hu=>k305 a0 hu
   let p8:=nn (fun hu=>k71 hu p6 p7)
   let p9:=fun hu=>k215 p8 hu
   let p10:=nn (fun hu=>k486 a2 hu p4 p5 p9)
   let p11:=fun hu=>k191 hu p10
   let p12:=fun hu=>k717 hu
   let p13:=fun hu=>k113 a0 hu
   let p14:=fun hu=>k264 hu p3
   let p15:=fun hu=>k776 hu
   let p16:=fun hu=>k131 a0 hu
   let p17:=nn (fun hu=>k63 p15 hu p16)
   let p18:=fun hu=>k295 hu p17
   let p19:=fun hu=>k420 hu p13 p14 p18
   let p20:=fun hu=>k122 a1 hu
   let p21:=fun hu=>k714 hu
   let p22:=nn (fun hu=>k423 p12 p19 p14 hu p20 p21)
   let p23:=fun hu=>k166 p22 hu
   k68 p0 p11 p23
  have k778:c 44 ≠ 2 → c 9 ≠ 0 → c 0 = 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k771 hu
   let p1:=nn (fun hu=>k18 a1 p0 hu)
   let p2:=nn (fun hu=>k515 a2 a0 a3 a1 hu)
   k163 p1 p2
  have k779:c 10 = 1 → c 27 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k717 hu
   let p1:=fun hu=>k738 hu
   let p2:=fun hu=>k777 hu a0 a1
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k111 p3 hu
   let p5:=fun hu=>k715 hu
   let p6:=fun hu=>k122 a0 hu
   let p7:=nn (fun hu=>k29 p5 p6 hu)
   let p8:=fun hu=>k195 p7 hu
   let p9:=fun hu=>k723 hu p4 a1 p8
   let p10:=nn (fun hu=>k55 p0 hu p9)
   let p11:=fun hu=>k249 hu p10
   let p12:=nn (fun hu=>k379 a1 p0 p11 hu)
   let p13:=fun hu=>k192 p12 hu
   let p14:=fun hu=>k197 hu p10
   let p15:=fun hu=>k775 hu
   let p16:=nn (fun hu=>k6 hu p14 p15)
   let p17:=fun hu=>k187 p16 hu
   k778 p13 p17 p3 p14
  have k780:c 10 = 2 → c 27 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k717 hu
   let p1:=fun hu=>k715 hu
   let p2:=fun hu=>k123 a0 hu
   let p3:=nn (fun hu=>k29 p1 hu p2)
   let p4:=fun hu=>k262 hu p3
   let p5:=nn (fun hu=>k379 a1 p0 p4 hu)
   let p6:=fun hu=>k192 p5 hu
   let p7:=fun hu=>k166 hu p5
   let p8:=nn (fun hu=>k55 p0 hu p7)
   let p9:=fun hu=>k197 hu p8
   let p10:=fun hu=>k775 hu
   let p11:=nn (fun hu=>k6 hu p9 p10)
   let p12:=fun hu=>k187 p11 hu
   let p13:=fun hu=>k778 p6 p12 hu p9
   let p14:=fun hu=>k727 a0 hu
   let p15:=fun hu=>k23 hu a0
   let p16:=fun hu=>k716 hu
   let p17:=fun hu=>k106 a0 hu
   let p18:=nn (fun hu=>k27 p16 hu p17)
   let p19:=fun hu=>k770 hu
   let p20:=fun hu=>k768 hu
   let p21:=nn (fun hu=>k442 p18 hu p19 p20)
   let p22:=fun hu=>k277 a0 hu
   let p23:=nn (fun hu=>k465 p21 hu p22 p15 p19)
   let p24:=fun hu=>k529 hu p15 p6 p12 p9 p23
   k2 p13 p14 p24
  have k781:c 6 = 1 → c 18 = 1 → c 27 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k780 hu a2
   let p1:=fun hu=>k262 a0 hu
   let p2:=nn (fun hu=>k438 a1 hu p0 p1)
   let p3:=fun hu=>k717 hu
   let p4:=fun hu=>k249 a0 hu
   let p5:=nn (fun hu=>k55 p3 p4 hu)
   let p6:=fun hu=>k166 p5 hu
   let p7:=fun hu=>k715 hu
   let p8:=nn (fun hu=>k29 p7 p1 hu)
   let p9:=fun hu=>k195 p8 hu
   let p10:=nn (fun hu=>k443 p5 hu p6 p9 a2)
   k155 p2 p10
  have k782:c 0 = 2 → c 27 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k779 hu a1
   let p1:=fun hu=>k780 hu a1
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k232 p2 hu
   let p4:=fun hu=>k253 a0 hu
   let p5:=nn (fun hu=>k38 p3 hu p4)
   let p6:=fun hu=>k176 p5 hu
   let p7:=fun hu=>k287 a0 hu
   let p8:=fun hu=>k254 hu a1
   let p9:=fun hu=>k527 hu p6 p7 p8
   let p10:=fun hu=>k717 hu
   let p11:=fun hu=>k781 hu p5 a1
   let p12:=nn (fun hu=>k379 a1 p10 p11 hu)
   let p13:=fun hu=>k192 p12 hu
   let p14:=nn (fun hu=>k85 hu p9 p13)
   let p15:=fun hu=>k282 hu p14
   let p16:=fun hu=>k166 hu p12
   let p17:=nn (fun hu=>k55 p10 hu p16)
   let p18:=fun hu=>k197 hu p17
   let p19:=fun hu=>k775 hu
   k6 p15 p18 p19
  have k783:c 33 = 2 → c 0 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k717 hu
   let p1:=fun hu=>k166 hu a0
   let p2:=nn (fun hu=>k55 p0 hu p1)
   let p3:=fun hu=>k197 hu p2
   let p4:=fun hu=>k775 hu
   let p5:=nn (fun hu=>k6 hu p3 p4)
   let p6:=fun hu=>k192 a0 hu
   let p7:=nn (fun hu=>k778 p6 hu a1 p3)
   k187 p5 p7
  have k784:c 27 = 0 → False :=fun a0=>
   let p0:=fun hu=>k717 hu
   let p1:=fun hu=>k203 a0 hu
   let p2:=fun hu=>k738 hu
   let p3:=fun hu=>k782 hu a0
   let p4:=nn (fun hu=>k2 hu p2 p3)
   let p5:=fun hu=>k783 hu p4
   let p6:=nn (fun hu=>k68 p1 hu p5)
   let p7:=fun hu=>k165 hu p6
   let p8:=nn (fun hu=>k55 p0 p7 hu)
   let p9:=fun hu=>k111 p4 hu
   let p10:=fun hu=>k779 hu a0
   let p11:=fun hu=>k780 hu a0
   let p12:=nn (fun hu=>k21 hu p10 p11)
   let p13:=fun hu=>k232 p12 hu
   let p14:=nn (fun hu=>k379 a0 p0 hu p5)
   let p15:=fun hu=>k781 p14 hu a0
   let p16:=nn (fun hu=>k38 p13 p15 hu)
   let p17:=fun hu=>k266 hu p16
   k443 p8 p9 p5 p17 a0
  have k785:c 3 ≠ 1 → c 44 ≠ 2 → c 0 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k775 hu
   let p1:=nn (fun hu=>k6 hu a0 p0)
   let p2:=nn (fun hu=>k778 a1 hu a2 a0)
   k187 p1 p2
  have k786:c 23 = 1 → c 34 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k784 hu
   let p1:=fun hu=>k52 a0 hu
   let p2:=fun hu=>k343 hu p0 p1
   let p3:=fun hu=>k99 a0 hu
   let p4:=nn (fun hu=>k77 p2 p3 hu)
   let p5:=fun hu=>k171 hu p4
   let p6:=fun hu=>k716 hu
   let p7:=fun hu=>k217 hu p4
   let p8:=nn (fun hu=>k71 a1 hu p7)
   let p9:=fun hu=>k276 hu p8
   let p10:=fun hu=>k770 hu
   let p11:=fun hu=>k768 hu
   let p12:=nn (fun hu=>k461 hu p5 p6 p9 p10 p11)
   k465 p12 p2 p7 p9 p10
  have k787:c 44 ≠ 2 → c 0 = 0 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k784 hu
   let p1:=fun hu=>k303 a1 hu
   let p2:=fun hu=>k786 hu p1
   let p3:=fun hu=>k495 hu a0 p0 p2
   let p4:=nn (fun hu=>k68 hu p3 a2)
   let p5:=nn (fun hu=>k785 hu a0 a1)
   let p6:=fun hu=>k283 p5 hu
   let p7:=nn (fun hu=>k85 hu p6 a0)
   k190 p4 p7
  have k788:c 0 = 0 → c 33 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k303 a0 hu
   let p1:=fun hu=>k786 hu p0
   let p2:=nn (fun hu=>k787 hu a0 a1)
   let p3:=fun hu=>k293 hu p2
   let p4:=nn (fun hu=>k50 hu p1 p3)
   let p5:=fun hu=>k148 hu p4
   let p6:=fun hu=>k285 a0 hu
   let p7:=fun hu=>k272 hu p2
   let p8:=nn (fun hu=>k72 p6 hu p7)
   let p9:=fun hu=>k209 hu p8
   let p10:=nn (fun hu=>k47 p5 p9 hu)
   let p11:=fun hu=>k126 hu p10
   let p12:=fun hu=>k716 hu
   let p13:=fun hu=>k784 hu
   let p14:=fun hu=>k343 hu p13 p3
   let p15:=fun hu=>k351 a0 hu p14 p2
   let p16:=fun hu=>k770 hu
   let p17:=fun hu=>k768 hu
   let p18:=nn (fun hu=>k461 hu p11 p12 p15 p16 p17)
   let p19:=fun hu=>k306 hu p18
   let p20:=nn (fun hu=>k24 p19 hu p11)
   let p21:=nn (fun hu=>k465 p18 p14 hu p15 p16)
   let p22:=fun hu=>k217 p21 hu
   let p23:=nn (fun hu=>k77 p14 hu p22)
   k170 p20 p23
  have k789:c 10 ≠ 1 → c 38 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k467 hu a0 a2 a1
   let p1:=fun hu=>k716 hu
   let p2:=fun hu=>k770 hu
   let p3:=fun hu=>k768 hu
   let p4:=nn (fun hu=>k461 hu p0 p1 a0 p2 p3)
   k465 p4 a1 a2 a0 p2
  have k790:c 44 = 2 → c 33 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k784 hu
   let p1:=fun hu=>k776 hu
   let p2:=fun hu=>k764 hu p0 a1 a0 p1
   let p3:=fun hu=>k293 hu a0
   let p4:=fun hu=>k343 hu p0 p3
   let p5:=fun hu=>k788 hu a1
   let p6:=fun hu=>k88 hu a0
   let p7:=fun hu=>k736 p6 hu
   let p8:=nn (fun hu=>k2 p5 p7 hu)
   let p9:=fun hu=>k305 p8 hu
   k789 p2 p4 p9
  have k791:c 10 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k788 hu a1
   let p1:=fun hu=>k738 hu
   let p2:=nn (fun hu=>k2 p0 p1 hu)
   let p3:=fun hu=>k790 hu a1
   let p4:=fun hu=>k287 p2 hu
   let p5:=fun hu=>k784 hu
   let p6:=fun hu=>k305 p2 hu
   let p7:=nn (fun hu=>k789 a0 hu p6)
   let p8:=fun hu=>k717 hu
   let p9:=fun hu=>k775 hu
   let p10:=nn (fun hu=>k463 p5 p7 p4 hu p8 p3 p9)
   let p11:=fun hu=>k48 hu p10
   let p12:=fun hu=>k771 hu
   let p13:=fun hu=>k215 hu p7
   let p14:=fun hu=>k786 hu p13
   let p15:=nn (fun hu=>k490 p4 p11 p3 hu p12 p14)
   let p16:=fun hu=>k187 p15 hu
   let p17:=fun hu=>k7 p15 hu
   k529 p2 a0 p3 p16 p17 p7
  have k792:c 33 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k788 hu a0
   let p1:=fun hu=>k738 hu
   let p2:=nn (fun hu=>k2 p0 p1 hu)
   let p3:=fun hu=>k784 hu
   let p4:=fun hu=>k714 hu
   let p5:=nn (fun hu=>k791 hu a0)
   let p6:=fun hu=>k233 p5 hu
   let p7:=fun hu=>k122 p5 hu
   let p8:=nn (fun hu=>k641 p2 p3 hu p4 a0 p6 p7)
   let p9:=fun hu=>k776 hu
   let p10:=fun hu=>k131 p2 hu
   let p11:=nn (fun hu=>k63 p9 hu p10)
   k295 p8 p11
  have k793:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k166 a0 hu
   k792 p0
  have k794:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k192 hu a0
   k790 a0 p0
  have k795:c 0 = 0 → False :=fun a0=>
   let p0:=fun hu=>k783 hu a0
   k788 a0 p0
  have k796:c 26 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k717 hu
   let p1:=fun hu=>k793 hu
   k55 p0 a0 p1
  have k797:c 0 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k795 hu
   let p1:=fun hu=>k738 hu
   k2 p0 p1 a0
  have k798:c 3 = 1 → False :=fun a0=>
   let p0:=fun hu=>k197 a0 hu
   k796 p0
  have k799:c 6 = 1 → False :=fun a0=>
   let p0:=fun hu=>k249 a0 hu
   k796 p0
  have k800:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k113 hu a0
   k797 p0
  have k801:c 30 = 2 → False :=fun a0=>
   let p0:=fun hu=>k131 hu a0
   k797 p0
  have k802:c 18 = 2 → False :=fun a0=>
   let p0:=fun hu=>k253 hu a0
   k797 p0
  have k803:c 34 = 2 → False :=fun a0=>
   let p0:=fun hu=>k305 hu a0
   k797 p0
  have k804:c 3 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k798 hu
   let p1:=fun hu=>k775 hu
   k6 a0 p0 p1
  have k805:c 30 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k776 hu
   let p1:=fun hu=>k801 hu
   k63 p0 a0 p1
  have k806:c 9 = 0 → False :=fun a0=>
   let p0:=fun hu=>k187 hu a0
   k804 p0
  have k807:c 5 = 1 → False :=fun a0=>
   let p0:=fun hu=>k295 a0 hu
   k805 p0
  have k808:c 10 = 1 → False :=fun a0=>
   let p0:=fun hu=>k122 a0 hu
   let p1:=fun hu=>k233 a0 hu
   let p2:=fun hu=>k802 hu
   let p3:=nn (fun hu=>k38 hu p1 p2)
   let p4:=fun hu=>k264 hu p3
   let p5:=fun hu=>k799 hu
   let p6:=fun hu=>k717 hu
   let p7:=fun hu=>k714 hu
   let p8:=nn (fun hu=>k345 p0 p4 p5 p6 hu p7)
   let p9:=fun hu=>k800 hu
   let p10:=fun hu=>k807 hu
   k420 p8 p9 p4 p10
  have k809:c 38 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k808 hu
   let p1:=fun hu=>k803 hu
   k789 p0 a0 p1
  have k810:False :=
   let p0:=nn (fun hu=>k797 hu)
   let p1:=fun hu=>k808 hu
   let p2:=fun hu=>k794 hu
   let p3:=fun hu=>k806 hu
   let p4:=fun hu=>k798 hu
   let p5:=nn (fun hu=>k809 hu)
   k529 p0 p1 p2 p3 p4 p5
  exact k810
