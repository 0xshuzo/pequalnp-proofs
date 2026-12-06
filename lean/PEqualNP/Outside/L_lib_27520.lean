import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27520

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

private theorem of_not_ne {a b : Fin 3} (h : a ≠ b → False) : a = b :=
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

end PEqualNP.Outside.L_lib_27520

open PEqualNP.Outside.L_lib_27520 in
theorem PEqualNP.Outside.L_lib_27520 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 11), (0, 27), (0, 39), (1, 6), (1, 8), (1, 18), (1, 23), (2, 3), (2, 9), (2, 26), (2, 36), (3, 13), (3, 18), (3, 23), (4, 10), (4, 24), (4, 40), (4, 42), (5, 17), (5, 22), (5, 33), (5, 38), (6, 10), (6, 24), (6, 28), (7, 11), (7, 39), (7, 42), (8, 10), (8, 15), (8, 17), (9, 13), (9, 14), (9, 19), (10, 41), (11, 21), (11, 41), (12, 24), (12, 31), (12, 35), (12, 40), (13, 20), (13, 22), (14, 20), (14, 29), (14, 37), (15, 21), (15, 34), (15, 41), (16, 21), (16, 26), (16, 34), (16, 36), (17, 18), (17, 34), (18, 22), (19, 26), (19, 29), (19, 30), (20, 31), (20, 35), (21, 27), (22, 31), (23, 28), (23, 36), (24, 38), (25, 39), (25, 40), (25, 42), (26, 27), (27, 30), (28, 33), (28, 38), (29, 39), (30, 39), (31, 38), (32, 35), (32, 39), (32, 40), (33, 34), (33, 36), (35, 37), (37, 39), (41, 42)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 0) (col0 39) (col0 n)
  have h : ∀ e ∈ [(0, 11), (0, 27), (0, 39), (1, 6), (1, 8), (1, 18), (1, 23), (2, 3), (2, 9), (2, 26), (2, 36), (3, 13), (3, 18), (3, 23), (4, 10), (4, 24), (4, 40), (4, 42), (5, 17), (5, 22), (5, 33), (5, 38), (6, 10), (6, 24), (6, 28), (7, 11), (7, 39), (7, 42), (8, 10), (8, 15), (8, 17), (9, 13), (9, 14), (9, 19), (10, 41), (11, 21), (11, 41), (12, 24), (12, 31), (12, 35), (12, 40), (13, 20), (13, 22), (14, 20), (14, 29), (14, 37), (15, 21), (15, 34), (15, 41), (16, 21), (16, 26), (16, 34), (16, 36), (17, 18), (17, 34), (18, 22), (19, 26), (19, 29), (19, 30), (20, 31), (20, 35), (21, 27), (22, 31), (23, 28), (23, 36), (24, 38), (25, 39), (25, 40), (25, 42), (26, 27), (27, 30), (28, 33), (28, 38), (29, 39), (30, 39), (31, 38), (32, 35), (32, 39), (32, 40), (33, 34), (33, 36), (35, 37), (37, 39), (41, 42)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 39) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 0 = 0 := perm_left (col0 0) (col0 39)
  have cv0 : c 39 = 1 := perm_right (col0 0) (col0 39) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e83 := (peel h).1
  have k0 : c 0 ≠ 0 → False := fun h => h cu0
  have k1 : c 39 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 = 0 → c 1 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 2 = 0 → c 2 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k7 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k10 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k13 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k14 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k15 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k16 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k17 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k18 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k19 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k20 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k21 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k22 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k24 : c 9 = 0 → c 9 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k25 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k26 : c 10 = 0 → c 10 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k27 : c 10 = 0 → c 10 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k28 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k29 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k30 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k31 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k33 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 13 = 1 → c 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k35 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k36 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k37 : c 15 = 0 → c 15 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k38 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k39 : c 16 = 0 → c 16 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k40 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k41 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k42 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k45 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k48 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k49 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k50 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k51 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k52 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k53 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k54 : c 22 = 0 → c 22 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k56 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k57 : c 23 = 0 → c 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k58 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k59 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k60 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k61 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k62 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k63 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k64 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k65 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k66 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k67 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k68 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k69 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k70 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k71 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k72 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k73 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k74 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k75 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k76 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k77 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k78 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k79 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k80 : c 34 = 0 → c 34 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k81 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k82 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k83 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k84 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k85 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k86 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k87 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k88 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k90 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k91 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k92 : c 41 = 0 → c 41 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k93 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k94 : c 0 = 0 → c 11 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k95 : c 0 = 0 → c 27 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k96 : c 1 = 0 → c 6 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k97 : c 1 = 1 → c 6 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k98 : c 1 = 2 → c 6 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k99 : c 1 = 0 → c 8 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k100 : c 1 = 1 → c 8 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k101 : c 1 = 2 → c 8 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k102 : c 1 = 0 → c 18 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k103 : c 1 = 1 → c 18 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k104 : c 1 = 2 → c 18 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k105 : c 1 = 0 → c 23 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k106 : c 1 = 1 → c 23 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k107 : c 1 = 2 → c 23 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k108 : c 2 = 0 → c 3 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k109 : c 2 = 1 → c 3 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k110 : c 2 = 2 → c 3 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k111 : c 2 = 0 → c 9 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k112 : c 2 = 1 → c 9 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k113 : c 2 = 2 → c 9 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k114 : c 2 = 0 → c 26 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k115 : c 2 = 1 → c 26 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k116 : c 2 = 2 → c 26 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k117 : c 2 = 0 → c 36 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k118 : c 2 = 1 → c 36 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k119 : c 2 = 2 → c 36 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k120 : c 3 = 0 → c 13 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k121 : c 3 = 1 → c 13 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k122 : c 3 = 2 → c 13 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k123 : c 3 = 0 → c 18 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k124 : c 3 = 1 → c 18 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k125 : c 3 = 2 → c 18 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k126 : c 3 = 0 → c 23 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k127 : c 3 = 1 → c 23 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k128 : c 3 = 2 → c 23 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k129 : c 4 = 0 → c 10 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k130 : c 4 = 1 → c 10 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k131 : c 4 = 2 → c 10 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k132 : c 4 = 0 → c 24 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k133 : c 4 = 1 → c 24 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k134 : c 4 = 2 → c 24 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k135 : c 4 = 0 → c 40 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k136 : c 4 = 1 → c 40 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k137 : c 4 = 2 → c 40 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k138 : c 4 = 1 → c 42 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k139 : c 4 = 2 → c 42 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k140 : c 5 = 0 → c 17 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k141 : c 5 = 1 → c 17 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k142 : c 5 = 2 → c 17 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k143 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k144 : c 5 = 1 → c 22 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k145 : c 5 = 2 → c 22 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k146 : c 5 = 0 → c 33 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k147 : c 5 = 1 → c 33 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k148 : c 5 = 2 → c 33 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k149 : c 5 = 0 → c 38 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k150 : c 5 = 1 → c 38 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k151 : c 5 = 2 → c 38 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k152 : c 6 = 0 → c 10 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k153 : c 6 = 1 → c 10 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k154 : c 6 = 2 → c 10 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k155 : c 6 = 0 → c 24 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k156 : c 6 = 1 → c 24 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k157 : c 6 = 2 → c 24 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k158 : c 6 = 0 → c 28 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k159 : c 6 = 1 → c 28 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k160 : c 6 = 2 → c 28 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k161 : c 7 = 2 → c 11 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k162 : c 7 = 1 → c 39 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k163 : c 7 = 0 → c 42 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k164 : c 8 = 0 → c 10 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k165 : c 8 = 1 → c 10 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k166 : c 8 = 2 → c 10 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k167 : c 8 = 0 → c 15 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k168 : c 8 = 1 → c 15 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k169 : c 8 = 2 → c 15 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k170 : c 8 = 0 → c 17 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k171 : c 8 = 1 → c 17 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k172 : c 8 = 2 → c 17 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k173 : c 9 = 0 → c 13 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k174 : c 9 = 1 → c 13 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k175 : c 9 = 2 → c 13 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k176 : c 9 = 0 → c 14 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k177 : c 9 = 1 → c 14 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k178 : c 9 = 2 → c 14 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k179 : c 9 = 1 → c 19 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k180 : c 9 = 2 → c 19 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k181 : c 10 = 0 → c 41 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k182 : c 10 = 1 → c 41 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k183 : c 10 = 2 → c 41 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k184 : c 11 = 1 → c 21 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k185 : c 11 = 2 → c 21 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k186 : c 11 = 1 → c 41 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k187 : c 11 = 2 → c 41 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k188 : c 12 = 0 → c 24 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k189 : c 12 = 1 → c 24 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k190 : c 12 = 2 → c 24 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k191 : c 12 = 0 → c 31 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k192 : c 12 = 1 → c 31 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k193 : c 12 = 2 → c 31 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k194 : c 12 = 0 → c 35 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k195 : c 12 = 1 → c 35 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k196 : c 12 = 2 → c 35 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k197 : c 12 = 0 → c 40 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k198 : c 12 = 1 → c 40 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k199 : c 12 = 2 → c 40 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k200 : c 13 = 0 → c 20 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k201 : c 13 = 1 → c 20 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k202 : c 13 = 2 → c 20 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k203 : c 13 = 0 → c 22 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k204 : c 13 = 1 → c 22 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k205 : c 13 = 2 → c 22 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k206 : c 14 = 0 → c 20 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k207 : c 14 = 1 → c 20 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k208 : c 14 = 2 → c 20 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k209 : c 14 = 0 → c 29 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k210 : c 14 = 2 → c 29 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k211 : c 14 = 0 → c 37 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k212 : c 14 = 2 → c 37 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k213 : c 15 = 0 → c 21 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k214 : c 15 = 1 → c 21 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k215 : c 15 = 2 → c 21 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k216 : c 15 = 0 → c 34 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k217 : c 15 = 1 → c 34 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k218 : c 15 = 2 → c 34 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k219 : c 15 = 0 → c 41 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k220 : c 15 = 1 → c 41 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k221 : c 15 = 2 → c 41 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k222 : c 16 = 0 → c 21 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k223 : c 16 = 1 → c 21 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k224 : c 16 = 2 → c 21 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k225 : c 16 = 0 → c 26 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k226 : c 16 = 1 → c 26 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k227 : c 16 = 2 → c 26 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k228 : c 16 = 0 → c 34 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k229 : c 16 = 1 → c 34 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k230 : c 16 = 2 → c 34 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k231 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k232 : c 16 = 1 → c 36 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k233 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k234 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k235 : c 17 = 1 → c 18 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k236 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k237 : c 17 = 0 → c 34 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k238 : c 17 = 1 → c 34 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k239 : c 17 = 2 → c 34 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k240 : c 18 = 0 → c 22 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k241 : c 18 = 1 → c 22 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k242 : c 18 = 2 → c 22 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k243 : c 19 = 0 → c 26 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k244 : c 19 = 1 → c 26 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k245 : c 19 = 2 → c 26 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k246 : c 19 = 0 → c 29 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k247 : c 19 = 2 → c 29 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k248 : c 19 = 0 → c 30 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k249 : c 20 = 0 → c 31 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k250 : c 20 = 1 → c 31 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k251 : c 20 = 2 → c 31 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k252 : c 20 = 0 → c 35 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k253 : c 20 = 1 → c 35 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k254 : c 20 = 2 → c 35 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k255 : c 21 = 1 → c 27 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k256 : c 21 = 2 → c 27 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k257 : c 22 = 0 → c 31 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k258 : c 22 = 1 → c 31 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k259 : c 22 = 2 → c 31 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k260 : c 23 = 0 → c 28 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k261 : c 23 = 1 → c 28 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k262 : c 23 = 2 → c 28 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k263 : c 23 = 0 → c 36 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k264 : c 23 = 1 → c 36 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k265 : c 23 = 2 → c 36 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k266 : c 24 = 0 → c 38 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k267 : c 24 = 1 → c 38 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k268 : c 24 = 2 → c 38 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k269 : c 25 = 1 → c 39 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k270 : c 25 = 0 → c 40 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k271 : c 25 = 2 → c 40 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k272 : c 25 = 0 → c 42 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k273 : c 25 = 2 → c 42 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k274 : c 26 = 1 → c 27 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k275 : c 26 = 2 → c 27 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k276 : c 27 = 2 → c 30 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k277 : c 28 = 0 → c 33 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k278 : c 28 = 1 → c 33 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k279 : c 28 = 2 → c 33 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k280 : c 28 = 0 → c 38 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k281 : c 28 = 1 → c 38 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k282 : c 28 = 2 → c 38 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k283 : c 29 = 1 → c 39 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k284 : c 30 = 1 → c 39 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k285 : c 31 = 0 → c 38 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k286 : c 31 = 1 → c 38 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k287 : c 31 = 2 → c 38 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k288 : c 32 = 0 → c 35 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k289 : c 32 = 2 → c 35 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k290 : c 32 = 1 → c 39 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k291 : c 32 = 0 → c 40 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k292 : c 32 = 2 → c 40 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k293 : c 33 = 0 → c 34 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k294 : c 33 = 1 → c 34 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k295 : c 33 = 2 → c 34 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k296 : c 33 = 0 → c 36 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k297 : c 33 = 1 → c 36 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k298 : c 33 = 2 → c 36 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k299 : c 35 = 0 → c 37 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k300 : c 35 = 2 → c 37 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k301 : c 37 = 1 → c 39 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k302 : c 41 = 0 → c 42 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k303 : c 41 = 1 → c 42 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k304 : c 41 = 2 → c 42 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k305 : c 11 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k94 p0 a0
  have k306 : c 27 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k0 hu)
    k95 p0 a0
  have k307 : c 7 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k162 a0 p0
  have k308 : c 25 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k269 a0 p0
  have k309 : c 29 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k283 a0 p0
  have k310 : c 30 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k284 a0 p0
  have k311 : c 32 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k290 a0 p0
  have k312 : c 37 = 1 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k1 hu)
    k301 a0 p0
  have k313 : c 21 = 1 → c 36 = 2 → c 14 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k309 hu
    let p1 := fun hu => k310 hu
    let p2 := fun hu => k306 hu
    let p3 := fun hu => k255 a0 hu
    let p4 := of_not_ne (fun hu => k64 p2 p3 hu)
    let p5 := fun hu => k276 p4 hu
    let p6 := of_not_ne (fun hu => k69 hu p1 p5)
    let p7 := fun hu => k248 hu p6
    let p8 := fun hu => k223 hu a0
    let p9 := fun hu => k233 hu a1
    let p10 := of_not_ne (fun hu => k38 hu p8 p9)
    let p11 := fun hu => k225 p10 hu
    let p12 := fun hu => k275 hu p4
    let p13 := of_not_ne (fun hu => k62 p11 hu p12)
    let p14 := fun hu => k244 hu p13
    let p15 := of_not_ne (fun hu => k47 p7 p14 hu)
    let p16 := fun hu => k247 p15 hu
    let p17 := of_not_ne (fun hu => k68 hu p0 p16)
    let p18 := fun hu => k209 hu p17
    let p19 := fun hu => k115 hu p13
    let p20 := fun hu => k119 hu a1
    let p21 := of_not_ne (fun hu => k5 hu p19 p20)
    let p22 := fun hu => k111 p21 hu
    let p23 := fun hu => k180 hu p15
    let p24 := of_not_ne (fun hu => k23 p22 hu p23)
    let p25 := fun hu => k177 p24 hu
    k35 p18 p25 a2
  have k314 : c 36 = 2 → c 33 ≠ 1 → c 14 ≠ 2 → c 41 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k298 hu a0
    let p1 := of_not_ne (fun hu => k74 hu a1 p0)
    let p2 := fun hu => k293 p1 hu
    let p3 := fun hu => k313 hu a0 a2
    let p4 := fun hu => k305 hu
    let p5 := fun hu => k186 hu a3
    let p6 := of_not_ne (fun hu => k28 p4 p5 hu)
    let p7 := fun hu => k185 p6 hu
    let p8 := of_not_ne (fun hu => k50 hu p3 p7)
    let p9 := fun hu => k222 hu p8
    let p10 := fun hu => k233 hu a0
    let p11 := of_not_ne (fun hu => k38 p9 hu p10)
    let p12 := fun hu => k229 p11 hu
    let p13 := fun hu => k213 hu p8
    let p14 := fun hu => k220 hu a3
    let p15 := of_not_ne (fun hu => k36 p13 p14 hu)
    let p16 := fun hu => k218 p15 hu
    k78 p2 p12 p16
  have k315 : c 18 = 2 → c 17 ≠ 0 → c 22 ≠ 1 → c 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k242 a0 hu
    let p1 := of_not_ne (fun hu => k52 hu a2 p0)
    let p2 := fun hu => k143 hu p1
    let p3 := fun hu => k236 hu a0
    let p4 := of_not_ne (fun hu => k41 a1 hu p3)
    let p5 := fun hu => k141 hu p4
    k13 p2 p5 a3
  have k316 : c 16 = 1 → c 34 ≠ 2 → c 36 ≠ 2 → c 23 ≠ 1 → c 1 ≠ 0 → c 22 ≠ 1 → c 14 ≠ 2 → c 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k232 a0 hu
    let p1 := of_not_ne (fun hu => k82 hu p0 a2)
    let p2 := fun hu => k263 hu p1
    let p3 := of_not_ne (fun hu => k56 p2 a3 hu)
    let p4 := fun hu => k107 hu p3
    let p5 := of_not_ne (fun hu => k2 a4 hu p4)
    let p6 := fun hu => k103 p5 hu
    let p7 := fun hu => k229 a0 hu
    let p8 := of_not_ne (fun hu => k78 hu p7 a1)
    let p9 := fun hu => k237 hu p8
    let p10 := fun hu => k315 hu p9 a5 a7
    let p11 := of_not_ne (fun hu => k44 hu p6 p10)
    let p12 := fun hu => k123 hu p11
    let p13 := fun hu => k128 hu p3
    let p14 := of_not_ne (fun hu => k8 p12 hu p13)
    let p15 := fun hu => k121 p14 hu
    let p16 := fun hu => k240 p11 hu
    let p17 := of_not_ne (fun hu => k52 p16 a5 hu)
    let p18 := fun hu => k205 hu p17
    let p19 := of_not_ne (fun hu => k32 hu p15 p18)
    let p20 := fun hu => k173 hu p19
    let p21 := fun hu => k117 hu p1
    let p22 := fun hu => k109 hu p14
    let p23 := of_not_ne (fun hu => k5 p21 p22 hu)
    let p24 := fun hu => k113 p23 hu
    let p25 := of_not_ne (fun hu => k23 p20 hu p24)
    let p26 := fun hu => k177 p25 hu
    let p27 := of_not_ne (fun hu => k35 hu p26 a6)
    let p28 := fun hu => k209 p27 hu
    let p29 := fun hu => k309 hu
    let p30 := fun hu => k226 a0 hu
    let p31 := fun hu => k116 p23 hu
    let p32 := of_not_ne (fun hu => k62 hu p30 p31)
    let p33 := fun hu => k243 hu p32
    let p34 := fun hu => k179 p25 hu
    let p35 := of_not_ne (fun hu => k47 p33 p34 hu)
    let p36 := fun hu => k247 p35 hu
    k68 p28 p29 p36
  have k317 : c 2 = 1 → c 3 ≠ 0 → c 36 ≠ 2 → c 23 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k118 a0 hu
    let p1 := of_not_ne (fun hu => k82 hu p0 a2)
    let p2 := fun hu => k263 hu p1
    let p3 := fun hu => k109 a0 hu
    let p4 := of_not_ne (fun hu => k8 a1 p3 hu)
    let p5 := fun hu => k128 p4 hu
    k56 p2 a3 p5
  have k318 : c 26 = 0 → c 19 ≠ 2 → c 2 ≠ 1 → c 3 ≠ 0 → c 13 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k243 hu a0
    let p1 := of_not_ne (fun hu => k47 p0 hu a1)
    let p2 := fun hu => k179 hu p1
    let p3 := fun hu => k114 hu a0
    let p4 := of_not_ne (fun hu => k5 p3 a2 hu)
    let p5 := fun hu => k113 p4 hu
    let p6 := of_not_ne (fun hu => k23 hu p2 p5)
    let p7 := fun hu => k173 p6 hu
    let p8 := fun hu => k110 p4 hu
    let p9 := of_not_ne (fun hu => k8 a3 hu p8)
    let p10 := fun hu => k121 p9 hu
    k32 p7 p10 a4
  have k319 : c 19 ≠ 2 → c 2 ≠ 1 → c 3 ≠ 0 → c 13 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k318 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => k62 p0 hu a4)
    let p2 := fun hu => k244 hu p1
    let p3 := of_not_ne (fun hu => k47 hu p2 a0)
    let p4 := fun hu => k248 p3 hu
    let p5 := fun hu => k310 hu
    let p6 := fun hu => k306 hu
    let p7 := fun hu => k274 p1 hu
    let p8 := of_not_ne (fun hu => k64 p6 p7 hu)
    let p9 := fun hu => k276 p8 hu
    k69 p4 p5 p9
  have k320 : c 3 ≠ 0 → c 13 ≠ 2 → c 26 ≠ 2 → c 36 ≠ 2 → c 23 ≠ 1 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k309 hu
    let p1 := fun hu => k317 hu a0 a3 a4
    let p2 := of_not_ne (fun hu => k319 hu p1 a0 a1 a2)
    let p3 := fun hu => k247 p2 hu
    let p4 := of_not_ne (fun hu => k68 hu p0 p3)
    let p5 := fun hu => k209 hu p4
    let p6 := of_not_ne (fun hu => k35 p5 hu a5)
    let p7 := fun hu => k177 hu p6
    let p8 := fun hu => k180 hu p2
    let p9 := of_not_ne (fun hu => k23 hu p7 p8)
    let p10 := fun hu => k173 p9 hu
    let p11 := of_not_ne (fun hu => k32 p10 hu a1)
    let p12 := fun hu => k121 hu p11
    let p13 := fun hu => k111 hu p9
    let p14 := of_not_ne (fun hu => k5 p13 p1 hu)
    let p15 := fun hu => k110 p14 hu
    k8 a0 p12 p15
  have k321 : c 3 = 0 → c 18 ≠ 2 → c 23 ≠ 1 → c 1 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k123 a0 hu
    let p1 := of_not_ne (fun hu => k44 p0 hu a1)
    let p2 := fun hu => k103 hu p1
    let p3 := fun hu => k126 a0 hu
    let p4 := of_not_ne (fun hu => k56 p3 a2 hu)
    let p5 := fun hu => k107 hu p4
    k2 a3 p2 p5
  have k322 : c 18 ≠ 2 → c 26 ≠ 2 → c 36 ≠ 2 → c 23 ≠ 1 → c 1 ≠ 0 → c 22 ≠ 1 → c 14 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k321 hu a0 a3 a4
    let p1 := of_not_ne (fun hu => k320 p0 hu a1 a2 a3 a6)
    let p2 := fun hu => k205 p1 hu
    let p3 := of_not_ne (fun hu => k52 hu a5 p2)
    let p4 := fun hu => k240 hu p3
    let p5 := fun hu => k122 hu p1
    let p6 := of_not_ne (fun hu => k8 p0 hu p5)
    let p7 := fun hu => k124 p6 hu
    k44 p4 p7 a0
  have k323 : c 18 = 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 22 ≠ 1 → c 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k315 a0 hu a3 a4)
    let p1 := fun hu => k170 hu p0
    let p2 := fun hu => k104 hu a0
    let p3 := of_not_ne (fun hu => k2 a1 hu p2)
    let p4 := fun hu => k100 p3 hu
    k19 p1 p4 a2
  have k324 : c 37 = 2 → c 38 = 2 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k292 hu a2
    let p3 := of_not_ne (fun hu => k73 hu p1 p2)
    let p4 := fun hu => k288 p3 hu
    let p5 := fun hu => k300 hu a0
    let p6 := of_not_ne (fun hu => k81 p4 hu p5)
    let p7 := fun hu => k195 hu p6
    let p8 := fun hu => k199 hu a2
    let p9 := of_not_ne (fun hu => k29 hu p7 p8)
    let p10 := fun hu => k188 p9 hu
    let p11 := fun hu => k268 hu a1
    let p12 := of_not_ne (fun hu => k60 p10 hu p11)
    let p13 := fun hu => k156 hu p12
    let p14 := fun hu => k133 hu p12
    let p15 := of_not_ne (fun hu => k12 hu p14 a4)
    let p16 := fun hu => k129 p15 hu
    let p17 := fun hu => k182 hu a3
    let p18 := of_not_ne (fun hu => k25 p16 p17 hu)
    let p19 := fun hu => k154 hu p18
    let p20 := of_not_ne (fun hu => k15 hu p13 p19)
    let p21 := fun hu => k96 hu p20
    let p22 := fun hu => k166 hu p18
    let p23 := fun hu => k191 p9 hu
    let p24 := fun hu => k287 hu a1
    let p25 := of_not_ne (fun hu => k70 p23 hu p24)
    let p26 := fun hu => k258 hu p25
    let p27 := fun hu => k151 hu a1
    let p28 := fun hu => k323 hu p21 p22 p26 p27
    let p29 := fun hu => k158 p20 hu
    let p30 := fun hu => k282 hu a1
    let p31 := of_not_ne (fun hu => k65 p29 hu p30)
    let p32 := fun hu => k278 p31 hu
    let p33 := fun hu => k212 hu a0
    let p34 := fun hu => k314 hu p32 p33 a3
    let p35 := fun hu => k261 hu p31
    let p36 := of_not_ne (fun hu => k322 p28 hu p34 p35 p21 p26 p33)
    let p37 := fun hu => k275 p36 hu
    let p38 := of_not_ne (fun hu => k64 p0 hu p37)
    let p39 := fun hu => k255 hu p38
    let p40 := fun hu => k305 hu
    let p41 := fun hu => k186 hu a3
    let p42 := of_not_ne (fun hu => k28 p40 p41 hu)
    let p43 := fun hu => k185 p42 hu
    let p44 := of_not_ne (fun hu => k50 hu p39 p43)
    let p45 := fun hu => k222 hu p44
    let p46 := fun hu => k321 hu p28 p35 p21
    let p47 := fun hu => k317 hu p46 p34 p35
    let p48 := fun hu => k116 hu p36
    let p49 := of_not_ne (fun hu => k5 hu p47 p48)
    let p50 := fun hu => k117 p49 hu
    let p51 := of_not_ne (fun hu => k82 p50 hu p34)
    let p52 := fun hu => k232 hu p51
    let p53 := fun hu => k227 hu p36
    k38 p45 p52 p53
  have k325 : c 24 = 1 → c 6 ≠ 0 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k133 hu a0
    let p1 := of_not_ne (fun hu => k12 hu p0 a3)
    let p2 := fun hu => k129 p1 hu
    let p3 := fun hu => k156 hu a0
    let p4 := of_not_ne (fun hu => k15 a1 p3 hu)
    let p5 := fun hu => k154 p4 hu
    k25 p2 a2 p5
  have k326 : c 12 = 1 → c 20 ≠ 1 → c 31 ≠ 2 → c 35 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k192 a0 hu
    let p1 := of_not_ne (fun hu => k70 hu p0 a2)
    let p2 := fun hu => k249 hu p1
    let p3 := fun hu => k195 a0 hu
    let p4 := of_not_ne (fun hu => k81 a3 p3 hu)
    let p5 := fun hu => k254 hu p4
    k48 p2 a1 p5
  have k327 : c 14 ≠ 2 → c 34 ≠ 2 → c 16 = 1 → c 23 ≠ 1 → c 36 ≠ 2 → c 14 ≠ 0 → c 31 ≠ 2 → c 24 ≠ 2 → c 5 ≠ 2 → c 40 = 2 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => k35 a5 hu a0)
    let p1 := fun hu => k207 p0 hu
    let p2 := fun hu => k311 hu
    let p3 := fun hu => k292 hu a9
    let p4 := of_not_ne (fun hu => k73 hu p2 p3)
    let p5 := fun hu => k288 p4 hu
    let p6 := fun hu => k326 hu p1 a6 p5
    let p7 := fun hu => k199 hu a9
    let p8 := of_not_ne (fun hu => k29 hu p6 p7)
    let p9 := fun hu => k191 p8 hu
    let p10 := of_not_ne (fun hu => k70 p9 hu a6)
    let p11 := fun hu => k258 hu p10
    let p12 := of_not_ne (fun hu => k316 a2 a1 a4 a3 hu p11 a0 a8)
    let p13 := fun hu => k188 p8 hu
    let p14 := of_not_ne (fun hu => k60 p13 hu a7)
    let p15 := of_not_ne (fun hu => k325 p14 hu a10 a11)
    k96 p12 p15
  have k328 : c 31 = 1 → c 3 = 0 → c 17 ≠ 0 → c 23 ≠ 1 → c 38 = 2 → c 12 ≠ 2 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k192 hu a0
    let p1 := of_not_ne (fun hu => k29 hu p0 a5)
    let p2 := fun hu => k188 p1 hu
    let p3 := fun hu => k258 hu a0
    let p4 := fun hu => k151 hu a4
    let p5 := fun hu => k315 hu a2 p3 p4
    let p6 := of_not_ne (fun hu => k321 a1 p5 a3 hu)
    let p7 := fun hu => k96 p6 hu
    let p8 := fun hu => k325 hu p7 a6 a7
    let p9 := fun hu => k268 hu a4
    k60 p2 p8 p9
  have k329 : c 26 = 2 → c 23 ≠ 1 → c 36 ≠ 2 → c 38 = 2 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k275 a0 hu
    let p2 := of_not_ne (fun hu => k64 p0 hu p1)
    let p3 := fun hu => k255 hu p2
    let p4 := fun hu => k305 hu
    let p5 := fun hu => k186 hu a5
    let p6 := of_not_ne (fun hu => k28 p4 p5 hu)
    let p7 := fun hu => k185 p6 hu
    let p8 := of_not_ne (fun hu => k50 hu p3 p7)
    let p9 := fun hu => k222 hu p8
    let p10 := fun hu => k227 hu a0
    let p11 := of_not_ne (fun hu => k38 p9 hu p10)
    let p12 := fun hu => k232 p11 hu
    let p13 := of_not_ne (fun hu => k82 hu p12 a2)
    let p14 := fun hu => k117 hu p13
    let p15 := fun hu => k116 hu a0
    let p16 := of_not_ne (fun hu => k5 p14 hu p15)
    let p17 := of_not_ne (fun hu => k317 p16 hu a2 a1)
    let p18 := fun hu => k229 p11 hu
    let p19 := fun hu => k213 hu p8
    let p20 := fun hu => k220 hu a5
    let p21 := of_not_ne (fun hu => k36 p19 p20 hu)
    let p22 := fun hu => k218 p21 hu
    let p23 := of_not_ne (fun hu => k78 hu p18 p22)
    let p24 := fun hu => k237 hu p23
    let p25 := fun hu => k199 hu a4
    let p26 := fun hu => k182 hu a5
    let p27 := fun hu => k328 hu p17 p24 a1 a3 p25 p26 a6
    let p28 := fun hu => k287 hu a3
    let p29 := of_not_ne (fun hu => k70 hu p27 p28)
    let p30 := fun hu => k191 hu p29
    let p31 := of_not_ne (fun hu => k29 p30 hu p25)
    let p32 := fun hu => k189 p31 hu
    let p33 := fun hu => k268 hu a3
    let p34 := of_not_ne (fun hu => k60 hu p32 p33)
    let p35 := fun hu => k155 hu p34
    let p36 := fun hu => k123 p17 hu
    let p37 := fun hu => k257 hu p29
    let p38 := fun hu => k120 p17 hu
    let p39 := fun hu => k249 hu p29
    let p40 := fun hu => k312 hu
    let p41 := fun hu => k324 hu a3 a4 a5 a6
    let p42 := of_not_ne (fun hu => k85 hu p40 p41)
    let p43 := fun hu => k211 hu p42
    let p44 := fun hu => k151 hu a3
    let p45 := of_not_ne (fun hu => k327 hu p22 p11 a1 a2 p43 p28 p33 p44 a4 p26 a6)
    let p46 := fun hu => k208 p45 hu
    let p47 := of_not_ne (fun hu => k48 p39 hu p46)
    let p48 := fun hu => k201 hu p47
    let p49 := of_not_ne (fun hu => k32 p38 p48 hu)
    let p50 := fun hu => k205 p49 hu
    let p51 := of_not_ne (fun hu => k52 p37 hu p50)
    let p52 := fun hu => k241 hu p51
    let p53 := of_not_ne (fun hu => k44 p36 p52 hu)
    let p54 := fun hu => k236 hu p53
    let p55 := of_not_ne (fun hu => k41 p24 hu p54)
    let p56 := fun hu => k171 hu p55
    let p57 := fun hu => k169 hu p21
    let p58 := of_not_ne (fun hu => k19 hu p56 p57)
    let p59 := fun hu => k99 hu p58
    let p60 := fun hu => k263 hu p13
    let p61 := of_not_ne (fun hu => k56 p60 a1 hu)
    let p62 := fun hu => k107 hu p61
    let p63 := of_not_ne (fun hu => k2 p59 hu p62)
    let p64 := fun hu => k97 p63 hu
    let p65 := fun hu => k164 p58 hu
    let p66 := of_not_ne (fun hu => k25 p65 p26 hu)
    let p67 := fun hu => k154 hu p66
    k15 p35 p64 p67
  have k330 : c 18 = 2 → c 5 = 0 → c 1 ≠ 0 → c 6 ≠ 0 → c 36 ≠ 2 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k220 hu a5
    let p1 := fun hu => k182 hu a5
    let p2 := fun hu => k104 hu a0
    let p3 := of_not_ne (fun hu => k2 a2 hu p2)
    let p4 := fun hu => k97 p3 hu
    let p5 := of_not_ne (fun hu => k15 a3 p4 hu)
    let p6 := fun hu => k154 p5 hu
    let p7 := of_not_ne (fun hu => k25 hu p1 p6)
    let p8 := fun hu => k164 hu p7
    let p9 := fun hu => k100 p3 hu
    let p10 := of_not_ne (fun hu => k19 p8 p9 hu)
    let p11 := fun hu => k169 p10 hu
    let p12 := of_not_ne (fun hu => k36 hu p0 p11)
    let p13 := fun hu => k213 p12 hu
    let p14 := fun hu => k305 hu
    let p15 := fun hu => k186 hu a5
    let p16 := of_not_ne (fun hu => k28 p14 p15 hu)
    let p17 := fun hu => k185 p16 hu
    let p18 := of_not_ne (fun hu => k50 p13 hu p17)
    let p19 := fun hu => k223 hu p18
    let p20 := fun hu => k216 p12 hu
    let p21 := fun hu => k140 a1 hu
    let p22 := fun hu => k236 hu a0
    let p23 := of_not_ne (fun hu => k41 p21 hu p22)
    let p24 := fun hu => k238 p23 hu
    let p25 := of_not_ne (fun hu => k78 p20 p24 hu)
    let p26 := fun hu => k230 hu p25
    let p27 := of_not_ne (fun hu => k38 hu p19 p26)
    let p28 := fun hu => k231 p27 hu
    let p29 := fun hu => k146 a1 hu
    let p30 := fun hu => k295 hu p25
    let p31 := of_not_ne (fun hu => k74 p29 hu p30)
    let p32 := fun hu => k297 p31 hu
    k82 p28 p32 a4
  have k331 : c 1 = 2 → c 6 ≠ 0 → c 23 ≠ 1 → c 28 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k107 a0 hu
    let p1 := of_not_ne (fun hu => k56 hu a2 p0)
    let p2 := fun hu => k260 p1 hu
    let p3 := fun hu => k98 a0 hu
    let p4 := of_not_ne (fun hu => k15 a1 hu p3)
    let p5 := fun hu => k159 p4 hu
    k65 p2 p5 a3
  have k332 : c 17 = 1 → c 33 ≠ 1 → c 34 ≠ 0 → c 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k141 hu a0
    let p1 := of_not_ne (fun hu => k13 hu p0 a3)
    let p2 := fun hu => k146 p1 hu
    let p3 := fun hu => k238 a0 hu
    let p4 := of_not_ne (fun hu => k78 a2 p3 hu)
    let p5 := fun hu => k295 hu p4
    k74 p2 a1 p5
  have k333 : c 17 = 0 → c 18 ≠ 1 → c 22 ≠ 0 → c 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k140 hu a0
    let p1 := of_not_ne (fun hu => k13 p0 hu a3)
    let p2 := fun hu => k144 p1 hu
    let p3 := fun hu => k234 a0 hu
    let p4 := of_not_ne (fun hu => k44 p3 a1 hu)
    let p5 := fun hu => k242 p4 hu
    k52 a2 p2 p5
  have k334 : c 1 = 1 → c 6 ≠ 0 → c 22 ≠ 0 → c 36 ≠ 2 → c 5 ≠ 2 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k220 hu a5
    let p1 := fun hu => k182 hu a5
    let p2 := fun hu => k97 a0 hu
    let p3 := of_not_ne (fun hu => k15 a1 p2 hu)
    let p4 := fun hu => k154 p3 hu
    let p5 := of_not_ne (fun hu => k25 hu p1 p4)
    let p6 := fun hu => k164 hu p5
    let p7 := fun hu => k100 a0 hu
    let p8 := of_not_ne (fun hu => k19 p6 p7 hu)
    let p9 := fun hu => k169 p8 hu
    let p10 := of_not_ne (fun hu => k36 hu p0 p9)
    let p11 := fun hu => k213 p10 hu
    let p12 := fun hu => k305 hu
    let p13 := fun hu => k186 hu a5
    let p14 := of_not_ne (fun hu => k28 p12 p13 hu)
    let p15 := fun hu => k185 p14 hu
    let p16 := of_not_ne (fun hu => k50 p11 hu p15)
    let p17 := fun hu => k223 hu p16
    let p18 := fun hu => k216 p10 hu
    let p19 := fun hu => k103 a0 hu
    let p20 := fun hu => k333 hu p19 a2 a4
    let p21 := fun hu => k172 p8 hu
    let p22 := of_not_ne (fun hu => k41 p20 hu p21)
    let p23 := fun hu => k238 p22 hu
    let p24 := of_not_ne (fun hu => k78 p18 p23 hu)
    let p25 := fun hu => k230 hu p24
    let p26 := of_not_ne (fun hu => k38 hu p17 p25)
    let p27 := of_not_ne (fun hu => k332 p22 hu p18 a4)
    let p28 := fun hu => k297 p27 hu
    let p29 := of_not_ne (fun hu => k82 hu p28 a3)
    k231 p26 p29
  have k335 : c 17 = 1 → c 8 ≠ 0 → c 36 ≠ 2 → c 5 ≠ 2 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k220 hu a4
    let p1 := fun hu => k171 hu a0
    let p2 := of_not_ne (fun hu => k19 a1 p1 hu)
    let p3 := fun hu => k169 p2 hu
    let p4 := of_not_ne (fun hu => k36 hu p0 p3)
    let p5 := fun hu => k213 p4 hu
    let p6 := fun hu => k305 hu
    let p7 := fun hu => k186 hu a4
    let p8 := of_not_ne (fun hu => k28 p6 p7 hu)
    let p9 := fun hu => k185 p8 hu
    let p10 := of_not_ne (fun hu => k50 p5 hu p9)
    let p11 := fun hu => k223 hu p10
    let p12 := fun hu => k216 p4 hu
    let p13 := fun hu => k238 a0 hu
    let p14 := of_not_ne (fun hu => k78 p12 p13 hu)
    let p15 := fun hu => k230 hu p14
    let p16 := of_not_ne (fun hu => k38 hu p11 p15)
    let p17 := of_not_ne (fun hu => k332 a0 hu p12 a3)
    let p18 := fun hu => k297 p17 hu
    let p19 := of_not_ne (fun hu => k82 hu p18 a2)
    k231 p16 p19
  have k336 : c 18 = 1 → c 3 ≠ 2 → c 13 ≠ 1 → c 22 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k124 hu a0
    let p1 := of_not_ne (fun hu => k8 hu p0 a1)
    let p2 := fun hu => k120 p1 hu
    let p3 := fun hu => k241 a0 hu
    let p4 := of_not_ne (fun hu => k52 a3 p3 hu)
    let p5 := fun hu => k205 hu p4
    k32 p2 a2 p5
  have k337 : c 31 = 0 → c 23 ≠ 1 → c 36 ≠ 2 → c 38 = 2 → c 40 = 2 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k191 hu a0
    let p1 := fun hu => k199 hu a4
    let p2 := of_not_ne (fun hu => k29 p0 hu p1)
    let p3 := fun hu => k189 p2 hu
    let p4 := fun hu => k268 hu a3
    let p5 := of_not_ne (fun hu => k60 hu p3 p4)
    let p6 := fun hu => k155 hu p5
    let p7 := fun hu => k257 hu a0
    let p8 := fun hu => k151 hu a3
    let p9 := fun hu => k334 hu p6 p7 a2 p8 a5
    let p10 := fun hu => k282 hu a3
    let p11 := fun hu => k331 hu p6 a1 p10
    let p12 := of_not_ne (fun hu => k2 hu p9 p11)
    let p13 := fun hu => k105 p12 hu
    let p14 := of_not_ne (fun hu => k56 p13 a1 hu)
    let p15 := fun hu => k128 hu p14
    let p16 := fun hu => k72 a0 hu
    let p17 := fun hu => k311 hu
    let p18 := fun hu => k292 hu a4
    let p19 := of_not_ne (fun hu => k73 hu p17 p18)
    let p20 := fun hu => k288 p19 hu
    let p21 := of_not_ne (fun hu => k326 p2 hu p16 p20)
    let p22 := fun hu => k201 hu p21
    let p23 := fun hu => k336 hu p15 p22 p7
    let p24 := fun hu => k333 hu p23 p7 p8
    let p25 := fun hu => k99 p12 hu
    let p26 := fun hu => k335 hu p25 a2 p8 a5
    let p27 := fun hu => k102 p12 hu
    let p28 := of_not_ne (fun hu => k44 p27 p23 hu)
    let p29 := fun hu => k236 hu p28
    k41 p24 p26 p29
  have k338 : c 13 = 1 → c 9 ≠ 2 → c 2 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k174 hu a0
    let p1 := of_not_ne (fun hu => k23 hu p0 a1)
    let p2 := fun hu => k111 hu p1
    let p3 := fun hu => k121 hu a0
    let p4 := of_not_ne (fun hu => k8 a3 p3 hu)
    let p5 := fun hu => k110 hu p4
    k5 p2 a2 p5
  have k339 : c 23 ≠ 1 → c 36 ≠ 2 → c 38 = 2 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k337 hu a0 a1 a2 a3 a4
    let p1 := fun hu => k287 hu a2
    let p2 := of_not_ne (fun hu => k70 p0 hu p1)
    let p3 := fun hu => k258 hu p2
    let p4 := fun hu => k250 hu p2
    let p5 := fun hu => k192 hu p2
    let p6 := fun hu => k199 hu a3
    let p7 := of_not_ne (fun hu => k29 hu p5 p6)
    let p8 := fun hu => k188 p7 hu
    let p9 := fun hu => k268 hu a2
    let p10 := of_not_ne (fun hu => k60 p8 hu p9)
    let p11 := fun hu => k182 hu a4
    let p12 := of_not_ne (fun hu => k325 p10 hu p11 a5)
    let p13 := fun hu => k96 hu p12
    let p14 := fun hu => k133 hu p10
    let p15 := of_not_ne (fun hu => k12 hu p14 a5)
    let p16 := fun hu => k129 p15 hu
    let p17 := of_not_ne (fun hu => k25 p16 p11 hu)
    let p18 := fun hu => k166 hu p17
    let p19 := fun hu => k151 hu a2
    let p20 := fun hu => k323 hu p13 p18 p3 p19
    let p21 := fun hu => k329 hu a0 a1 a2 a3 a4 a5
    let p22 := of_not_ne (fun hu => k322 p20 p21 a1 a0 p13 p3 hu)
    let p23 := fun hu => k208 p22 hu
    let p24 := of_not_ne (fun hu => k48 hu p4 p23)
    let p25 := fun hu => k200 hu p24
    let p26 := fun hu => k178 hu p22
    let p27 := fun hu => k321 hu p20 a0 p13
    let p28 := fun hu => k317 hu p27 a1 a0
    let p29 := fun hu => k338 hu p26 p28 p27
    let p30 := of_not_ne (fun hu => k32 p25 p29 hu)
    let p31 := fun hu => k205 p30 hu
    let p32 := of_not_ne (fun hu => k52 hu p3 p31)
    let p33 := fun hu => k240 hu p32
    let p34 := fun hu => k122 hu p30
    let p35 := of_not_ne (fun hu => k8 p27 hu p34)
    let p36 := fun hu => k124 p35 hu
    k44 p33 p36 p20
  have k340 : c 3 ≠ 2 → c 18 ≠ 2 → c 22 ≠ 0 → c 13 ≠ 1 → c 3 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k8 hu a4 a0)
    let p1 := fun hu => k123 p0 hu
    let p2 := fun hu => k336 hu a0 a3 a2
    k44 p1 p2 a1
  have k341 : c 3 = 2 → c 9 ≠ 2 → c 13 ≠ 1 → c 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k122 a0 hu
    let p1 := of_not_ne (fun hu => k32 hu a2 p0)
    let p2 := fun hu => k173 hu p1
    let p3 := fun hu => k110 hu a0
    let p4 := of_not_ne (fun hu => k5 a3 hu p3)
    let p5 := fun hu => k112 p4 hu
    k23 p2 p5 a1
  have k342 : c 36 ≠ 2 → c 38 = 2 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k312 hu
    let p1 := fun hu => k324 hu a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => k85 hu p0 p1)
    let p3 := fun hu => k211 hu p2
    let p4 := of_not_ne (fun hu => k339 hu a0 a1 a2 a3 a4)
    let p5 := fun hu => k261 p4 hu
    let p6 := fun hu => k282 hu a1
    let p7 := of_not_ne (fun hu => k65 hu p5 p6)
    let p8 := fun hu => k158 hu p7
    let p9 := fun hu => k182 hu a3
    let p10 := fun hu => k325 hu p8 p9 a4
    let p11 := fun hu => k268 hu a1
    let p12 := of_not_ne (fun hu => k60 hu p10 p11)
    let p13 := fun hu => k188 hu p12
    let p14 := fun hu => k199 hu a2
    let p15 := of_not_ne (fun hu => k29 p13 hu p14)
    let p16 := fun hu => k287 hu a1
    let p17 := fun hu => k311 hu
    let p18 := fun hu => k292 hu a2
    let p19 := of_not_ne (fun hu => k73 hu p17 p18)
    let p20 := fun hu => k288 p19 hu
    let p21 := of_not_ne (fun hu => k326 p15 hu p16 p20)
    let p22 := fun hu => k207 hu p21
    let p23 := of_not_ne (fun hu => k35 p3 p22 hu)
    let p24 := fun hu => k178 hu p23
    let p25 := fun hu => k201 hu p21
    let p26 := fun hu => k264 p4 hu
    let p27 := of_not_ne (fun hu => k82 hu p26 a0)
    let p28 := fun hu => k117 hu p27
    let p29 := fun hu => k341 hu p24 p25 p28
    let p30 := fun hu => k192 p15 hu
    let p31 := of_not_ne (fun hu => k70 hu p30 p16)
    let p32 := fun hu => k257 hu p31
    let p33 := fun hu => k336 hu p29 p25 p32
    let p34 := fun hu => k151 hu a1
    let p35 := fun hu => k333 hu p33 p32 p34
    let p36 := fun hu => k127 hu p4
    let p37 := of_not_ne (fun hu => k340 p29 hu p32 p25 p36)
    let p38 := fun hu => k236 hu p37
    let p39 := of_not_ne (fun hu => k41 p35 hu p38)
    let p40 := fun hu => k106 hu p4
    let p41 := fun hu => k104 hu p37
    let p42 := of_not_ne (fun hu => k2 hu p40 p41)
    let p43 := fun hu => k99 p42 hu
    k335 p39 p43 a0 p34 a3
  have k343 : c 3 = 0 → c 18 = 2 → c 33 ≠ 2 → c 23 ≠ 2 → c 16 ≠ 2 → c 2 ≠ 2 → c 28 ≠ 2 → c 5 ≠ 2 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k220 hu a8
    let p1 := fun hu => k126 a0 hu
    let p2 := of_not_ne (fun hu => k56 p1 hu a3)
    let p3 := fun hu => k106 hu p2
    let p4 := fun hu => k104 hu a1
    let p5 := of_not_ne (fun hu => k2 hu p3 p4)
    let p6 := fun hu => k99 p5 hu
    let p7 := fun hu => k261 p2 hu
    let p8 := of_not_ne (fun hu => k65 hu p7 a6)
    let p9 := fun hu => k277 p8 hu
    let p10 := of_not_ne (fun hu => k74 p9 hu a2)
    let p11 := fun hu => k147 hu p10
    let p12 := of_not_ne (fun hu => k13 hu p11 a7)
    let p13 := fun hu => k140 p12 hu
    let p14 := fun hu => k236 hu a1
    let p15 := of_not_ne (fun hu => k41 p13 hu p14)
    let p16 := fun hu => k171 hu p15
    let p17 := of_not_ne (fun hu => k19 p6 p16 hu)
    let p18 := fun hu => k169 p17 hu
    let p19 := of_not_ne (fun hu => k36 hu p0 p18)
    let p20 := fun hu => k213 p19 hu
    let p21 := fun hu => k305 hu
    let p22 := fun hu => k186 hu a8
    let p23 := of_not_ne (fun hu => k28 p21 p22 hu)
    let p24 := fun hu => k185 p23 hu
    let p25 := of_not_ne (fun hu => k50 p20 hu p24)
    let p26 := fun hu => k223 hu p25
    let p27 := of_not_ne (fun hu => k38 hu p26 a4)
    let p28 := fun hu => k225 p27 hu
    let p29 := fun hu => k108 hu a0
    let p30 := of_not_ne (fun hu => k5 p29 hu a5)
    let p31 := fun hu => k115 p30 hu
    let p32 := fun hu => k306 hu
    let p33 := fun hu => k255 p25 hu
    let p34 := of_not_ne (fun hu => k64 p32 p33 hu)
    let p35 := fun hu => k275 hu p34
    k62 p28 p31 p35
  have k344 : c 18 = 2 → c 33 ≠ 2 → c 23 ≠ 2 → c 16 ≠ 2 → c 2 ≠ 2 → c 31 ≠ 2 → c 28 ≠ 2 → c 24 ≠ 2 → c 5 ≠ 2 → c 12 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => k343 hu a0 a1 a2 a3 a4 a6 a8 a10
    let p1 := fun hu => k125 hu a0
    let p2 := of_not_ne (fun hu => k8 p0 hu p1)
    let p3 := fun hu => k127 p2 hu
    let p4 := of_not_ne (fun hu => k56 hu p3 a2)
    let p5 := fun hu => k260 p4 hu
    let p6 := of_not_ne (fun hu => k65 p5 hu a6)
    let p7 := fun hu => k278 p6 hu
    let p8 := of_not_ne (fun hu => k74 hu p7 a1)
    let p9 := fun hu => k293 p8 hu
    let p10 := fun hu => k332 hu p7 p9 a8
    let p11 := fun hu => k236 hu a0
    let p12 := of_not_ne (fun hu => k41 hu p10 p11)
    let p13 := fun hu => k46 hu a0
    let p14 := of_not_ne (fun hu => k333 p12 p13 hu a8)
    let p15 := fun hu => k257 p14 hu
    let p16 := of_not_ne (fun hu => k70 p15 hu a5)
    let p17 := fun hu => k192 hu p16
    let p18 := of_not_ne (fun hu => k29 hu p17 a9)
    let p19 := fun hu => k182 hu a10
    let p20 := fun hu => k105 hu p4
    let p21 := fun hu => k146 hu p8
    let p22 := of_not_ne (fun hu => k13 p21 hu a8)
    let p23 := fun hu => k144 p22 hu
    let p24 := of_not_ne (fun hu => k323 a0 p20 hu p23 a8)
    let p25 := fun hu => k166 p24 hu
    let p26 := of_not_ne (fun hu => k25 hu p19 p25)
    let p27 := fun hu => k152 hu p26
    let p28 := fun hu => k325 hu p27 p19 a11
    let p29 := of_not_ne (fun hu => k60 hu p28 a7)
    k188 p18 p29
  have k345 : c 3 = 1 → c 18 ≠ 2 → c 36 = 2 → c 31 ≠ 2 → c 28 ≠ 2 → c 24 ≠ 2 → c 5 ≠ 2 → c 12 ≠ 2 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k124 a0 hu
    let p1 := of_not_ne (fun hu => k44 hu p0 a1)
    let p2 := fun hu => k102 hu p1
    let p3 := fun hu => k121 a0 hu
    let p4 := fun hu => k240 p1 hu
    let p5 := fun hu => k127 a0 hu
    let p6 := fun hu => k265 hu a2
    let p7 := of_not_ne (fun hu => k56 hu p5 p6)
    let p8 := fun hu => k260 p7 hu
    let p9 := of_not_ne (fun hu => k65 p8 hu a4)
    let p10 := fun hu => k278 p9 hu
    let p11 := fun hu => k298 hu a2
    let p12 := of_not_ne (fun hu => k74 hu p10 p11)
    let p13 := fun hu => k146 hu p12
    let p14 := of_not_ne (fun hu => k13 p13 hu a6)
    let p15 := fun hu => k144 p14 hu
    let p16 := of_not_ne (fun hu => k52 p4 p15 hu)
    let p17 := fun hu => k205 hu p16
    let p18 := of_not_ne (fun hu => k32 hu p3 p17)
    let p19 := fun hu => k200 p18 hu
    let p20 := of_not_ne (fun hu => k314 a2 p10 hu a8)
    let p21 := fun hu => k208 p20 hu
    let p22 := of_not_ne (fun hu => k48 p19 hu p21)
    let p23 := fun hu => k250 p22 hu
    let p24 := of_not_ne (fun hu => k70 hu p23 a3)
    let p25 := fun hu => k191 hu p24
    let p26 := of_not_ne (fun hu => k29 p25 hu a7)
    let p27 := fun hu => k189 p26 hu
    let p28 := of_not_ne (fun hu => k60 hu p27 a5)
    let p29 := fun hu => k155 hu p28
    let p30 := fun hu => k331 hu p29 p5 a4
    let p31 := of_not_ne (fun hu => k2 p2 hu p30)
    let p32 := fun hu => k100 p31 hu
    let p33 := fun hu => k234 hu p1
    let p34 := fun hu => k293 p12 hu
    let p35 := fun hu => k332 hu p10 p34 a6
    let p36 := of_not_ne (fun hu => k41 p33 p35 hu)
    let p37 := fun hu => k172 hu p36
    let p38 := of_not_ne (fun hu => k19 hu p32 p37)
    let p39 := fun hu => k182 hu a8
    let p40 := fun hu => k159 hu p9
    let p41 := of_not_ne (fun hu => k15 p29 p40 hu)
    let p42 := fun hu => k154 p41 hu
    let p43 := of_not_ne (fun hu => k25 hu p39 p42)
    k164 p38 p43
  have k346 : c 3 ≠ 2 → c 3 ≠ 1 → c 18 ≠ 2 → c 33 ≠ 2 → c 23 ≠ 2 → c 31 ≠ 2 → c 28 ≠ 2 → c 24 ≠ 2 → c 5 ≠ 2 → c 40 = 2 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := of_not_ne (fun hu => k8 hu a1 a0)
    let p1 := fun hu => k123 p0 hu
    let p2 := of_not_ne (fun hu => k44 p1 hu a2)
    let p3 := fun hu => k126 p0 hu
    let p4 := of_not_ne (fun hu => k56 p3 hu a4)
    let p5 := fun hu => k261 p4 hu
    let p6 := of_not_ne (fun hu => k65 hu p5 a6)
    let p7 := fun hu => k277 p6 hu
    let p8 := of_not_ne (fun hu => k74 p7 hu a3)
    let p9 := fun hu => k147 hu p8
    let p10 := of_not_ne (fun hu => k13 hu p9 a8)
    let p11 := fun hu => k143 p10 hu
    let p12 := of_not_ne (fun hu => k336 p2 a0 hu p11)
    let p13 := fun hu => k158 hu p6
    let p14 := fun hu => k325 hu p13 a10 a11
    let p15 := of_not_ne (fun hu => k60 hu p14 a7)
    let p16 := fun hu => k188 hu p15
    let p17 := fun hu => k199 hu a9
    let p18 := of_not_ne (fun hu => k29 p16 hu p17)
    let p19 := fun hu => k311 hu
    let p20 := fun hu => k292 hu a9
    let p21 := of_not_ne (fun hu => k73 hu p19 p20)
    let p22 := fun hu => k288 p21 hu
    let p23 := of_not_ne (fun hu => k326 p18 hu a5 p22)
    k201 p12 p23
  have k347 : c 23 = 1 → c 38 = 2 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k261 a0 hu
    let p1 := fun hu => k282 hu a1
    let p2 := of_not_ne (fun hu => k65 hu p0 p1)
    let p3 := fun hu => k277 p2 hu
    let p4 := of_not_ne (fun hu => k342 hu a1 a2 a3 a4)
    let p5 := fun hu => k298 hu p4
    let p6 := of_not_ne (fun hu => k74 p3 hu p5)
    let p7 := fun hu => k147 hu p6
    let p8 := fun hu => k151 hu a1
    let p9 := of_not_ne (fun hu => k13 hu p7 p8)
    let p10 := fun hu => k140 p9 hu
    let p11 := fun hu => k127 hu a0
    let p12 := fun hu => k59 a0 hu
    let p13 := fun hu => k233 hu p4
    let p14 := fun hu => k119 hu p4
    let p15 := fun hu => k287 hu a1
    let p16 := fun hu => k268 hu a1
    let p17 := fun hu => k199 hu a2
    let p18 := fun hu => k344 hu p5 p12 p13 p14 p15 p1 p16 p8 p17 a3 a4
    let p19 := fun hu => k182 hu a3
    let p20 := of_not_ne (fun hu => k346 hu p11 p18 p5 p12 p15 p1 p16 p8 a2 p19 a4)
    let p21 := fun hu => k312 hu
    let p22 := fun hu => k324 hu a1 a2 a3 a4
    let p23 := of_not_ne (fun hu => k85 hu p21 p22)
    let p24 := fun hu => k211 hu p23
    let p25 := fun hu => k158 hu p2
    let p26 := fun hu => k325 hu p25 p19 a4
    let p27 := of_not_ne (fun hu => k60 hu p26 p16)
    let p28 := fun hu => k188 hu p27
    let p29 := of_not_ne (fun hu => k29 p28 hu p17)
    let p30 := fun hu => k311 hu
    let p31 := fun hu => k292 hu a2
    let p32 := of_not_ne (fun hu => k73 hu p30 p31)
    let p33 := fun hu => k288 p32 hu
    let p34 := of_not_ne (fun hu => k326 p29 hu p15 p33)
    let p35 := fun hu => k207 hu p34
    let p36 := of_not_ne (fun hu => k35 p24 p35 hu)
    let p37 := fun hu => k178 hu p36
    let p38 := fun hu => k201 hu p34
    let p39 := of_not_ne (fun hu => k341 p20 p37 p38 hu)
    let p40 := fun hu => k114 p39 hu
    let p41 := fun hu => k309 hu
    let p42 := fun hu => k210 p36 hu
    let p43 := of_not_ne (fun hu => k68 hu p41 p42)
    let p44 := fun hu => k246 hu p43
    let p45 := fun hu => k122 p20 hu
    let p46 := of_not_ne (fun hu => k32 hu p38 p45)
    let p47 := fun hu => k173 hu p46
    let p48 := of_not_ne (fun hu => k23 p47 hu p37)
    let p49 := fun hu => k179 p48 hu
    let p50 := of_not_ne (fun hu => k47 p44 p49 hu)
    let p51 := fun hu => k245 p50 hu
    let p52 := of_not_ne (fun hu => k62 p40 hu p51)
    let p53 := fun hu => k226 hu p52
    let p54 := of_not_ne (fun hu => k38 hu p53 p13)
    let p55 := fun hu => k228 p54 hu
    let p56 := fun hu => k294 p6 hu
    let p57 := of_not_ne (fun hu => k78 p55 p56 hu)
    let p58 := fun hu => k239 hu p57
    let p59 := of_not_ne (fun hu => k41 p10 hu p58)
    let p60 := fun hu => k235 p59 hu
    let p61 := of_not_ne (fun hu => k44 hu p60 p18)
    let p62 := fun hu => k102 hu p61
    let p63 := fun hu => k106 hu a0
    let p64 := fun hu => k220 hu a3
    let p65 := fun hu => k218 hu p57
    let p66 := of_not_ne (fun hu => k36 hu p64 p65)
    let p67 := fun hu => k167 hu p66
    let p68 := fun hu => k171 hu p59
    let p69 := of_not_ne (fun hu => k19 p67 p68 hu)
    let p70 := fun hu => k101 hu p69
    k2 p62 p63 p70
  have k348 : c 6 ≠ 0 → c 17 ≠ 1 → c 6 ≠ 1 → c 1 ≠ 0 → c 23 ≠ 1 → c 18 ≠ 2 → c 28 ≠ 2 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k15 a0 a2 hu)
    let p1 := fun hu => k98 hu p0
    let p2 := of_not_ne (fun hu => k2 a3 hu p1)
    let p3 := fun hu => k103 p2 hu
    let p4 := of_not_ne (fun hu => k44 hu p3 a5)
    let p5 := fun hu => k234 hu p4
    let p6 := fun hu => k154 p0 hu
    let p7 := of_not_ne (fun hu => k25 hu a7 p6)
    let p8 := fun hu => k164 hu p7
    let p9 := fun hu => k100 p2 hu
    let p10 := of_not_ne (fun hu => k19 p8 p9 hu)
    let p11 := fun hu => k172 p10 hu
    k41 p5 a1 p11
  have k349 : c 16 = 0 → c 26 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k222 a0 hu
    let p2 := of_not_ne (fun hu => k50 p1 hu a2)
    let p3 := fun hu => k255 p2 hu
    let p4 := fun hu => k225 a0 hu
    let p5 := of_not_ne (fun hu => k62 p4 a1 hu)
    let p6 := fun hu => k275 p5 hu
    k64 p0 p3 p6
  have k350 : c 38 = 2 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k347 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => k342 hu a0 a1 a2 a3)
    let p2 := fun hu => k265 hu p1
    let p3 := of_not_ne (fun hu => k56 hu p0 p2)
    let p4 := fun hu => k260 p3 hu
    let p5 := fun hu => k282 hu a0
    let p6 := of_not_ne (fun hu => k65 p4 hu p5)
    let p7 := fun hu => k278 p6 hu
    let p8 := fun hu => k298 hu p1
    let p9 := of_not_ne (fun hu => k74 hu p7 p8)
    let p10 := fun hu => k293 p9 hu
    let p11 := fun hu => k151 hu a0
    let p12 := fun hu => k332 hu p7 p10 p11
    let p13 := fun hu => k159 hu p6
    let p14 := fun hu => k105 hu p3
    let p15 := fun hu => k233 hu p1
    let p16 := fun hu => k119 hu p1
    let p17 := fun hu => k287 hu a0
    let p18 := fun hu => k268 hu a0
    let p19 := fun hu => k199 hu a1
    let p20 := fun hu => k344 hu p8 p2 p15 p16 p17 p5 p18 p11 p19 a2 a3
    let p21 := fun hu => k182 hu a2
    let p22 := of_not_ne (fun hu => k348 hu p12 p13 p14 p0 p20 p5 p21)
    let p23 := fun hu => k155 p22 hu
    let p24 := of_not_ne (fun hu => k60 p23 hu p18)
    let p25 := fun hu => k189 hu p24
    let p26 := of_not_ne (fun hu => k29 hu p25 p19)
    let p27 := fun hu => k191 p26 hu
    let p28 := of_not_ne (fun hu => k70 p27 hu p17)
    let p29 := fun hu => k250 hu p28
    let p30 := of_not_ne (fun hu => k314 p1 p7 hu a2)
    let p31 := fun hu => k208 p30 hu
    let p32 := of_not_ne (fun hu => k48 hu p29 p31)
    let p33 := fun hu => k200 hu p32
    let p34 := fun hu => k345 hu p20 p1 p17 p5 p18 p11 p19 a2
    let p35 := of_not_ne (fun hu => k346 hu p34 p20 p8 p2 p17 p5 p18 p11 a1 p21 a3)
    let p36 := fun hu => k122 p35 hu
    let p37 := of_not_ne (fun hu => k32 p33 hu p36)
    let p38 := fun hu => k178 hu p30
    let p39 := fun hu => k10 hu p35
    let p40 := of_not_ne (fun hu => k338 p37 p38 hu p39)
    let p41 := fun hu => k115 p40 hu
    let p42 := fun hu => k305 hu
    let p43 := fun hu => k186 hu a2
    let p44 := of_not_ne (fun hu => k28 p42 p43 hu)
    let p45 := fun hu => k185 p44 hu
    let p46 := fun hu => k349 hu p41 p45
    let p47 := of_not_ne (fun hu => k38 p46 hu p15)
    let p48 := fun hu => k223 p47 hu
    let p49 := of_not_ne (fun hu => k50 hu p48 p45)
    let p50 := fun hu => k213 hu p49
    let p51 := fun hu => k220 hu a2
    let p52 := fun hu => k229 p47 hu
    let p53 := of_not_ne (fun hu => k78 p10 p52 hu)
    let p54 := fun hu => k218 hu p53
    k36 p50 p51 p54
  have k351 : c 28 = 1 → c 23 ≠ 1 → c 18 ≠ 2 → c 2 = 1 → c 33 ≠ 0 → c 38 ≠ 2 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k278 a0 hu
    let p1 := of_not_ne (fun hu => k74 a4 p0 hu)
    let p2 := fun hu => k298 p1 hu
    let p3 := of_not_ne (fun hu => k317 a3 hu p2 a1)
    let p4 := of_not_ne (fun hu => k321 p3 a2 a1 hu)
    let p5 := fun hu => k96 p4 hu
    let p6 := fun hu => k159 hu a0
    let p7 := of_not_ne (fun hu => k15 p5 p6 hu)
    let p8 := fun hu => k281 a0 hu
    let p9 := of_not_ne (fun hu => k86 hu p8 a5)
    let p10 := fun hu => k266 hu p9
    let p11 := fun hu => k325 hu p5 a6 a7
    let p12 := of_not_ne (fun hu => k60 p10 p11 hu)
    k157 p7 p12
  have k352 : c 28 = 0 → c 5 ≠ 2 → c 23 ≠ 1 → c 18 ≠ 2 → c 3 ≠ 1 → c 38 ≠ 2 → c 35 ≠ 0 → c 12 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k260 hu a0
    let p1 := of_not_ne (fun hu => k56 p0 a2 hu)
    let p2 := fun hu => k128 hu p1
    let p3 := fun hu => k280 a0 hu
    let p4 := of_not_ne (fun hu => k86 p3 hu a5)
    let p5 := fun hu => k150 hu p4
    let p6 := of_not_ne (fun hu => k13 hu p5 a1)
    let p7 := fun hu => k143 p6 hu
    let p8 := of_not_ne (fun hu => k340 p2 a3 p7 hu a4)
    let p9 := fun hu => k201 p8 hu
    let p10 := fun hu => k204 p8 hu
    let p11 := of_not_ne (fun hu => k52 p7 p10 hu)
    let p12 := fun hu => k259 p11 hu
    let p13 := fun hu => k326 hu p9 p12 a6
    let p14 := of_not_ne (fun hu => k29 hu p13 a7)
    let p15 := fun hu => k286 hu p4
    let p16 := of_not_ne (fun hu => k70 hu p15 p12)
    k191 p14 p16
  have k353 : c 31 ≠ 2 → c 31 ≠ 1 → c 3 = 2 → c 2 ≠ 0 → c 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k312 hu
    let p1 := fun hu => k311 hu
    let p2 := fun hu => k292 hu a4
    let p3 := of_not_ne (fun hu => k73 hu p1 p2)
    let p4 := fun hu => k288 p3 hu
    let p5 := of_not_ne (fun hu => k70 hu a1 a0)
    let p6 := fun hu => k191 hu p5
    let p7 := fun hu => k199 hu a4
    let p8 := of_not_ne (fun hu => k29 p6 hu p7)
    let p9 := fun hu => k195 p8 hu
    let p10 := of_not_ne (fun hu => k81 p4 p9 hu)
    let p11 := fun hu => k300 p10 hu
    let p12 := of_not_ne (fun hu => k85 hu p0 p11)
    let p13 := fun hu => k211 hu p12
    let p14 := of_not_ne (fun hu => k326 p8 hu a0 p4)
    let p15 := fun hu => k207 hu p14
    let p16 := fun hu => k201 hu p14
    let p17 := of_not_ne (fun hu => k341 a2 hu p16 a3)
    let p18 := fun hu => k178 p17 hu
    k35 p13 p15 p18
  have k354 : c 5 = 2 → c 18 ≠ 2 → c 2 = 1 → c 17 ≠ 0 → c 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k142 a0 hu
    let p1 := of_not_ne (fun hu => k41 a3 hu p0)
    let p2 := fun hu => k235 p1 hu
    let p3 := of_not_ne (fun hu => k44 hu p2 a1)
    let p4 := fun hu => k240 p3 hu
    let p5 := fun hu => k145 a0 hu
    let p6 := of_not_ne (fun hu => k52 p4 hu p5)
    let p7 := fun hu => k204 hu p6
    let p8 := fun hu => k123 hu p3
    let p9 := fun hu => k109 a2 hu
    let p10 := of_not_ne (fun hu => k8 p8 p9 hu)
    let p11 := fun hu => k122 p10 hu
    let p12 := of_not_ne (fun hu => k32 hu p7 p11)
    let p13 := fun hu => k200 p12 hu
    let p14 := fun hu => k258 p6 hu
    let p15 := fun hu => k6 hu a2
    let p16 := of_not_ne (fun hu => k353 hu p14 p10 p15 a4)
    let p17 := fun hu => k251 hu p16
    let p18 := of_not_ne (fun hu => k48 p13 hu p17)
    let p19 := fun hu => k207 hu p18
    let p20 := of_not_ne (fun hu => k341 p10 hu p7 p15)
    let p21 := fun hu => k178 p20 hu
    let p22 := of_not_ne (fun hu => k35 hu p19 p21)
    let p23 := fun hu => k211 p22 hu
    let p24 := fun hu => k312 hu
    let p25 := fun hu => k311 hu
    let p26 := fun hu => k292 hu a4
    let p27 := of_not_ne (fun hu => k73 hu p25 p26)
    let p28 := fun hu => k288 p27 hu
    let p29 := fun hu => k253 p18 hu
    let p30 := of_not_ne (fun hu => k81 p28 p29 hu)
    let p31 := fun hu => k300 p30 hu
    k85 p23 p24 p31
  have k355 : c 13 ≠ 1 → c 20 ≠ 2 → c 3 = 2 → c 2 ≠ 0 → c 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k122 a2 hu
    let p1 := of_not_ne (fun hu => k32 hu a0 p0)
    let p2 := fun hu => k200 p1 hu
    let p3 := of_not_ne (fun hu => k48 p2 hu a1)
    let p4 := fun hu => k207 hu p3
    let p5 := of_not_ne (fun hu => k341 a2 hu a0 a3)
    let p6 := fun hu => k178 p5 hu
    let p7 := of_not_ne (fun hu => k35 hu p4 p6)
    let p8 := fun hu => k211 p7 hu
    let p9 := fun hu => k312 hu
    let p10 := fun hu => k253 p3 hu
    let p11 := of_not_ne (fun hu => k81 a4 p10 hu)
    let p12 := fun hu => k300 p11 hu
    k85 p8 p9 p12
  have k356 : c 5 = 1 → c 3 ≠ 0 → c 2 = 1 → c 33 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k147 a0 hu
    let p1 := of_not_ne (fun hu => k74 a3 p0 hu)
    let p2 := fun hu => k298 p1 hu
    let p3 := of_not_ne (fun hu => k317 a2 a1 p2 hu)
    let p4 := fun hu => k150 a0 hu
    let p5 := of_not_ne (fun hu => k86 hu p4 a4)
    let p6 := fun hu => k280 hu p5
    let p7 := fun hu => k279 hu p1
    let p8 := of_not_ne (fun hu => k65 p6 hu p7)
    k261 p3 p8
  have k357 : c 3 ≠ 0 → c 5 ≠ 2 → c 2 = 1 → c 33 ≠ 0 → c 38 ≠ 2 → c 40 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k356 hu a0 a2 a3 a4
    let p1 := of_not_ne (fun hu => k13 hu p0 a1)
    let p2 := fun hu => k149 p1 hu
    let p3 := of_not_ne (fun hu => k86 p2 hu a4)
    let p4 := fun hu => k286 hu p3
    let p5 := fun hu => k109 a2 hu
    let p6 := of_not_ne (fun hu => k8 a0 p5 hu)
    let p7 := fun hu => k6 hu a2
    let p8 := of_not_ne (fun hu => k353 hu p4 p6 p7 a5)
    let p9 := fun hu => k251 hu p8
    let p10 := fun hu => k311 hu
    let p11 := fun hu => k292 hu a5
    let p12 := of_not_ne (fun hu => k73 hu p10 p11)
    let p13 := fun hu => k288 p12 hu
    let p14 := of_not_ne (fun hu => k355 hu p9 p6 p7 p13)
    let p15 := fun hu => k143 p1 hu
    let p16 := fun hu => k259 hu p8
    let p17 := of_not_ne (fun hu => k52 p15 hu p16)
    k204 p14 p17
  have k358 : c 38 = 1 → c 22 ≠ 1 → c 3 ≠ 2 → c 5 ≠ 2 → c 18 ≠ 2 → c 3 ≠ 1 → c 40 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k8 hu a5 a2)
    let p1 := fun hu => k123 p0 hu
    let p2 := of_not_ne (fun hu => k44 p1 hu a4)
    let p3 := fun hu => k150 hu a0
    let p4 := of_not_ne (fun hu => k13 hu p3 a3)
    let p5 := fun hu => k143 p4 hu
    let p6 := of_not_ne (fun hu => k336 p2 a2 hu p5)
    let p7 := fun hu => k201 p6 hu
    let p8 := of_not_ne (fun hu => k52 p5 a1 hu)
    let p9 := fun hu => k259 p8 hu
    let p10 := fun hu => k311 hu
    let p11 := fun hu => k292 hu a6
    let p12 := of_not_ne (fun hu => k73 hu p10 p11)
    let p13 := fun hu => k288 p12 hu
    let p14 := fun hu => k326 hu p7 p9 p13
    let p15 := fun hu => k199 hu a6
    let p16 := of_not_ne (fun hu => k29 hu p14 p15)
    let p17 := fun hu => k286 hu a0
    let p18 := of_not_ne (fun hu => k70 hu p17 p9)
    k191 p16 p18
  have k359 : c 18 ≠ 2 → c 2 = 1 → c 34 = 0 → c 38 ≠ 2 → c 40 = 2 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k237 hu a2
    let p1 := fun hu => k354 hu a0 a1 p0 a4
    let p2 := fun hu => k293 hu a2
    let p3 := of_not_ne (fun hu => k357 hu p1 a1 p2 a3 a4)
    let p4 := fun hu => k123 p3 hu
    let p5 := of_not_ne (fun hu => k44 p4 hu a0)
    let p6 := fun hu => k241 p5 hu
    let p7 := fun hu => k10 p3 hu
    let p8 := fun hu => k109 a1 hu
    let p9 := fun hu => k358 hu p6 p7 p1 a0 p8 a4
    let p10 := of_not_ne (fun hu => k86 hu p9 a3)
    let p11 := fun hu => k280 hu p10
    let p12 := fun hu => k149 hu p10
    let p13 := of_not_ne (fun hu => k13 p12 hu p1)
    let p14 := fun hu => k147 p13 hu
    let p15 := of_not_ne (fun hu => k74 p2 p14 hu)
    let p16 := fun hu => k279 hu p15
    let p17 := of_not_ne (fun hu => k65 p11 hu p16)
    let p18 := fun hu => k261 hu p17
    k351 p17 p18 a0 a1 p2 a3 a5 a6
  have k360 : c 2 = 1 → c 34 = 0 → c 8 ≠ 2 → c 38 ≠ 2 → c 40 = 2 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k237 hu a1
    let p1 := of_not_ne (fun hu => k359 hu a0 a1 a3 a4 a5 a6)
    let p2 := fun hu => k236 hu p1
    let p3 := of_not_ne (fun hu => k41 p0 hu p2)
    let p4 := fun hu => k171 hu p3
    let p5 := of_not_ne (fun hu => k19 hu p4 a2)
    let p6 := fun hu => k99 hu p5
    let p7 := fun hu => k104 hu p1
    let p8 := of_not_ne (fun hu => k2 p6 hu p7)
    let p9 := fun hu => k97 p8 hu
    let p10 := fun hu => k164 p5 hu
    let p11 := of_not_ne (fun hu => k25 p10 a5 hu)
    let p12 := fun hu => k154 hu p11
    let p13 := of_not_ne (fun hu => k15 hu p9 p12)
    let p14 := fun hu => k158 p13 hu
    let p15 := fun hu => k109 a0 hu
    let p16 := fun hu => k125 hu p1
    let p17 := of_not_ne (fun hu => k8 hu p15 p16)
    let p18 := fun hu => k126 p17 hu
    let p19 := fun hu => k106 p8 hu
    let p20 := of_not_ne (fun hu => k56 p18 p19 hu)
    let p21 := fun hu => k262 p20 hu
    let p22 := of_not_ne (fun hu => k65 p14 hu p21)
    let p23 := fun hu => k281 p22 hu
    let p24 := of_not_ne (fun hu => k86 hu p23 a3)
    let p25 := fun hu => k149 hu p24
    let p26 := fun hu => k141 hu p3
    let p27 := fun hu => k293 hu a1
    let p28 := fun hu => k278 p22 hu
    let p29 := of_not_ne (fun hu => k74 p27 p28 hu)
    let p30 := fun hu => k148 hu p29
    k13 p25 p26 p30
  have k361 : c 38 = 0 → c 5 ≠ 2 → c 3 = 0 → c 34 = 0 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k237 hu a3
    let p1 := fun hu => k149 hu a0
    let p2 := of_not_ne (fun hu => k13 p1 hu a1)
    let p3 := fun hu => k144 p2 hu
    let p4 := fun hu => k315 hu p0 p3 a1
    let p5 := fun hu => k280 hu a0
    let p6 := fun hu => k293 hu a3
    let p7 := fun hu => k147 p2 hu
    let p8 := of_not_ne (fun hu => k74 p6 p7 hu)
    let p9 := fun hu => k279 hu p8
    let p10 := of_not_ne (fun hu => k65 p5 hu p9)
    let p11 := fun hu => k261 hu p10
    let p12 := of_not_ne (fun hu => k321 a2 p4 p11 hu)
    let p13 := fun hu => k96 p12 hu
    let p14 := fun hu => k159 hu p10
    let p15 := of_not_ne (fun hu => k15 p13 p14 hu)
    let p16 := fun hu => k266 hu a0
    let p17 := fun hu => k325 hu p13 a4 a5
    let p18 := of_not_ne (fun hu => k60 p16 p17 hu)
    k157 p15 p18
  have k362 : c 18 ≠ 2 → c 38 = 1 → c 5 ≠ 2 → c 3 = 0 → c 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k123 a3 hu
    let p1 := of_not_ne (fun hu => k44 p0 hu a0)
    let p2 := fun hu => k10 a3 hu
    let p3 := fun hu => k9 a3 hu
    let p4 := of_not_ne (fun hu => k358 a1 hu p2 a2 a0 p3 a4)
    k241 p1 p4
  have k363 : c 5 ≠ 2 → c 36 ≠ 2 → c 3 = 0 → c 34 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k126 a2 hu
    let p1 := fun hu => k237 hu a3
    let p2 := fun hu => k182 hu a5
    let p3 := fun hu => k361 hu a0 a2 a3 p2 a6
    let p4 := fun hu => k350 hu a4 a5 a6
    let p5 := of_not_ne (fun hu => k86 p3 hu p4)
    let p6 := of_not_ne (fun hu => k362 hu p5 a0 a2 a4)
    let p7 := fun hu => k236 hu p6
    let p8 := of_not_ne (fun hu => k41 p1 hu p7)
    let p9 := of_not_ne (fun hu => k335 p8 hu a1 a0 a5)
    let p10 := fun hu => k99 hu p9
    let p11 := fun hu => k104 hu p6
    let p12 := of_not_ne (fun hu => k2 p10 hu p11)
    let p13 := fun hu => k106 p12 hu
    let p14 := of_not_ne (fun hu => k56 p0 p13 hu)
    let p15 := fun hu => k150 hu p5
    let p16 := of_not_ne (fun hu => k13 hu p15 a0)
    let p17 := of_not_ne (fun hu => k330 p6 p16 p10 hu a1 a5)
    let p18 := fun hu => k158 p17 hu
    let p19 := fun hu => k281 hu p5
    let p20 := of_not_ne (fun hu => k65 p18 p19 hu)
    k262 p14 p20
  have k364 : c 3 = 0 → c 16 = 1 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k229 a1 hu
    let p1 := fun hu => k223 a1 hu
    let p2 := fun hu => k305 hu
    let p3 := fun hu => k186 hu a3
    let p4 := of_not_ne (fun hu => k28 p2 p3 hu)
    let p5 := fun hu => k185 p4 hu
    let p6 := of_not_ne (fun hu => k50 hu p1 p5)
    let p7 := fun hu => k213 hu p6
    let p8 := fun hu => k220 hu a3
    let p9 := of_not_ne (fun hu => k36 p7 p8 hu)
    let p10 := fun hu => k218 p9 hu
    let p11 := of_not_ne (fun hu => k78 hu p0 p10)
    let p12 := fun hu => k237 hu p11
    let p13 := fun hu => k108 hu a0
    let p14 := fun hu => k169 hu p9
    let p15 := fun hu => k350 hu a2 a3 a4
    let p16 := fun hu => k182 hu a3
    let p17 := fun hu => k360 hu p11 p14 p15 a2 p16 a4
    let p18 := of_not_ne (fun hu => k5 p13 p17 hu)
    let p19 := fun hu => k119 p18 hu
    let p20 := of_not_ne (fun hu => k363 hu p19 a0 p11 a2 a3 a4)
    let p21 := fun hu => k142 p20 hu
    let p22 := of_not_ne (fun hu => k41 p12 hu p21)
    let p23 := fun hu => k171 hu p22
    let p24 := of_not_ne (fun hu => k19 hu p23 p14)
    let p25 := fun hu => k99 hu p24
    let p26 := fun hu => k123 a0 hu
    let p27 := fun hu => k235 p22 hu
    let p28 := of_not_ne (fun hu => k44 p26 p27 hu)
    let p29 := fun hu => k104 hu p28
    let p30 := of_not_ne (fun hu => k2 p25 hu p29)
    let p31 := fun hu => k97 p30 hu
    let p32 := fun hu => k164 p24 hu
    let p33 := of_not_ne (fun hu => k25 p32 p16 hu)
    let p34 := fun hu => k154 hu p33
    let p35 := of_not_ne (fun hu => k15 hu p31 p34)
    let p36 := fun hu => k158 p35 hu
    let p37 := fun hu => k293 hu p11
    let p38 := fun hu => k148 p20 hu
    let p39 := of_not_ne (fun hu => k74 p37 hu p38)
    let p40 := fun hu => k278 hu p39
    let p41 := fun hu => k126 a0 hu
    let p42 := fun hu => k106 p30 hu
    let p43 := of_not_ne (fun hu => k56 p41 p42 hu)
    let p44 := fun hu => k262 p43 hu
    k65 p36 p40 p44
  have k365 : c 14 = 2 → c 19 ≠ 2 → c 9 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k309 hu
    let p1 := fun hu => k210 a0 hu
    let p2 := of_not_ne (fun hu => k68 hu p0 p1)
    let p3 := fun hu => k246 hu p2
    let p4 := fun hu => k178 hu a0
    let p5 := of_not_ne (fun hu => k23 a2 hu p4)
    let p6 := fun hu => k179 p5 hu
    k47 p3 p6 a1
  have k366 : c 14 = 0 → c 31 ≠ 1 → c 40 = 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k292 hu a2
    let p2 := of_not_ne (fun hu => k73 hu p0 p1)
    let p3 := fun hu => k288 p2 hu
    let p4 := fun hu => k211 a0 hu
    let p5 := fun hu => k312 hu
    let p6 := of_not_ne (fun hu => k85 p4 p5 hu)
    let p7 := fun hu => k300 hu p6
    let p8 := of_not_ne (fun hu => k81 p3 hu p7)
    let p9 := fun hu => k195 hu p8
    let p10 := fun hu => k199 hu a2
    let p11 := of_not_ne (fun hu => k29 hu p9 p10)
    let p12 := fun hu => k191 p11 hu
    let p13 := fun hu => k206 a0 hu
    let p14 := fun hu => k253 hu p8
    let p15 := of_not_ne (fun hu => k48 p13 p14 hu)
    let p16 := fun hu => k251 p15 hu
    k70 p12 a1 p16
  have k367 : c 31 ≠ 1 → c 14 ≠ 2 → c 9 ≠ 0 → c 13 ≠ 1 → c 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k366 hu a0 a4
    let p1 := of_not_ne (fun hu => k35 p0 hu a1)
    let p2 := fun hu => k207 p1 hu
    let p3 := fun hu => k177 hu p1
    let p4 := of_not_ne (fun hu => k23 a2 p3 hu)
    let p5 := fun hu => k175 p4 hu
    let p6 := of_not_ne (fun hu => k32 hu a3 p5)
    let p7 := fun hu => k200 p6 hu
    let p8 := of_not_ne (fun hu => k48 p7 p2 hu)
    let p9 := fun hu => k251 p8 hu
    let p10 := fun hu => k311 hu
    let p11 := fun hu => k292 hu a4
    let p12 := of_not_ne (fun hu => k73 hu p10 p11)
    let p13 := fun hu => k288 p12 hu
    let p14 := fun hu => k326 hu p2 p9 p13
    let p15 := fun hu => k199 hu a4
    let p16 := of_not_ne (fun hu => k29 hu p14 p15)
    let p17 := of_not_ne (fun hu => k70 hu a0 p9)
    k191 p16 p17
  have k368 : c 18 = 2 → c 6 ≠ 2 → c 1 ≠ 0 → c 28 ≠ 1 → c 22 ≠ 2 → c 3 ≠ 0 → c 2 ≠ 1 → c 36 ≠ 1 → c 26 ≠ 1 → c 40 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k104 hu a0
    let p1 := of_not_ne (fun hu => k2 a2 hu p0)
    let p2 := fun hu => k106 p1 hu
    let p3 := fun hu => k97 p1 hu
    let p4 := of_not_ne (fun hu => k15 hu p3 a1)
    let p5 := fun hu => k158 p4 hu
    let p6 := of_not_ne (fun hu => k65 p5 a3 hu)
    let p7 := fun hu => k262 hu p6
    let p8 := of_not_ne (fun hu => k56 hu p2 p7)
    let p9 := fun hu => k263 p8 hu
    let p10 := of_not_ne (fun hu => k82 p9 a7 hu)
    let p11 := fun hu => k119 hu p10
    let p12 := of_not_ne (fun hu => k5 hu a6 p11)
    let p13 := fun hu => k114 p12 hu
    let p14 := of_not_ne (fun hu => k62 p13 a8 hu)
    let p15 := fun hu => k245 hu p14
    let p16 := fun hu => k111 p12 hu
    let p17 := fun hu => k365 hu p15 p16
    let p18 := fun hu => k125 hu a0
    let p19 := of_not_ne (fun hu => k8 a5 hu p18)
    let p20 := fun hu => k121 p19 hu
    let p21 := of_not_ne (fun hu => k367 hu p17 p16 p20 a9)
    let p22 := fun hu => k250 hu p21
    let p23 := fun hu => k258 hu p21
    let p24 := of_not_ne (fun hu => k52 hu p23 a4)
    let p25 := fun hu => k203 hu p24
    let p26 := of_not_ne (fun hu => k32 p25 p20 hu)
    let p27 := fun hu => k202 p26 hu
    let p28 := of_not_ne (fun hu => k48 hu p22 p27)
    let p29 := fun hu => k206 hu p28
    let p30 := fun hu => k175 hu p26
    let p31 := of_not_ne (fun hu => k23 p16 hu p30)
    let p32 := fun hu => k177 p31 hu
    k35 p29 p32 p17
  have k369 : c 23 = 2 → c 6 ≠ 2 → c 1 ≠ 0 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k262 a0 hu
    let p1 := of_not_ne (fun hu => k65 hu a3 p0)
    let p2 := fun hu => k158 hu p1
    let p3 := fun hu => k107 hu a0
    let p4 := of_not_ne (fun hu => k2 a2 hu p3)
    let p5 := fun hu => k97 p4 hu
    k15 p2 p5 a1
  have k370 : c 2 = 0 → c 22 = 1 → c 26 ≠ 1 → c 40 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k258 a1 hu
    let p1 := fun hu => k111 a0 hu
    let p2 := fun hu => k204 hu a1
    let p3 := of_not_ne (fun hu => k367 p0 hu p1 p2 a3)
    let p4 := fun hu => k114 a0 hu
    let p5 := of_not_ne (fun hu => k62 p4 a2 hu)
    let p6 := fun hu => k245 hu p5
    k365 p3 p6 p1
  have k371 : c 5 = 2 → c 3 ≠ 0 → c 2 ≠ 1 → c 33 ≠ 0 → c 17 ≠ 0 → c 8 ≠ 2 → c 36 ≠ 1 → c 26 ≠ 1 → c 40 = 2 → c 10 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k142 a0 hu
    let p1 := of_not_ne (fun hu => k41 a4 hu p0)
    let p2 := fun hu => k235 p1 hu
    let p3 := fun hu => k171 hu p1
    let p4 := of_not_ne (fun hu => k19 hu p3 a5)
    let p5 := fun hu => k164 p4 hu
    let p6 := of_not_ne (fun hu => k25 p5 a9 hu)
    let p7 := fun hu => k154 hu p6
    let p8 := fun hu => k99 hu p4
    let p9 := fun hu => k148 a0 hu
    let p10 := of_not_ne (fun hu => k74 a3 hu p9)
    let p11 := fun hu => k278 hu p10
    let p12 := fun hu => k145 a0 hu
    let p13 := fun hu => k368 hu p7 p8 p11 p12 a1 a2 a6 a7 a8
    let p14 := of_not_ne (fun hu => k44 hu p2 p13)
    let p15 := fun hu => k240 p14 hu
    let p16 := of_not_ne (fun hu => k52 p15 hu p12)
    let p17 := fun hu => k370 hu p16 a7 a8
    let p18 := of_not_ne (fun hu => k5 p17 a2 hu)
    let p19 := fun hu => k119 p18 hu
    let p20 := of_not_ne (fun hu => k82 hu a6 p19)
    let p21 := fun hu => k263 hu p20
    let p22 := fun hu => k110 p18 hu
    let p23 := fun hu => k204 hu p16
    let p24 := of_not_ne (fun hu => k340 p22 p13 p15 p23 hu)
    let p25 := fun hu => k127 p24 hu
    let p26 := fun hu => k369 hu p7 p8 p11
    k56 p21 p25 p26
  have k372 : c 1 = 0 → c 18 ≠ 1 → c 36 ≠ 2 → c 5 ≠ 2 → c 17 ≠ 0 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k99 a0 hu
    let p1 := fun hu => k335 hu p0 a2 a3 a5
    let p2 := of_not_ne (fun hu => k41 a4 p1 hu)
    let p3 := fun hu => k102 a0 hu
    let p4 := of_not_ne (fun hu => k44 p3 a1 hu)
    k236 p2 p4
  have k373 : c 2 = 2 → c 5 ≠ 2 → c 3 ≠ 0 → c 2 ≠ 1 → c 16 = 1 → c 38 ≠ 2 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k113 a0 hu
    let p1 := fun hu => k338 hu p0 a3 a2
    let p2 := fun hu => k110 a0 hu
    let p3 := of_not_ne (fun hu => k8 a2 hu p2)
    let p4 := fun hu => k124 p3 hu
    let p5 := fun hu => k229 a4 hu
    let p6 := fun hu => k223 a4 hu
    let p7 := fun hu => k305 hu
    let p8 := fun hu => k186 hu a6
    let p9 := of_not_ne (fun hu => k28 p7 p8 hu)
    let p10 := fun hu => k185 p9 hu
    let p11 := of_not_ne (fun hu => k50 hu p6 p10)
    let p12 := fun hu => k213 hu p11
    let p13 := fun hu => k220 hu a6
    let p14 := of_not_ne (fun hu => k36 p12 p13 hu)
    let p15 := fun hu => k218 p14 hu
    let p16 := of_not_ne (fun hu => k78 hu p5 p15)
    let p17 := fun hu => k237 hu p16
    let p18 := fun hu => k232 a4 hu
    let p19 := fun hu => k119 a0 hu
    let p20 := of_not_ne (fun hu => k82 hu p18 p19)
    let p21 := fun hu => k263 hu p20
    let p22 := fun hu => k127 p3 hu
    let p23 := of_not_ne (fun hu => k56 p21 p22 hu)
    let p24 := fun hu => k372 hu p4 p19 a1 p17 a6
    let p25 := fun hu => k107 hu p23
    let p26 := of_not_ne (fun hu => k2 p24 hu p25)
    let p27 := fun hu => k100 p26 hu
    let p28 := fun hu => k169 hu p14
    let p29 := of_not_ne (fun hu => k19 hu p27 p28)
    let p30 := fun hu => k164 p29 hu
    let p31 := fun hu => k182 hu a6
    let p32 := of_not_ne (fun hu => k25 p30 p31 hu)
    let p33 := fun hu => k154 hu p32
    let p34 := of_not_ne (fun hu => k369 p23 p33 p24 hu)
    let p35 := fun hu => k281 p34 hu
    let p36 := of_not_ne (fun hu => k86 hu p35 a5)
    let p37 := fun hu => k149 hu p36
    let p38 := of_not_ne (fun hu => k13 p37 hu a1)
    let p39 := fun hu => k144 p38 hu
    let p40 := fun hu => k315 hu p17 p39 a1
    let p41 := of_not_ne (fun hu => k44 hu p4 p40)
    let p42 := fun hu => k240 p41 hu
    let p43 := of_not_ne (fun hu => k52 p42 p39 hu)
    let p44 := fun hu => k205 hu p43
    let p45 := of_not_ne (fun hu => k32 hu p1 p44)
    let p46 := fun hu => k200 p45 hu
    let p47 := fun hu => k285 hu p36
    let p48 := fun hu => k259 p43 hu
    let p49 := of_not_ne (fun hu => k70 p47 hu p48)
    let p50 := fun hu => k250 hu p49
    let p51 := of_not_ne (fun hu => k316 a4 p15 p19 p22 p24 p39 hu a1)
    let p52 := fun hu => k208 p51 hu
    k48 p46 p50 p52
  have k374 : c 16 = 1 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k229 a0 hu
    let p1 := fun hu => k223 a0 hu
    let p2 := fun hu => k305 hu
    let p3 := fun hu => k186 hu a2
    let p4 := of_not_ne (fun hu => k28 p2 p3 hu)
    let p5 := fun hu => k185 p4 hu
    let p6 := of_not_ne (fun hu => k50 hu p1 p5)
    let p7 := fun hu => k213 hu p6
    let p8 := fun hu => k220 hu a2
    let p9 := of_not_ne (fun hu => k36 p7 p8 hu)
    let p10 := fun hu => k218 p9 hu
    let p11 := of_not_ne (fun hu => k78 hu p0 p10)
    let p12 := fun hu => k293 hu p11
    let p13 := fun hu => k169 hu p9
    let p14 := fun hu => k350 hu a1 a2 a3
    let p15 := fun hu => k182 hu a2
    let p16 := fun hu => k360 hu p11 p13 p14 a1 p15 a3
    let p17 := fun hu => k364 hu a0 a1 a2 a3
    let p18 := fun hu => k237 hu p11
    let p19 := fun hu => k232 a0 hu
    let p20 := fun hu => k226 a0 hu
    let p21 := fun hu => k371 hu p17 p16 p12 p18 p13 p19 p20 a1 p15
    let p22 := fun hu => k373 hu p21 p17 p16 a0 p14 a2
    let p23 := of_not_ne (fun hu => k5 hu p16 p22)
    let p24 := fun hu => k117 p23 hu
    let p25 := of_not_ne (fun hu => k82 p24 p19 hu)
    let p26 := fun hu => k298 hu p25
    let p27 := of_not_ne (fun hu => k74 p12 hu p26)
    let p28 := fun hu => k147 hu p27
    let p29 := of_not_ne (fun hu => k13 hu p28 p21)
    let p30 := fun hu => k149 p29 hu
    let p31 := of_not_ne (fun hu => k86 p30 hu p14)
    let p32 := fun hu => k286 hu p31
    let p33 := fun hu => k143 p29 hu
    let p34 := fun hu => k370 p23 hu p20 a1
    let p35 := of_not_ne (fun hu => k52 p33 p34 hu)
    let p36 := fun hu => k259 p35 hu
    let p37 := of_not_ne (fun hu => k70 hu p32 p36)
    let p38 := fun hu => k191 hu p37
    let p39 := fun hu => k114 p23 hu
    let p40 := of_not_ne (fun hu => k62 p39 p20 hu)
    let p41 := fun hu => k245 hu p40
    let p42 := fun hu => k111 p23 hu
    let p43 := fun hu => k365 hu p41 p42
    let p44 := of_not_ne (fun hu => k367 p32 p43 p42 hu a1)
    let p45 := fun hu => k201 p44 hu
    let p46 := fun hu => k311 hu
    let p47 := fun hu => k292 hu a1
    let p48 := of_not_ne (fun hu => k73 hu p46 p47)
    let p49 := fun hu => k288 p48 hu
    let p50 := fun hu => k326 hu p45 p36 p49
    let p51 := fun hu => k199 hu a1
    k29 p38 p50 p51
  have k375 : c 34 = 2 → c 17 ≠ 0 → c 8 ≠ 2 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k218 hu a0
    let p1 := of_not_ne (fun hu => k36 hu a3 p0)
    let p2 := fun hu => k167 hu p1
    let p3 := fun hu => k239 hu a0
    let p4 := of_not_ne (fun hu => k41 a1 hu p3)
    let p5 := fun hu => k171 hu p4
    k19 p2 p5 a2
  have k376 : c 22 = 2 → c 31 ≠ 0 → c 20 ≠ 2 → c 13 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k205 hu a0
    let p1 := of_not_ne (fun hu => k32 hu a3 p0)
    let p2 := fun hu => k200 p1 hu
    let p3 := fun hu => k259 a0 hu
    let p4 := of_not_ne (fun hu => k70 a1 hu p3)
    let p5 := fun hu => k250 hu p4
    k48 p2 p5 a2
  have k377 : c 17 ≠ 0 → c 8 ≠ 2 → c 33 ≠ 2 → c 5 ≠ 2 → c 20 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 34 ≠ 0 → c 38 ≠ 2 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k375 hu a0 a1 a9
    let p1 := of_not_ne (fun hu => k78 a7 hu p0)
    let p2 := fun hu => k294 hu p1
    let p3 := of_not_ne (fun hu => k74 hu p2 a2)
    let p4 := fun hu => k146 hu p3
    let p5 := of_not_ne (fun hu => k13 p4 hu a3)
    let p6 := fun hu => k144 p5 hu
    let p7 := fun hu => k150 p5 hu
    let p8 := of_not_ne (fun hu => k86 hu p7 a8)
    let p9 := fun hu => k285 hu p8
    let p10 := fun hu => k376 hu p9 a4 a5
    let p11 := of_not_ne (fun hu => k52 hu p6 p10)
    let p12 := fun hu => k240 hu p11
    let p13 := fun hu => k238 hu p1
    let p14 := of_not_ne (fun hu => k41 a0 p13 hu)
    let p15 := fun hu => k236 p14 hu
    let p16 := of_not_ne (fun hu => k44 p12 hu p15)
    let p17 := fun hu => k124 hu p16
    let p18 := fun hu => k203 hu p11
    let p19 := of_not_ne (fun hu => k32 p18 a5 hu)
    let p20 := fun hu => k122 hu p19
    k8 a6 p17 p20
  have k378 : c 8 ≠ 2 → c 36 = 2 → c 5 ≠ 2 → c 20 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 34 ≠ 0 → c 38 ≠ 2 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k298 hu a1
    let p1 := of_not_ne (fun hu => k377 hu a0 p0 a2 a3 a4 a5 a6 a7 a8)
    let p2 := fun hu => k234 p1 hu
    let p3 := fun hu => k140 hu p1
    let p4 := of_not_ne (fun hu => k13 p3 hu a2)
    let p5 := fun hu => k144 p4 hu
    let p6 := fun hu => k150 p4 hu
    let p7 := of_not_ne (fun hu => k86 hu p6 a7)
    let p8 := fun hu => k285 hu p7
    let p9 := fun hu => k376 hu p8 a3 a4
    let p10 := of_not_ne (fun hu => k52 hu p5 p9)
    let p11 := fun hu => k203 hu p10
    let p12 := of_not_ne (fun hu => k32 p11 a4 hu)
    let p13 := fun hu => k122 hu p12
    let p14 := of_not_ne (fun hu => k8 a5 hu p13)
    let p15 := fun hu => k124 p14 hu
    let p16 := of_not_ne (fun hu => k44 p2 p15 hu)
    let p17 := fun hu => k127 p14 hu
    let p18 := fun hu => k265 hu a1
    let p19 := of_not_ne (fun hu => k56 hu p17 p18)
    let p20 := fun hu => k105 hu p19
    k323 p16 p20 a0 p5 a2
  have k379 : c 22 = 0 → c 24 ≠ 1 → c 6 ≠ 0 → c 1 ≠ 2 → c 23 ≠ 2 → c 5 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k203 hu a0
    let p1 := of_not_ne (fun hu => k32 p0 a6 hu)
    let p2 := fun hu => k122 hu p1
    let p3 := of_not_ne (fun hu => k8 a7 hu p2)
    let p4 := fun hu => k127 p3 hu
    let p5 := of_not_ne (fun hu => k56 hu p4 a4)
    let p6 := fun hu => k105 hu p5
    let p7 := of_not_ne (fun hu => k2 p6 hu a3)
    let p8 := fun hu => k143 hu a0
    let p9 := of_not_ne (fun hu => k13 p8 hu a5)
    let p10 := fun hu => k150 p9 hu
    let p11 := of_not_ne (fun hu => k86 hu p10 a8)
    let p12 := fun hu => k266 hu p11
    let p13 := of_not_ne (fun hu => k60 p12 a1 hu)
    let p14 := fun hu => k157 hu p13
    let p15 := of_not_ne (fun hu => k15 a2 hu p14)
    k97 p7 p15
  have k380 : c 22 = 2 → c 6 ≠ 0 → c 17 ≠ 2 → c 1 ≠ 2 → c 23 ≠ 2 → c 5 ≠ 2 → c 20 ≠ 2 → c 13 ≠ 1 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k376 a0 hu a6 a7)
    let p1 := fun hu => k285 p0 hu
    let p2 := of_not_ne (fun hu => k86 p1 hu a8)
    let p3 := fun hu => k150 hu p2
    let p4 := of_not_ne (fun hu => k13 hu p3 a5)
    let p5 := fun hu => k140 p4 hu
    let p6 := of_not_ne (fun hu => k41 p5 hu a2)
    let p7 := fun hu => k235 p6 hu
    let p8 := fun hu => k242 hu a0
    let p9 := of_not_ne (fun hu => k44 hu p7 p8)
    let p10 := fun hu => k102 hu p9
    let p11 := of_not_ne (fun hu => k2 p10 hu a3)
    let p12 := fun hu => k106 p11 hu
    let p13 := of_not_ne (fun hu => k56 hu p12 a4)
    let p14 := fun hu => k260 p13 hu
    let p15 := fun hu => k281 hu p2
    let p16 := fun hu => k97 p11 hu
    let p17 := of_not_ne (fun hu => k15 a1 p16 hu)
    let p18 := fun hu => k160 p17 hu
    k65 p14 p15 p18
  have k381 : c 1 = 1 → c 28 ≠ 1 → c 6 ≠ 0 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k106 a0 hu
    let p1 := of_not_ne (fun hu => k56 hu p0 a3)
    let p2 := fun hu => k260 p1 hu
    let p3 := fun hu => k97 a0 hu
    let p4 := of_not_ne (fun hu => k15 a2 p3 hu)
    let p5 := fun hu => k160 p4 hu
    k65 p2 a1 p5
  have k382 : c 36 = 2 → c 5 ≠ 2 → c 20 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 34 ≠ 0 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k182 hu a7
    let p1 := fun hu => k220 hu a7
    let p2 := of_not_ne (fun hu => k378 hu a0 a1 a2 a3 a4 a5 a6 p1)
    let p3 := fun hu => k166 p2 hu
    let p4 := of_not_ne (fun hu => k25 hu p0 p3)
    let p5 := fun hu => k152 hu p4
    let p6 := fun hu => k325 hu p5 p0 a8
    let p7 := fun hu => k101 hu p2
    let p8 := fun hu => k265 hu a0
    let p9 := fun hu => k379 hu p6 p5 p7 p8 a1 a3 a4 a6
    let p10 := fun hu => k172 p2 hu
    let p11 := fun hu => k380 hu p5 p10 p7 p8 a1 a2 a3 a6
    let p12 := of_not_ne (fun hu => k52 p9 hu p11)
    let p13 := fun hu => k241 hu p12
    let p14 := fun hu => k333 hu p13 p9 a1
    let p15 := of_not_ne (fun hu => k41 p14 hu p10)
    let p16 := of_not_ne (fun hu => k332 p15 hu a5 a1)
    let p17 := fun hu => k278 hu p16
    let p18 := fun hu => k381 hu p17 p5 p8
    let p19 := of_not_ne (fun hu => k2 hu p18 p7)
    let p20 := fun hu => k105 p19 hu
    let p21 := of_not_ne (fun hu => k56 p20 hu p8)
    let p22 := fun hu => k127 hu p21
    let p23 := fun hu => k102 p19 hu
    let p24 := of_not_ne (fun hu => k44 p23 p13 hu)
    let p25 := fun hu => k125 hu p24
    k8 a4 p22 p25
  have k383 : c 1 = 0 → c 23 ≠ 1 → c 36 ≠ 2 → c 5 ≠ 2 → c 3 ≠ 0 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k96 a0 hu
    let p1 := fun hu => k105 a0 hu
    let p2 := of_not_ne (fun hu => k56 p1 a1 hu)
    let p3 := fun hu => k128 hu p2
    let p4 := of_not_ne (fun hu => k8 a4 hu p3)
    let p5 := fun hu => k124 p4 hu
    let p6 := of_not_ne (fun hu => k372 a0 p5 a2 a3 hu a6)
    let p7 := fun hu => k140 hu p6
    let p8 := of_not_ne (fun hu => k13 p7 hu a3)
    let p9 := fun hu => k150 p8 hu
    let p10 := of_not_ne (fun hu => k86 hu p9 a5)
    let p11 := fun hu => k280 hu p10
    let p12 := fun hu => k262 p2 hu
    let p13 := of_not_ne (fun hu => k65 p11 hu p12)
    let p14 := fun hu => k159 hu p13
    let p15 := fun hu => k266 hu p10
    let p16 := fun hu => k182 hu a6
    let p17 := fun hu => k325 hu p0 p16 a7
    let p18 := of_not_ne (fun hu => k60 p15 p17 hu)
    let p19 := fun hu => k157 hu p18
    k15 p0 p14 p19
  have k384 : c 6 ≠ 0 → c 1 = 1 → c 36 ≠ 2 → c 5 ≠ 2 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k182 hu a5
    let p1 := fun hu => k325 hu a0 p0 a6
    let p2 := fun hu => k97 a1 hu
    let p3 := of_not_ne (fun hu => k15 a0 p2 hu)
    let p4 := fun hu => k157 p3 hu
    let p5 := of_not_ne (fun hu => k60 hu p1 p4)
    let p6 := fun hu => k266 p5 hu
    let p7 := of_not_ne (fun hu => k334 a1 a0 hu a2 a3 a5)
    let p8 := fun hu => k143 hu p7
    let p9 := of_not_ne (fun hu => k13 p8 hu a3)
    let p10 := fun hu => k150 p9 hu
    k86 p6 p10 a4
  have k385 : c 23 = 2 → c 1 ≠ 0 → c 17 ≠ 1 → c 36 ≠ 2 → c 5 ≠ 2 → c 20 ≠ 2 → c 13 ≠ 1 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k107 hu a0
    let p1 := of_not_ne (fun hu => k2 a1 hu p0)
    let p2 := fun hu => k103 p1 hu
    let p3 := fun hu => k100 p1 hu
    let p4 := of_not_ne (fun hu => k384 hu p1 a3 a4 a7 a8 a9)
    let p5 := fun hu => k152 p4 hu
    let p6 := fun hu => k182 hu a8
    let p7 := of_not_ne (fun hu => k25 p5 p6 hu)
    let p8 := fun hu => k166 hu p7
    let p9 := of_not_ne (fun hu => k19 hu p3 p8)
    let p10 := fun hu => k170 p9 hu
    let p11 := of_not_ne (fun hu => k41 p10 a2 hu)
    let p12 := fun hu => k236 p11 hu
    let p13 := of_not_ne (fun hu => k44 hu p2 p12)
    let p14 := fun hu => k16 p4 hu
    let p15 := of_not_ne (fun hu => k369 a0 p14 a1 hu)
    let p16 := fun hu => k281 p15 hu
    let p17 := of_not_ne (fun hu => k86 hu p16 a7)
    let p18 := fun hu => k149 hu p17
    let p19 := of_not_ne (fun hu => k13 p18 hu a4)
    let p20 := fun hu => k144 p19 hu
    let p21 := fun hu => k285 hu p17
    let p22 := fun hu => k376 hu p21 a5 a6
    let p23 := of_not_ne (fun hu => k52 hu p20 p22)
    k240 p13 p23
  have k386 : c 5 = 1 → c 8 ≠ 2 → c 1 ≠ 0 → c 5 ≠ 2 → c 20 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k144 a0 hu
    let p1 := fun hu => k150 a0 hu
    let p2 := of_not_ne (fun hu => k86 hu p1 a7)
    let p3 := fun hu => k285 hu p2
    let p4 := fun hu => k376 hu p3 a4 a5
    let p5 := of_not_ne (fun hu => k52 hu p0 p4)
    let p6 := fun hu => k240 hu p5
    let p7 := fun hu => k323 hu a2 a1 p0 a3
    let p8 := of_not_ne (fun hu => k44 p6 hu p7)
    let p9 := fun hu => k124 hu p8
    let p10 := fun hu => k203 hu p5
    let p11 := of_not_ne (fun hu => k32 p10 a5 hu)
    let p12 := fun hu => k122 hu p11
    k8 a6 p9 p12
  have k387 : c 8 ≠ 2 → c 28 ≠ 0 → c 1 ≠ 0 → c 5 ≠ 2 → c 20 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 34 ≠ 0 → c 38 ≠ 2 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k386 hu a0 a2 a3 a4 a5 a6 a8
    let p1 := of_not_ne (fun hu => k13 hu p0 a3)
    let p2 := fun hu => k149 p1 hu
    let p3 := of_not_ne (fun hu => k86 p2 hu a8)
    let p4 := fun hu => k281 hu p3
    let p5 := fun hu => k140 p1 hu
    let p6 := of_not_ne (fun hu => k377 p5 a0 hu a3 a4 a5 a6 a7 a8 a9)
    let p7 := fun hu => k279 hu p6
    k65 a1 p4 p7
  have k388 : c 5 ≠ 2 → c 2 = 0 → c 16 = 0 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k117 a1 hu
    let p1 := fun hu => k309 hu
    let p2 := fun hu => k310 hu
    let p3 := fun hu => k306 hu
    let p4 := fun hu => k222 a2 hu
    let p5 := fun hu => k305 hu
    let p6 := fun hu => k186 hu a4
    let p7 := of_not_ne (fun hu => k28 p5 p6 hu)
    let p8 := fun hu => k185 p7 hu
    let p9 := of_not_ne (fun hu => k50 p4 hu p8)
    let p10 := fun hu => k255 p9 hu
    let p11 := of_not_ne (fun hu => k64 p3 p10 hu)
    let p12 := fun hu => k276 p11 hu
    let p13 := of_not_ne (fun hu => k69 hu p2 p12)
    let p14 := fun hu => k248 hu p13
    let p15 := of_not_ne (fun hu => k349 a2 hu p8)
    let p16 := fun hu => k244 hu p15
    let p17 := of_not_ne (fun hu => k47 p14 p16 hu)
    let p18 := fun hu => k247 p17 hu
    let p19 := of_not_ne (fun hu => k68 hu p1 p18)
    let p20 := fun hu => k209 hu p19
    let p21 := fun hu => k111 a1 hu
    let p22 := fun hu => k180 hu p17
    let p23 := of_not_ne (fun hu => k23 p21 hu p22)
    let p24 := fun hu => k177 p23 hu
    let p25 := of_not_ne (fun hu => k35 p20 p24 hu)
    let p26 := fun hu => k208 p25 hu
    let p27 := fun hu => k6 a1 hu
    let p28 := fun hu => k108 a1 hu
    let p29 := fun hu => k338 hu p22 p27 p28
    let p30 := fun hu => k228 a2 hu
    let p31 := fun hu => k382 hu a0 p26 p29 p28 p30 a3 a4 a5
    let p32 := of_not_ne (fun hu => k82 p0 hu p31)
    let p33 := fun hu => k297 hu p32
    let p34 := fun hu => k332 hu p33 p30 a0
    let p35 := fun hu => k264 hu p32
    let p36 := fun hu => k383 hu p35 p31 a0 p28 a3 a4 a5
    let p37 := fun hu => k385 hu p36 p34 p31 a0 p26 p29 a3 a4 a5
    let p38 := of_not_ne (fun hu => k56 hu p35 p37)
    let p39 := fun hu => k260 p38 hu
    let p40 := fun hu => k220 hu a4
    let p41 := of_not_ne (fun hu => k387 hu p39 p36 a0 p26 p29 p28 p30 a3 p40)
    let p42 := fun hu => k172 p41 hu
    let p43 := of_not_ne (fun hu => k41 hu p34 p42)
    let p44 := fun hu => k101 hu p41
    let p45 := of_not_ne (fun hu => k2 p36 hu p44)
    let p46 := fun hu => k103 p45 hu
    let p47 := of_not_ne (fun hu => k333 p43 p46 hu a0)
    let p48 := fun hu => k182 hu a4
    let p49 := fun hu => k166 p41 hu
    let p50 := of_not_ne (fun hu => k25 hu p48 p49)
    let p51 := fun hu => k152 hu p50
    let p52 := fun hu => k325 hu p51 p48 a5
    k379 p47 p52 p51 p44 p37 a0 p29 p28 a3
  have k389 : c 8 = 2 → c 1 ≠ 0 → c 28 ≠ 0 → c 38 ≠ 2 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k166 a0 hu
    let p1 := of_not_ne (fun hu => k25 hu a4 p0)
    let p2 := fun hu => k152 hu p1
    let p3 := fun hu => k325 hu p2 a4 a5
    let p4 := fun hu => k101 hu a0
    let p5 := of_not_ne (fun hu => k2 a1 hu p4)
    let p6 := fun hu => k97 p5 hu
    let p7 := of_not_ne (fun hu => k15 p2 p6 hu)
    let p8 := fun hu => k157 p7 hu
    let p9 := of_not_ne (fun hu => k60 hu p3 p8)
    let p10 := fun hu => k266 p9 hu
    let p11 := fun hu => k160 p7 hu
    let p12 := of_not_ne (fun hu => k65 a2 hu p11)
    let p13 := fun hu => k281 p12 hu
    k86 p10 p13 a3
  have k390 : c 18 = 1 → c 22 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k241 a0 hu
    let p1 := of_not_ne (fun hu => k52 hu p0 a1)
    let p2 := fun hu => k203 hu p1
    let p3 := fun hu => k124 hu a0
    let p4 := of_not_ne (fun hu => k8 a3 p3 hu)
    let p5 := fun hu => k122 p4 hu
    k32 p2 a2 p5
  have k391 : c 17 ≠ 0 → c 8 ≠ 2 → c 17 ≠ 2 → c 34 ≠ 0 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k41 a0 hu a2)
    let p1 := fun hu => k238 p0 hu
    let p2 := fun hu => k375 hu a0 a1 a4
    k78 a3 p1 p2
  have k392 : c 1 ≠ 0 → c 28 ≠ 0 → c 18 ≠ 1 → c 17 ≠ 2 → c 34 ≠ 0 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k182 hu a6
    let p1 := fun hu => k389 hu a0 a1 a5 p0 a7
    let p2 := fun hu => k220 hu a6
    let p3 := of_not_ne (fun hu => k391 hu p1 a3 a4 p2)
    let p4 := fun hu => k170 hu p3
    let p5 := of_not_ne (fun hu => k19 p4 hu p1)
    let p6 := fun hu => k100 hu p5
    let p7 := fun hu => k234 p3 hu
    let p8 := of_not_ne (fun hu => k44 p7 a2 hu)
    let p9 := fun hu => k104 hu p8
    k2 a0 p6 p9
  have k393 : c 36 = 1 → c 18 ≠ 1 → c 33 ≠ 2 → c 17 ≠ 2 → c 34 ≠ 0 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k297 hu a0
    let p1 := of_not_ne (fun hu => k74 hu p0 a2)
    let p2 := fun hu => k277 hu p1
    let p3 := of_not_ne (fun hu => k392 hu p2 a1 a3 a4 a5 a6 a7)
    let p4 := fun hu => k105 p3 hu
    let p5 := fun hu => k264 hu a0
    let p6 := of_not_ne (fun hu => k56 p4 p5 hu)
    let p7 := fun hu => k262 p6 hu
    let p8 := of_not_ne (fun hu => k65 p2 hu p7)
    let p9 := fun hu => k281 p8 hu
    let p10 := of_not_ne (fun hu => k86 hu p9 a5)
    let p11 := fun hu => k266 hu p10
    let p12 := fun hu => k96 p3 hu
    let p13 := fun hu => k182 hu a6
    let p14 := fun hu => k325 hu p12 p13 a7
    let p15 := fun hu => k159 hu p8
    let p16 := of_not_ne (fun hu => k15 p12 p15 hu)
    let p17 := fun hu => k157 p16 hu
    k60 p11 p14 p17
  have k394 : c 1 = 0 → c 23 ≠ 2 → c 18 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k105 a0 hu
    let p1 := of_not_ne (fun hu => k56 p0 hu a1)
    let p2 := fun hu => k127 hu p1
    let p3 := fun hu => k102 a0 hu
    let p4 := of_not_ne (fun hu => k44 p3 a2 hu)
    let p5 := fun hu => k125 hu p4
    k8 a3 p2 p5
  have k395 : c 2 = 0 → c 16 = 0 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k117 a0 hu
    let p1 := of_not_ne (fun hu => k388 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => k145 p1 hu
    let p3 := fun hu => k310 hu
    let p4 := fun hu => k306 hu
    let p5 := fun hu => k222 a1 hu
    let p6 := fun hu => k305 hu
    let p7 := fun hu => k186 hu a3
    let p8 := of_not_ne (fun hu => k28 p6 p7 hu)
    let p9 := fun hu => k185 p8 hu
    let p10 := of_not_ne (fun hu => k50 p5 hu p9)
    let p11 := fun hu => k255 p10 hu
    let p12 := of_not_ne (fun hu => k64 p4 p11 hu)
    let p13 := fun hu => k276 p12 hu
    let p14 := of_not_ne (fun hu => k69 hu p3 p13)
    let p15 := fun hu => k248 hu p14
    let p16 := of_not_ne (fun hu => k349 a1 hu p9)
    let p17 := fun hu => k244 hu p16
    let p18 := of_not_ne (fun hu => k47 p15 p17 hu)
    let p19 := fun hu => k180 hu p18
    let p20 := fun hu => k6 a0 hu
    let p21 := fun hu => k108 a0 hu
    let p22 := fun hu => k338 hu p19 p20 p21
    let p23 := fun hu => k390 hu p2 p22 p21
    let p24 := fun hu => k148 p1 hu
    let p25 := fun hu => k142 p1 hu
    let p26 := fun hu => k228 a1 hu
    let p27 := fun hu => k393 hu p23 p24 p25 p26 a2 a3 a4
    let p28 := of_not_ne (fun hu => k82 p0 p27 hu)
    let p29 := fun hu => k265 hu p28
    let p30 := fun hu => k394 hu p29 p23 p21
    let p31 := of_not_ne (fun hu => k392 p30 hu p23 p25 p26 a2 a3 a4)
    let p32 := fun hu => k66 p31 hu
    let p33 := fun hu => k158 hu p31
    let p34 := fun hu => k381 hu p32 p33 p29
    let p35 := of_not_ne (fun hu => k2 p30 p34 hu)
    let p36 := fun hu => k101 p35 hu
    let p37 := fun hu => k220 hu a3
    let p38 := of_not_ne (fun hu => k391 hu p36 p25 p26 p37)
    let p39 := fun hu => k104 p35 hu
    let p40 := of_not_ne (fun hu => k44 hu p23 p39)
    k234 p38 p40
  have k396 : c 20 = 2 → c 3 ≠ 0 → c 23 ≠ 1 → c 36 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k202 hu a0
    let p1 := fun hu => k208 hu a0
    k320 a1 p0 a4 a3 a2 p1
  have k397 : c 5 ≠ 2 → c 3 ≠ 0 → c 1 ≠ 0 → c 16 = 0 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k395 hu a3 a4 a5 a6
    let p1 := fun hu => k305 hu
    let p2 := fun hu => k186 hu a5
    let p3 := of_not_ne (fun hu => k28 p1 p2 hu)
    let p4 := fun hu => k185 p3 hu
    let p5 := of_not_ne (fun hu => k349 a3 hu p4)
    let p6 := fun hu => k115 hu p5
    let p7 := of_not_ne (fun hu => k5 p0 p6 hu)
    let p8 := fun hu => k110 p7 hu
    let p9 := of_not_ne (fun hu => k8 a1 hu p8)
    let p10 := fun hu => k127 p9 hu
    let p11 := fun hu => k231 a3 hu
    let p12 := fun hu => k119 p7 hu
    let p13 := of_not_ne (fun hu => k82 p11 hu p12)
    let p14 := fun hu => k297 hu p13
    let p15 := fun hu => k228 a3 hu
    let p16 := fun hu => k332 hu p14 p15 a0
    let p17 := fun hu => k63 p5 hu
    let p18 := fun hu => k396 hu a1 p10 p12 p17
    let p19 := fun hu => k113 p7 hu
    let p20 := fun hu => k338 hu p19 p6 a1
    let p21 := fun hu => k385 hu a2 p16 p12 a0 p18 p20 a4 a5 a6
    let p22 := of_not_ne (fun hu => k56 hu p10 p21)
    let p23 := fun hu => k260 p22 hu
    let p24 := fun hu => k220 hu a5
    let p25 := of_not_ne (fun hu => k387 hu p23 a2 a0 p18 p20 a1 p15 a4 p24)
    let p26 := fun hu => k182 hu a5
    k389 p25 a2 p23 a4 p26 a6
  have k398 : c 3 ≠ 0 → c 1 ≠ 0 → c 16 = 0 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k231 a2 hu
    let p1 := of_not_ne (fun hu => k397 hu a0 a1 a2 a3 a4 a5)
    let p2 := fun hu => k145 p1 hu
    let p3 := fun hu => k395 hu a2 a3 a4 a5
    let p4 := fun hu => k305 hu
    let p5 := fun hu => k186 hu a4
    let p6 := of_not_ne (fun hu => k28 p4 p5 hu)
    let p7 := fun hu => k185 p6 hu
    let p8 := of_not_ne (fun hu => k349 a2 hu p7)
    let p9 := fun hu => k115 hu p8
    let p10 := of_not_ne (fun hu => k5 p3 p9 hu)
    let p11 := fun hu => k113 p10 hu
    let p12 := fun hu => k338 hu p11 p9 a0
    let p13 := fun hu => k390 hu p2 p12 a0
    let p14 := fun hu => k148 p1 hu
    let p15 := fun hu => k142 p1 hu
    let p16 := fun hu => k228 a2 hu
    let p17 := fun hu => k393 hu p13 p14 p15 p16 a3 a4 a5
    let p18 := fun hu => k119 p10 hu
    k82 p0 p17 p18
  have k399 : c 1 ≠ 0 → c 16 = 0 → c 38 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k398 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k231 a1 hu
    let p2 := fun hu => k395 hu a1 a2 a3 a4
    let p3 := fun hu => k305 hu
    let p4 := fun hu => k186 hu a3
    let p5 := of_not_ne (fun hu => k28 p3 p4 hu)
    let p6 := fun hu => k185 p5 hu
    let p7 := of_not_ne (fun hu => k349 a1 hu p6)
    let p8 := fun hu => k115 hu p7
    let p9 := of_not_ne (fun hu => k5 p2 p8 hu)
    let p10 := fun hu => k119 p9 hu
    let p11 := of_not_ne (fun hu => k82 p1 hu p10)
    let p12 := fun hu => k264 hu p11
    let p13 := of_not_ne (fun hu => k321 p0 hu p12 a0)
    let p14 := fun hu => k46 hu p13
    let p15 := fun hu => k236 hu p13
    let p16 := fun hu => k228 a1 hu
    let p17 := of_not_ne (fun hu => k392 a0 hu p14 p15 p16 a2 a3 a4)
    let p18 := fun hu => k158 hu p17
    let p19 := fun hu => k104 hu p13
    let p20 := of_not_ne (fun hu => k2 a0 hu p19)
    let p21 := of_not_ne (fun hu => k393 p11 p14 hu p15 p16 a2 a3 a4)
    let p22 := fun hu => k148 hu p21
    k384 p18 p20 p10 p22 a2 a3 a4
  have k400 : c 38 = 0 → c 28 ≠ 2 → c 24 ≠ 1 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k280 hu a0
    let p1 := of_not_ne (fun hu => k65 p0 hu a1)
    let p2 := fun hu => k159 hu p1
    let p3 := fun hu => k266 hu a0
    let p4 := of_not_ne (fun hu => k60 p3 a2 hu)
    let p5 := fun hu => k157 hu p4
    k15 a3 p2 p5
  have k401 : c 5 ≠ 2 → c 3 = 0 → c 38 = 1 → c 1 = 0 → c 36 ≠ 2 → c 40 = 2 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k362 hu a2 a0 a1 a5)
    let p1 := fun hu => k46 hu p0
    let p2 := fun hu => k150 hu a2
    let p3 := of_not_ne (fun hu => k13 hu p2 a0)
    let p4 := fun hu => k140 p3 hu
    k372 a3 p1 a4 a0 p4 a6
  have k402 : c 16 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k350 hu a1 a2 a3
    let p1 := of_not_ne (fun hu => k399 hu a0 p0 a2 a3)
    let p2 := fun hu => k105 p1 hu
    let p3 := fun hu => k231 a0 hu
    let p4 := fun hu => k395 hu a0 p0 a2 a3
    let p5 := fun hu => k305 hu
    let p6 := fun hu => k186 hu a2
    let p7 := of_not_ne (fun hu => k28 p5 p6 hu)
    let p8 := fun hu => k185 p7 hu
    let p9 := of_not_ne (fun hu => k349 a0 hu p8)
    let p10 := fun hu => k115 hu p9
    let p11 := of_not_ne (fun hu => k5 p4 p10 hu)
    let p12 := fun hu => k119 p11 hu
    let p13 := of_not_ne (fun hu => k82 p3 hu p12)
    let p14 := fun hu => k264 hu p13
    let p15 := of_not_ne (fun hu => k56 p2 p14 hu)
    let p16 := fun hu => k262 p15 hu
    let p17 := fun hu => k96 p1 hu
    let p18 := fun hu => k182 hu a2
    let p19 := fun hu => k325 hu p17 p18 a3
    let p20 := fun hu => k400 hu p16 p19 p17
    let p21 := of_not_ne (fun hu => k86 p20 hu p0)
    let p22 := fun hu => k281 hu p21
    let p23 := of_not_ne (fun hu => k65 hu p22 p16)
    let p24 := fun hu => k277 p23 hu
    let p25 := fun hu => k297 hu p13
    let p26 := of_not_ne (fun hu => k74 p24 p25 hu)
    let p27 := fun hu => k148 hu p26
    let p28 := of_not_ne (fun hu => k383 p1 p14 p12 p27 hu p0 a2 a3)
    k401 p27 p28 p21 p1 p12 a1 a2
  have k403 : c 34 = 0 → c 17 ≠ 2 → c 8 ≠ 0 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k237 hu a0
    let p1 := of_not_ne (fun hu => k41 p0 hu a1)
    let p2 := fun hu => k171 hu p1
    let p3 := fun hu => k216 hu a0
    let p4 := of_not_ne (fun hu => k36 p3 a3 hu)
    let p5 := fun hu => k169 hu p4
    k19 a2 p2 p5
  have k404 : c 33 = 0 → c 28 ≠ 1 → c 23 ≠ 0 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k296 a0 hu
    let p1 := of_not_ne (fun hu => k82 p0 hu a3)
    let p2 := fun hu => k264 hu p1
    let p3 := fun hu => k277 hu a0
    let p4 := of_not_ne (fun hu => k65 p3 a1 hu)
    let p5 := fun hu => k262 hu p4
    k56 a2 p2 p5
  have k405 : c 28 = 2 → c 33 ≠ 0 → c 1 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k105 a2 hu
    let p1 := fun hu => k262 hu a0
    let p2 := of_not_ne (fun hu => k56 p0 hu p1)
    let p3 := fun hu => k264 p2 hu
    let p4 := fun hu => k402 hu a3 a4 a5
    let p5 := fun hu => k374 hu a3 a4 a5
    let p6 := of_not_ne (fun hu => k38 p4 p5 hu)
    let p7 := fun hu => k233 p6 hu
    let p8 := of_not_ne (fun hu => k82 hu p3 p7)
    let p9 := fun hu => k117 hu p8
    let p10 := fun hu => k279 a0 hu
    let p11 := of_not_ne (fun hu => k74 a1 hu p10)
    let p12 := fun hu => k294 p11 hu
    let p13 := fun hu => k230 p6 hu
    let p14 := of_not_ne (fun hu => k78 hu p12 p13)
    let p15 := fun hu => k99 a2 hu
    let p16 := fun hu => k220 hu a4
    let p17 := of_not_ne (fun hu => k403 p14 hu p15 p16)
    let p18 := fun hu => k236 p17 hu
    let p19 := fun hu => k282 a0 hu
    let p20 := fun hu => k182 hu a4
    let p21 := fun hu => k359 p18 hu p14 p19 a3 p20 a5
    let p22 := of_not_ne (fun hu => k5 p9 p21 hu)
    let p23 := fun hu => k142 hu p17
    let p24 := fun hu => k363 p23 p7 hu p14 a3 a4 a5
    let p25 := fun hu => k127 hu p2
    let p26 := of_not_ne (fun hu => k8 p24 p25 hu)
    k110 p22 p26
  have k406 : c 34 = 0 → c 23 = 1 → c 8 ≠ 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k264 a1 hu
    let p1 := fun hu => k228 hu a0
    let p2 := fun hu => k374 hu a3 a4 a5
    let p3 := of_not_ne (fun hu => k38 p1 p2 hu)
    let p4 := fun hu => k233 p3 hu
    let p5 := of_not_ne (fun hu => k82 hu p0 p4)
    let p6 := fun hu => k117 hu p5
    let p7 := fun hu => k220 hu a4
    let p8 := of_not_ne (fun hu => k403 a0 hu a2 p7)
    let p9 := fun hu => k236 p8 hu
    let p10 := fun hu => k350 hu a3 a4 a5
    let p11 := fun hu => k182 hu a4
    let p12 := fun hu => k359 p9 hu a0 p10 a3 p11 a5
    let p13 := fun hu => k142 hu p8
    let p14 := fun hu => k363 p13 p4 hu a0 a3 a4 a5
    let p15 := fun hu => k127 hu a1
    let p16 := of_not_ne (fun hu => k8 p14 p15 hu)
    let p17 := fun hu => k110 hu p16
    k5 p6 p12 p17
  have k407 : c 23 = 1 → c 38 = 1 → c 1 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k264 a0 hu
    let p1 := fun hu => k402 hu a3 a4 a5
    let p2 := fun hu => k374 hu a3 a4 a5
    let p3 := of_not_ne (fun hu => k38 p1 p2 hu)
    let p4 := fun hu => k233 p3 hu
    let p5 := of_not_ne (fun hu => k82 hu p0 p4)
    let p6 := fun hu => k117 hu p5
    let p7 := fun hu => k261 a0 hu
    let p8 := fun hu => k57 hu a0
    let p9 := fun hu => k404 hu p7 p8 p4
    let p10 := fun hu => k99 a2 hu
    let p11 := fun hu => k406 hu a0 p10 a3 a4 a5
    let p12 := fun hu => k230 p3 hu
    let p13 := of_not_ne (fun hu => k78 p11 hu p12)
    let p14 := fun hu => k294 hu p13
    let p15 := of_not_ne (fun hu => k74 p9 p14 hu)
    let p16 := fun hu => k148 hu p15
    let p17 := fun hu => k401 p16 hu a1 a2 p4 a3 a4
    let p18 := fun hu => k88 a1 hu
    let p19 := fun hu => k357 p17 p16 hu p9 p18 a3
    let p20 := fun hu => k127 hu a0
    let p21 := of_not_ne (fun hu => k8 p17 p20 hu)
    let p22 := fun hu => k110 hu p21
    k5 p6 p19 p22
  have k408 : c 5 ≠ 2 → c 38 = 1 → c 1 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k407 hu a1 a2 a3 a4 a5
    let p1 := fun hu => k402 hu a3 a4 a5
    let p2 := fun hu => k374 hu a3 a4 a5
    let p3 := of_not_ne (fun hu => k38 p1 p2 hu)
    let p4 := fun hu => k233 p3 hu
    let p5 := fun hu => k88 a1 hu
    let p6 := of_not_ne (fun hu => k383 a2 p0 p4 a0 hu p5 a4 a5)
    k401 a0 p6 a1 a2 p4 a3 a4
  have k409 : c 38 = 1 → c 1 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k281 hu a0
    let p1 := fun hu => k105 a1 hu
    let p2 := fun hu => k402 hu a2 a3 a4
    let p3 := fun hu => k374 hu a2 a3 a4
    let p4 := of_not_ne (fun hu => k38 p2 p3 hu)
    let p5 := fun hu => k233 p4 hu
    let p6 := fun hu => k404 hu p0 p1 p5
    let p7 := of_not_ne (fun hu => k408 hu a0 a1 a2 a3 a4)
    let p8 := fun hu => k148 p7 hu
    let p9 := of_not_ne (fun hu => k74 p6 hu p8)
    let p10 := fun hu => k142 p7 hu
    let p11 := fun hu => k99 a1 hu
    let p12 := fun hu => k220 hu a3
    let p13 := fun hu => k403 hu p10 p11 p12
    let p14 := fun hu => k230 p4 hu
    let p15 := of_not_ne (fun hu => k78 p13 hu p14)
    k294 p9 p15
  have k410 : c 1 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k409 hu a0 a1 a2 a3
    let p1 := fun hu => k350 hu a1 a2 a3
    let p2 := of_not_ne (fun hu => k86 hu p0 p1)
    let p3 := fun hu => k96 a0 hu
    let p4 := fun hu => k182 hu a2
    let p5 := fun hu => k325 hu p3 p4 a3
    let p6 := of_not_ne (fun hu => k400 p2 hu p5 p3)
    let p7 := of_not_ne (fun hu => k405 p6 hu a0 a1 a2 a3)
    let p8 := fun hu => k67 hu p6
    let p9 := fun hu => k105 a0 hu
    let p10 := fun hu => k402 hu a1 a2 a3
    let p11 := fun hu => k374 hu a1 a2 a3
    let p12 := of_not_ne (fun hu => k38 p10 p11 hu)
    let p13 := fun hu => k233 p12 hu
    k404 p7 p8 p9 p13
  have k411 : c 33 = 0 → c 23 ≠ 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k410 hu a2 a3 a4
    let p1 := fun hu => k277 hu a0
    let p2 := fun hu => k402 hu a2 a3 a4
    let p3 := fun hu => k374 hu a2 a3 a4
    let p4 := of_not_ne (fun hu => k38 p2 p3 hu)
    let p5 := fun hu => k233 p4 hu
    let p6 := of_not_ne (fun hu => k404 a0 hu a1 p5)
    let p7 := fun hu => k261 hu p6
    let p8 := of_not_ne (fun hu => k56 a1 p7 hu)
    let p9 := fun hu => k107 hu p8
    let p10 := of_not_ne (fun hu => k2 p0 hu p9)
    let p11 := fun hu => k103 p10 hu
    let p12 := fun hu => k293 a0 hu
    let p13 := fun hu => k350 hu a2 a3 a4
    let p14 := of_not_ne (fun hu => k392 p0 p1 p11 hu p12 p13 a3 a4)
    let p15 := fun hu => k43 hu p14
    let p16 := fun hu => k182 hu a3
    let p17 := fun hu => k389 hu p0 p1 p13 p16 a4
    let p18 := fun hu => k76 a0 hu
    let p19 := fun hu => k142 hu p14
    let p20 := fun hu => k236 p14 hu
    let p21 := fun hu => k321 hu p20 p7 p0
    let p22 := fun hu => k227 p4 hu
    let p23 := fun hu => k396 hu p21 p7 p5 p22
    let p24 := fun hu => k128 hu p8
    let p25 := of_not_ne (fun hu => k8 p21 hu p24)
    let p26 := fun hu => k121 p25 hu
    let p27 := fun hu => k220 hu a3
    k377 p15 p17 p18 p19 p23 p26 p21 p12 p13 p27
  have k412 : c 28 = 1 → c 23 ≠ 0 → c 38 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k410 hu a3 a4 a5
    let p1 := fun hu => k261 hu a0
    let p2 := of_not_ne (fun hu => k56 a1 p1 hu)
    let p3 := fun hu => k107 hu p2
    let p4 := of_not_ne (fun hu => k2 p0 hu p3)
    let p5 := fun hu => k103 p4 hu
    let p6 := fun hu => k66 hu a0
    let p7 := fun hu => k87 a2 hu
    let p8 := fun hu => k182 hu a4
    let p9 := fun hu => k389 hu p0 p6 p7 p8 a5
    let p10 := fun hu => k149 hu a2
    let p11 := fun hu => k411 hu a1 a3 a4 a5
    let p12 := fun hu => k278 a0 hu
    let p13 := of_not_ne (fun hu => k74 p11 p12 hu)
    let p14 := fun hu => k148 hu p13
    let p15 := of_not_ne (fun hu => k13 p10 hu p14)
    let p16 := fun hu => k144 p15 hu
    let p17 := fun hu => k323 hu p0 p9 p16 p14
    let p18 := of_not_ne (fun hu => k44 hu p5 p17)
    let p19 := fun hu => k240 p18 hu
    let p20 := of_not_ne (fun hu => k52 p19 p16 hu)
    let p21 := fun hu => k285 hu a2
    let p22 := fun hu => k123 hu p18
    let p23 := fun hu => k402 hu a3 a4 a5
    let p24 := fun hu => k374 hu a3 a4 a5
    let p25 := of_not_ne (fun hu => k38 p23 p24 hu)
    let p26 := fun hu => k233 p25 hu
    let p27 := fun hu => k227 p25 hu
    let p28 := fun hu => k396 hu p22 p1 p26 p27
    let p29 := fun hu => k128 hu p2
    let p30 := of_not_ne (fun hu => k8 p22 hu p29)
    let p31 := fun hu => k121 p30 hu
    k376 p20 p21 p28 p31
  have k413 : c 23 ≠ 0 → c 38 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k280 hu a1
    let p1 := fun hu => k412 hu a0 a1 a2 a3 a4
    let p2 := of_not_ne (fun hu => k65 p0 p1 hu)
    let p3 := fun hu => k262 hu p2
    let p4 := of_not_ne (fun hu => k56 a0 hu p3)
    let p5 := fun hu => k127 hu p4
    let p6 := fun hu => k264 p4 hu
    let p7 := fun hu => k402 hu a2 a3 a4
    let p8 := fun hu => k374 hu a2 a3 a4
    let p9 := of_not_ne (fun hu => k38 p7 p8 hu)
    let p10 := fun hu => k233 p9 hu
    let p11 := of_not_ne (fun hu => k82 hu p6 p10)
    let p12 := fun hu => k117 hu p11
    let p13 := fun hu => k149 hu a1
    let p14 := fun hu => k411 hu a0 a2 a3 a4
    let p15 := fun hu => k279 p2 hu
    let p16 := of_not_ne (fun hu => k74 p14 hu p15)
    let p17 := fun hu => k147 hu p16
    let p18 := of_not_ne (fun hu => k13 p13 p17 hu)
    let p19 := fun hu => k410 hu a2 a3 a4
    let p20 := fun hu => k106 hu p4
    let p21 := of_not_ne (fun hu => k2 p19 p20 hu)
    let p22 := fun hu => k104 p21 hu
    let p23 := fun hu => k294 p16 hu
    let p24 := fun hu => k230 p9 hu
    let p25 := of_not_ne (fun hu => k78 hu p23 p24)
    let p26 := fun hu => k237 hu p25
    let p27 := fun hu => k354 p18 p22 hu p26 a2
    let p28 := of_not_ne (fun hu => k5 p12 p27 hu)
    let p29 := fun hu => k110 p28 hu
    let p30 := of_not_ne (fun hu => k8 hu p5 p29)
    let p31 := fun hu => k142 p18 hu
    let p32 := of_not_ne (fun hu => k41 p26 hu p31)
    let p33 := fun hu => k235 p32 hu
    let p34 := of_not_ne (fun hu => k44 hu p33 p22)
    k123 p30 p34
  have k414 : c 5 ≠ 2 → c 3 ≠ 0 → c 23 ≠ 1 → c 8 ≠ 2 → c 5 ≠ 0 → c 1 ≠ 0 → c 36 ≠ 2 → c 26 ≠ 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k13 a4 hu a0)
    let p1 := fun hu => k396 hu a1 a2 a6 a7
    let p2 := of_not_ne (fun hu => k386 p0 a3 a5 a0 p1 hu a1 a8)
    let p3 := fun hu => k144 p0 hu
    let p4 := fun hu => k323 hu a5 a3 p3 a0
    let p5 := of_not_ne (fun hu => k322 p4 a7 a6 a2 a5 p3 hu)
    let p6 := fun hu => k178 hu p5
    let p7 := fun hu => k317 hu a1 a6 a2
    k338 p2 p6 p7 a1
  have k415 : c 38 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k410 hu a1 a2 a3
    let p1 := fun hu => k280 hu a0
    let p2 := of_not_ne (fun hu => k413 hu a0 a1 a2 a3)
    let p3 := fun hu => k126 hu p2
    let p4 := fun hu => k57 p2 hu
    let p5 := fun hu => k87 a0 hu
    let p6 := fun hu => k182 hu a2
    let p7 := fun hu => k389 hu p0 p1 p5 p6 a3
    let p8 := fun hu => k149 hu a0
    let p9 := fun hu => k402 hu a1 a2 a3
    let p10 := fun hu => k374 hu a1 a2 a3
    let p11 := of_not_ne (fun hu => k38 p9 p10 hu)
    let p12 := fun hu => k233 p11 hu
    let p13 := fun hu => k227 p11 hu
    let p14 := of_not_ne (fun hu => k414 hu p3 p4 p7 p8 p0 p12 p13 p5)
    let p15 := fun hu => k142 p14 hu
    let p16 := fun hu => k263 p2 hu
    let p17 := of_not_ne (fun hu => k82 p16 hu p12)
    let p18 := fun hu => k297 hu p17
    let p19 := fun hu => k148 p14 hu
    let p20 := of_not_ne (fun hu => k74 hu p18 p19)
    let p21 := fun hu => k293 p20 hu
    let p22 := of_not_ne (fun hu => k392 p0 p1 hu p15 p21 p5 a2 a3)
    let p23 := fun hu => k145 p14 hu
    let p24 := of_not_ne (fun hu => k390 p22 p23 hu p3)
    let p25 := fun hu => k46 p22 hu
    let p26 := fun hu => k241 p22 hu
    let p27 := of_not_ne (fun hu => k322 p25 p13 p12 p4 p0 p26 hu)
    let p28 := fun hu => k178 hu p27
    let p29 := fun hu => k317 hu p3 p12 p4
    k338 p24 p28 p29 p3
  have k416 : c 23 = 0 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k105 hu a0
    let p1 := fun hu => k260 a0 hu
    let p2 := fun hu => k126 hu a0
    let p3 := fun hu => k57 a0 hu
    let p4 := fun hu => k350 hu a1 a2 a3
    let p5 := fun hu => k182 hu a2
    let p6 := fun hu => k389 hu p0 p1 p4 p5 a3
    let p7 := fun hu => k263 a0 hu
    let p8 := fun hu => k399 p0 hu p4 a2 a3
    let p9 := fun hu => k374 hu a1 a2 a3
    let p10 := of_not_ne (fun hu => k38 p8 p9 hu)
    let p11 := fun hu => k233 p10 hu
    let p12 := of_not_ne (fun hu => k82 p7 hu p11)
    let p13 := fun hu => k297 hu p12
    let p14 := fun hu => k415 hu a1 a2 a3
    let p15 := of_not_ne (fun hu => k86 p14 hu p4)
    let p16 := fun hu => k281 hu p15
    let p17 := of_not_ne (fun hu => k65 p1 p16 hu)
    let p18 := fun hu => k279 p17 hu
    let p19 := of_not_ne (fun hu => k74 hu p13 p18)
    let p20 := fun hu => k146 hu p19
    let p21 := fun hu => k227 p10 hu
    let p22 := of_not_ne (fun hu => k414 hu p2 p3 p6 p20 p0 p11 p21 p4)
    let p23 := fun hu => k142 p22 hu
    let p24 := fun hu => k293 p19 hu
    let p25 := of_not_ne (fun hu => k392 p0 p1 hu p23 p24 p4 a2 a3)
    let p26 := fun hu => k145 p22 hu
    let p27 := of_not_ne (fun hu => k390 p25 p26 hu p2)
    let p28 := fun hu => k46 p25 hu
    let p29 := fun hu => k241 p25 hu
    let p30 := of_not_ne (fun hu => k322 p28 p21 p11 p3 p0 p29 hu)
    let p31 := fun hu => k178 hu p30
    let p32 := fun hu => k317 hu p2 p11 p3
    k338 p27 p31 p32 p2
  have k417 : c 5 = 2 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k416 hu a1 a2 a3
    let p1 := fun hu => k415 hu a1 a2 a3
    let p2 := fun hu => k151 a0 hu
    let p3 := of_not_ne (fun hu => k86 p1 hu p2)
    let p4 := fun hu => k281 hu p3
    let p5 := fun hu => k402 hu a1 a2 a3
    let p6 := fun hu => k374 hu a1 a2 a3
    let p7 := of_not_ne (fun hu => k38 p5 p6 hu)
    let p8 := fun hu => k233 p7 hu
    let p9 := fun hu => k404 hu p4 p0 p8
    let p10 := fun hu => k148 a0 hu
    let p11 := of_not_ne (fun hu => k74 p9 hu p10)
    let p12 := fun hu => k294 p11 hu
    let p13 := fun hu => k230 p7 hu
    let p14 := of_not_ne (fun hu => k78 hu p12 p13)
    let p15 := fun hu => k142 a0 hu
    let p16 := fun hu => k220 hu a2
    let p17 := of_not_ne (fun hu => k403 p14 p15 hu p16)
    let p18 := fun hu => k164 p17 hu
    let p19 := fun hu => k182 hu a2
    let p20 := of_not_ne (fun hu => k25 p18 p19 hu)
    let p21 := fun hu => k154 hu p20
    let p22 := fun hu => k410 hu a1 a2 a3
    let p23 := fun hu => k369 hu p21 p22 p4
    let p24 := of_not_ne (fun hu => k56 p0 hu p23)
    let p25 := fun hu => k127 hu p24
    let p26 := fun hu => k297 p11 hu
    let p27 := of_not_ne (fun hu => k82 hu p26 p8)
    let p28 := fun hu => k117 hu p27
    let p29 := fun hu => k21 p17 hu
    let p30 := fun hu => k360 hu p14 p29 p2 a1 p19 a3
    let p31 := of_not_ne (fun hu => k5 p28 p30 hu)
    let p32 := fun hu => k110 p31 hu
    let p33 := of_not_ne (fun hu => k8 hu p25 p32)
    let p34 := fun hu => k123 p33 hu
    let p35 := fun hu => k237 hu p14
    let p36 := of_not_ne (fun hu => k41 p35 hu p15)
    let p37 := fun hu => k235 p36 hu
    let p38 := fun hu => k106 hu p24
    let p39 := of_not_ne (fun hu => k2 p22 p38 hu)
    let p40 := fun hu => k104 p39 hu
    k44 p34 p37 p40
  have k418 : c 23 = 2 → c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k410 hu a1 a2 a3
    let p1 := fun hu => k107 hu a0
    let p2 := of_not_ne (fun hu => k2 p0 hu p1)
    let p3 := fun hu => k265 a0 hu
    let p4 := fun hu => k417 hu a1 a2 a3
    let p5 := fun hu => k350 hu a1 a2 a3
    let p6 := of_not_ne (fun hu => k384 hu p2 p3 p4 p5 a2 a3)
    let p7 := fun hu => k415 hu a1 a2 a3
    let p8 := of_not_ne (fun hu => k86 p7 hu p5)
    let p9 := fun hu => k281 hu p8
    let p10 := of_not_ne (fun hu => k369 a0 hu p0 p9)
    k16 p6 p10
  have k419 : c 40 = 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k416 hu a0 a1 a2
    let p1 := fun hu => k418 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k56 p0 hu p1)
    let p3 := fun hu => k264 p2 hu
    let p4 := fun hu => k402 hu a0 a1 a2
    let p5 := fun hu => k374 hu a0 a1 a2
    let p6 := of_not_ne (fun hu => k38 p4 p5 hu)
    let p7 := fun hu => k233 p6 hu
    let p8 := of_not_ne (fun hu => k82 hu p3 p7)
    let p9 := fun hu => k117 hu p8
    let p10 := fun hu => k410 hu a0 a1 a2
    let p11 := fun hu => k106 hu p2
    let p12 := of_not_ne (fun hu => k2 p10 p11 hu)
    let p13 := fun hu => k104 p12 hu
    let p14 := fun hu => k415 hu a0 a1 a2
    let p15 := fun hu => k350 hu a0 a1 a2
    let p16 := of_not_ne (fun hu => k86 p14 hu p15)
    let p17 := fun hu => k417 hu a0 a1 a2
    let p18 := fun hu => k362 p13 p16 p17 hu a0
    let p19 := fun hu => k261 p2 hu
    let p20 := fun hu => k404 hu p19 p0 p7
    let p21 := fun hu => k357 p18 p17 hu p20 p15 a0
    let p22 := fun hu => k127 hu p2
    let p23 := of_not_ne (fun hu => k8 p18 p22 hu)
    let p24 := fun hu => k110 hu p23
    k5 p9 p21 p24
  have k420 : c 3 ≠ 0 → c 2 ≠ 0 → c 33 ≠ 0 → c 3 ≠ 1 → c 5 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k8 a0 a3 hu)
    let p1 := fun hu => k110 hu p0
    let p2 := of_not_ne (fun hu => k5 a1 hu p1)
    let p3 := fun hu => k356 hu a0 p2 a2 a5
    let p4 := of_not_ne (fun hu => k13 hu p3 a4)
    let p5 := fun hu => k149 p4 hu
    let p6 := of_not_ne (fun hu => k86 p5 hu a5)
    let p7 := fun hu => k267 hu p6
    let p8 := of_not_ne (fun hu => k60 a6 p7 hu)
    let p9 := fun hu => k190 hu p8
    let p10 := of_not_ne (fun hu => k29 hu a7 p9)
    let p11 := fun hu => k191 p10 hu
    let p12 := fun hu => k286 hu p6
    let p13 := of_not_ne (fun hu => k70 p11 p12 hu)
    let p14 := fun hu => k251 hu p13
    let p15 := fun hu => k194 p10 hu
    let p16 := of_not_ne (fun hu => k355 hu p14 p0 a1 p15)
    let p17 := fun hu => k143 p4 hu
    let p18 := fun hu => k259 hu p13
    let p19 := of_not_ne (fun hu => k52 p17 hu p18)
    k204 p16 p19
  have k421 : c 38 = 1 → c 22 ≠ 1 → c 5 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k267 hu a0
    let p1 := of_not_ne (fun hu => k60 a3 p0 hu)
    let p2 := fun hu => k190 hu p1
    let p3 := of_not_ne (fun hu => k29 hu a4 p2)
    let p4 := fun hu => k191 p3 hu
    let p5 := fun hu => k286 hu a0
    let p6 := fun hu => k150 hu a0
    let p7 := of_not_ne (fun hu => k13 hu p6 a2)
    let p8 := fun hu => k143 p7 hu
    let p9 := of_not_ne (fun hu => k52 p8 a1 hu)
    let p10 := fun hu => k259 p9 hu
    k70 p4 p5 p10
  have k422 : c 23 = 1 → c 5 ≠ 2 → c 23 ≠ 0 → c 38 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 24 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k261 a0 hu
    let p1 := fun hu => k404 hu p0 a2 a4
    let p2 := fun hu => k264 a0 hu
    let p3 := of_not_ne (fun hu => k82 hu p2 a4)
    let p4 := fun hu => k117 hu p3
    let p5 := fun hu => k127 hu a0
    let p6 := of_not_ne (fun hu => k420 hu p4 p1 p5 a1 a3 a6 a7)
    let p7 := fun hu => k123 p6 hu
    let p8 := fun hu => k106 hu a0
    let p9 := of_not_ne (fun hu => k2 a5 p8 hu)
    let p10 := fun hu => k104 p9 hu
    let p11 := of_not_ne (fun hu => k44 p7 hu p10)
    let p12 := fun hu => k241 p11 hu
    let p13 := fun hu => k421 hu p12 a1 a6 a7
    let p14 := of_not_ne (fun hu => k86 hu p13 a3)
    let p15 := fun hu => k149 hu p14
    let p16 := of_not_ne (fun hu => k13 p15 hu a1)
    let p17 := fun hu => k147 p16 hu
    let p18 := fun hu => k280 hu p14
    let p19 := of_not_ne (fun hu => k65 p18 p0 hu)
    let p20 := fun hu => k279 p19 hu
    k74 p1 p17 p20
  have k423 : c 5 ≠ 2 → c 23 ≠ 0 → c 16 ≠ 0 → c 38 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 6 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 15 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k422 hu a0 a1 a3 a4 a5 a8 a9
    let p1 := of_not_ne (fun hu => k56 a1 p0 hu)
    let p2 := fun hu => k107 hu p1
    let p3 := of_not_ne (fun hu => k2 a5 hu p2)
    let p4 := fun hu => k100 p3 hu
    let p5 := of_not_ne (fun hu => k19 hu p4 a6)
    let p6 := fun hu => k170 p5 hu
    let p7 := of_not_ne (fun hu => k369 p1 a7 a5 hu)
    let p8 := fun hu => k281 p7 hu
    let p9 := of_not_ne (fun hu => k86 hu p8 a3)
    let p10 := fun hu => k149 hu p9
    let p11 := of_not_ne (fun hu => k13 p10 hu a0)
    let p12 := fun hu => k144 p11 hu
    let p13 := fun hu => k315 hu p6 p12 a0
    let p14 := fun hu => k321 hu p13 p0 a5
    let p15 := of_not_ne (fun hu => k414 a0 p14 p0 a6 p10 a5 a4 hu a3)
    let p16 := fun hu => k227 hu p15
    let p17 := of_not_ne (fun hu => k38 a2 hu p16)
    let p18 := fun hu => k375 hu p6 a6 a10
    let p19 := fun hu => k128 hu p1
    let p20 := of_not_ne (fun hu => k8 p14 hu p19)
    let p21 := fun hu => k121 p20 hu
    let p22 := of_not_ne (fun hu => k386 p11 a6 a5 a0 hu p21 p14 a3)
    let p23 := fun hu => k208 hu p22
    k316 p17 p18 a4 p0 a5 p12 p23 a0
  have k424 : c 23 = 2 → c 28 ≠ 0 → c 5 = 2 → c 38 ≠ 2 → c 1 ≠ 0 → c 6 ≠ 2 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k369 a0 a5 a4 hu)
    let p1 := fun hu => k278 p0 hu
    let p2 := fun hu => k148 a2 hu
    let p3 := of_not_ne (fun hu => k74 hu p1 p2)
    let p4 := fun hu => k107 hu a0
    let p5 := of_not_ne (fun hu => k2 a4 hu p4)
    let p6 := fun hu => k103 p5 hu
    let p7 := fun hu => k142 a2 hu
    let p8 := of_not_ne (fun hu => k392 a4 a1 p6 p7 hu a3 a6 a7)
    k293 p3 p8
  have k425 : c 34 = 2 → c 16 ≠ 0 → c 41 = 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k220 hu a2
    let p1 := fun hu => k218 hu a0
    let p2 := of_not_ne (fun hu => k36 hu p0 p1)
    let p3 := fun hu => k213 p2 hu
    let p4 := fun hu => k230 hu a0
    let p5 := of_not_ne (fun hu => k38 a1 hu p4)
    let p6 := fun hu => k223 p5 hu
    let p7 := fun hu => k305 hu
    let p8 := fun hu => k186 hu a2
    let p9 := of_not_ne (fun hu => k28 p7 p8 hu)
    let p10 := fun hu => k185 p9 hu
    k50 p3 p6 p10
  have k426 : c 38 = 0 → c 5 = 2 → c 23 ≠ 0 → c 38 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 6 ≠ 2 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k285 hu a0
    let p1 := fun hu => k280 hu a0
    let p2 := fun hu => k424 hu p1 a1 a3 a5 a6 a8 a9
    let p3 := of_not_ne (fun hu => k56 a2 hu p2)
    let p4 := fun hu => k261 p3 hu
    let p5 := fun hu => k404 hu p4 a2 a4
    let p6 := fun hu => k148 a1 hu
    let p7 := of_not_ne (fun hu => k74 p5 hu p6)
    let p8 := fun hu => k294 p7 hu
    let p9 := fun hu => k399 a5 hu a3 a8 a9
    let p10 := fun hu => k425 hu p9 a8
    let p11 := of_not_ne (fun hu => k78 hu p8 p10)
    let p12 := fun hu => k237 hu p11
    let p13 := fun hu => k142 a1 hu
    let p14 := of_not_ne (fun hu => k41 p12 hu p13)
    let p15 := fun hu => k235 p14 hu
    let p16 := fun hu => k106 hu p3
    let p17 := of_not_ne (fun hu => k2 a5 p16 hu)
    let p18 := fun hu => k104 p17 hu
    let p19 := of_not_ne (fun hu => k44 hu p15 p18)
    let p20 := fun hu => k240 p19 hu
    let p21 := fun hu => k145 a1 hu
    let p22 := of_not_ne (fun hu => k52 p20 hu p21)
    let p23 := fun hu => k258 p22 hu
    let p24 := of_not_ne (fun hu => k70 p0 p23 hu)
    let p25 := fun hu => k193 hu p24
    let p26 := of_not_ne (fun hu => k29 hu a7 p25)
    let p27 := fun hu => k204 hu p22
    let p28 := fun hu => k251 hu p24
    let p29 := fun hu => k123 hu p19
    let p30 := fun hu => k127 hu p3
    let p31 := of_not_ne (fun hu => k8 p29 p30 hu)
    let p32 := fun hu => k264 p3 hu
    let p33 := of_not_ne (fun hu => k82 hu p32 a4)
    let p34 := fun hu => k117 hu p33
    let p35 := of_not_ne (fun hu => k355 p27 p28 p31 p34 hu)
    k194 p26 p35
  have k427 : c 23 ≠ 0 → c 38 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 6 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k399 a3 hu a1 a8 a9
    let p1 := fun hu => k220 hu a8
    let p2 := of_not_ne (fun hu => k423 hu a0 p0 a1 a2 a3 a4 a5 a6 a7 p1)
    let p3 := fun hu => k426 hu p2 a0 a1 a2 a3 a5 a7 a8 a9
    let p4 := of_not_ne (fun hu => k86 p3 hu a1)
    let p5 := fun hu => k281 hu p4
    let p6 := fun hu => k404 hu p5 a0 a2
    let p7 := fun hu => k148 p2 hu
    let p8 := of_not_ne (fun hu => k74 p6 hu p7)
    let p9 := fun hu => k294 p8 hu
    let p10 := fun hu => k425 hu p0 a8
    let p11 := of_not_ne (fun hu => k78 hu p9 p10)
    let p12 := fun hu => k237 hu p11
    let p13 := fun hu => k142 p2 hu
    let p14 := of_not_ne (fun hu => k41 p12 hu p13)
    let p15 := fun hu => k235 p14 hu
    let p16 := fun hu => k369 hu a5 a3 p5
    let p17 := of_not_ne (fun hu => k56 a0 hu p16)
    let p18 := fun hu => k106 hu p17
    let p19 := of_not_ne (fun hu => k2 a3 p18 hu)
    let p20 := fun hu => k104 p19 hu
    let p21 := of_not_ne (fun hu => k44 hu p15 p20)
    let p22 := fun hu => k240 p21 hu
    let p23 := fun hu => k145 p2 hu
    let p24 := of_not_ne (fun hu => k52 p22 hu p23)
    let p25 := fun hu => k204 hu p24
    let p26 := fun hu => k267 hu p4
    let p27 := of_not_ne (fun hu => k60 a6 p26 hu)
    let p28 := fun hu => k190 hu p27
    let p29 := of_not_ne (fun hu => k29 hu a7 p28)
    let p30 := fun hu => k191 p29 hu
    let p31 := fun hu => k286 hu p4
    let p32 := of_not_ne (fun hu => k70 p30 p31 hu)
    let p33 := fun hu => k251 hu p32
    let p34 := fun hu => k123 hu p21
    let p35 := fun hu => k127 hu p17
    let p36 := of_not_ne (fun hu => k8 p34 p35 hu)
    let p37 := fun hu => k264 p17 hu
    let p38 := of_not_ne (fun hu => k82 hu p37 a2)
    let p39 := fun hu => k117 hu p38
    let p40 := fun hu => k194 p29 hu
    k355 p25 p33 p36 p39 p40
  have k428 : c 33 = 2 → c 26 ≠ 2 → c 28 ≠ 0 → c 3 ≠ 0 → c 23 ≠ 1 → c 38 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k148 hu a0
    let p1 := of_not_ne (fun hu => k414 p0 a3 a4 a8 hu a7 a6 a1 a5)
    let p2 := fun hu => k149 p1 hu
    let p3 := fun hu => k279 hu a0
    let p4 := of_not_ne (fun hu => k65 a2 hu p3)
    let p5 := fun hu => k281 p4 hu
    k86 p2 p5 a5
  have k429 : c 38 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 6 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k427 hu a0 a1 a2 a3 a4 a5 a6 a7 a8)
    let p1 := fun hu => k260 p0 hu
    let p2 := fun hu => k126 hu p0
    let p3 := fun hu => k57 p0 hu
    let p4 := fun hu => k263 p0 hu
    let p5 := of_not_ne (fun hu => k82 p4 hu a1)
    let p6 := fun hu => k297 hu p5
    let p7 := fun hu => k399 a2 hu a0 a7 a8
    let p8 := fun hu => k232 hu p5
    let p9 := of_not_ne (fun hu => k38 p7 p8 hu)
    let p10 := fun hu => k227 p9 hu
    let p11 := fun hu => k428 hu p10 p1 p2 p3 a0 a1 a2 a3
    let p12 := of_not_ne (fun hu => k74 hu p6 p11)
    let p13 := fun hu => k146 hu p12
    let p14 := of_not_ne (fun hu => k414 hu p2 p3 a3 p13 a2 a1 p10 a0)
    let p15 := fun hu => k142 p14 hu
    let p16 := fun hu => k293 p12 hu
    let p17 := of_not_ne (fun hu => k392 a2 p1 hu p15 p16 a0 a7 a8)
    let p18 := fun hu => k145 p14 hu
    let p19 := of_not_ne (fun hu => k390 p17 p18 hu p2)
    let p20 := fun hu => k46 p17 hu
    let p21 := fun hu => k241 p17 hu
    let p22 := of_not_ne (fun hu => k322 p20 p10 a1 p3 a2 p21 hu)
    let p23 := fun hu => k178 hu p22
    let p24 := fun hu => k317 hu p2 a1 p3
    k338 p19 p23 p24 p2
  have k430 : c 31 = 0 → c 35 ≠ 0 → c 20 ≠ 2 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k249 hu a0
    let p1 := of_not_ne (fun hu => k48 p0 hu a2)
    let p2 := fun hu => k253 p1 hu
    let p3 := fun hu => k191 hu a0
    let p4 := of_not_ne (fun hu => k29 p3 a3 hu)
    let p5 := fun hu => k196 p4 hu
    k81 a1 p2 p5
  have k431 : c 26 ≠ 2 → c 18 ≠ 2 → c 22 ≠ 1 → c 3 ≠ 0 → c 23 ≠ 1 → c 36 ≠ 2 → c 1 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k312 hu
    let p1 := of_not_ne (fun hu => k322 a1 a0 a5 a4 a6 a2 hu)
    let p2 := fun hu => k212 p1 hu
    let p3 := of_not_ne (fun hu => k85 hu p0 p2)
    let p4 := fun hu => k299 hu p3
    let p5 := fun hu => k396 hu a3 a4 a5 a0
    let p6 := fun hu => k430 hu p4 p5 a7
    let p7 := fun hu => k178 hu p1
    let p8 := fun hu => k317 hu a3 a5 a4
    let p9 := fun hu => k338 hu p7 p8 a3
    let p10 := fun hu => k376 hu p6 p5 p9
    let p11 := fun hu => k390 hu p10 p9 a3
    let p12 := of_not_ne (fun hu => k44 hu p11 a1)
    let p13 := of_not_ne (fun hu => k52 hu a2 p10)
    k240 p12 p13
  have k432 : c 26 = 2 → c 16 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k63 hu a0
    let p1 := fun hu => k349 hu p0 a2
    let p2 := fun hu => k227 hu a0
    k38 p1 a1 p2
  have k433 : c 22 ≠ 1 → c 26 ≠ 2 → c 3 ≠ 0 → c 23 ≠ 1 → c 5 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k323 hu a6 a7 a0 a4
    k431 a1 p0 a0 a2 a3 a5 a6 a8
  have k434 : c 26 ≠ 2 → c 3 ≠ 0 → c 23 ≠ 1 → c 31 ≠ 2 → c 5 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k306 hu
    let p1 := of_not_ne (fun hu => k433 hu a0 a1 a2 a4 a5 a6 a7 a8)
    let p2 := fun hu => k258 p1 hu
    let p3 := of_not_ne (fun hu => k70 hu p2 a3)
    let p4 := fun hu => k249 hu p3
    let p5 := fun hu => k396 hu a1 a2 a5 a0
    let p6 := of_not_ne (fun hu => k48 p4 hu p5)
    let p7 := fun hu => k207 hu p6
    let p8 := of_not_ne (fun hu => k430 p3 hu p5 a8)
    let p9 := fun hu => k299 p8 hu
    let p10 := fun hu => k312 hu
    let p11 := of_not_ne (fun hu => k85 p9 p10 hu)
    let p12 := fun hu => k212 hu p11
    let p13 := of_not_ne (fun hu => k35 hu p7 p12)
    let p14 := fun hu => k176 hu p13
    let p15 := of_not_ne (fun hu => k320 a1 hu a0 a5 a2 p12)
    let p16 := fun hu => k175 hu p15
    let p17 := of_not_ne (fun hu => k23 p14 hu p16)
    let p18 := fun hu => k179 p17 hu
    let p19 := fun hu => k209 p13 hu
    let p20 := fun hu => k309 hu
    let p21 := of_not_ne (fun hu => k68 p19 p20 hu)
    let p22 := fun hu => k247 hu p21
    let p23 := of_not_ne (fun hu => k47 hu p18 p22)
    let p24 := fun hu => k243 p23 hu
    let p25 := of_not_ne (fun hu => k62 p24 hu a0)
    let p26 := fun hu => k274 p25 hu
    let p27 := fun hu => k248 p23 hu
    let p28 := fun hu => k310 hu
    let p29 := of_not_ne (fun hu => k69 p27 p28 hu)
    let p30 := fun hu => k276 hu p29
    k64 p0 p26 p30
  have k435 : c 3 ≠ 0 → c 23 ≠ 1 → c 31 ≠ 2 → c 5 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 12 ≠ 1 → c 21 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k317 hu a0 a4 a1
    let p1 := of_not_ne (fun hu => k434 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p2 := fun hu => k116 hu p1
    let p3 := of_not_ne (fun hu => k5 hu p0 p2)
    let p4 := fun hu => k117 p3 hu
    let p5 := of_not_ne (fun hu => k432 p1 hu a8)
    let p6 := fun hu => k232 p5 hu
    k82 p4 p6 a4
  have k436 : c 23 ≠ 1 → c 31 ≠ 2 → c 21 ≠ 2 → c 5 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k306 hu
    let p1 := of_not_ne (fun hu => k435 hu a0 a1 a3 a4 a5 a6 a7 a2)
    let p2 := of_not_ne (fun hu => k321 p1 hu a0 a5)
    let p3 := of_not_ne (fun hu => k323 p2 a5 a6 hu a3)
    let p4 := fun hu => k258 p3 hu
    let p5 := of_not_ne (fun hu => k70 hu p4 a1)
    let p6 := fun hu => k249 hu p5
    let p7 := fun hu => k120 p1 hu
    let p8 := fun hu => k204 hu p3
    let p9 := of_not_ne (fun hu => k32 p7 p8 hu)
    let p10 := fun hu => k202 p9 hu
    let p11 := of_not_ne (fun hu => k48 p6 hu p10)
    let p12 := fun hu => k207 hu p11
    let p13 := of_not_ne (fun hu => k430 p5 hu p10 a7)
    let p14 := fun hu => k299 p13 hu
    let p15 := fun hu => k312 hu
    let p16 := of_not_ne (fun hu => k85 p14 p15 hu)
    let p17 := fun hu => k212 hu p16
    let p18 := of_not_ne (fun hu => k35 hu p12 p17)
    let p19 := fun hu => k176 hu p18
    let p20 := fun hu => k175 hu p9
    let p21 := of_not_ne (fun hu => k23 p19 hu p20)
    let p22 := fun hu => k179 p21 hu
    let p23 := fun hu => k209 p18 hu
    let p24 := fun hu => k309 hu
    let p25 := of_not_ne (fun hu => k68 p23 p24 hu)
    let p26 := fun hu => k247 hu p25
    let p27 := of_not_ne (fun hu => k47 hu p22 p26)
    let p28 := fun hu => k243 p27 hu
    let p29 := fun hu => k108 hu p1
    let p30 := fun hu => k112 hu p21
    let p31 := of_not_ne (fun hu => k5 p29 p30 hu)
    let p32 := fun hu => k116 p31 hu
    let p33 := of_not_ne (fun hu => k62 p28 hu p32)
    let p34 := fun hu => k274 p33 hu
    let p35 := fun hu => k248 p27 hu
    let p36 := fun hu => k310 hu
    let p37 := of_not_ne (fun hu => k69 p35 p36 hu)
    let p38 := fun hu => k276 hu p37
    k64 p0 p34 p38
  have k437 : c 36 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 6 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k429 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => k268 hu p0
    let p2 := of_not_ne (fun hu => k60 a4 hu p1)
    let p3 := fun hu => k182 hu a6
    let p4 := of_not_ne (fun hu => k325 p2 hu p3 a7)
    let p5 := fun hu => k287 hu p0
    let p6 := fun hu => k305 hu
    let p7 := fun hu => k186 hu a6
    let p8 := of_not_ne (fun hu => k28 p6 p7 hu)
    let p9 := fun hu => k185 p8 hu
    let p10 := fun hu => k151 hu p0
    let p11 := of_not_ne (fun hu => k436 hu p5 p9 p10 a0 a1 a2 a5)
    let p12 := fun hu => k261 p11 hu
    let p13 := fun hu => k282 hu p0
    let p14 := of_not_ne (fun hu => k65 hu p12 p13)
    k158 p4 p14
  have k438 : c 13 ≠ 1 → c 18 ≠ 2 → c 31 ≠ 0 → c 22 ≠ 1 → c 20 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k376 hu a2 a4 a0
    let p1 := fun hu => k390 hu p0 a0 a5
    let p2 := of_not_ne (fun hu => k44 hu p1 a1)
    let p3 := of_not_ne (fun hu => k52 hu a3 p0)
    k240 p2 p3
  have k439 : c 33 ≠ 1 → c 5 ≠ 2 → c 3 ≠ 0 → c 36 = 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 12 ≠ 1 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k298 hu a3
    let p1 := of_not_ne (fun hu => k74 hu a0 p0)
    let p2 := fun hu => k146 hu p1
    let p3 := of_not_ne (fun hu => k13 p2 hu a1)
    let p4 := fun hu => k144 p3 hu
    let p5 := fun hu => k323 hu a4 a5 p4 a1
    let p6 := fun hu => k312 hu
    let p7 := of_not_ne (fun hu => k314 a3 a0 hu a7)
    let p8 := fun hu => k212 p7 hu
    let p9 := of_not_ne (fun hu => k85 hu p6 p8)
    let p10 := fun hu => k299 hu p9
    let p11 := fun hu => k208 p7 hu
    let p12 := fun hu => k430 hu p10 p11 a6
    let p13 := of_not_ne (fun hu => k438 hu p5 p12 p4 p11 a2)
    let p14 := fun hu => k178 hu p7
    let p15 := of_not_ne (fun hu => k338 p13 p14 hu a2)
    let p16 := fun hu => k115 p15 hu
    let p17 := fun hu => k305 hu
    let p18 := fun hu => k186 hu a7
    let p19 := of_not_ne (fun hu => k28 p17 p18 hu)
    let p20 := fun hu => k185 p19 hu
    let p21 := fun hu => k349 hu p16 p20
    let p22 := fun hu => k233 hu a3
    let p23 := of_not_ne (fun hu => k38 p21 hu p22)
    let p24 := fun hu => k293 p1 hu
    let p25 := fun hu => k425 hu p21 a7
    let p26 := of_not_ne (fun hu => k78 p24 hu p25)
    k229 p23 p26
  have k440 : c 2 = 1 → c 38 ≠ 2 → c 33 ≠ 0 → c 5 ≠ 2 → c 3 ≠ 0 → c 24 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k6 hu a0
    let p1 := fun hu => k109 a0 hu
    k420 a4 p0 a2 p1 a3 a1 a5 a6
  have k441 : c 20 = 1 → c 14 ≠ 2 → c 35 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k207 hu a0
    let p1 := of_not_ne (fun hu => k35 hu p0 a1)
    let p2 := fun hu => k211 p1 hu
    let p3 := fun hu => k312 hu
    let p4 := fun hu => k253 a0 hu
    let p5 := of_not_ne (fun hu => k81 a2 p4 hu)
    let p6 := fun hu => k300 p5 hu
    k85 p2 p3 p6
  have k442 : c 5 ≠ 2 → c 23 = 0 → c 36 = 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k260 a1 hu
    let p1 := fun hu => k126 hu a1
    let p2 := of_not_ne (fun hu => k439 hu a0 p1 a2 a3 a4 a6 a7)
    let p3 := fun hu => k278 hu p2
    let p4 := of_not_ne (fun hu => k65 p0 p3 hu)
    let p5 := fun hu => k282 p4 hu
    let p6 := fun hu => k75 hu p2
    let p7 := fun hu => k440 hu p5 p6 a0 p1 a5 a6
    let p8 := fun hu => k119 hu a2
    let p9 := of_not_ne (fun hu => k5 hu p7 p8)
    let p10 := fun hu => k111 p9 hu
    let p11 := fun hu => k114 p9 hu
    let p12 := fun hu => k399 a3 hu p5 a7 a8
    let p13 := fun hu => k233 hu a2
    let p14 := of_not_ne (fun hu => k38 p12 hu p13)
    let p15 := fun hu => k226 p14 hu
    let p16 := of_not_ne (fun hu => k62 p11 p15 hu)
    let p17 := fun hu => k245 hu p16
    let p18 := fun hu => k365 hu p17 p10
    let p19 := fun hu => k147 hu p2
    let p20 := of_not_ne (fun hu => k13 hu p19 a0)
    let p21 := fun hu => k149 p20 hu
    let p22 := of_not_ne (fun hu => k86 p21 hu p5)
    let p23 := fun hu => k267 hu p22
    let p24 := of_not_ne (fun hu => k60 a5 p23 hu)
    let p25 := fun hu => k190 hu p24
    let p26 := of_not_ne (fun hu => k29 hu a6 p25)
    let p27 := fun hu => k194 p26 hu
    let p28 := fun hu => k441 hu p18 p27
    let p29 := fun hu => k191 p26 hu
    let p30 := fun hu => k286 hu p22
    let p31 := of_not_ne (fun hu => k70 p29 p30 hu)
    let p32 := fun hu => k251 hu p31
    let p33 := of_not_ne (fun hu => k48 hu p28 p32)
    let p34 := fun hu => k206 hu p33
    let p35 := of_not_ne (fun hu => k35 p34 hu p18)
    let p36 := fun hu => k177 hu p35
    let p37 := fun hu => k200 hu p33
    let p38 := of_not_ne (fun hu => k421 p22 hu a0 a5 a6)
    let p39 := fun hu => k204 hu p38
    let p40 := of_not_ne (fun hu => k32 p37 p39 hu)
    let p41 := fun hu => k175 hu p40
    k23 p10 p36 p41
  have k443 : c 13 = 1 → c 18 ≠ 1 → c 22 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k204 a0 hu
    let p1 := of_not_ne (fun hu => k52 hu p0 a2)
    let p2 := fun hu => k240 hu p1
    let p3 := fun hu => k121 hu a0
    let p4 := of_not_ne (fun hu => k8 a3 p3 hu)
    let p5 := fun hu => k125 p4 hu
    k44 p2 a1 p5
  have k444 : c 14 ≠ 2 → c 35 ≠ 0 → c 20 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k441 hu a0 a1
    let p1 := of_not_ne (fun hu => k48 hu p0 a2)
    let p2 := fun hu => k206 hu p1
    let p3 := of_not_ne (fun hu => k35 p2 hu a0)
    let p4 := fun hu => k177 hu p3
    let p5 := fun hu => k200 hu p1
    let p6 := of_not_ne (fun hu => k32 p5 a3 hu)
    let p7 := fun hu => k175 hu p6
    let p8 := of_not_ne (fun hu => k23 hu p4 p7)
    let p9 := fun hu => k111 hu p8
    let p10 := fun hu => k122 hu p6
    let p11 := of_not_ne (fun hu => k8 a4 hu p10)
    let p12 := fun hu => k109 hu p11
    k5 p9 p12 a5
  have k445 : c 2 = 0 → c 14 = 2 → c 26 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k111 a0 hu
    let p1 := of_not_ne (fun hu => k365 a1 hu p0)
    let p2 := fun hu => k114 a0 hu
    let p3 := of_not_ne (fun hu => k62 p2 a2 hu)
    k245 p1 p3
  have k446 : c 14 = 2 → c 13 ≠ 1 → c 26 ≠ 1 → c 3 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k445 hu a0 a2
    let p1 := of_not_ne (fun hu => k5 p0 hu a4)
    let p2 := fun hu => k109 p1 hu
    let p3 := fun hu => k178 hu a0
    let p4 := fun hu => k341 hu p3 a1 p0
    k8 a3 p2 p4
  have k447 : c 20 ≠ 2 → c 14 ≠ 2 → c 13 ≠ 1 → c 38 ≠ 2 → c 3 ≠ 0 → c 2 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k444 a1 hu a0 a2 a4 a5)
    let p1 := fun hu => k252 hu p0
    let p2 := of_not_ne (fun hu => k48 p1 hu a0)
    let p3 := fun hu => k250 p2 hu
    let p4 := fun hu => k194 hu p0
    let p5 := of_not_ne (fun hu => k29 p4 a7 hu)
    let p6 := fun hu => k193 p5 hu
    let p7 := of_not_ne (fun hu => k70 hu p3 p6)
    let p8 := fun hu => k285 p7 hu
    let p9 := fun hu => k190 p5 hu
    let p10 := of_not_ne (fun hu => k60 a6 hu p9)
    let p11 := fun hu => k267 p10 hu
    k86 p8 p11 a3
  have k448 : c 23 = 0 → c 36 = 2 → c 1 ≠ 0 → c 8 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k442 hu a0 a1 a2 a3 a4 a5 a6 a7)
    let p1 := fun hu => k151 p0 hu
    let p2 := fun hu => k399 a2 hu p1 a6 a7
    let p3 := fun hu => k233 hu a1
    let p4 := of_not_ne (fun hu => k38 p2 hu p3)
    let p5 := fun hu => k229 p4 hu
    let p6 := fun hu => k425 hu p2 a6
    let p7 := of_not_ne (fun hu => k78 hu p5 p6)
    let p8 := fun hu => k237 hu p7
    let p9 := fun hu => k142 p0 hu
    let p10 := of_not_ne (fun hu => k41 p8 hu p9)
    let p11 := fun hu => k235 p10 hu
    let p12 := fun hu => k145 p0 hu
    let p13 := fun hu => k126 hu a0
    let p14 := fun hu => k443 hu p11 p12 p13
    let p15 := fun hu => k226 p4 hu
    let p16 := fun hu => k119 hu a1
    let p17 := fun hu => k446 hu p14 p15 p13 p16
    let p18 := of_not_ne (fun hu => k447 hu p17 p14 p1 p13 p16 a4 a5)
    let p19 := fun hu => k202 hu p18
    let p20 := of_not_ne (fun hu => k32 hu p14 p19)
    let p21 := fun hu => k203 p20 hu
    let p22 := of_not_ne (fun hu => k52 p21 hu p12)
    let p23 := fun hu => k258 p22 hu
    let p24 := fun hu => k251 p18 hu
    let p25 := of_not_ne (fun hu => k70 hu p23 p24)
    let p26 := fun hu => k285 p25 hu
    let p27 := of_not_ne (fun hu => k86 p26 hu p1)
    let p28 := fun hu => k267 hu p27
    let p29 := fun hu => k191 hu p25
    let p30 := of_not_ne (fun hu => k29 p29 a5 hu)
    let p31 := fun hu => k190 p30 hu
    k60 a4 p28 p31
  have k449 : c 31 = 0 → c 28 ≠ 1 → c 24 ≠ 0 → c 12 ≠ 1 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k191 hu a0
    let p1 := of_not_ne (fun hu => k29 p0 a3 hu)
    let p2 := fun hu => k190 p1 hu
    let p3 := of_not_ne (fun hu => k60 a2 hu p2)
    let p4 := of_not_ne (fun hu => k325 p3 hu a4 a5)
    let p5 := fun hu => k158 p4 hu
    let p6 := fun hu => k285 a0 hu
    let p7 := fun hu => k267 p3 hu
    let p8 := of_not_ne (fun hu => k86 p6 p7 hu)
    let p9 := fun hu => k282 hu p8
    k65 p5 a1 p9
  have k450 : c 38 = 2 → c 28 ≠ 1 → c 24 ≠ 0 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k268 hu a0
    let p1 := of_not_ne (fun hu => k60 a2 hu p0)
    let p2 := fun hu => k282 hu a0
    let p3 := of_not_ne (fun hu => k65 hu a1 p2)
    let p4 := fun hu => k158 hu p3
    k325 p1 p4 a3 a4
  have k451 : c 13 ≠ 1 → c 13 ≠ 2 → c 3 ≠ 0 → c 26 ≠ 1 → c 38 ≠ 2 → c 31 ≠ 0 → c 36 = 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k119 hu a6
    let p1 := fun hu => k446 hu a0 a3 a2 p0
    let p2 := of_not_ne (fun hu => k447 hu p1 a0 a4 a2 p0 a7 a8)
    let p3 := fun hu => k251 p2 hu
    let p4 := of_not_ne (fun hu => k70 a5 hu p3)
    let p5 := fun hu => k286 p4 hu
    let p6 := of_not_ne (fun hu => k86 hu p5 a4)
    let p7 := fun hu => k149 hu p6
    let p8 := of_not_ne (fun hu => k314 a6 hu p1 a9)
    let p9 := fun hu => k147 hu p8
    let p10 := of_not_ne (fun hu => k32 hu a0 a1)
    let p11 := fun hu => k203 p10 hu
    let p12 := fun hu => k258 hu p4
    let p13 := of_not_ne (fun hu => k52 p11 p12 hu)
    let p14 := fun hu => k145 hu p13
    k13 p7 p9 p14
  have k452 : c 5 = 2 → c 13 = 1 → c 3 ≠ 0 → c 17 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k142 a0 hu
    let p1 := of_not_ne (fun hu => k41 a3 hu p0)
    let p2 := fun hu => k145 a0 hu
    let p3 := of_not_ne (fun hu => k443 a1 hu p2 a2)
    k235 p1 p3
  have k453 : c 3 ≠ 0 → c 5 ≠ 1 → c 17 ≠ 0 → c 26 ≠ 1 → c 38 ≠ 2 → c 31 ≠ 0 → c 3 ≠ 1 → c 36 = 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => k8 a0 a6 hu)
    let p1 := fun hu => k122 p0 hu
    let p2 := of_not_ne (fun hu => k451 hu p1 a0 a3 a4 a5 a7 a8 a9 a10)
    let p3 := fun hu => k452 hu p2 a0 a2
    let p4 := of_not_ne (fun hu => k13 hu a1 p3)
    let p5 := fun hu => k149 p4 hu
    let p6 := fun hu => k204 p2 hu
    let p7 := fun hu => k421 hu p6 p3 a8 a9
    k86 p5 p7 a4
  have k454 : c 1 ≠ 0 → c 8 ≠ 2 → c 6 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k437 hu a0 a1 a2 a3 a4 a5 a6)
    let p1 := fun hu => k448 hu p0 a0 a1 a3 a4 a5 a6
    let p2 := fun hu => k265 hu p0
    let p3 := of_not_ne (fun hu => k56 p1 hu p2)
    let p4 := fun hu => k261 p3 hu
    let p5 := fun hu => k182 hu a5
    let p6 := fun hu => k450 hu p4 a3 p5 a6
    let p7 := fun hu => k399 a0 hu p6 a5 a6
    let p8 := fun hu => k233 hu p0
    let p9 := of_not_ne (fun hu => k38 p7 hu p8)
    let p10 := fun hu => k229 p9 hu
    let p11 := fun hu => k425 hu p7 a5
    let p12 := of_not_ne (fun hu => k78 hu p10 p11)
    let p13 := fun hu => k237 hu p12
    let p14 := fun hu => k293 hu p12
    let p15 := fun hu => k298 hu p0
    let p16 := of_not_ne (fun hu => k74 p14 hu p15)
    let p17 := fun hu => k147 hu p16
    let p18 := fun hu => k226 p9 hu
    let p19 := fun hu => k449 hu p4 a3 a4 p5 a6
    let p20 := fun hu => k127 hu p3
    let p21 := of_not_ne (fun hu => k453 hu p17 p13 p18 p6 p19 p20 p0 a3 a4 a5)
    let p22 := fun hu => k123 p21 hu
    let p23 := fun hu => k106 hu p3
    let p24 := of_not_ne (fun hu => k2 a0 p23 hu)
    let p25 := fun hu => k104 p24 hu
    let p26 := of_not_ne (fun hu => k44 p22 hu p25)
    let p27 := fun hu => k235 hu p26
    let p28 := of_not_ne (fun hu => k41 p13 p27 hu)
    let p29 := fun hu => k142 hu p28
    let p30 := fun hu => k361 hu p29 p21 p12 p5 a6
    let p31 := fun hu => k241 p26 hu
    let p32 := fun hu => k421 hu p31 p29 a3 a4
    k86 p30 p32 p6
  have k455 : c 34 = 0 → c 3 = 0 → c 38 ≠ 2 → c 18 ≠ 0 → c 8 ≠ 0 → c 24 ≠ 0 → c 12 ≠ 1 → c 15 ≠ 1 → c 10 ≠ 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k403 a0 hu a4 a7)
    let p1 := fun hu => k142 hu p0
    let p2 := fun hu => k361 hu p1 a1 a0 a8 a9
    let p3 := of_not_ne (fun hu => k86 p2 hu a2)
    let p4 := fun hu => k236 p0 hu
    let p5 := of_not_ne (fun hu => k44 a3 hu p4)
    let p6 := fun hu => k241 p5 hu
    k421 p3 p6 p1 a5 a6
  have k456 : c 16 ≠ 0 → c 34 ≠ 0 → c 28 ≠ 1 → c 24 ≠ 1 → c 1 = 0 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k105 a4 hu
    let p1 := fun hu => k425 hu a0 a7
    let p2 := of_not_ne (fun hu => k78 a1 hu p1)
    let p3 := fun hu => k229 hu p2
    let p4 := of_not_ne (fun hu => k38 a0 p3 hu)
    let p5 := fun hu => k233 p4 hu
    let p6 := fun hu => k404 hu a2 p0 p5
    let p7 := fun hu => k294 hu p2
    let p8 := of_not_ne (fun hu => k74 p6 p7 hu)
    let p9 := fun hu => k279 hu p8
    let p10 := fun hu => k96 a4 hu
    let p11 := fun hu => k400 hu p9 a3 p10
    let p12 := of_not_ne (fun hu => k60 a5 a3 hu)
    let p13 := fun hu => k268 p12 hu
    let p14 := of_not_ne (fun hu => k86 p11 hu p13)
    let p15 := fun hu => k148 hu p8
    let p16 := of_not_ne (fun hu => k421 p14 hu p15 a5 a6)
    let p17 := fun hu => k241 hu p16
    let p18 := fun hu => k150 hu p14
    let p19 := of_not_ne (fun hu => k13 hu p18 p15)
    let p20 := fun hu => k140 p19 hu
    k372 a4 p17 p5 p15 p20 a7
  have k457 : c 3 = 0 → c 28 ≠ 1 → c 1 = 0 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k105 a2 hu
    let p1 := fun hu => k182 hu a5
    let p2 := fun hu => k450 hu a1 a3 p1 a6
    let p3 := fun hu => k102 a2 hu
    let p4 := fun hu => k99 a2 hu
    let p5 := fun hu => k220 hu a5
    let p6 := fun hu => k455 hu a0 p2 p3 p4 a3 a4 p5 p1 a6
    let p7 := fun hu => k96 a2 hu
    let p8 := fun hu => k325 hu p7 p1 a6
    let p9 := of_not_ne (fun hu => k456 hu p6 a1 p8 a2 a3 a4 a5)
    let p10 := fun hu => k231 p9 hu
    let p11 := fun hu => k108 hu a0
    let p12 := fun hu => k305 hu
    let p13 := fun hu => k186 hu a5
    let p14 := of_not_ne (fun hu => k28 p12 p13 hu)
    let p15 := fun hu => k185 p14 hu
    let p16 := of_not_ne (fun hu => k349 p9 hu p15)
    let p17 := fun hu => k115 hu p16
    let p18 := of_not_ne (fun hu => k5 p11 p17 hu)
    let p19 := fun hu => k119 p18 hu
    let p20 := of_not_ne (fun hu => k82 p10 hu p19)
    let p21 := fun hu => k264 hu p20
    let p22 := of_not_ne (fun hu => k56 p0 p21 hu)
    let p23 := fun hu => k262 p22 hu
    let p24 := of_not_ne (fun hu => k65 hu a1 p23)
    let p25 := fun hu => k404 hu a1 p0 p19
    let p26 := fun hu => k297 hu p20
    let p27 := of_not_ne (fun hu => k74 p25 p26 hu)
    let p28 := fun hu => k148 hu p27
    let p29 := fun hu => k9 a0 hu
    let p30 := of_not_ne (fun hu => k60 a3 p8 hu)
    let p31 := fun hu => k190 hu p30
    let p32 := of_not_ne (fun hu => k29 hu a4 p31)
    let p33 := fun hu => k194 p32 hu
    let p34 := of_not_ne (fun hu => k352 p24 p28 p21 hu p29 p2 p33 p31)
    let p35 := fun hu => k46 hu p34
    let p36 := fun hu => k400 hu p23 p8 p7
    let p37 := of_not_ne (fun hu => k86 p36 hu p2)
    let p38 := fun hu => k150 hu p37
    let p39 := of_not_ne (fun hu => k13 hu p38 p28)
    let p40 := fun hu => k140 p39 hu
    k372 a2 p35 p19 p28 p40 a5
  have k458 : c 2 = 2 → c 5 ≠ 2 → c 3 ≠ 0 → c 38 ≠ 2 → c 1 = 0 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k110 a0 hu
    let p1 := of_not_ne (fun hu => k8 a2 hu p0)
    let p2 := fun hu => k119 a0 hu
    let p3 := of_not_ne (fun hu => k383 a4 hu p2 a1 a2 a3 a5 a6)
    k127 p1 p3
  have k459 : c 36 ≠ 2 → c 5 ≠ 2 → c 28 ≠ 1 → c 1 = 0 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k182 hu a6
    let p1 := fun hu => k450 hu a2 a4 p0 a7
    let p2 := fun hu => k105 a3 hu
    let p3 := fun hu => k404 hu a2 p2 a0
    let p4 := fun hu => k457 hu a2 a3 a4 a5 a6 a7
    let p5 := fun hu => k440 hu p1 p3 a1 p4 a4 a5
    let p6 := fun hu => k458 hu a1 p4 p1 a3 a6 a7
    let p7 := of_not_ne (fun hu => k5 hu p5 p6)
    let p8 := fun hu => k117 p7 hu
    let p9 := of_not_ne (fun hu => k383 a3 hu a0 a1 p4 p1 a6 a7)
    let p10 := fun hu => k264 p9 hu
    k82 p8 p10 a0
  have k460 : c 5 ≠ 2 → c 28 ≠ 1 → c 1 = 0 → c 8 ≠ 2 → c 24 ≠ 0 → c 12 ≠ 1 → c 41 = 1 → c 4 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k459 hu a0 a1 a2 a4 a5 a6 a7)
    let p1 := fun hu => k265 hu p0
    let p2 := fun hu => k457 hu a1 a2 a4 a5 a6 a7
    let p3 := of_not_ne (fun hu => k394 a2 p1 hu p2)
    let p4 := fun hu => k241 p3 hu
    let p5 := fun hu => k421 hu p4 a0 a4 a5
    let p6 := fun hu => k182 hu a6
    let p7 := fun hu => k450 hu a1 a4 p6 a7
    let p8 := of_not_ne (fun hu => k86 hu p5 p7)
    let p9 := fun hu => k149 hu p8
    let p10 := of_not_ne (fun hu => k13 p9 hu a0)
    let p11 := fun hu => k147 p10 hu
    let p12 := of_not_ne (fun hu => k314 p0 p11 hu a6)
    let p13 := fun hu => k208 p12 hu
    let p14 := fun hu => k298 hu p0
    let p15 := of_not_ne (fun hu => k74 hu p11 p14)
    let p16 := fun hu => k293 p15 hu
    let p17 := fun hu => k220 hu a6
    let p18 := of_not_ne (fun hu => k378 a3 p0 a0 p13 hu p2 p16 p7 p17)
    let p19 := fun hu => k178 hu p12
    let p20 := of_not_ne (fun hu => k338 p18 p19 hu p2)
    let p21 := fun hu => k96 a2 hu
    let p22 := fun hu => k325 hu p21 p6 a7
    let p23 := of_not_ne (fun hu => k456 hu p16 a1 p22 a2 a4 a5 a6)
    let p24 := fun hu => k305 hu
    let p25 := fun hu => k186 hu a6
    let p26 := of_not_ne (fun hu => k28 p24 p25 hu)
    let p27 := fun hu => k185 p26 hu
    let p28 := of_not_ne (fun hu => k349 p23 hu p27)
    k115 p20 p28
  have k461 : c 41 = 1 → c 42 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k308 hu
    let p1 := fun hu => k273 hu a1
    let p2 := of_not_ne (fun hu => k61 hu p0 p1)
    let p3 := fun hu => k270 p2 hu
    let p4 := fun hu => k139 hu a1
    let p5 := fun hu => k419 hu a0 p4
    let p6 := of_not_ne (fun hu => k89 p3 hu p5)
    let p7 := fun hu => k136 hu p6
    let p8 := of_not_ne (fun hu => k12 hu p7 p4)
    let p9 := fun hu => k129 p8 hu
    let p10 := fun hu => k182 hu a0
    let p11 := of_not_ne (fun hu => k25 p9 p10 hu)
    let p12 := fun hu => k166 hu p11
    let p13 := fun hu => k154 hu p11
    let p14 := fun hu => k132 p8 hu
    let p15 := fun hu => k198 hu p6
    let p16 := of_not_ne (fun hu => k454 hu p12 p13 p14 p15 a0 p4)
    let p17 := fun hu => k96 p16 hu
    let p18 := of_not_ne (fun hu => k15 p17 hu p13)
    let p19 := fun hu => k159 p18 hu
    let p20 := of_not_ne (fun hu => k460 hu p19 p16 p12 p14 p15 a0 p4)
    let p21 := fun hu => k142 p20 hu
    let p22 := fun hu => k99 p16 hu
    let p23 := fun hu => k220 hu a0
    let p24 := fun hu => k403 hu p21 p22 p23
    let p25 := fun hu => k325 hu p17 p10 p4
    let p26 := of_not_ne (fun hu => k456 hu p24 p19 p25 p16 p14 p15 a0)
    let p27 := fun hu => k231 p26 hu
    let p28 := fun hu => k145 p20 hu
    let p29 := of_not_ne (fun hu => k60 p14 p25 hu)
    let p30 := fun hu => k268 p29 hu
    let p31 := fun hu => k395 hu p26 p30 a0 p4
    let p32 := fun hu => k305 hu
    let p33 := fun hu => k186 hu a0
    let p34 := of_not_ne (fun hu => k28 p32 p33 hu)
    let p35 := fun hu => k185 p34 hu
    let p36 := of_not_ne (fun hu => k349 p26 hu p35)
    let p37 := fun hu => k115 hu p36
    let p38 := of_not_ne (fun hu => k5 p31 p37 hu)
    let p39 := fun hu => k113 p38 hu
    let p40 := fun hu => k457 hu p19 p16 p14 p15 a0 p4
    let p41 := fun hu => k338 hu p39 p37 p40
    let p42 := fun hu => k390 hu p28 p41 p40
    let p43 := fun hu => k148 p20 hu
    let p44 := fun hu => k393 hu p42 p43 p21 p24 p30 a0 p4
    let p45 := fun hu => k119 p38 hu
    k82 p27 p44 p45
  have k462 : c 15 ≠ 1 → c 34 ≠ 1 → c 8 ≠ 0 → c 17 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k403 hu a3 a2 a0
    let p1 := of_not_ne (fun hu => k36 a4 a0 hu)
    let p2 := fun hu => k218 p1 hu
    k78 p0 a1 p2
  have k463 : c 28 ≠ 1 → c 36 ≠ 2 → c 1 = 0 → c 5 = 2 → c 38 ≠ 2 → c 24 ≠ 0 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k96 a2 hu
    let p1 := fun hu => k181 hu a6
    let p2 := fun hu => k99 a2 hu
    let p3 := fun hu => k105 a2 hu
    let p4 := fun hu => k404 hu a0 p3 a1
    let p5 := fun hu => k148 a3 hu
    let p6 := of_not_ne (fun hu => k74 p4 hu p5)
    let p7 := fun hu => k294 p6 hu
    let p8 := fun hu => k142 a3 hu
    let p9 := fun hu => k219 hu a6
    let p10 := of_not_ne (fun hu => k462 hu p7 p2 p8 p9)
    let p11 := fun hu => k168 hu p10
    let p12 := of_not_ne (fun hu => k19 p2 p11 hu)
    let p13 := fun hu => k166 p12 hu
    let p14 := of_not_ne (fun hu => k25 p1 hu p13)
    let p15 := fun hu => k153 hu p14
    let p16 := of_not_ne (fun hu => k15 p0 p15 hu)
    let p17 := fun hu => k160 p16 hu
    let p18 := of_not_ne (fun hu => k65 hu a0 p17)
    let p19 := fun hu => k280 p18 hu
    let p20 := fun hu => k157 p16 hu
    let p21 := of_not_ne (fun hu => k60 a5 hu p20)
    let p22 := fun hu => k267 p21 hu
    k86 p19 p22 a4
  have k464 : c 36 ≠ 2 → c 1 = 0 → c 5 = 2 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k463 hu a0 a1 a2 a4 a5 a6)
    let p1 := fun hu => k278 p0 hu
    let p2 := fun hu => k148 a2 hu
    let p3 := of_not_ne (fun hu => k74 hu p1 p2)
    let p4 := fun hu => k296 p3 hu
    let p5 := of_not_ne (fun hu => k82 p4 hu a0)
    let p6 := fun hu => k118 hu p5
    let p7 := fun hu => k232 hu p5
    let p8 := fun hu => k293 p3 hu
    let p9 := fun hu => k219 hu a6
    let p10 := fun hu => k99 a1 hu
    let p11 := fun hu => k181 hu a6
    let p12 := fun hu => k96 a1 hu
    let p13 := fun hu => k159 hu p0
    let p14 := of_not_ne (fun hu => k15 p12 p13 hu)
    let p15 := fun hu => k154 p14 hu
    let p16 := of_not_ne (fun hu => k25 p11 hu p15)
    let p17 := fun hu => k165 hu p16
    let p18 := of_not_ne (fun hu => k19 p10 p17 hu)
    let p19 := fun hu => k169 p18 hu
    let p20 := of_not_ne (fun hu => k36 p9 hu p19)
    let p21 := fun hu => k217 p20 hu
    let p22 := of_not_ne (fun hu => k78 p8 p21 hu)
    let p23 := fun hu => k230 hu p22
    let p24 := of_not_ne (fun hu => k38 hu p7 p23)
    let p25 := fun hu => k225 p24 hu
    let p26 := fun hu => k306 hu
    let p27 := fun hu => k222 p24 hu
    let p28 := fun hu => k214 p20 hu
    let p29 := of_not_ne (fun hu => k50 p27 p28 hu)
    let p30 := fun hu => k256 p29 hu
    let p31 := of_not_ne (fun hu => k64 p26 hu p30)
    let p32 := fun hu => k274 hu p31
    let p33 := of_not_ne (fun hu => k62 p25 p32 hu)
    let p34 := fun hu => k116 hu p33
    let p35 := of_not_ne (fun hu => k5 hu p6 p34)
    let p36 := fun hu => k108 p35 hu
    let p37 := fun hu => k105 a1 hu
    let p38 := fun hu => k261 hu p0
    let p39 := of_not_ne (fun hu => k56 p37 p38 hu)
    let p40 := fun hu => k128 hu p39
    let p41 := of_not_ne (fun hu => k8 p36 hu p40)
    let p42 := fun hu => k121 p41 hu
    let p43 := fun hu => k245 hu p33
    let p44 := fun hu => k111 p35 hu
    let p45 := fun hu => k365 hu p43 p44
    let p46 := of_not_ne (fun hu => k447 hu p45 p42 a4 p36 p34 a5 a3)
    let p47 := fun hu => k202 hu p46
    let p48 := of_not_ne (fun hu => k32 hu p42 p47)
    let p49 := fun hu => k203 p48 hu
    let p50 := fun hu => k281 p0 hu
    let p51 := of_not_ne (fun hu => k86 hu p50 a4)
    let p52 := fun hu => k285 hu p51
    let p53 := fun hu => k251 p46 hu
    let p54 := of_not_ne (fun hu => k70 p52 hu p53)
    let p55 := fun hu => k258 hu p54
    let p56 := fun hu => k145 a2 hu
    k52 p49 p55 p56
  have k465 : c 6 = 2 → c 28 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k160 a0 hu
    let p1 := of_not_ne (fun hu => k65 hu a1 p0)
    let p2 := fun hu => k280 p1 hu
    let p3 := fun hu => k157 a0 hu
    let p4 := of_not_ne (fun hu => k60 a3 hu p3)
    let p5 := fun hu => k267 p4 hu
    k86 p2 p5 a2
  have k466 : c 1 = 0 → c 5 = 2 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k464 hu a0 a1 a2 a3 a4 a5)
    let p1 := fun hu => k265 hu p0
    let p2 := fun hu => k145 a1 hu
    let p3 := fun hu => k99 a0 hu
    let p4 := fun hu => k181 hu a5
    let p5 := fun hu => k96 a0 hu
    let p6 := fun hu => k105 a0 hu
    let p7 := of_not_ne (fun hu => k56 p6 hu p1)
    let p8 := fun hu => k261 p7 hu
    let p9 := fun hu => k465 hu p8 a3 a4
    let p10 := of_not_ne (fun hu => k15 p5 hu p9)
    let p11 := fun hu => k153 p10 hu
    let p12 := of_not_ne (fun hu => k25 p4 p11 hu)
    let p13 := fun hu => k166 hu p12
    let p14 := of_not_ne (fun hu => k19 p3 hu p13)
    let p15 := fun hu => k168 p14 hu
    let p16 := fun hu => k142 a1 hu
    let p17 := fun hu => k219 hu a5
    let p18 := of_not_ne (fun hu => k462 p15 hu p3 p16 p17)
    let p19 := fun hu => k229 hu p18
    let p20 := fun hu => k233 hu p0
    let p21 := of_not_ne (fun hu => k38 hu p19 p20)
    let p22 := fun hu => k222 p21 hu
    let p23 := of_not_ne (fun hu => k36 p17 p15 hu)
    let p24 := fun hu => k215 p23 hu
    let p25 := of_not_ne (fun hu => k50 p22 hu p24)
    let p26 := of_not_ne (fun hu => k313 p25 p0 hu)
    let p27 := fun hu => k178 hu p26
    let p28 := of_not_ne (fun hu => k349 p21 hu p24)
    let p29 := fun hu => k115 hu p28
    let p30 := fun hu => k119 hu p0
    let p31 := of_not_ne (fun hu => k5 hu p29 p30)
    let p32 := fun hu => k108 p31 hu
    let p33 := fun hu => k338 hu p27 p29 p32
    let p34 := fun hu => k390 hu p2 p33 p32
    k394 a0 p1 p34 p32
  have k467 : c 8 ≠ 0 → c 15 ≠ 1 → c 23 ≠ 0 → c 18 ≠ 2 → c 8 ≠ 2 → c 31 ≠ 0 → c 28 ≠ 1 → c 5 = 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k19 a0 hu a4)
    let p1 := fun hu => k171 p0 hu
    let p2 := fun hu => k142 a7 hu
    let p3 := of_not_ne (fun hu => k41 hu p1 p2)
    let p4 := fun hu => k234 p3 hu
    let p5 := of_not_ne (fun hu => k44 p4 hu a3)
    let p6 := fun hu => k145 a7 hu
    let p7 := of_not_ne (fun hu => k462 a1 hu a0 p2 a8)
    let p8 := fun hu => k229 hu p7
    let p9 := fun hu => k294 hu p7
    let p10 := fun hu => k148 a7 hu
    let p11 := of_not_ne (fun hu => k74 hu p9 p10)
    let p12 := of_not_ne (fun hu => k404 p11 a6 a2 hu)
    let p13 := fun hu => k233 hu p12
    let p14 := of_not_ne (fun hu => k38 hu p8 p13)
    let p15 := fun hu => k222 p14 hu
    let p16 := of_not_ne (fun hu => k36 a8 a1 hu)
    let p17 := fun hu => k215 p16 hu
    let p18 := of_not_ne (fun hu => k50 p15 hu p17)
    let p19 := of_not_ne (fun hu => k313 p18 p12 hu)
    let p20 := fun hu => k178 hu p19
    let p21 := of_not_ne (fun hu => k349 p14 hu p17)
    let p22 := fun hu => k115 hu p21
    let p23 := fun hu => k119 hu p12
    let p24 := of_not_ne (fun hu => k5 hu p22 p23)
    let p25 := fun hu => k108 p24 hu
    let p26 := fun hu => k338 hu p20 p22 p25
    k390 p5 p6 p26 p25
  have k468 : c 15 ≠ 1 → c 23 = 1 → c 35 ≠ 0 → c 18 ≠ 2 → c 8 ≠ 2 → c 31 ≠ 0 → c 28 ≠ 1 → c 5 = 2 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
    let p0 := fun hu => k57 hu a1
    let p1 := of_not_ne (fun hu => k467 hu a0 p0 a3 a4 a5 a6 a7 a11)
    let p2 := fun hu => k170 p1 hu
    let p3 := fun hu => k142 a7 hu
    let p4 := of_not_ne (fun hu => k391 p2 a4 p3 hu a0)
    let p5 := fun hu => k228 hu p4
    let p6 := of_not_ne (fun hu => k41 p2 hu p3)
    let p7 := fun hu => k235 p6 hu
    let p8 := fun hu => k145 a7 hu
    let p9 := of_not_ne (fun hu => k44 hu p7 a3)
    let p10 := fun hu => k123 hu p9
    let p11 := fun hu => k443 hu p7 p8 p10
    let p12 := fun hu => k240 p9 hu
    let p13 := of_not_ne (fun hu => k52 p12 hu p8)
    let p14 := fun hu => k258 p13 hu
    let p15 := of_not_ne (fun hu => k70 a5 p14 hu)
    let p16 := fun hu => k251 hu p15
    let p17 := fun hu => k127 hu a1
    let p18 := of_not_ne (fun hu => k8 p10 p17 hu)
    let p19 := of_not_ne (fun hu => k355 p11 p16 p18 hu a2)
    let p20 := fun hu => k110 hu p18
    let p21 := of_not_ne (fun hu => k444 hu a2 p16 p11 p10 p20)
    let p22 := of_not_ne (fun hu => k445 p19 p21 hu)
    let p23 := fun hu => k226 hu p22
    let p24 := of_not_ne (fun hu => k38 p5 p23 hu)
    let p25 := fun hu => k117 p19 hu
    let p26 := fun hu => k264 a1 hu
    let p27 := of_not_ne (fun hu => k82 p25 p26 hu)
    k233 p24 p27
  have k469 : c 23 = 1 → c 35 ≠ 0 → c 18 ≠ 2 → c 8 ≠ 2 → c 31 ≠ 0 → c 28 ≠ 1 → c 5 = 2 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => k468 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
    let p1 := fun hu => k168 hu p0
    let p2 := of_not_ne (fun hu => k19 hu p1 a3)
    let p3 := fun hu => k170 p2 hu
    let p4 := fun hu => k142 a6 hu
    let p5 := of_not_ne (fun hu => k41 p3 hu p4)
    let p6 := fun hu => k235 p5 hu
    let p7 := fun hu => k145 a6 hu
    let p8 := of_not_ne (fun hu => k44 hu p6 a2)
    let p9 := fun hu => k123 hu p8
    let p10 := fun hu => k443 hu p6 p7 p9
    let p11 := fun hu => k240 p8 hu
    let p12 := of_not_ne (fun hu => k52 p11 hu p7)
    let p13 := fun hu => k258 p12 hu
    let p14 := of_not_ne (fun hu => k70 a4 p13 hu)
    let p15 := fun hu => k251 hu p14
    let p16 := fun hu => k127 hu a0
    let p17 := of_not_ne (fun hu => k8 p9 p16 hu)
    let p18 := of_not_ne (fun hu => k355 p10 p15 p17 hu a1)
    let p19 := fun hu => k110 hu p17
    let p20 := of_not_ne (fun hu => k444 hu a1 p15 p10 p9 p19)
    let p21 := of_not_ne (fun hu => k445 p18 p20 hu)
    let p22 := fun hu => k226 hu p21
    let p23 := fun hu => k117 p18 hu
    let p24 := fun hu => k264 a0 hu
    let p25 := of_not_ne (fun hu => k82 p23 p24 hu)
    let p26 := fun hu => k233 hu p25
    let p27 := of_not_ne (fun hu => k38 hu p22 p26)
    let p28 := fun hu => k214 p0 hu
    let p29 := fun hu => k306 hu
    let p30 := fun hu => k274 p21 hu
    let p31 := of_not_ne (fun hu => k64 p29 p30 hu)
    let p32 := fun hu => k256 hu p31
    let p33 := of_not_ne (fun hu => k50 hu p28 p32)
    k222 p27 p33
  have k470 : c 36 = 2 → c 20 ≠ 2 → c 13 ≠ 1 → c 21 ≠ 1 → c 3 ≠ 0 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k119 hu a0
    let p1 := of_not_ne (fun hu => k447 a1 hu a2 a6 a4 p0 a7 a5)
    let p2 := of_not_ne (fun hu => k446 p1 a2 hu a4 p0)
    let p3 := fun hu => k226 hu p2
    let p4 := fun hu => k233 hu a0
    let p5 := of_not_ne (fun hu => k38 hu p3 p4)
    let p6 := fun hu => k222 p5 hu
    let p7 := fun hu => k306 hu
    let p8 := fun hu => k274 p2 hu
    let p9 := of_not_ne (fun hu => k64 p7 p8 hu)
    let p10 := fun hu => k256 hu p9
    k50 p6 a3 p10
  have k471 : c 15 = 1 → c 36 ≠ 0 → c 3 ≠ 0 → c 18 ≠ 2 → c 8 ≠ 2 → c 31 ≠ 0 → c 5 = 2 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k168 hu a0
    let p1 := of_not_ne (fun hu => k19 hu p0 a4)
    let p2 := fun hu => k170 p1 hu
    let p3 := fun hu => k142 a6 hu
    let p4 := of_not_ne (fun hu => k41 p2 hu p3)
    let p5 := fun hu => k235 p4 hu
    let p6 := of_not_ne (fun hu => k44 hu p5 a3)
    let p7 := fun hu => k240 p6 hu
    let p8 := fun hu => k145 a6 hu
    let p9 := of_not_ne (fun hu => k52 p7 hu p8)
    let p10 := fun hu => k258 p9 hu
    let p11 := of_not_ne (fun hu => k70 a5 p10 hu)
    let p12 := fun hu => k193 hu p11
    let p13 := of_not_ne (fun hu => k29 hu a7 p12)
    let p14 := fun hu => k194 p13 hu
    let p15 := fun hu => k251 hu p11
    let p16 := fun hu => k452 a6 hu a2 p2
    let p17 := fun hu => k214 a0 hu
    let p18 := fun hu => k470 hu p15 p16 p17 a2 a7 a8 a9
    let p19 := of_not_ne (fun hu => k82 a1 hu p18)
    let p20 := fun hu => k232 hu p19
    let p21 := fun hu => k297 hu p19
    let p22 := fun hu => k148 a6 hu
    let p23 := of_not_ne (fun hu => k74 hu p21 p22)
    let p24 := fun hu => k293 p23 hu
    let p25 := fun hu => k217 a0 hu
    let p26 := of_not_ne (fun hu => k78 p24 p25 hu)
    let p27 := fun hu => k230 hu p26
    let p28 := of_not_ne (fun hu => k38 hu p20 p27)
    let p29 := fun hu => k225 p28 hu
    let p30 := fun hu => k306 hu
    let p31 := fun hu => k222 p28 hu
    let p32 := of_not_ne (fun hu => k50 p31 p17 hu)
    let p33 := fun hu => k256 p32 hu
    let p34 := of_not_ne (fun hu => k64 p30 hu p33)
    let p35 := fun hu => k274 hu p34
    let p36 := of_not_ne (fun hu => k62 p29 p35 hu)
    let p37 := fun hu => k116 hu p36
    let p38 := of_not_ne (fun hu => k444 hu p14 p15 p16 a2 p37)
    k446 p38 p16 p35 a2 p37
  have k472 : c 36 ≠ 2 → c 21 ≠ 2 → c 15 ≠ 1 → c 36 ≠ 0 → c 23 ≠ 1 → c 18 ≠ 2 → c 8 ≠ 2 → c 1 ≠ 0 → c 33 ≠ 2 → c 17 ≠ 2 → c 12 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => k82 a3 hu a0)
    let p1 := fun hu => k297 hu p0
    let p2 := of_not_ne (fun hu => k74 hu p1 a8)
    let p3 := fun hu => k293 p2 hu
    let p4 := of_not_ne (fun hu => k391 hu a6 a9 p3 a2)
    let p5 := fun hu => k234 p4 hu
    let p6 := fun hu => k232 hu p0
    let p7 := fun hu => k432 hu p6 a1
    let p8 := fun hu => k321 hu a5 a4 a7
    let p9 := of_not_ne (fun hu => k431 p7 a5 hu p8 a4 a0 a7 a10)
    let p10 := fun hu => k241 hu p9
    k44 p5 p10 a5
  have k473 : c 16 = 0 → c 36 = 2 → c 21 ≠ 2 → c 15 ≠ 1 → c 3 ≠ 0 → c 18 ≠ 2 → c 8 ≠ 2 → c 31 ≠ 0 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k228 a0 hu
    let p1 := of_not_ne (fun hu => k391 hu a6 a8 p0 a3)
    let p2 := fun hu => k234 p1 hu
    let p3 := of_not_ne (fun hu => k44 p2 hu a5)
    let p4 := fun hu => k222 a0 hu
    let p5 := of_not_ne (fun hu => k50 p4 hu a2)
    let p6 := of_not_ne (fun hu => k313 p5 a1 hu)
    let p7 := fun hu => k208 p6 hu
    let p8 := fun hu => k178 hu p6
    let p9 := of_not_ne (fun hu => k349 a0 hu a2)
    let p10 := fun hu => k115 hu p9
    let p11 := fun hu => k338 hu p8 p10 a4
    let p12 := fun hu => k376 hu a7 p7 p11
    k390 p3 p12 p11 a4
  have k474 : c 6 = 1 → c 28 ≠ 1 → c 5 = 2 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → c 42 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k156 a0 hu
    let p1 := of_not_ne (fun hu => k60 a5 p0 hu)
    let p2 := fun hu => k190 hu p1
    let p3 := of_not_ne (fun hu => k29 hu a3 p2)
    let p4 := fun hu => k194 p3 hu
    let p5 := fun hu => k461 hu a6
    let p6 := fun hu => k304 hu a6
    let p7 := of_not_ne (fun hu => k91 hu p5 p6)
    let p8 := fun hu => k466 hu a2 a3 a4 a5 p7
    let p9 := fun hu => k97 hu a0
    let p10 := of_not_ne (fun hu => k2 p8 p9 hu)
    let p11 := fun hu => k104 p10 hu
    let p12 := fun hu => k101 p10 hu
    let p13 := fun hu => k153 a0 hu
    let p14 := fun hu => k139 hu a6
    let p15 := fun hu => k449 hu a1 a5 a3 p13 p14
    let p16 := fun hu => k219 hu p7
    let p17 := fun hu => k469 hu p4 p11 p12 p15 a1 a2 a3 a4 a5 p16
    let p18 := fun hu => k107 p10 hu
    let p19 := of_not_ne (fun hu => k56 hu p17 p18)
    let p20 := fun hu => k126 hu p19
    let p21 := fun hu => k263 p19 hu
    let p22 := fun hu => k471 hu p21 p20 p11 p12 p15 a2 a3 a4 a5
    let p23 := of_not_ne (fun hu => k36 p16 p22 hu)
    let p24 := fun hu => k215 p23 hu
    let p25 := fun hu => k148 a2 hu
    let p26 := fun hu => k142 a2 hu
    let p27 := of_not_ne (fun hu => k472 hu p24 p22 p21 p17 p11 p12 p8 p25 p26 a3)
    let p28 := fun hu => k473 hu p27 p24 p22 p20 p11 p12 p15 p26
    let p29 := fun hu => k233 hu p27
    let p30 := of_not_ne (fun hu => k38 p28 hu p29)
    let p31 := fun hu => k229 p30 hu
    let p32 := of_not_ne (fun hu => k462 p22 p31 hu p26 p16)
    let p33 := fun hu => k170 p32 hu
    let p34 := fun hu => k452 a2 hu p20 p33
    let p35 := fun hu => k223 p30 hu
    let p36 := of_not_ne (fun hu => k470 p27 hu p34 p35 p20 a3 a4 a5)
    let p37 := fun hu => k202 hu p36
    let p38 := of_not_ne (fun hu => k32 hu p34 p37)
    let p39 := fun hu => k203 p38 hu
    let p40 := fun hu => k251 p36 hu
    let p41 := of_not_ne (fun hu => k70 p15 hu p40)
    let p42 := fun hu => k258 hu p41
    let p43 := fun hu => k145 a2 hu
    k52 p39 p42 p43
  have k475 : c 31 = 0 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k285 a0 hu
    let p1 := of_not_ne (fun hu => k86 p0 hu a2)
    let p2 := fun hu => k267 hu p1
    let p3 := fun hu => k191 hu a0
    let p4 := of_not_ne (fun hu => k29 p3 a1 hu)
    let p5 := fun hu => k190 p4 hu
    k60 a3 p2 p5
  have k476 : c 16 = 1 → c 13 ≠ 0 → c 36 = 2 → c 15 ≠ 1 → c 3 ≠ 0 → c 5 = 2 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k229 a0 hu
    let p1 := fun hu => k142 a5 hu
    let p2 := of_not_ne (fun hu => k462 a3 p0 hu p1 a9)
    let p3 := fun hu => k170 p2 hu
    let p4 := fun hu => k452 a5 hu a4 p3
    let p5 := of_not_ne (fun hu => k32 a1 p4 hu)
    let p6 := fun hu => k223 a0 hu
    let p7 := of_not_ne (fun hu => k470 a2 hu p4 p6 a4 a6 a7 a8)
    k202 p5 p7
  have k477 : c 16 = 0 → c 36 = 2 → c 21 ≠ 2 → c 8 ≠ 2 → c 15 ≠ 1 → c 3 ≠ 0 → c 1 ≠ 0 → c 17 ≠ 2 → c 31 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k473 a0 a1 a2 a4 a5 hu a3 a8 a7)
    let p1 := fun hu => k104 hu p0
    let p2 := of_not_ne (fun hu => k2 a6 hu p1)
    let p3 := fun hu => k228 a0 hu
    let p4 := of_not_ne (fun hu => k391 hu a3 a7 p3 a4)
    let p5 := fun hu => k170 hu p4
    let p6 := of_not_ne (fun hu => k19 p5 hu a3)
    k100 p2 p6
  have k478 : c 36 = 2 → c 15 ≠ 1 → c 3 ≠ 0 → c 1 ≠ 0 → c 5 = 2 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k475 hu a5 a6 a7
    let p1 := of_not_ne (fun hu => k36 a8 a1 hu)
    let p2 := fun hu => k215 p1 hu
    let p3 := fun hu => k169 hu p1
    let p4 := fun hu => k142 a4 hu
    let p5 := fun hu => k477 hu a0 p2 p3 a1 a2 a3 p4 p0
    let p6 := fun hu => k233 hu a0
    let p7 := of_not_ne (fun hu => k38 p5 hu p6)
    let p8 := of_not_ne (fun hu => k476 p7 hu a0 a1 a2 a4 a5 a6 a7 a8)
    let p9 := fun hu => k203 p8 hu
    let p10 := fun hu => k145 a4 hu
    let p11 := of_not_ne (fun hu => k52 p9 hu p10)
    let p12 := fun hu => k258 p11 hu
    let p13 := fun hu => k33 p8 hu
    let p14 := fun hu => k226 p7 hu
    let p15 := fun hu => k119 hu a0
    let p16 := fun hu => k446 hu p13 p14 a2 p15
    let p17 := of_not_ne (fun hu => k447 hu p16 p13 a6 a2 p15 a7 a5)
    let p18 := fun hu => k251 p17 hu
    k70 p0 p12 p18
  have k479 : c 15 ≠ 1 → c 36 ≠ 0 → c 3 ≠ 0 → c 23 ≠ 1 → c 1 ≠ 0 → c 5 = 2 → c 12 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 0 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k36 a9 a0 hu)
    let p1 := fun hu => k169 hu p0
    let p2 := fun hu => k142 a5 hu
    let p3 := fun hu => k478 hu a0 a2 a4 a5 a6 a7 a8 a9
    let p4 := of_not_ne (fun hu => k82 a1 hu p3)
    let p5 := fun hu => k297 hu p4
    let p6 := fun hu => k148 a5 hu
    let p7 := of_not_ne (fun hu => k74 hu p5 p6)
    let p8 := fun hu => k293 p7 hu
    let p9 := of_not_ne (fun hu => k391 hu p1 p2 p8 a0)
    let p10 := fun hu => k170 hu p9
    let p11 := fun hu => k215 p0 hu
    let p12 := of_not_ne (fun hu => k472 p3 p11 a0 a1 a3 hu p1 a4 p6 p2 a6)
    let p13 := fun hu => k104 hu p12
    let p14 := of_not_ne (fun hu => k2 a4 hu p13)
    let p15 := fun hu => k100 p14 hu
    k19 p10 p15 p1
  have k480 : c 13 ≠ 1 → c 14 ≠ 2 → c 2 ≠ 2 → c 3 ≠ 0 → c 22 ≠ 2 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k447 hu a1 a0 a5 a3 a2 a7 a6)
    let p1 := fun hu => k202 hu p0
    let p2 := of_not_ne (fun hu => k32 hu a0 p1)
    let p3 := fun hu => k203 p2 hu
    let p4 := fun hu => k475 hu a6 a5 a7
    let p5 := fun hu => k251 p0 hu
    let p6 := of_not_ne (fun hu => k70 p4 hu p5)
    let p7 := fun hu => k258 hu p6
    k52 p3 p7 a4
  have k481 : c 23 = 0 → c 3 ≠ 0 → c 36 ≠ 2 → c 15 = 1 → c 5 = 2 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k105 hu a0
    let p1 := fun hu => k263 a0 hu
    let p2 := of_not_ne (fun hu => k82 p1 hu a2)
    let p3 := fun hu => k232 hu p2
    let p4 := fun hu => k297 hu p2
    let p5 := fun hu => k148 a4 hu
    let p6 := of_not_ne (fun hu => k74 hu p4 p5)
    let p7 := fun hu => k293 p6 hu
    let p8 := fun hu => k217 a3 hu
    let p9 := of_not_ne (fun hu => k78 p7 p8 hu)
    let p10 := fun hu => k230 hu p9
    let p11 := of_not_ne (fun hu => k38 hu p3 p10)
    let p12 := fun hu => k225 p11 hu
    let p13 := fun hu => k306 hu
    let p14 := fun hu => k222 p11 hu
    let p15 := fun hu => k214 a3 hu
    let p16 := of_not_ne (fun hu => k50 p14 p15 hu)
    let p17 := fun hu => k256 p16 hu
    let p18 := of_not_ne (fun hu => k64 p13 hu p17)
    let p19 := fun hu => k274 hu p18
    let p20 := of_not_ne (fun hu => k62 p12 p19 hu)
    let p21 := fun hu => k245 hu p20
    let p22 := fun hu => k57 a0 hu
    let p23 := fun hu => k317 hu a1 a2 p22
    let p24 := fun hu => k116 hu p20
    let p25 := of_not_ne (fun hu => k5 hu p23 p24)
    let p26 := fun hu => k111 p25 hu
    let p27 := fun hu => k365 hu p21 p26
    let p28 := fun hu => k145 a4 hu
    let p29 := of_not_ne (fun hu => k480 hu p27 p24 a1 p28 a5 a6 a7)
    let p30 := of_not_ne (fun hu => k443 p29 hu p28 a1)
    let p31 := fun hu => k103 hu p30
    let p32 := of_not_ne (fun hu => k2 p0 p31 hu)
    let p33 := fun hu => k46 p30 hu
    let p34 := fun hu => k475 hu a6 a5 a7
    let p35 := of_not_ne (fun hu => k471 a3 p1 a1 p33 hu p34 a4 a6 a5 a7)
    k101 p32 p35
  have k482 : c 13 = 1 → c 23 ≠ 0 → c 3 ≠ 0 → c 8 ≠ 1 → c 5 = 2 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k145 a4 hu
    let p1 := of_not_ne (fun hu => k443 a0 hu p0 a2)
    let p2 := fun hu => k103 hu p1
    let p3 := of_not_ne (fun hu => k452 a4 a0 a2 hu)
    let p4 := fun hu => k170 hu p3
    let p5 := of_not_ne (fun hu => k19 p4 a3 hu)
    let p6 := fun hu => k101 hu p5
    let p7 := of_not_ne (fun hu => k2 hu p2 p6)
    let p8 := fun hu => k96 p7 hu
    let p9 := fun hu => k121 hu a0
    let p10 := of_not_ne (fun hu => k8 a2 p9 hu)
    let p11 := fun hu => k128 p10 hu
    let p12 := of_not_ne (fun hu => k56 a1 hu p11)
    let p13 := fun hu => k261 p12 hu
    let p14 := fun hu => k465 hu p13 a5 a7
    let p15 := of_not_ne (fun hu => k15 p8 hu p14)
    let p16 := fun hu => k153 p15 hu
    let p17 := fun hu => k166 p5 hu
    let p18 := of_not_ne (fun hu => k25 hu p16 p17)
    let p19 := fun hu => k129 hu p18
    let p20 := fun hu => k156 p15 hu
    let p21 := of_not_ne (fun hu => k60 a7 p20 hu)
    let p22 := fun hu => k134 hu p21
    let p23 := of_not_ne (fun hu => k12 p19 hu p22)
    let p24 := fun hu => k138 p23 hu
    let p25 := fun hu => k474 p15 p13 a4 a6 a5 a7 hu
    let p26 := of_not_ne (fun hu => k93 hu p24 p25)
    let p27 := fun hu => k272 hu p26
    let p28 := fun hu => k308 hu
    let p29 := fun hu => k190 hu p21
    let p30 := of_not_ne (fun hu => k29 hu a6 p29)
    let p31 := fun hu => k197 p30 hu
    let p32 := fun hu => k136 p23 hu
    let p33 := of_not_ne (fun hu => k89 p31 p32 hu)
    let p34 := fun hu => k271 hu p33
    k61 p27 p28 p34
  have k483 : c 4 = 1 → c 40 ≠ 0 → c 42 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k138 a0 hu
    let p1 := of_not_ne (fun hu => k93 hu p0 a2)
    let p2 := fun hu => k272 hu p1
    let p3 := fun hu => k308 hu
    let p4 := fun hu => k136 a0 hu
    let p5 := of_not_ne (fun hu => k89 a1 p4 hu)
    let p6 := fun hu => k271 hu p5
    k61 p2 p3 p6
  have k484 : c 16 = 0 → c 13 ≠ 1 → c 3 ≠ 0 → c 21 ≠ 1 → c 22 ≠ 2 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k222 a0 hu
    let p2 := of_not_ne (fun hu => k50 p1 a3 hu)
    let p3 := fun hu => k256 p2 hu
    let p4 := of_not_ne (fun hu => k64 p0 hu p3)
    let p5 := fun hu => k274 hu p4
    let p6 := fun hu => k225 a0 hu
    let p7 := of_not_ne (fun hu => k62 p6 p5 hu)
    let p8 := fun hu => k116 hu p7
    let p9 := fun hu => k446 hu a1 p5 a2 p8
    k480 a1 p9 p8 a2 a4 a5 a6 a7
  have k485 : c 6 = 1 → c 42 ≠ 2 → c 10 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k153 a0 hu
    let p1 := of_not_ne (fun hu => k25 hu p0 a2)
    let p2 := fun hu => k129 hu p1
    let p3 := fun hu => k156 a0 hu
    let p4 := of_not_ne (fun hu => k60 a4 p3 hu)
    let p5 := fun hu => k134 hu p4
    let p6 := of_not_ne (fun hu => k12 p2 hu p5)
    let p7 := fun hu => k190 hu p4
    let p8 := of_not_ne (fun hu => k29 hu a3 p7)
    let p9 := fun hu => k197 p8 hu
    k483 p6 p9 a1
  have k486 : c 33 = 0 → c 16 ≠ 0 → c 36 ≠ 2 → c 34 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k296 a0 hu
    let p1 := of_not_ne (fun hu => k82 p0 hu a2)
    let p2 := fun hu => k232 hu p1
    let p3 := fun hu => k293 a0 hu
    let p4 := of_not_ne (fun hu => k78 p3 a3 hu)
    let p5 := fun hu => k230 hu p4
    k38 a1 p2 p5
  have k487 : c 1 ≠ 0 → c 35 ≠ 0 → c 28 ≠ 1 → c 23 ≠ 0 → c 36 ≠ 2 → c 15 ≠ 0 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k465 hu a2 a6 a8
    let p1 := fun hu => k369 hu p0 a0 a2
    let p2 := of_not_ne (fun hu => k56 a3 hu p1)
    let p3 := fun hu => k106 hu p2
    let p4 := of_not_ne (fun hu => k2 a0 p3 hu)
    let p5 := fun hu => k104 p4 hu
    let p6 := fun hu => k101 p4 hu
    let p7 := fun hu => k475 hu a7 a6 a8
    let p8 := of_not_ne (fun hu => k422 p2 hu a3 a6 a4 a0 a8 a7)
    k469 p2 a1 p5 p6 p7 a2 p8 a7 a6 a8 a5
  have k488 : c 1 = 0 → c 6 ≠ 2 → c 15 = 1 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k96 a0 hu
    let p1 := of_not_ne (fun hu => k15 p0 hu a1)
    let p2 := fun hu => k153 p1 hu
    let p3 := fun hu => k99 a0 hu
    let p4 := fun hu => k168 hu a2
    let p5 := of_not_ne (fun hu => k19 p3 p4 hu)
    let p6 := fun hu => k166 p5 hu
    let p7 := of_not_ne (fun hu => k25 hu p2 p6)
    let p8 := fun hu => k181 p7 hu
    let p9 := fun hu => k220 a2 hu
    let p10 := of_not_ne (fun hu => k485 p1 hu p6 a3 a4)
    let p11 := fun hu => k304 hu p10
    k91 p8 p9 p11
  have k489 : c 28 ≠ 1 → c 23 ≠ 0 → c 36 ≠ 2 → c 15 = 1 → c 22 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k465 hu a0 a7 a9
    let p1 := fun hu => k488 hu p0 a3 a8 a9
    let p2 := fun hu => k37 hu a3
    let p3 := of_not_ne (fun hu => k487 p1 hu a0 a1 a2 p2 a7 a8 a9)
    let p4 := fun hu => k299 p3 hu
    let p5 := fun hu => k312 hu
    let p6 := of_not_ne (fun hu => k85 p4 p5 hu)
    let p7 := fun hu => k212 hu p6
    let p8 := fun hu => k369 hu p0 p1 a0
    let p9 := of_not_ne (fun hu => k56 a1 hu p8)
    let p10 := fun hu => k127 hu p9
    let p11 := of_not_ne (fun hu => k8 a6 p10 hu)
    let p12 := fun hu => k110 hu p11
    k480 a5 p7 p12 a6 a4 a7 a8 a9
  have k490 : c 28 = 1 → c 17 ≠ 0 → c 33 ≠ 0 → c 36 ≠ 2 → c 26 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 31 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k281 a0 hu
    let p1 := of_not_ne (fun hu => k86 hu p0 a8)
    let p2 := fun hu => k149 hu p1
    let p3 := fun hu => k278 a0 hu
    let p4 := of_not_ne (fun hu => k74 a2 p3 hu)
    let p5 := fun hu => k148 hu p4
    let p6 := of_not_ne (fun hu => k13 p2 hu p5)
    let p7 := fun hu => k144 p6 hu
    let p8 := fun hu => k315 hu a1 p7 p5
    let p9 := fun hu => k261 hu a0
    let p10 := fun hu => k396 hu a6 p9 a3 a4
    k438 a5 p8 a7 p7 p10 a6
  have k491 : c 33 = 0 → c 23 = 0 → c 36 ≠ 2 → c 15 = 1 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k105 hu a1
    let p1 := fun hu => k146 hu a0
    let p2 := fun hu => k126 hu a1
    let p3 := fun hu => k481 a1 p2 a2 a3 hu a4 a5 a6
    let p4 := of_not_ne (fun hu => k13 p1 hu p3)
    let p5 := fun hu => k141 p4 hu
    let p6 := fun hu => k293 a0 hu
    let p7 := fun hu => k217 a3 hu
    let p8 := of_not_ne (fun hu => k78 p6 p7 hu)
    let p9 := fun hu => k239 hu p8
    let p10 := of_not_ne (fun hu => k41 hu p5 p9)
    let p11 := fun hu => k170 hu p10
    let p12 := fun hu => k168 hu a3
    let p13 := of_not_ne (fun hu => k19 p11 p12 hu)
    let p14 := fun hu => k101 hu p13
    let p15 := of_not_ne (fun hu => k2 p0 hu p14)
    let p16 := fun hu => k103 p15 hu
    let p17 := of_not_ne (fun hu => k333 p10 p16 hu p3)
    let p18 := fun hu => k54 p17 hu
    let p19 := fun hu => k443 hu p16 p18 p2
    let p20 := of_not_ne (fun hu => k486 a0 hu a2 p7)
    let p21 := fun hu => k225 p20 hu
    let p22 := fun hu => k306 hu
    let p23 := fun hu => k222 p20 hu
    let p24 := fun hu => k214 a3 hu
    let p25 := of_not_ne (fun hu => k50 p23 p24 hu)
    let p26 := fun hu => k256 p25 hu
    let p27 := of_not_ne (fun hu => k64 p22 hu p26)
    let p28 := fun hu => k274 hu p27
    let p29 := of_not_ne (fun hu => k62 p21 p28 hu)
    let p30 := fun hu => k245 hu p29
    let p31 := fun hu => k57 a1 hu
    let p32 := fun hu => k317 hu p2 a2 p31
    let p33 := fun hu => k116 hu p29
    let p34 := of_not_ne (fun hu => k5 hu p32 p33)
    let p35 := fun hu => k111 p34 hu
    let p36 := fun hu => k365 hu p30 p35
    k480 p19 p36 p33 p2 p18 a4 a5 a6
  have k492 : c 23 = 0 → c 36 ≠ 2 → c 15 = 1 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k217 a2 hu
    let p1 := fun hu => k491 hu a0 a1 a2 a3 a4 a5
    let p2 := fun hu => k263 a0 hu
    let p3 := of_not_ne (fun hu => k82 p2 hu a1)
    let p4 := fun hu => k297 hu p3
    let p5 := of_not_ne (fun hu => k74 p1 p4 hu)
    let p6 := fun hu => k295 p5 hu
    let p7 := of_not_ne (fun hu => k78 hu p0 p6)
    let p8 := fun hu => k228 hu p7
    let p9 := fun hu => k232 hu p3
    let p10 := of_not_ne (fun hu => k38 p8 p9 hu)
    let p11 := fun hu => k227 p10 hu
    let p12 := fun hu => k237 hu p7
    let p13 := fun hu => k260 a0 hu
    let p14 := fun hu => k279 hu p5
    let p15 := of_not_ne (fun hu => k65 p13 hu p14)
    let p16 := fun hu => k281 p15 hu
    let p17 := of_not_ne (fun hu => k86 hu p16 a3)
    let p18 := fun hu => k149 hu p17
    let p19 := fun hu => k126 hu a0
    let p20 := fun hu => k481 a0 p19 a1 a2 hu a3 a4 a5
    let p21 := of_not_ne (fun hu => k13 p18 hu p20)
    let p22 := fun hu => k144 p21 hu
    let p23 := fun hu => k315 hu p12 p22 p20
    let p24 := fun hu => k57 a0 hu
    let p25 := fun hu => k105 hu a0
    k431 p11 p23 p22 p19 p24 a1 p25 a4
  have k493 : c 23 ≠ 1 → c 26 ≠ 2 → c 17 ≠ 0 → c 33 ≠ 0 → c 3 ≠ 0 → c 36 ≠ 2 → c 15 = 1 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k492 hu a5 a6 a7 a8 a9
    let p1 := fun hu => k475 hu a8 a7 a9
    let p2 := fun hu => k396 hu a4 a0 a5 a1
    let p3 := of_not_ne (fun hu => k56 p0 a0 hu)
    let p4 := fun hu => k128 hu p3
    let p5 := of_not_ne (fun hu => k8 a4 hu p4)
    let p6 := fun hu => k121 p5 hu
    let p7 := fun hu => k376 hu p1 p2 p6
    let p8 := of_not_ne (fun hu => k489 hu p0 a5 a6 p7 p6 a4 a7 a8 a9)
    k490 p8 a2 a3 a5 a1 p6 a4 p1 a7
  have k494 : c 23 = 1 → c 5 ≠ 2 → c 36 ≠ 2 → c 15 = 1 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k57 hu a0
    let p1 := of_not_ne (fun hu => k422 a0 a1 p0 a4 a2 hu a6 a5)
    let p2 := fun hu => k261 a0 hu
    let p3 := fun hu => k465 hu p2 a4 a6
    k488 p1 p3 a3 a5 a6
  have k495 : c 16 ≠ 0 → c 3 ≠ 0 → c 33 ≠ 1 → c 36 ≠ 2 → c 15 = 1 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k217 a4 hu
    let p1 := fun hu => k486 hu a0 a3 p0
    let p2 := of_not_ne (fun hu => k74 p1 a2 hu)
    let p3 := fun hu => k148 hu p2
    let p4 := fun hu => k440 hu a5 p1 p3 a1 a7 a6
    let p5 := fun hu => k494 hu p3 a3 a4 a5 a6 a7
    let p6 := fun hu => k295 p2 hu
    let p7 := of_not_ne (fun hu => k78 hu p0 p6)
    let p8 := fun hu => k237 hu p7
    let p9 := of_not_ne (fun hu => k493 p5 hu p8 p1 a1 a3 a4 a5 a6 a7)
    let p10 := fun hu => k116 hu p9
    let p11 := of_not_ne (fun hu => k5 hu p4 p10)
    let p12 := fun hu => k117 p11 hu
    let p13 := fun hu => k227 hu p9
    let p14 := of_not_ne (fun hu => k38 a0 hu p13)
    let p15 := fun hu => k232 p14 hu
    k82 p12 p15 a3
  have k496 : c 3 ≠ 0 → c 33 ≠ 1 → c 36 ≠ 2 → c 15 = 1 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k492 hu a2 a3 a4 a5 a6
    let p1 := of_not_ne (fun hu => k495 hu a0 a1 a2 a3 a4 a5 a6)
    let p2 := fun hu => k231 p1 hu
    let p3 := of_not_ne (fun hu => k82 p2 hu a2)
    let p4 := fun hu => k264 hu p3
    let p5 := of_not_ne (fun hu => k56 p0 p4 hu)
    let p6 := fun hu => k128 hu p5
    let p7 := of_not_ne (fun hu => k8 a0 hu p6)
    let p8 := fun hu => k124 p7 hu
    let p9 := fun hu => k121 p7 hu
    let p10 := fun hu => k306 hu
    let p11 := fun hu => k222 p1 hu
    let p12 := fun hu => k214 a3 hu
    let p13 := of_not_ne (fun hu => k50 p11 p12 hu)
    let p14 := fun hu => k256 p13 hu
    let p15 := of_not_ne (fun hu => k64 p10 hu p14)
    let p16 := fun hu => k274 hu p15
    let p17 := fun hu => k225 p1 hu
    let p18 := of_not_ne (fun hu => k62 p17 p16 hu)
    let p19 := fun hu => k116 hu p18
    let p20 := fun hu => k446 hu p9 p16 a0 p19
    let p21 := of_not_ne (fun hu => k480 p9 p20 p19 a0 hu a4 a5 a6)
    let p22 := fun hu => k54 hu p21
    let p23 := fun hu => k145 hu p21
    let p24 := fun hu => k333 hu p8 p22 p23
    let p25 := fun hu => k228 p1 hu
    let p26 := fun hu => k332 hu a1 p25 p23
    let p27 := fun hu => k217 a3 hu
    let p28 := of_not_ne (fun hu => k78 p25 p27 hu)
    let p29 := fun hu => k239 hu p28
    k41 p24 p26 p29
  have k497 : c 16 = 0 → c 5 ≠ 2 → c 17 ≠ 0 → c 36 ≠ 2 → c 34 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k231 a0 hu
    let p1 := of_not_ne (fun hu => k82 p0 hu a3)
    let p2 := fun hu => k297 hu p1
    let p3 := fun hu => k228 a0 hu
    let p4 := fun hu => k332 hu p2 p3 a1
    let p5 := of_not_ne (fun hu => k78 p3 a4 hu)
    let p6 := fun hu => k239 hu p5
    k41 a2 p4 p6
  have k498 : c 28 ≠ 1 → c 23 = 2 → c 15 = 1 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k465 hu a0 a3 a5
    let p1 := fun hu => k488 hu p0 a2 a4 a5
    k369 a1 p0 p1 a0
  have k499 : c 5 ≠ 2 → c 17 ≠ 0 → c 3 = 0 → c 36 ≠ 2 → c 15 = 1 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k126 a2 hu
    let p1 := fun hu => k494 hu a0 a3 a4 a5 a6 a7
    let p2 := of_not_ne (fun hu => k56 p0 p1 hu)
    let p3 := of_not_ne (fun hu => k498 hu p2 a4 a5 a6 a7)
    let p4 := fun hu => k281 p3 hu
    let p5 := of_not_ne (fun hu => k86 hu p4 a5)
    let p6 := fun hu => k149 hu p5
    let p7 := of_not_ne (fun hu => k13 p6 hu a0)
    let p8 := fun hu => k144 p7 hu
    let p9 := fun hu => k315 hu a1 p8 a0
    let p10 := of_not_ne (fun hu => k321 a2 p9 p1 hu)
    let p11 := fun hu => k99 p10 hu
    let p12 := fun hu => k168 hu a4
    let p13 := fun hu => k141 p7 hu
    let p14 := of_not_ne (fun hu => k41 a1 p13 hu)
    let p15 := fun hu => k172 hu p14
    k19 p11 p12 p15
  have k500 : c 33 = 0 → c 2 ≠ 0 → c 36 ≠ 2 → c 15 = 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k217 a3 hu
    let p1 := of_not_ne (fun hu => k486 a0 hu a2 p0)
    let p2 := fun hu => k225 p1 hu
    let p3 := fun hu => k296 a0 hu
    let p4 := of_not_ne (fun hu => k82 p3 hu a2)
    let p5 := fun hu => k118 hu p4
    let p6 := of_not_ne (fun hu => k5 a1 p5 hu)
    let p7 := fun hu => k116 p6 hu
    let p8 := of_not_ne (fun hu => k62 p2 hu p7)
    let p9 := fun hu => k306 hu
    let p10 := fun hu => k222 p1 hu
    let p11 := fun hu => k214 a3 hu
    let p12 := of_not_ne (fun hu => k50 p10 p11 hu)
    let p13 := fun hu => k256 p12 hu
    let p14 := of_not_ne (fun hu => k64 p9 hu p13)
    k274 p8 p14
  have k501 : c 23 = 2 → c 15 = 1 → c 38 ≠ 2 → c 12 ≠ 1 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k498 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k278 p0 hu
    let p2 := fun hu => k265 a0 hu
    let p3 := of_not_ne (fun hu => k496 hu p1 p2 a1 a2 a3 a4)
    let p4 := fun hu => k108 hu p3
    let p5 := fun hu => k500 hu p4 p2 a1
    let p6 := of_not_ne (fun hu => k74 p5 p1 hu)
    let p7 := fun hu => k148 hu p6
    let p8 := of_not_ne (fun hu => k499 p7 hu p3 p2 a1 a2 a3 a4)
    let p9 := fun hu => k217 a1 hu
    let p10 := fun hu => k295 p6 hu
    let p11 := of_not_ne (fun hu => k78 hu p9 p10)
    k237 p8 p11
  have k502 : c 17 = 0 → c 18 ≠ 2 → c 1 ≠ 0 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k234 a0 hu
    let p1 := of_not_ne (fun hu => k44 p0 hu a1)
    let p2 := fun hu => k103 hu p1
    let p3 := fun hu => k170 hu a0
    let p4 := of_not_ne (fun hu => k19 p3 a3 hu)
    let p5 := fun hu => k101 hu p4
    k2 a2 p2 p5
  have k503 : c 12 ≠ 1 → c 24 ≠ 0 → c 13 ≠ 1 → c 38 ≠ 2 → c 22 ≠ 2 → c 36 = 2 → c 2 ≠ 2 → c 3 ≠ 0 → c 21 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k480 a2 hu a6 a7 a4 a3 a0 a1)
    let p1 := of_not_ne (fun hu => k470 a5 hu a2 a8 a7 a0 a3 a1)
    k208 p0 p1
  have k504 : c 26 = 1 → c 16 ≠ 2 → c 21 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k226 hu a0
    let p1 := of_not_ne (fun hu => k38 hu p0 a1)
    let p2 := fun hu => k222 p1 hu
    let p3 := fun hu => k306 hu
    let p4 := fun hu => k274 a0 hu
    let p5 := of_not_ne (fun hu => k64 p3 p4 hu)
    let p6 := fun hu => k256 hu p5
    k50 p2 a2 p6
  have k505 : c 24 ≠ 0 → c 40 ≠ 2 → c 13 ≠ 1 → c 38 ≠ 2 → c 22 ≠ 2 → c 36 = 2 → c 2 ≠ 2 → c 23 = 0 → c 15 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k168 hu a8
    let p1 := fun hu => k105 hu a7
    let p2 := fun hu => k260 a7 hu
    let p3 := fun hu => k126 hu a7
    let p4 := fun hu => k214 a8 hu
    let p5 := of_not_ne (fun hu => k503 hu a0 a2 a3 a4 a5 a6 p3 p4)
    let p6 := fun hu => k198 p5 hu
    let p7 := of_not_ne (fun hu => k89 hu p6 a1)
    let p8 := fun hu => k135 hu p7
    let p9 := fun hu => k189 p5 hu
    let p10 := of_not_ne (fun hu => k60 a0 p9 hu)
    let p11 := fun hu => k134 hu p10
    let p12 := of_not_ne (fun hu => k12 p8 hu p11)
    let p13 := fun hu => k130 p12 hu
    let p14 := fun hu => k389 hu p1 p2 a3 p13 p11
    let p15 := of_not_ne (fun hu => k19 hu p0 p14)
    let p16 := fun hu => k164 p15 hu
    let p17 := of_not_ne (fun hu => k25 p16 p13 hu)
    let p18 := fun hu => k138 p12 hu
    let p19 := fun hu => k270 hu p7
    let p20 := fun hu => k308 hu
    let p21 := of_not_ne (fun hu => k61 p19 p20 hu)
    let p22 := fun hu => k273 p21 hu
    let p23 := of_not_ne (fun hu => k93 hu p18 p22)
    let p24 := fun hu => k302 hu p23
    let p25 := fun hu => k220 a8 hu
    let p26 := of_not_ne (fun hu => k91 p24 p25 hu)
    k183 p17 p26
  have k506 : c 31 = 1 → c 8 ≠ 2 → c 24 ≠ 0 → c 38 ≠ 2 → c 5 ≠ 1 → c 18 ≠ 2 → c 3 ≠ 0 → c 36 ≠ 0 → c 15 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k71 hu a0
    let p1 := fun hu => k192 hu a0
    let p2 := fun hu => k471 a8 a7 a6 a5 a1 p0 hu p1 a3 a2
    let p3 := of_not_ne (fun hu => k13 hu a4 p2)
    let p4 := fun hu => k286 a0 hu
    let p5 := of_not_ne (fun hu => k86 hu p4 a3)
    k149 p3 p5
  have k507 : c 8 ≠ 2 → c 24 ≠ 0 → c 38 ≠ 2 → c 9 ≠ 0 → c 5 ≠ 1 → c 18 ≠ 2 → c 23 = 0 → c 13 ≠ 1 → c 3 ≠ 0 → c 36 = 2 → c 15 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k83 hu a9
    let p1 := fun hu => k506 hu a0 a1 a2 a4 a5 a8 p0 a10
    let p2 := fun hu => k233 hu a9
    let p3 := fun hu => k214 a10 hu
    let p4 := fun hu => k504 hu p2 p3
    let p5 := fun hu => k119 hu a9
    let p6 := fun hu => k446 hu a7 p4 a8 p5
    let p7 := fun hu => k367 p1 p6 a3 a7 hu
    let p8 := of_not_ne (fun hu => k505 a1 p7 a7 a2 hu a9 p5 a6 a10)
    let p9 := fun hu => k259 p8 hu
    let p10 := of_not_ne (fun hu => k70 hu p1 p9)
    let p11 := of_not_ne (fun hu => k475 p10 hu a2 a1)
    let p12 := fun hu => k198 p11 hu
    let p13 := of_not_ne (fun hu => k89 hu p12 p7)
    let p14 := fun hu => k135 hu p13
    let p15 := fun hu => k189 p11 hu
    let p16 := of_not_ne (fun hu => k60 a1 p15 hu)
    let p17 := fun hu => k134 hu p16
    let p18 := of_not_ne (fun hu => k12 p14 hu p17)
    let p19 := fun hu => k138 p18 hu
    let p20 := fun hu => k270 hu p13
    let p21 := fun hu => k308 hu
    let p22 := of_not_ne (fun hu => k61 p20 p21 hu)
    let p23 := fun hu => k273 p22 hu
    let p24 := of_not_ne (fun hu => k93 hu p19 p23)
    let p25 := fun hu => k302 hu p24
    let p26 := fun hu => k220 a10 hu
    let p27 := fun hu => k168 hu a10
    let p28 := of_not_ne (fun hu => k19 hu p27 a0)
    let p29 := fun hu => k164 p28 hu
    let p30 := fun hu => k130 p18 hu
    let p31 := of_not_ne (fun hu => k25 p29 p30 hu)
    let p32 := fun hu => k183 p31 hu
    k91 p25 p26 p32
  have k508 : c 40 ≠ 2 → c 1 = 1 → c 17 ≠ 2 → c 10 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 0 → c 13 ≠ 1 → c 36 = 2 → c 15 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k103 a1 hu
    let p1 := fun hu => k119 hu a7
    let p2 := fun hu => k106 a1 hu
    let p3 := fun hu => k265 hu a7
    let p4 := of_not_ne (fun hu => k56 hu p2 p3)
    let p5 := of_not_ne (fun hu => k505 a5 a0 a6 a4 hu a7 p1 p4 a8)
    let p6 := fun hu => k54 hu p5
    let p7 := fun hu => k145 hu p5
    let p8 := fun hu => k333 hu p0 p6 p7
    let p9 := of_not_ne (fun hu => k41 p8 hu a2)
    let p10 := fun hu => k141 hu p9
    let p11 := of_not_ne (fun hu => k13 hu p10 p7)
    let p12 := fun hu => k149 p11 hu
    let p13 := of_not_ne (fun hu => k86 p12 hu a4)
    let p14 := fun hu => k55 hu p5
    let p15 := of_not_ne (fun hu => k421 p13 p14 p7 a5 hu)
    let p16 := fun hu => k198 p15 hu
    let p17 := of_not_ne (fun hu => k89 hu p16 a0)
    let p18 := fun hu => k135 hu p17
    let p19 := fun hu => k205 hu p5
    let p20 := of_not_ne (fun hu => k32 hu a6 p19)
    let p21 := fun hu => k173 hu p20
    let p22 := fun hu => k242 hu p5
    let p23 := fun hu => k126 hu p4
    let p24 := of_not_ne (fun hu => k507 hu a5 a4 p21 p10 p22 p4 a6 p23 a7 a8)
    let p25 := fun hu => k3 hu a1
    let p26 := fun hu => k260 p4 hu
    let p27 := fun hu => k267 hu p13
    let p28 := of_not_ne (fun hu => k60 a5 p27 hu)
    let p29 := fun hu => k134 hu p28
    let p30 := of_not_ne (fun hu => k389 p24 p25 p26 a4 hu p29)
    let p31 := fun hu => k130 hu p30
    k12 p18 p31 p29
  have k509 : c 8 = 2 → c 1 ≠ 0 → c 38 ≠ 2 → c 24 ≠ 0 → c 13 ≠ 1 → c 3 ≠ 0 → c 36 = 2 → c 15 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k233 hu a6
    let p1 := fun hu => k214 a7 hu
    let p2 := fun hu => k504 hu p0 p1
    let p3 := fun hu => k119 hu a6
    let p4 := fun hu => k446 hu a4 p2 a5 p3
    let p5 := fun hu => k311 hu
    let p6 := fun hu => k101 hu a0
    let p7 := of_not_ne (fun hu => k2 a1 hu p6)
    let p8 := fun hu => k172 a0 hu
    let p9 := fun hu => k166 a0 hu
    let p10 := of_not_ne (fun hu => k508 hu p7 p8 p9 a2 a3 a4 a6 a7)
    let p11 := fun hu => k292 hu p10
    let p12 := of_not_ne (fun hu => k73 hu p5 p11)
    let p13 := fun hu => k288 p12 hu
    let p14 := fun hu => k441 hu p4 p13
    let p15 := of_not_ne (fun hu => k444 p4 p13 hu a4 a5 p3)
    let p16 := fun hu => k251 p15 hu
    let p17 := fun hu => k326 hu p14 p16 p13
    let p18 := fun hu => k475 hu p17 a2 a3
    let p19 := of_not_ne (fun hu => k70 p18 hu p16)
    let p20 := fun hu => k286 p19 hu
    let p21 := of_not_ne (fun hu => k86 hu p20 a2)
    let p22 := fun hu => k149 hu p21
    let p23 := fun hu => k103 p7 hu
    let p24 := of_not_ne (fun hu => k480 a4 p4 p3 a5 hu a2 p17 a3)
    let p25 := fun hu => k54 hu p24
    let p26 := fun hu => k145 hu p24
    let p27 := fun hu => k333 hu p23 p25 p26
    let p28 := of_not_ne (fun hu => k41 p27 hu p8)
    let p29 := fun hu => k141 hu p28
    k13 p22 p29 p26
  have k510 : c 5 = 1 → c 17 ≠ 0 → c 33 ≠ 2 → c 34 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k147 a0 hu
    let p1 := of_not_ne (fun hu => k74 hu p0 a2)
    let p2 := fun hu => k293 p1 hu
    let p3 := fun hu => k141 a0 hu
    let p4 := of_not_ne (fun hu => k41 a1 p3 hu)
    let p5 := fun hu => k239 p4 hu
    k78 p2 a3 p5
  have k511 : c 40 = 2 → c 14 ≠ 2 → c 13 ≠ 1 → c 3 ≠ 0 → c 31 ≠ 1 → c 33 ≠ 0 → c 5 ≠ 2 → c 38 ≠ 2 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k357 a3 a6 hu a5 a7 a0
    let p1 := of_not_ne (fun hu => k5 hu p0 a8)
    let p2 := of_not_ne (fun hu => k367 a4 a1 hu a2 a0)
    k111 p1 p2
  have k512 : c 9 = 0 → c 13 ≠ 1 → c 3 ≠ 0 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k111 hu a0
    let p1 := of_not_ne (fun hu => k5 p0 hu a3)
    let p2 := fun hu => k24 a0 hu
    let p3 := fun hu => k341 hu p2 a1 p0
    let p4 := of_not_ne (fun hu => k8 a2 hu p3)
    k109 p1 p4
  have k513 : c 40 = 0 → c 4 ≠ 2 → c 10 ≠ 0 → c 41 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k135 hu a0
    let p1 := of_not_ne (fun hu => k12 p0 hu a1)
    let p2 := fun hu => k138 p1 hu
    let p3 := fun hu => k270 hu a0
    let p4 := fun hu => k308 hu
    let p5 := of_not_ne (fun hu => k61 p3 p4 hu)
    let p6 := fun hu => k273 p5 hu
    let p7 := of_not_ne (fun hu => k93 hu p2 p6)
    let p8 := fun hu => k302 hu p7
    let p9 := fun hu => k130 p1 hu
    let p10 := of_not_ne (fun hu => k25 a2 p9 hu)
    let p11 := fun hu => k183 p10 hu
    k91 p8 a3 p11
  have k514 : c 13 ≠ 1 → c 3 ≠ 0 → c 40 ≠ 0 → c 31 ≠ 1 → c 33 ≠ 0 → c 5 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 0 → c 26 ≠ 1 → c 2 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k446 hu a0 a8 a1 a9
    let p1 := fun hu => k511 hu p0 a0 a1 a3 a4 a5 a6 a9
    let p2 := of_not_ne (fun hu => k89 a2 hu p1)
    let p3 := fun hu => k198 hu p2
    let p4 := of_not_ne (fun hu => k447 hu p0 a0 a6 a1 a9 a7 p3)
    let p5 := fun hu => k475 hu p3 a6 a7
    let p6 := of_not_ne (fun hu => k70 p5 a3 hu)
    k251 p4 p6
  have k515 : c 13 = 1 → c 40 ≠ 0 → c 38 = 1 → c 22 ≠ 0 → c 5 ≠ 2 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k204 a0 hu
    let p1 := of_not_ne (fun hu => k421 a2 p0 a4 a5 hu)
    let p2 := fun hu => k201 a0 hu
    let p3 := of_not_ne (fun hu => k52 a3 p0 hu)
    let p4 := fun hu => k259 p3 hu
    let p5 := of_not_ne (fun hu => k326 p1 p2 p4 hu)
    let p6 := fun hu => k288 hu p5
    let p7 := fun hu => k311 hu
    let p8 := fun hu => k198 p1 hu
    let p9 := of_not_ne (fun hu => k89 a1 p8 hu)
    let p10 := fun hu => k292 hu p9
    k73 p6 p7 p10
  have k516 : c 17 = 2 → c 5 ≠ 1 → c 10 ≠ 0 → c 38 ≠ 2 → c 24 ≠ 0 → c 26 ≠ 1 → c 2 ≠ 2 → c 41 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k142 hu a0
    let p1 := of_not_ne (fun hu => k13 hu a1 p0)
    let p2 := fun hu => k149 p1 hu
    let p3 := of_not_ne (fun hu => k86 p2 hu a3)
    let p4 := fun hu => k267 hu p3
    let p5 := of_not_ne (fun hu => k60 a4 p4 hu)
    let p6 := fun hu => k134 hu p5
    let p7 := fun hu => k513 hu p6 a2 a7
    let p8 := fun hu => k143 p1 hu
    let p9 := fun hu => k515 hu p7 p3 p8 p0 a4
    let p10 := fun hu => k286 hu p3
    let p11 := fun hu => k146 p1 hu
    let p12 := of_not_ne (fun hu => k514 p9 hu p7 p10 p11 p0 a3 a4 a5 a6)
    let p13 := fun hu => k10 p12 hu
    let p14 := fun hu => k236 a0 hu
    let p15 := fun hu => k9 p12 hu
    k340 p13 p14 p8 p9 p15
  have k517 : c 1 = 0 → c 6 ≠ 2 → c 8 ≠ 1 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k96 a0 hu
    let p1 := of_not_ne (fun hu => k15 p0 hu a1)
    let p2 := fun hu => k153 p1 hu
    let p3 := fun hu => k99 a0 hu
    let p4 := of_not_ne (fun hu => k19 p3 a2 hu)
    let p5 := fun hu => k166 p4 hu
    k25 a3 p2 p5
  have k518 : c 6 ≠ 2 → c 1 ≠ 2 → c 8 ≠ 1 → c 28 ≠ 1 → c 23 ≠ 0 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k517 hu a0 a2 a5
    let p1 := of_not_ne (fun hu => k2 p0 hu a1)
    let p2 := fun hu => k106 p1 hu
    let p3 := fun hu => k369 hu a0 p0 a3
    k56 a4 p2 p3
  have k519 : c 6 = 2 → c 28 ≠ 1 → c 38 ≠ 2 → c 4 ≠ 2 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k465 a0 a1 a2 hu)
    let p1 := fun hu => k132 hu p0
    let p2 := fun hu => k154 a0 hu
    let p3 := of_not_ne (fun hu => k25 a4 hu p2)
    let p4 := fun hu => k130 hu p3
    k12 p1 p4 a3
  have k520 : c 15 ≠ 0 → c 33 ≠ 2 → c 17 ≠ 2 → c 2 ≠ 0 → c 15 ≠ 1 → c 23 ≠ 0 → c 8 ≠ 0 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k462 a4 hu a6 a2 a0)
    let p1 := fun hu => k229 hu p0
    let p2 := fun hu => k294 hu p0
    let p3 := of_not_ne (fun hu => k74 hu p2 a1)
    let p4 := of_not_ne (fun hu => k404 p3 a7 a5 hu)
    let p5 := fun hu => k233 hu p4
    let p6 := of_not_ne (fun hu => k38 hu p1 p5)
    let p7 := fun hu => k119 hu p4
    let p8 := of_not_ne (fun hu => k5 a3 hu p7)
    let p9 := fun hu => k115 p8 hu
    let p10 := of_not_ne (fun hu => k36 a0 a4 hu)
    let p11 := fun hu => k215 p10 hu
    k349 p6 p9 p11
  have k521 : c 41 = 1 → c 42 ≠ 1 → False := fun a0 a1 =>
    let p0 := fun hu => k461 a0 hu
    let p1 := of_not_ne (fun hu => k93 hu a1 p0)
    let p2 := fun hu => k163 hu p1
    let p3 := fun hu => k307 hu
    let p4 := fun hu => k305 hu
    let p5 := fun hu => k186 hu a0
    let p6 := of_not_ne (fun hu => k28 p4 p5 hu)
    let p7 := fun hu => k161 hu p6
    k18 p2 p3 p7
  have k522 : c 17 ≠ 2 → c 2 ≠ 0 → c 15 ≠ 0 → c 17 ≠ 1 → c 15 ≠ 1 → c 23 ≠ 0 → c 8 ≠ 0 → c 38 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k41 hu a3 a0)
    let p1 := fun hu => k140 hu p0
    let p2 := fun hu => k150 hu a7
    let p3 := of_not_ne (fun hu => k13 p1 p2 hu)
    let p4 := fun hu => k281 hu a7
    let p5 := of_not_ne (fun hu => k520 a2 hu a0 a1 a4 a5 a6 p4)
    k148 p3 p5
  have k523 : c 3 = 0 → c 15 ≠ 0 → c 40 = 2 → c 17 ≠ 1 → c 15 ≠ 1 → c 23 ≠ 0 → c 8 ≠ 0 → c 38 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k108 hu a0
    let p1 := of_not_ne (fun hu => k522 hu p0 a1 a3 a4 a5 a6 a7)
    let p2 := fun hu => k236 p1 hu
    let p3 := fun hu => k142 hu p1
    k362 p2 a7 p3 a0 a2
  have k524 : c 2 ≠ 0 → c 31 ≠ 2 → c 17 = 2 → c 3 = 2 → c 38 = 1 → c 4 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k181 hu a6
    let p1 := fun hu => k92 a6 hu
    let p2 := fun hu => k513 hu a5 p0 p1
    let p3 := fun hu => k286 hu a4
    let p4 := fun hu => k353 a1 p3 a3 a0 hu
    let p5 := of_not_ne (fun hu => k89 p2 hu p4)
    let p6 := fun hu => k136 hu p5
    let p7 := of_not_ne (fun hu => k12 hu p6 a5)
    let p8 := fun hu => k10 hu a3
    let p9 := fun hu => k150 hu a4
    let p10 := fun hu => k142 hu a2
    let p11 := of_not_ne (fun hu => k13 hu p9 p10)
    let p12 := fun hu => k146 p11 hu
    let p13 := fun hu => k11 hu a3
    let p14 := fun hu => k88 a4 hu
    let p15 := fun hu => k198 hu p5
    let p16 := of_not_ne (fun hu => k420 p8 a0 p12 p13 p10 p14 hu p15)
    k132 p7 p16
  have k525 : c 17 = 2 → c 36 ≠ 1 → c 3 = 2 → c 22 ≠ 1 → c 38 = 1 → c 8 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k286 hu a4
    let p1 := fun hu => k150 hu a4
    let p2 := fun hu => k142 hu a0
    let p3 := of_not_ne (fun hu => k13 hu p1 p2)
    let p4 := fun hu => k143 p3 hu
    let p5 := of_not_ne (fun hu => k52 p4 a3 hu)
    let p6 := fun hu => k259 p5 hu
    let p7 := of_not_ne (fun hu => k70 hu p0 p6)
    let p8 := fun hu => k191 hu p7
    let p9 := fun hu => k181 hu a6
    let p10 := fun hu => k165 a5 hu
    let p11 := of_not_ne (fun hu => k25 p9 p10 hu)
    let p12 := fun hu => k131 hu p11
    let p13 := fun hu => k92 a6 hu
    let p14 := fun hu => k513 hu p12 p9 p13
    let p15 := fun hu => k88 a4 hu
    let p16 := fun hu => k146 p3 hu
    let p17 := of_not_ne (fun hu => k524 hu p6 a0 a2 a4 p12 a6)
    let p18 := fun hu => k117 p17 hu
    let p19 := of_not_ne (fun hu => k82 p18 a1 hu)
    let p20 := fun hu => k298 hu p19
    let p21 := of_not_ne (fun hu => k74 p16 hu p20)
    let p22 := fun hu => k294 p21 hu
    let p23 := fun hu => k239 a0 hu
    let p24 := of_not_ne (fun hu => k78 hu p22 p23)
    let p25 := fun hu => k228 hu p24
    let p26 := fun hu => k233 hu p19
    let p27 := of_not_ne (fun hu => k38 p25 hu p26)
    let p28 := fun hu => k226 p27 hu
    let p29 := fun hu => k110 hu a2
    let p30 := of_not_ne (fun hu => k516 a0 p1 p9 p15 hu p28 p29 p13)
    let p31 := fun hu => k132 hu p30
    let p32 := of_not_ne (fun hu => k12 p31 hu p12)
    let p33 := fun hu => k136 p32 hu
    let p34 := of_not_ne (fun hu => k89 p14 p33 hu)
    let p35 := fun hu => k199 hu p34
    let p36 := of_not_ne (fun hu => k29 p8 hu p35)
    let p37 := fun hu => k445 p17 hu p28
    let p38 := fun hu => k111 p17 hu
    let p39 := of_not_ne (fun hu => k367 p0 p37 p38 hu p34)
    let p40 := fun hu => k201 p39 hu
    let p41 := fun hu => k311 hu
    let p42 := fun hu => k292 hu p34
    let p43 := of_not_ne (fun hu => k73 hu p41 p42)
    let p44 := fun hu => k288 p43 hu
    k326 p36 p40 p6 p44
  have k526 : c 18 ≠ 2 → c 3 ≠ 0 → c 18 ≠ 0 → c 23 ≠ 0 → c 38 = 1 → c 8 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k44 a2 hu a0)
    let p1 := fun hu => k241 p0 hu
    let p2 := fun hu => k171 a5 hu
    let p3 := fun hu => k124 hu p0
    let p4 := of_not_ne (fun hu => k8 a1 p3 hu)
    let p5 := fun hu => k128 p4 hu
    let p6 := of_not_ne (fun hu => k56 a3 hu p5)
    let p7 := fun hu => k264 p6 hu
    let p8 := fun hu => k525 hu p7 p4 p1 a4 a5 a6
    let p9 := of_not_ne (fun hu => k41 hu p2 p8)
    let p10 := fun hu => k140 hu p9
    let p11 := fun hu => k150 hu a4
    let p12 := of_not_ne (fun hu => k13 p10 p11 hu)
    let p13 := fun hu => k145 p12 hu
    let p14 := of_not_ne (fun hu => k52 hu p1 p13)
    let p15 := fun hu => k20 hu a5
    let p16 := fun hu => k168 a5 hu
    let p17 := fun hu => k22 a5 hu
    let p18 := fun hu => k281 hu a4
    let p19 := fun hu => k219 hu a6
    let p20 := of_not_ne (fun hu => k467 p15 p16 a3 a0 p17 hu p18 p12 p19)
    k257 p14 p20
  have k527 : c 3 ≠ 0 → c 1 = 0 → c 23 ≠ 0 → c 38 = 1 → c 8 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k171 a4 hu
    let p1 := fun hu => k102 a1 hu
    let p2 := of_not_ne (fun hu => k526 hu a0 p1 a2 a3 a4 a5)
    let p3 := fun hu => k236 hu p2
    let p4 := of_not_ne (fun hu => k41 hu p0 p3)
    let p5 := fun hu => k140 hu p4
    let p6 := fun hu => k150 hu a3
    let p7 := of_not_ne (fun hu => k13 p5 p6 hu)
    let p8 := fun hu => k281 hu a3
    let p9 := fun hu => k46 hu p2
    let p10 := of_not_ne (fun hu => k394 a1 hu p9 a0)
    let p11 := fun hu => k265 p10 hu
    let p12 := fun hu => k404 hu p8 a2 p11
    let p13 := fun hu => k168 a4 hu
    let p14 := fun hu => k20 hu a4
    let p15 := fun hu => k219 hu a5
    let p16 := of_not_ne (fun hu => k462 p13 hu p14 p3 p15)
    let p17 := fun hu => k294 hu p16
    let p18 := of_not_ne (fun hu => k74 p12 p17 hu)
    k148 p7 p18
  have k528 : c 1 = 0 → c 23 ≠ 0 → c 38 = 1 → c 8 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k102 a0 hu
    let p1 := of_not_ne (fun hu => k527 hu a0 a1 a2 a3 a4)
    let p2 := fun hu => k108 hu p1
    let p3 := fun hu => k219 hu a4
    let p4 := fun hu => k171 a3 hu
    let p5 := fun hu => k168 a3 hu
    let p6 := fun hu => k20 hu a3
    let p7 := of_not_ne (fun hu => k522 hu p2 p3 p4 p5 a1 p6 a2)
    let p8 := fun hu => k236 p7 hu
    let p9 := of_not_ne (fun hu => k44 p0 hu p8)
    let p10 := fun hu => k241 p9 hu
    let p11 := fun hu => k142 hu p7
    let p12 := fun hu => k181 hu a4
    let p13 := fun hu => k165 a3 hu
    let p14 := of_not_ne (fun hu => k25 p12 p13 hu)
    let p15 := fun hu => k131 hu p14
    let p16 := fun hu => k92 a4 hu
    let p17 := fun hu => k513 hu p15 p12 p16
    let p18 := fun hu => k523 p1 p3 hu p4 p5 a1 p6 a2
    let p19 := of_not_ne (fun hu => k89 p17 hu p18)
    let p20 := fun hu => k136 hu p19
    let p21 := of_not_ne (fun hu => k12 hu p20 p15)
    let p22 := fun hu => k132 p21 hu
    let p23 := fun hu => k198 hu p19
    k421 a2 p10 p11 p22 p23
  have k529 : c 4 ≠ 2 → c 13 = 1 → c 40 ≠ 2 → c 5 ≠ 2 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k181 hu a5
    let p1 := fun hu => k92 a5 hu
    let p2 := fun hu => k513 hu a0 p0 p1
    let p3 := of_not_ne (fun hu => k89 p2 hu a2)
    let p4 := fun hu => k136 hu p3
    let p5 := of_not_ne (fun hu => k12 hu p4 a0)
    let p6 := fun hu => k204 a1 hu
    let p7 := fun hu => k198 hu p3
    let p8 := of_not_ne (fun hu => k421 a4 p6 a3 hu p7)
    k132 p5 p8
  have k530 : c 17 = 2 → c 3 = 0 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k181 hu a3
    let p1 := fun hu => k123 a1 hu
    let p2 := fun hu => k236 a0 hu
    let p3 := of_not_ne (fun hu => k44 p1 hu p2)
    let p4 := fun hu => k10 a1 hu
    let p5 := fun hu => k150 hu a2
    let p6 := fun hu => k142 hu a0
    let p7 := of_not_ne (fun hu => k13 hu p5 p6)
    let p8 := fun hu => k143 p7 hu
    let p9 := of_not_ne (fun hu => k336 p3 p4 hu p8)
    let p10 := fun hu => k362 p2 a2 p6 a1 hu
    let p11 := of_not_ne (fun hu => k529 hu p9 p10 p6 a2 a3)
    let p12 := fun hu => k131 p11 hu
    let p13 := of_not_ne (fun hu => k25 p0 hu p12)
    let p14 := fun hu => k165 hu p13
    let p15 := fun hu => k172 hu a0
    let p16 := of_not_ne (fun hu => k19 hu p14 p15)
    let p17 := fun hu => k99 hu p16
    let p18 := fun hu => k103 hu p3
    let p19 := fun hu => k267 hu a2
    let p20 := fun hu => k134 p11 hu
    let p21 := of_not_ne (fun hu => k60 hu p19 p20)
    let p22 := fun hu => k155 hu p21
    let p23 := fun hu => k153 hu p13
    let p24 := of_not_ne (fun hu => k15 p22 p23 hu)
    let p25 := fun hu => k98 hu p24
    k2 p17 p18 p25
  have k531 : c 14 = 0 → c 9 ≠ 2 → c 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k306 hu
    let p1 := fun hu => k176 hu a0
    let p2 := of_not_ne (fun hu => k23 p1 hu a1)
    let p3 := fun hu => k179 p2 hu
    let p4 := fun hu => k209 a0 hu
    let p5 := fun hu => k309 hu
    let p6 := of_not_ne (fun hu => k68 p4 p5 hu)
    let p7 := fun hu => k247 hu p6
    let p8 := of_not_ne (fun hu => k47 hu p3 p7)
    let p9 := fun hu => k243 p8 hu
    let p10 := fun hu => k112 hu p2
    let p11 := of_not_ne (fun hu => k5 a2 p10 hu)
    let p12 := fun hu => k116 p11 hu
    let p13 := of_not_ne (fun hu => k62 p9 hu p12)
    let p14 := fun hu => k274 p13 hu
    let p15 := fun hu => k248 p8 hu
    let p16 := fun hu => k310 hu
    let p17 := of_not_ne (fun hu => k69 p15 p16 hu)
    let p18 := fun hu => k276 hu p17
    k64 p0 p14 p18
  have k532 : c 20 = 0 → c 40 ≠ 2 → c 12 ≠ 0 → c 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k249 a0 hu
    let p1 := of_not_ne (fun hu => k70 p0 a3 hu)
    let p2 := fun hu => k193 hu p1
    let p3 := of_not_ne (fun hu => k29 a2 hu p2)
    let p4 := fun hu => k198 p3 hu
    let p5 := of_not_ne (fun hu => k89 hu p4 a1)
    let p6 := fun hu => k291 hu p5
    let p7 := fun hu => k311 hu
    let p8 := fun hu => k252 a0 hu
    let p9 := fun hu => k195 p3 hu
    let p10 := of_not_ne (fun hu => k81 p8 p9 hu)
    let p11 := fun hu => k289 hu p10
    k73 p6 p7 p11
  have k533 : c 5 ≠ 2 → c 17 ≠ 2 → c 23 ≠ 0 → c 18 ≠ 0 → c 13 ≠ 0 → c 2 ≠ 0 → c 38 = 1 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k312 hu
    let p2 := fun hu => k150 hu a6
    let p3 := of_not_ne (fun hu => k13 hu p2 a0)
    let p4 := fun hu => k140 p3 hu
    let p5 := of_not_ne (fun hu => k41 p4 hu a1)
    let p6 := fun hu => k235 p5 hu
    let p7 := of_not_ne (fun hu => k44 a3 p6 hu)
    let p8 := of_not_ne (fun hu => k315 p7 p4 hu a0)
    let p9 := fun hu => k204 hu p8
    let p10 := of_not_ne (fun hu => k32 a4 p9 hu)
    let p11 := fun hu => k175 hu p10
    let p12 := fun hu => k531 hu p11 a5
    let p13 := fun hu => k104 hu p7
    let p14 := fun hu => k171 hu p5
    let p15 := fun hu => k281 hu a6
    let p16 := of_not_ne (fun hu => k518 hu p13 p14 p15 a2 a7)
    let p17 := fun hu => k88 a6 hu
    let p18 := of_not_ne (fun hu => k519 p16 p15 p17 hu a7)
    let p19 := fun hu => k137 p18 hu
    let p20 := of_not_ne (fun hu => k465 p16 p15 p17 hu)
    let p21 := fun hu => k188 hu p20
    let p22 := fun hu => k286 hu a6
    let p23 := fun hu => k532 hu p19 p21 p22
    let p24 := fun hu => k202 p10 hu
    let p25 := of_not_ne (fun hu => k48 p23 hu p24)
    let p26 := fun hu => k207 hu p25
    let p27 := of_not_ne (fun hu => k35 p12 p26 hu)
    let p28 := fun hu => k212 p27 hu
    let p29 := of_not_ne (fun hu => k85 hu p1 p28)
    let p30 := fun hu => k299 hu p29
    let p31 := fun hu => k253 p25 hu
    let p32 := of_not_ne (fun hu => k81 p30 p31 hu)
    let p33 := fun hu => k289 hu p32
    let p34 := of_not_ne (fun hu => k73 hu p0 p33)
    let p35 := fun hu => k291 p34 hu
    let p36 := fun hu => k196 hu p32
    let p37 := of_not_ne (fun hu => k29 p21 hu p36)
    let p38 := fun hu => k198 p37 hu
    k89 p35 p38 p19
  have k534 : c 1 ≠ 2 → c 1 ≠ 1 → c 6 ≠ 2 → c 23 ≠ 0 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k2 hu a1 a0)
    let p1 := fun hu => k181 hu a5
    let p2 := of_not_ne (fun hu => k517 p0 a2 hu p1)
    k528 p0 a3 a4 p2 a5
  have k535 : c 1 = 2 → c 33 ≠ 2 → c 17 ≠ 2 → c 23 ≠ 0 → c 18 ≠ 0 → c 2 ≠ 0 → c 28 ≠ 1 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k104 a0 hu
    let p1 := of_not_ne (fun hu => k44 a4 hu p0)
    let p2 := fun hu => k235 hu p1
    let p3 := of_not_ne (fun hu => k41 hu p2 a2)
    let p4 := fun hu => k4 hu a0
    let p5 := of_not_ne (fun hu => k502 p3 p0 p4 hu)
    let p6 := fun hu => k170 hu p3
    let p7 := of_not_ne (fun hu => k520 a7 a1 a2 a5 hu a3 p6 a6)
    k168 p5 p7
  have k536 : c 20 = 1 → c 14 ≠ 2 → c 3 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k207 hu a0
    let p1 := of_not_ne (fun hu => k35 hu p0 a1)
    let p2 := fun hu => k120 a2 hu
    let p3 := fun hu => k201 hu a0
    let p4 := of_not_ne (fun hu => k32 p2 p3 hu)
    let p5 := fun hu => k175 hu p4
    let p6 := fun hu => k108 hu a2
    k531 p1 p5 p6
  have k537 : c 20 = 2 → c 22 ≠ 2 → c 13 ≠ 0 → c 31 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k251 a0 hu
    let p1 := of_not_ne (fun hu => k70 hu a3 p0)
    let p2 := fun hu => k257 hu p1
    let p3 := fun hu => k202 hu a0
    let p4 := of_not_ne (fun hu => k32 a2 hu p3)
    let p5 := fun hu => k204 p4 hu
    k52 p2 p5 a1
  have k538 : c 6 ≠ 2 → c 6 ≠ 0 → c 3 = 0 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k530 hu a2 a3 a4
    let p1 := fun hu => k126 a2 hu
    let p2 := fun hu => k123 a2 hu
    let p3 := fun hu => k120 a2 hu
    let p4 := fun hu => k108 hu a2
    let p5 := fun hu => k181 hu a4
    let p6 := of_not_ne (fun hu => k533 hu p0 p1 p2 p3 p4 a3 p5)
    let p7 := of_not_ne (fun hu => k15 a1 hu a0)
    let p8 := fun hu => k97 hu p7
    let p9 := of_not_ne (fun hu => k534 hu p8 a0 p1 a3 a4)
    let p10 := fun hu => k159 p7 hu
    let p11 := fun hu => k219 hu a4
    let p12 := of_not_ne (fun hu => k535 p9 hu p0 p1 p2 p4 p10 p11)
    k148 p6 p12
  have k539 : c 24 = 0 → c 3 = 0 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k312 hu
    let p2 := fun hu => k155 hu a0
    let p3 := of_not_ne (fun hu => k538 hu p2 a1 a2 a3)
    let p4 := fun hu => k281 hu a2
    let p5 := fun hu => k88 a2 hu
    let p6 := fun hu => k181 hu a3
    let p7 := of_not_ne (fun hu => k519 p3 p4 p5 hu p6)
    let p8 := fun hu => k137 p7 hu
    let p9 := fun hu => k188 hu a0
    let p10 := fun hu => k286 hu a2
    let p11 := fun hu => k532 hu p8 p9 p10
    let p12 := fun hu => k530 hu a1 a2 a3
    let p13 := fun hu => k126 a1 hu
    let p14 := fun hu => k123 a1 hu
    let p15 := fun hu => k120 a1 hu
    let p16 := fun hu => k108 hu a1
    let p17 := of_not_ne (fun hu => k533 hu p12 p13 p14 p15 p16 a2 p6)
    let p18 := fun hu => k145 p17 hu
    let p19 := fun hu => k537 hu p18 p15 p10
    let p20 := of_not_ne (fun hu => k48 p11 hu p19)
    let p21 := of_not_ne (fun hu => k536 p20 hu a1)
    let p22 := fun hu => k212 p21 hu
    let p23 := of_not_ne (fun hu => k85 hu p1 p22)
    let p24 := fun hu => k299 hu p23
    let p25 := fun hu => k253 p20 hu
    let p26 := of_not_ne (fun hu => k81 p24 p25 hu)
    let p27 := fun hu => k289 hu p26
    let p28 := of_not_ne (fun hu => k73 hu p0 p27)
    let p29 := fun hu => k291 p28 hu
    let p30 := fun hu => k196 hu p26
    let p31 := of_not_ne (fun hu => k29 p9 hu p30)
    let p32 := fun hu => k198 p31 hu
    k89 p29 p32 p8
  have k540 : c 3 = 0 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k530 hu a0 a1 a2
    let p1 := fun hu => k126 a0 hu
    let p2 := fun hu => k123 a0 hu
    let p3 := fun hu => k120 a0 hu
    let p4 := fun hu => k108 hu a0
    let p5 := fun hu => k181 hu a2
    let p6 := of_not_ne (fun hu => k533 hu p0 p1 p2 p3 p4 a1 p5)
    let p7 := fun hu => k148 p6 hu
    let p8 := fun hu => k281 hu a1
    let p9 := fun hu => k219 hu a2
    let p10 := fun hu => k535 hu p7 p0 p1 p2 p4 p8 p9
    let p11 := fun hu => k539 hu a0 a1 a2
    let p12 := fun hu => k267 hu a1
    let p13 := of_not_ne (fun hu => k60 p11 p12 hu)
    let p14 := fun hu => k157 hu p13
    let p15 := of_not_ne (fun hu => k534 p10 hu p14 p1 a1 a2)
    let p16 := of_not_ne (fun hu => k518 p14 p10 hu p8 p1 p5)
    k100 p15 p16
  have k541 : c 23 ≠ 0 → c 1 ≠ 2 → c 6 ≠ 2 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k534 a1 hu a2 a0 a3 a4)
    let p1 := fun hu => k281 hu a3
    let p2 := fun hu => k181 hu a4
    let p3 := of_not_ne (fun hu => k518 a2 a1 hu p1 a0 p2)
    k100 p0 p3
  have k542 : c 2 ≠ 0 → c 2 ≠ 1 → c 17 ≠ 2 → c 33 ≠ 2 → c 8 ≠ 1 → c 36 ≠ 0 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k5 a0 a1 hu)
    let p1 := fun hu => k119 p0 hu
    let p2 := of_not_ne (fun hu => k82 a5 hu p1)
    let p3 := fun hu => k297 hu p2
    let p4 := of_not_ne (fun hu => k74 hu p3 a3)
    let p5 := fun hu => k500 p4 a0 p1 hu
    let p6 := of_not_ne (fun hu => k36 a6 p5 hu)
    let p7 := fun hu => k169 hu p6
    let p8 := of_not_ne (fun hu => k19 hu a4 p7)
    let p9 := fun hu => k293 p4 hu
    let p10 := of_not_ne (fun hu => k391 hu p7 a2 p9 p5)
    k170 p8 p10
  have k543 : c 17 = 0 → c 2 = 0 → c 13 ≠ 1 → c 8 ≠ 1 → c 23 = 0 → c 40 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k170 hu a0
    let p1 := of_not_ne (fun hu => k19 p0 a3 hu)
    let p2 := fun hu => k105 hu a4
    let p3 := fun hu => k169 p1 hu
    let p4 := of_not_ne (fun hu => k36 a10 hu p3)
    let p5 := fun hu => k509 p1 p2 a9 a6 a2 a7 hu p4
    let p6 := of_not_ne (fun hu => k492 a4 p5 p4 a9 hu a6)
    let p7 := fun hu => k198 p6 hu
    let p8 := fun hu => k114 a1 hu
    let p9 := fun hu => k237 a0 hu
    let p10 := fun hu => k217 p4 hu
    let p11 := of_not_ne (fun hu => k78 p9 p10 hu)
    let p12 := fun hu => k230 hu p11
    let p13 := fun hu => k214 p4 hu
    let p14 := fun hu => k504 hu p12 p13
    let p15 := of_not_ne (fun hu => k62 p8 p14 hu)
    let p16 := fun hu => k245 hu p15
    let p17 := fun hu => k111 a1 hu
    let p18 := fun hu => k365 hu p16 p17
    let p19 := fun hu => k367 a8 p18 p17 a2 hu
    k89 a5 p7 p19
  have k544 : c 8 ≠ 0 → c 2 = 0 → c 13 ≠ 1 → c 17 ≠ 2 → c 33 ≠ 2 → c 8 ≠ 1 → c 23 = 0 → c 40 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => k111 a1 hu
    let p1 := of_not_ne (fun hu => k19 a0 a5 hu)
    let p2 := fun hu => k105 hu a6
    let p3 := fun hu => k169 p1 hu
    let p4 := of_not_ne (fun hu => k36 a12 hu p3)
    let p5 := fun hu => k509 p1 p2 a11 a8 a2 a9 hu p4
    let p6 := of_not_ne (fun hu => k492 a6 p5 p4 a11 hu a8)
    let p7 := fun hu => k198 p6 hu
    let p8 := of_not_ne (fun hu => k89 a7 p7 hu)
    let p9 := of_not_ne (fun hu => k367 a10 hu p0 a2 p8)
    let p10 := of_not_ne (fun hu => k445 a1 p9 hu)
    let p11 := fun hu => k117 a1 hu
    let p12 := of_not_ne (fun hu => k82 p11 hu p5)
    let p13 := fun hu => k297 hu p12
    let p14 := of_not_ne (fun hu => k74 hu p13 a4)
    let p15 := fun hu => k217 p4 hu
    let p16 := of_not_ne (fun hu => k486 p14 hu p5 p15)
    let p17 := fun hu => k40 p16 hu
    let p18 := fun hu => k214 p4 hu
    k504 p10 p17 p18
  have k545 : c 36 ≠ 2 → c 15 = 1 → c 34 ≠ 1 → c 2 = 0 → c 13 ≠ 1 → c 23 = 0 → c 40 ≠ 0 → c 24 ≠ 0 → c 38 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k117 a3 hu
    let p1 := of_not_ne (fun hu => k82 p0 hu a0)
    let p2 := fun hu => k297 hu p1
    let p3 := fun hu => k260 a5 hu
    let p4 := fun hu => k281 hu a8
    let p5 := of_not_ne (fun hu => k65 p3 p4 hu)
    let p6 := fun hu => k279 p5 hu
    let p7 := of_not_ne (fun hu => k74 hu p2 p6)
    let p8 := of_not_ne (fun hu => k486 p7 hu a0 a2)
    let p9 := fun hu => k286 hu a8
    let p10 := fun hu => k111 a3 hu
    let p11 := fun hu => k88 a8 hu
    let p12 := of_not_ne (fun hu => k492 a5 a0 a1 p11 hu a7)
    let p13 := fun hu => k198 p12 hu
    let p14 := of_not_ne (fun hu => k89 a6 p13 hu)
    let p15 := of_not_ne (fun hu => k367 p9 hu p10 a4 p14)
    let p16 := of_not_ne (fun hu => k445 a3 p15 hu)
    let p17 := fun hu => k214 a1 hu
    let p18 := of_not_ne (fun hu => k504 p16 hu p17)
    k40 p8 p18
  have k546 : c 15 = 1 → c 8 ≠ 2 → c 34 ≠ 1 → c 2 = 0 → c 2 ≠ 1 → c 13 ≠ 1 → c 22 ≠ 2 → c 23 = 0 → c 40 ≠ 0 → c 24 ≠ 0 → c 6 ≠ 2 → c 3 ≠ 0 → c 38 = 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    let p0 := fun hu => k286 hu a12
    let p1 := fun hu => k114 a3 hu
    let p2 := of_not_ne (fun hu => k545 hu a0 a2 a3 a5 a7 a8 a9 a12)
    let p3 := fun hu => k233 hu p2
    let p4 := fun hu => k214 a0 hu
    let p5 := fun hu => k504 hu p3 p4
    let p6 := of_not_ne (fun hu => k62 p1 p5 hu)
    let p7 := fun hu => k245 hu p6
    let p8 := fun hu => k111 a3 hu
    let p9 := fun hu => k365 hu p7 p8
    let p10 := fun hu => k88 a12 hu
    let p11 := fun hu => k7 a3 hu
    let p12 := of_not_ne (fun hu => k505 a9 hu a5 p10 a6 p2 p11 a7 a0)
    k367 p0 p9 p8 a5 p12
  have k547 : c 5 = 2 → c 13 ≠ 0 → c 18 ≠ 1 → c 8 ≠ 1 → c 23 = 0 → c 40 ≠ 0 → c 24 ≠ 0 → c 6 ≠ 2 → c 3 ≠ 0 → c 38 = 1 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k145 a0 hu
    let p1 := fun hu => k443 hu a2 p0 a8
    let p2 := of_not_ne (fun hu => k32 a1 p1 hu)
    let p3 := fun hu => k122 hu p2
    let p4 := of_not_ne (fun hu => k8 a8 hu p3)
    let p5 := fun hu => k109 hu p4
    let p6 := fun hu => k142 a0 hu
    let p7 := fun hu => k148 a0 hu
    let p8 := fun hu => k263 a4 hu
    let p9 := of_not_ne (fun hu => k542 hu p5 p6 p7 a3 p8 a10)
    let p10 := fun hu => k286 hu a9
    let p11 := fun hu => k88 a9 hu
    let p12 := fun hu => k543 hu p9 p1 a3 a4 a5 a6 a8 p10 p11 a10
    let p13 := of_not_ne (fun hu => k544 hu p9 p1 p6 p7 a3 a4 a5 a6 a8 p10 p11 a10)
    let p14 := fun hu => k21 p13 hu
    let p15 := of_not_ne (fun hu => k41 p12 hu p6)
    let p16 := fun hu => k238 p15 hu
    let p17 := fun hu => k546 hu p14 p16 p9 p5 p1 p0 a4 a5 a6 a7 a8 a9
    let p18 := of_not_ne (fun hu => k391 p12 p14 p6 hu p17)
    let p19 := fun hu => k228 hu p18
    let p20 := fun hu => k111 p9 hu
    let p21 := fun hu => k57 a4 hu
    let p22 := fun hu => k105 hu a4
    let p23 := of_not_ne (fun hu => k479 p17 p8 a8 p21 p22 a0 hu p11 a6 a10)
    let p24 := fun hu => k198 p23 hu
    let p25 := of_not_ne (fun hu => k89 a5 p24 hu)
    let p26 := of_not_ne (fun hu => k367 p10 hu p20 p1 p25)
    let p27 := of_not_ne (fun hu => k445 p9 p26 hu)
    let p28 := fun hu => k226 hu p27
    let p29 := fun hu => k293 hu p18
    let p30 := of_not_ne (fun hu => k74 p29 hu p7)
    let p31 := fun hu => k297 p30 hu
    let p32 := of_not_ne (fun hu => k82 p8 p31 hu)
    let p33 := fun hu => k233 hu p32
    k38 p19 p28 p33
  have k548 : c 5 ≠ 2 → c 23 = 0 → c 40 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 38 = 1 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k150 hu a5
    let p1 := of_not_ne (fun hu => k13 hu p0 a0)
    let p2 := fun hu => k143 p1 hu
    let p3 := fun hu => k515 hu a2 a5 p2 a0 a3
    let p4 := fun hu => k286 hu a5
    let p5 := fun hu => k146 p1 hu
    let p6 := fun hu => k88 a5 hu
    let p7 := fun hu => k263 a1 hu
    let p8 := fun hu => k260 a1 hu
    let p9 := fun hu => k281 hu a5
    let p10 := of_not_ne (fun hu => k65 p8 p9 hu)
    let p11 := fun hu => k279 p10 hu
    let p12 := of_not_ne (fun hu => k74 p5 hu p11)
    let p13 := fun hu => k297 p12 hu
    let p14 := of_not_ne (fun hu => k82 p7 p13 hu)
    let p15 := fun hu => k119 hu p14
    let p16 := of_not_ne (fun hu => k514 p3 a4 a2 p4 p5 a0 p6 a3 hu p15)
    let p17 := fun hu => k233 hu p14
    let p18 := of_not_ne (fun hu => k504 p16 p17 hu)
    let p19 := fun hu => k214 hu p18
    let p20 := of_not_ne (fun hu => k36 a6 p19 hu)
    let p21 := fun hu => k226 hu p16
    let p22 := of_not_ne (fun hu => k38 hu p21 p17)
    let p23 := fun hu => k228 p22 hu
    let p24 := fun hu => k294 p12 hu
    let p25 := of_not_ne (fun hu => k78 p23 p24 hu)
    k218 p20 p25
  have k549 : c 15 ≠ 1 → c 22 = 1 → c 9 ≠ 0 → c 13 ≠ 1 → c 5 = 2 → c 33 ≠ 2 → c 8 ≠ 1 → c 36 ≠ 0 → c 1 ≠ 0 → c 23 ≠ 1 → c 40 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    let p0 := of_not_ne (fun hu => k36 a15 a0 hu)
    let p1 := fun hu => k169 hu p0
    let p2 := of_not_ne (fun hu => k19 hu a6 p1)
    let p3 := fun hu => k170 p2 hu
    let p4 := fun hu => k142 a4 hu
    let p5 := of_not_ne (fun hu => k391 p3 p1 p4 hu a0)
    let p6 := fun hu => k228 hu p5
    let p7 := fun hu => k293 hu p5
    let p8 := of_not_ne (fun hu => k74 p7 hu a5)
    let p9 := fun hu => k297 p8 hu
    let p10 := of_not_ne (fun hu => k82 a7 p9 hu)
    let p11 := fun hu => k233 hu p10
    let p12 := of_not_ne (fun hu => k38 p6 hu p11)
    let p13 := of_not_ne (fun hu => k479 a0 a7 a12 a9 a8 a4 hu a14 a11 a15)
    let p14 := fun hu => k198 p13 hu
    let p15 := of_not_ne (fun hu => k89 a10 p14 hu)
    let p16 := of_not_ne (fun hu => k367 a13 hu a2 a3 p15)
    let p17 := fun hu => k119 hu p10
    let p18 := of_not_ne (fun hu => k446 p16 a3 hu a12 p17)
    let p19 := of_not_ne (fun hu => k504 p18 p11 hu)
    k223 p12 p19
  have k550 : c 36 = 2 → c 15 = 1 → c 9 ≠ 0 → c 13 ≠ 1 → c 22 ≠ 2 → c 23 = 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k119 hu a0
    let p1 := of_not_ne (fun hu => k505 a6 hu a3 a9 a4 a0 p0 a5 a1)
    let p2 := of_not_ne (fun hu => k367 a8 hu a2 a3 p1)
    let p3 := fun hu => k233 hu a0
    let p4 := fun hu => k214 a1 hu
    let p5 := fun hu => k504 hu p3 p4
    k446 p2 a3 p5 a7 p0
  have k551 : c 1 ≠ 2 → c 24 ≠ 0 → c 6 ≠ 2 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k541 hu a0 a2 a3 a4)
    let p1 := fun hu => k267 hu a3
    let p2 := of_not_ne (fun hu => k60 a1 p1 hu)
    let p3 := fun hu => k134 hu p2
    let p4 := fun hu => k181 hu a4
    let p5 := fun hu => k92 a4 hu
    let p6 := fun hu => k513 hu p3 p4 p5
    let p7 := fun hu => k540 hu a3 a4
    let p8 := fun hu => k219 hu a4
    let p9 := of_not_ne (fun hu => k548 hu p0 p6 a1 p7 a3 p8)
    let p10 := fun hu => k105 hu p0
    let p11 := of_not_ne (fun hu => k2 p10 hu a0)
    let p12 := fun hu => k103 p11 hu
    let p13 := fun hu => k100 p11 hu
    let p14 := of_not_ne (fun hu => k547 p9 hu p12 p13 p0 p6 a1 a2 p7 a3 p8)
    let p15 := fun hu => k203 p14 hu
    let p16 := fun hu => k145 p9 hu
    let p17 := of_not_ne (fun hu => k52 p15 hu p16)
    let p18 := fun hu => k173 hu p14
    let p19 := fun hu => k443 hu p12 p16 p7
    let p20 := fun hu => k148 p9 hu
    let p21 := fun hu => k263 p0 hu
    let p22 := fun hu => k57 p0 hu
    let p23 := fun hu => k286 hu a3
    let p24 := fun hu => k88 a3 hu
    let p25 := of_not_ne (fun hu => k549 hu p17 p18 p19 p9 p20 p13 p21 p10 p22 p6 a1 p7 p23 p24 p8)
    let p26 := fun hu => k550 hu p25 p18 p19 p16 p0 a1 p7 p23 p24
    let p27 := fun hu => k217 p25 hu
    let p28 := of_not_ne (fun hu => k82 p21 hu p26)
    let p29 := fun hu => k118 hu p28
    let p30 := fun hu => k142 p9 hu
    let p31 := of_not_ne (fun hu => k542 hu p29 p30 p20 p13 p21 p8)
    k545 p26 p25 p27 p31 p19 p0 p6 a1 a3
  have k552 : c 8 ≠ 1 → c 23 = 0 → c 18 ≠ 2 → c 1 ≠ 0 → c 40 ≠ 0 → c 24 ≠ 0 → c 6 ≠ 2 → c 3 ≠ 0 → c 38 = 1 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k548 hu a1 a4 a5 a7 a8 a9)
    let p1 := fun hu => k502 hu a2 a3 a0
    let p2 := fun hu => k142 p0 hu
    let p3 := of_not_ne (fun hu => k41 p1 hu p2)
    let p4 := fun hu => k235 p3 hu
    let p5 := of_not_ne (fun hu => k547 p0 hu p4 a0 a1 a4 a5 a6 a7 a8 a9)
    let p6 := fun hu => k203 p5 hu
    let p7 := fun hu => k145 p0 hu
    let p8 := of_not_ne (fun hu => k52 p6 hu p7)
    let p9 := fun hu => k173 hu p5
    let p10 := fun hu => k452 p0 hu a7 p1
    let p11 := fun hu => k148 p0 hu
    let p12 := fun hu => k263 a1 hu
    let p13 := fun hu => k57 a1 hu
    let p14 := fun hu => k286 hu a8
    let p15 := fun hu => k88 a8 hu
    let p16 := of_not_ne (fun hu => k549 hu p8 p9 p10 p0 p11 a0 p12 a3 p13 a4 a5 a7 p14 p15 a9)
    let p17 := fun hu => k550 hu p16 p9 p10 p7 a1 a5 a7 p14 p15
    let p18 := fun hu => k238 p3 hu
    let p19 := of_not_ne (fun hu => k82 p12 hu p17)
    let p20 := fun hu => k118 hu p19
    let p21 := of_not_ne (fun hu => k542 hu p20 p2 p11 a0 p12 a9)
    k545 p17 p16 p18 p21 p10 a1 a4 a5 a8
  have k553 : c 36 ≠ 2 → c 13 = 1 → c 22 ≠ 1 → c 26 ≠ 2 → c 23 ≠ 1 → c 1 = 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k317 hu a6 a0 a4
    let p1 := of_not_ne (fun hu => k338 a1 hu p0 a6)
    let p2 := fun hu => k34 a1 hu
    let p3 := of_not_ne (fun hu => k320 a6 p2 a3 a0 a4 hu)
    k178 p1 p3
  have k554 : c 23 = 0 → c 1 = 2 → c 40 ≠ 0 → c 24 ≠ 0 → c 6 ≠ 2 → c 3 ≠ 0 → c 38 = 1 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k104 a1 hu
    let p1 := fun hu => k4 hu a1
    let p2 := of_not_ne (fun hu => k552 hu a0 p0 p1 a2 a3 a4 a5 a6 a7)
    let p3 := fun hu => k171 p2 hu
    let p4 := of_not_ne (fun hu => k548 hu a0 a2 a3 a5 a6 a7)
    let p5 := fun hu => k142 p4 hu
    let p6 := of_not_ne (fun hu => k41 hu p3 p5)
    let p7 := fun hu => k234 p6 hu
    let p8 := of_not_ne (fun hu => k44 p7 hu p0)
    let p9 := fun hu => k145 p4 hu
    let p10 := of_not_ne (fun hu => k390 p8 p9 hu a5)
    let p11 := fun hu => k241 p8 hu
    let p12 := fun hu => k168 p2 hu
    let p13 := fun hu => k20 hu p2
    let p14 := of_not_ne (fun hu => k462 p12 hu p13 p5 a7)
    let p15 := fun hu => k229 hu p14
    let p16 := of_not_ne (fun hu => k36 a7 p12 hu)
    let p17 := fun hu => k215 p16 hu
    let p18 := fun hu => k432 hu p15 p17
    let p19 := fun hu => k57 a0 hu
    let p20 := of_not_ne (fun hu => k553 hu p10 p11 p18 p19 a1 a5)
    let p21 := fun hu => k101 a1 hu
    let p22 := of_not_ne (fun hu => k52 hu p11 p9)
    let p23 := fun hu => k257 p22 hu
    let p24 := fun hu => k473 hu p20 p17 p12 a5 p0 p21 p23 p5
    let p25 := fun hu => k233 hu p20
    k38 p24 p15 p25
  have k555 : c 5 ≠ 2 → c 13 = 1 → c 40 ≠ 0 → c 24 ≠ 0 → c 38 = 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k150 hu a4
    let p1 := of_not_ne (fun hu => k13 hu p0 a0)
    let p2 := of_not_ne (fun hu => k515 a1 a2 a4 hu a0 a3)
    k143 p1 p2
  have k556 : c 17 = 0 → c 23 ≠ 0 → c 18 ≠ 2 → c 1 ≠ 0 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k234 a0 hu
    let p1 := of_not_ne (fun hu => k502 a0 a2 a3 hu)
    let p2 := of_not_ne (fun hu => k526 a2 hu p0 a1 a4 p1 a5)
    k540 p2 a4 a5
  have k557 : c 13 = 1 → c 17 ≠ 0 → c 40 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 38 = 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k452 hu a0 a4 a1
    k555 p0 a0 a2 a3 a5
  have k558 : c 21 ≠ 1 → c 22 ≠ 2 → c 36 = 2 → c 13 ≠ 1 → c 2 ≠ 2 → c 40 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k233 hu a2
    let p1 := fun hu => k504 hu p0 a0
    let p2 := fun hu => k446 hu a3 p1 a7 a4
    let p3 := fun hu => k512 hu a3 a7 a4
    let p4 := of_not_ne (fun hu => k503 hu a6 a3 a9 a1 a2 a4 a7 a0)
    let p5 := fun hu => k198 p4 hu
    let p6 := of_not_ne (fun hu => k89 a5 p5 hu)
    k367 a8 p2 p3 a3 p6
  have k559 : c 5 = 2 → c 36 = 2 → c 13 ≠ 1 → c 17 ≠ 0 → c 2 ≠ 2 → c 8 ≠ 2 → c 40 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k145 a0 hu
    let p1 := of_not_ne (fun hu => k558 hu p0 a1 a2 a4 a6 a7 a8 a9 a10)
    let p2 := fun hu => k223 hu p1
    let p3 := fun hu => k233 hu a1
    let p4 := of_not_ne (fun hu => k38 hu p2 p3)
    let p5 := fun hu => k142 a0 hu
    let p6 := fun hu => k214 hu p1
    let p7 := of_not_ne (fun hu => k391 a3 a5 p5 hu p6)
    k228 p4 p7
  have k560 : c 36 = 2 → c 13 ≠ 1 → c 17 ≠ 0 → c 2 ≠ 2 → c 8 ≠ 2 → c 40 ≠ 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 31 ≠ 1 → c 5 ≠ 1 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k559 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a10
    let p1 := of_not_ne (fun hu => k13 hu a9 p0)
    let p2 := fun hu => k146 p1 hu
    let p3 := of_not_ne (fun hu => k514 a1 a7 a5 a8 p2 p0 a10 a6 hu a3)
    let p4 := fun hu => k226 hu p3
    let p5 := fun hu => k233 hu a0
    let p6 := of_not_ne (fun hu => k38 hu p4 p5)
    let p7 := fun hu => k228 p6 hu
    let p8 := fun hu => k298 hu a0
    let p9 := of_not_ne (fun hu => k74 p2 hu p8)
    let p10 := fun hu => k294 p9 hu
    let p11 := of_not_ne (fun hu => k504 p3 p5 hu)
    let p12 := fun hu => k214 hu p11
    let p13 := fun hu => k375 hu a2 a4 p12
    k78 p7 p10 p13
  have k561 : c 24 ≠ 0 → c 6 ≠ 2 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k551 hu a0 a1 a2 a3)
    let p1 := fun hu => k267 hu a2
    let p2 := of_not_ne (fun hu => k60 a0 p1 hu)
    let p3 := fun hu => k134 hu p2
    let p4 := fun hu => k181 hu a3
    let p5 := fun hu => k92 a3 hu
    let p6 := fun hu => k513 hu p3 p4 p5
    let p7 := fun hu => k540 hu a2 a3
    let p8 := fun hu => k219 hu a3
    let p9 := fun hu => k554 hu p0 p6 a0 a1 p7 a2 p8
    let p10 := fun hu => k104 p0 hu
    let p11 := fun hu => k4 hu p0
    let p12 := fun hu => k556 hu p9 p10 p11 a2 a3
    let p13 := fun hu => k557 hu p12 p6 a0 p7 a2
    let p14 := fun hu => k107 p0 hu
    let p15 := of_not_ne (fun hu => k56 p9 hu p14)
    let p16 := fun hu => k127 hu p15
    let p17 := of_not_ne (fun hu => k8 p7 p16 hu)
    let p18 := fun hu => k264 p15 hu
    let p19 := fun hu => k110 hu p17
    let p20 := fun hu => k101 p0 hu
    let p21 := fun hu => k286 hu a2
    let p22 := fun hu => k150 hu a2
    let p23 := fun hu => k88 a2 hu
    let p24 := fun hu => k560 hu p13 p12 p19 p20 p6 a0 p7 p21 p22 p23
    let p25 := of_not_ne (fun hu => k82 hu p18 p24)
    let p26 := fun hu => k117 hu p25
    let p27 := of_not_ne (fun hu => k341 p17 hu p13 p26)
    let p28 := fun hu => k178 p27 hu
    let p29 := fun hu => k296 hu p25
    let p30 := of_not_ne (fun hu => k5 p26 hu p19)
    let p31 := fun hu => k115 p30 hu
    let p32 := of_not_ne (fun hu => k514 p13 p7 p6 p21 p29 hu p23 a0 p31 p19)
    let p33 := fun hu => k145 p32 hu
    let p34 := fun hu => k512 hu p13 p7 p19
    let p35 := fun hu => k367 p21 p28 p34 p13 hu
    let p36 := of_not_ne (fun hu => k89 p6 hu p35)
    let p37 := fun hu => k198 hu p36
    k480 p13 p28 p19 p7 p33 p23 p37 a0
  have k562 : c 2 ≠ 2 → c 36 ≠ 2 → c 2 ≠ 1 → c 17 ≠ 0 → c 5 = 2 → c 13 ≠ 1 → c 20 ≠ 2 → c 35 ≠ 0 → c 8 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k5 hu a2 a0)
    let p1 := of_not_ne (fun hu => k444 hu a7 a6 a5 a9 a0)
    let p2 := of_not_ne (fun hu => k445 p0 p1 hu)
    let p3 := fun hu => k117 p0 hu
    let p4 := of_not_ne (fun hu => k82 p3 hu a1)
    let p5 := fun hu => k297 hu p4
    let p6 := fun hu => k148 a4 hu
    let p7 := of_not_ne (fun hu => k74 hu p5 p6)
    let p8 := fun hu => k142 a4 hu
    let p9 := of_not_ne (fun hu => k41 a3 hu p8)
    let p10 := fun hu => k238 p9 hu
    let p11 := of_not_ne (fun hu => k486 p7 hu a1 p10)
    let p12 := fun hu => k40 p11 hu
    let p13 := fun hu => k293 p7 hu
    let p14 := of_not_ne (fun hu => k391 a3 a8 p8 p13 hu)
    let p15 := fun hu => k214 p14 hu
    k504 p2 p12 p15
  have k563 : c 2 = 2 → c 2 ≠ 1 → c 23 ≠ 2 → c 8 ≠ 1 → c 5 = 2 → c 3 ≠ 0 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k7 hu a0
    let p1 := fun hu => k142 a4 hu
    let p2 := fun hu => k148 a4 hu
    let p3 := of_not_ne (fun hu => k542 p0 a1 p1 p2 a3 hu a6)
    let p4 := fun hu => k263 hu p3
    let p5 := fun hu => k110 a0 hu
    let p6 := of_not_ne (fun hu => k8 a5 hu p5)
    let p7 := fun hu => k127 p6 hu
    k56 p4 p7 a2
  have k564 : c 17 ≠ 0 → c 5 = 2 → c 13 ≠ 1 → c 6 ≠ 2 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k142 a1 hu
    let p1 := of_not_ne (fun hu => k41 a0 hu p0)
    let p2 := fun hu => k171 hu p1
    let p3 := fun hu => k181 hu a5
    let p4 := fun hu => k517 hu a3 p2 p3
    let p5 := of_not_ne (fun hu => k561 hu a3 a4 a5)
    let p6 := fun hu => k155 hu p5
    let p7 := of_not_ne (fun hu => k15 p6 hu a3)
    let p8 := fun hu => k97 hu p7
    let p9 := of_not_ne (fun hu => k2 p4 p8 hu)
    let p10 := fun hu => k101 p9 hu
    let p11 := fun hu => k104 p9 hu
    let p12 := fun hu => k153 p7 hu
    let p13 := of_not_ne (fun hu => k25 p3 p12 hu)
    let p14 := fun hu => k131 hu p13
    let p15 := fun hu => k92 a5 hu
    let p16 := fun hu => k513 hu p14 p3 p15
    let p17 := fun hu => k132 hu p5
    let p18 := of_not_ne (fun hu => k12 p17 hu p14)
    let p19 := fun hu => k136 p18 hu
    let p20 := of_not_ne (fun hu => k89 p16 p19 hu)
    let p21 := fun hu => k354 a1 p11 hu a0 p20
    let p22 := fun hu => k281 hu a4
    let p23 := fun hu => k369 hu a3 p4 p22
    let p24 := fun hu => k540 hu a4 a5
    let p25 := fun hu => k219 hu a5
    let p26 := fun hu => k563 hu p21 p23 p2 a1 p24 p25
    let p27 := of_not_ne (fun hu => k5 hu p21 p26)
    let p28 := fun hu => k235 p1 hu
    let p29 := of_not_ne (fun hu => k44 hu p28 p11)
    let p30 := fun hu => k240 p29 hu
    let p31 := fun hu => k145 a1 hu
    let p32 := of_not_ne (fun hu => k52 p30 hu p31)
    let p33 := of_not_ne (fun hu => k370 p27 p32 hu p20)
    let p34 := fun hu => k226 hu p33
    let p35 := fun hu => k286 hu a4
    let p36 := fun hu => k111 p27 hu
    let p37 := of_not_ne (fun hu => k367 p35 hu p36 a2 p20)
    let p38 := fun hu => k208 p37 hu
    let p39 := fun hu => k311 hu
    let p40 := fun hu => k292 hu p20
    let p41 := of_not_ne (fun hu => k73 hu p39 p40)
    let p42 := fun hu => k288 p41 hu
    let p43 := of_not_ne (fun hu => k562 p26 hu p21 a0 a1 a2 p38 p42 p10 p24)
    let p44 := fun hu => k233 hu p43
    let p45 := of_not_ne (fun hu => k38 hu p34 p44)
    let p46 := fun hu => k228 p45 hu
    let p47 := of_not_ne (fun hu => k504 p33 p44 hu)
    let p48 := fun hu => k214 hu p47
    k391 a0 p10 p0 p46 p48
  have k565 : c 1 ≠ 2 → c 6 ≠ 2 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k541 hu a0 a1 a2 a3)
    let p1 := fun hu => k105 hu p0
    let p2 := fun hu => k281 hu a2
    let p3 := of_not_ne (fun hu => k561 hu a1 a2 a3)
    let p4 := fun hu => k155 hu p3
    let p5 := fun hu => k58 p0 hu
    let p6 := fun hu => k381 hu p2 p4 p5
    k2 p1 p6 a0
  have k566 : c 5 = 2 → c 13 ≠ 1 → c 6 ≠ 2 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k564 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k234 p0 hu
    let p2 := fun hu => k145 a0 hu
    let p3 := fun hu => k540 hu a3 a4
    let p4 := fun hu => k390 hu p2 a1 p3
    let p5 := of_not_ne (fun hu => k565 hu a2 a3 a4)
    let p6 := fun hu => k104 p5 hu
    k44 p1 p4 p6
  have k567 : c 23 = 0 → c 33 ≠ 0 → c 5 ≠ 2 → c 13 ≠ 1 → c 1 = 2 → c 20 ≠ 2 → c 35 ≠ 0 → c 8 ≠ 2 → c 6 ≠ 0 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := fun hu => k263 a0 hu
    let p1 := fun hu => k57 a0 hu
    let p2 := of_not_ne (fun hu => k331 a4 a8 p1 hu)
    let p3 := fun hu => k279 p2 hu
    let p4 := of_not_ne (fun hu => k74 a1 hu p3)
    let p5 := fun hu => k297 p4 hu
    let p6 := of_not_ne (fun hu => k82 p0 p5 hu)
    let p7 := fun hu => k119 hu p6
    let p8 := of_not_ne (fun hu => k444 hu a6 a5 a3 a9 p7)
    let p9 := of_not_ne (fun hu => k446 p8 a3 hu a9 p7)
    let p10 := fun hu => k233 hu p6
    let p11 := of_not_ne (fun hu => k504 p9 p10 hu)
    let p12 := fun hu => k223 hu p11
    let p13 := of_not_ne (fun hu => k38 hu p12 p10)
    let p14 := fun hu => k4 hu a4
    let p15 := fun hu => k386 hu a7 p14 a2 a5 a3 a9 a10
    let p16 := of_not_ne (fun hu => k13 hu p15 a2)
    let p17 := fun hu => k140 p16 hu
    let p18 := fun hu => k214 hu p11
    let p19 := of_not_ne (fun hu => k377 p17 a7 p3 a2 a5 a3 a9 hu a10 p18)
    k228 p13 p19
  have k568 : c 13 ≠ 1 → c 6 ≠ 2 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k150 hu a2
    let p1 := fun hu => k566 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => k13 hu p0 p1)
    let p3 := fun hu => k140 p2 hu
    let p4 := of_not_ne (fun hu => k565 hu a1 a2 a3)
    let p5 := fun hu => k101 p4 hu
    let p6 := fun hu => k311 hu
    let p7 := fun hu => k181 hu a3
    let p8 := of_not_ne (fun hu => k561 hu a1 a2 a3)
    let p9 := fun hu => k155 hu p8
    let p10 := of_not_ne (fun hu => k15 p9 hu a1)
    let p11 := fun hu => k153 p10 hu
    let p12 := of_not_ne (fun hu => k25 p7 p11 hu)
    let p13 := fun hu => k131 hu p12
    let p14 := fun hu => k92 a3 hu
    let p15 := fun hu => k513 hu p13 p7 p14
    let p16 := fun hu => k132 hu p8
    let p17 := of_not_ne (fun hu => k12 p16 hu p13)
    let p18 := fun hu => k136 p17 hu
    let p19 := of_not_ne (fun hu => k89 p15 p18 hu)
    let p20 := fun hu => k292 hu p19
    let p21 := of_not_ne (fun hu => k73 hu p6 p20)
    let p22 := fun hu => k288 p21 hu
    let p23 := fun hu => k188 hu p8
    let p24 := fun hu => k199 hu p19
    let p25 := of_not_ne (fun hu => k29 p23 hu p24)
    let p26 := fun hu => k195 p25 hu
    let p27 := of_not_ne (fun hu => k81 p22 p26 hu)
    let p28 := fun hu => k254 hu p27
    let p29 := fun hu => k104 p4 hu
    let p30 := fun hu => k143 p2 hu
    let p31 := fun hu => k146 p2 hu
    let p32 := fun hu => k540 hu a2 a3
    let p33 := fun hu => k88 a2 hu
    let p34 := fun hu => k567 hu p31 p1 a0 p4 p28 p22 p5 p9 p32 p33
    let p35 := fun hu => k107 p4 hu
    let p36 := of_not_ne (fun hu => k56 p34 hu p35)
    let p37 := fun hu => k127 hu p36
    let p38 := of_not_ne (fun hu => k340 hu p29 p30 a0 p37)
    let p39 := of_not_ne (fun hu => k355 a0 p28 p38 hu p22)
    let p40 := fun hu => k117 p39 hu
    let p41 := fun hu => k264 p36 hu
    let p42 := of_not_ne (fun hu => k82 p40 p41 hu)
    let p43 := fun hu => k298 hu p42
    let p44 := fun hu => k286 hu a2
    let p45 := fun hu => k111 p39 hu
    let p46 := of_not_ne (fun hu => k367 p44 hu p45 a0 p19)
    let p47 := of_not_ne (fun hu => k445 p39 p46 hu)
    let p48 := fun hu => k226 hu p47
    let p49 := fun hu => k233 hu p42
    let p50 := of_not_ne (fun hu => k38 hu p48 p49)
    let p51 := fun hu => k228 p50 hu
    let p52 := of_not_ne (fun hu => k504 p47 p49 hu)
    let p53 := fun hu => k214 hu p52
    k377 p3 p5 p43 p1 p28 a0 p32 p51 p33 p53
  have k569 : c 6 ≠ 2 → c 38 = 1 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k568 hu a0 a1 a2)
    let p1 := fun hu => k204 p0 hu
    let p2 := of_not_ne (fun hu => k561 hu a0 a1 a2)
    let p3 := fun hu => k188 hu p2
    let p4 := fun hu => k181 hu a2
    let p5 := fun hu => k155 hu p2
    let p6 := of_not_ne (fun hu => k15 p5 hu a0)
    let p7 := fun hu => k153 p6 hu
    let p8 := of_not_ne (fun hu => k25 p4 p7 hu)
    let p9 := fun hu => k131 hu p8
    let p10 := fun hu => k92 a2 hu
    let p11 := fun hu => k513 hu p9 p4 p10
    let p12 := fun hu => k132 hu p2
    let p13 := of_not_ne (fun hu => k12 p12 hu p9)
    let p14 := fun hu => k136 p13 hu
    let p15 := of_not_ne (fun hu => k89 p11 p14 hu)
    let p16 := fun hu => k199 hu p15
    let p17 := of_not_ne (fun hu => k29 p3 hu p16)
    let p18 := fun hu => k201 p0 hu
    let p19 := fun hu => k311 hu
    let p20 := fun hu => k292 hu p15
    let p21 := of_not_ne (fun hu => k73 hu p19 p20)
    let p22 := fun hu => k288 p21 hu
    let p23 := of_not_ne (fun hu => k326 p17 p18 hu p22)
    let p24 := fun hu => k259 hu p23
    let p25 := of_not_ne (fun hu => k52 hu p1 p24)
    let p26 := fun hu => k143 hu p25
    let p27 := fun hu => k150 hu a1
    let p28 := of_not_ne (fun hu => k13 p26 p27 hu)
    let p29 := fun hu => k540 hu a1 a2
    let p30 := of_not_ne (fun hu => k452 p28 p0 p29 hu)
    let p31 := of_not_ne (fun hu => k565 hu a0 a1 a2)
    let p32 := fun hu => k104 p31 hu
    let p33 := fun hu => k4 hu p31
    let p34 := of_not_ne (fun hu => k502 p30 p32 p33 hu)
    let p35 := fun hu => k168 p34 hu
    let p36 := fun hu => k20 hu p34
    let p37 := fun hu => k142 p28 hu
    let p38 := fun hu => k219 hu a2
    let p39 := of_not_ne (fun hu => k462 p35 hu p36 p37 p38)
    let p40 := fun hu => k229 hu p39
    let p41 := of_not_ne (fun hu => k36 p38 p35 hu)
    let p42 := fun hu => k215 p41 hu
    let p43 := fun hu => k432 hu p40 p42
    let p44 := of_not_ne (fun hu => k443 p0 hu p24 p29)
    let p45 := fun hu => k45 hu p44
    let p46 := of_not_ne (fun hu => k526 p32 p29 p45 hu a1 p34 a2)
    let p47 := fun hu => k57 p46 hu
    let p48 := of_not_ne (fun hu => k553 hu p0 p1 p43 p47 p31 p29)
    let p49 := fun hu => k101 p31 hu
    let p50 := fun hu => k72 hu p23
    let p51 := fun hu => k473 hu p48 p42 p35 p29 p32 p49 p50 p37
    let p52 := fun hu => k233 hu p48
    k38 p51 p40 p52
  have k570 : c 13 = 1 → c 20 ≠ 0 → c 8 ≠ 1 → c 1 ≠ 2 → c 6 ≠ 0 → c 3 ≠ 0 → c 31 ≠ 1 → c 28 ≠ 1 → c 5 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k201 a0 hu
    let p1 := of_not_ne (fun hu => k48 a1 p0 hu)
    let p2 := fun hu => k33 hu a0
    let p3 := of_not_ne (fun hu => k537 p1 hu p2 a6)
    let p4 := fun hu => k145 hu p3
    let p5 := of_not_ne (fun hu => k13 hu a8 p4)
    let p6 := fun hu => k140 p5 hu
    let p7 := fun hu => k121 hu a0
    let p8 := of_not_ne (fun hu => k8 a5 p7 hu)
    let p9 := fun hu => k128 p8 hu
    let p10 := fun hu => k381 hu a7 a4 p9
    let p11 := of_not_ne (fun hu => k2 hu p10 a3)
    let p12 := of_not_ne (fun hu => k394 p11 p9 hu a5)
    let p13 := fun hu => k235 hu p12
    let p14 := fun hu => k99 p11 hu
    let p15 := of_not_ne (fun hu => k19 p14 a2 hu)
    let p16 := fun hu => k172 p15 hu
    k41 p6 p13 p16
  have k571 : c 23 = 2 → c 20 = 2 → c 34 ≠ 1 → c 17 ≠ 0 → c 5 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k265 a0 hu
    let p1 := fun hu => k59 hu a0
    let p2 := fun hu => k317 hu a5 p0 p1
    let p3 := fun hu => k202 hu a1
    let p4 := fun hu => k208 hu a1
    let p5 := of_not_ne (fun hu => k320 a5 p3 hu p0 p1 p4)
    let p6 := fun hu => k116 hu p5
    let p7 := of_not_ne (fun hu => k5 hu p2 p6)
    let p8 := fun hu => k117 p7 hu
    let p9 := fun hu => k497 hu a4 a3 p0 a2
    let p10 := fun hu => k227 hu p5
    let p11 := of_not_ne (fun hu => k38 p9 hu p10)
    let p12 := fun hu => k232 p11 hu
    k82 p8 p12 p0
  have k572 : c 23 ≠ 2 → c 18 ≠ 1 → c 1 ≠ 2 → c 6 ≠ 0 → c 3 ≠ 0 → c 28 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k394 hu a0 a1 a4
    let p1 := fun hu => k381 hu a5 a3 a0
    k2 p0 p1 a2
  have k573 : c 35 = 2 → c 40 ≠ 2 → c 12 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k311 hu
    let p1 := fun hu => k289 hu a0
    let p2 := of_not_ne (fun hu => k73 hu p0 p1)
    let p3 := fun hu => k291 p2 hu
    let p4 := fun hu => k196 hu a0
    let p5 := of_not_ne (fun hu => k29 a2 hu p4)
    let p6 := fun hu => k198 p5 hu
    k89 p3 p6 a1
  have k574 : c 2 ≠ 0 → c 14 = 0 → c 2 ≠ 1 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k5 a0 a2 hu)
    let p1 := fun hu => k113 p0 hu
    k531 a1 p1 a0
  have k575 : c 8 = 2 → c 17 ≠ 0 → c 5 ≠ 2 → c 35 ≠ 2 → c 20 ≠ 0 → c 1 ≠ 2 → c 6 ≠ 0 → c 3 ≠ 0 → c 28 ≠ 1 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k172 a0 hu
    let p1 := of_not_ne (fun hu => k41 a1 hu p0)
    let p2 := fun hu => k235 p1 hu
    let p3 := of_not_ne (fun hu => k572 hu p2 a5 a6 a7 a8)
    let p4 := fun hu => k169 a0 hu
    let p5 := of_not_ne (fun hu => k36 a9 hu p4)
    let p6 := fun hu => k217 p5 hu
    let p7 := fun hu => k571 p3 hu p6 a1 a2 a7
    let p8 := of_not_ne (fun hu => k48 a4 hu p7)
    let p9 := fun hu => k207 hu p8
    let p10 := fun hu => k253 p8 hu
    let p11 := of_not_ne (fun hu => k81 hu p10 a3)
    let p12 := fun hu => k299 p11 hu
    let p13 := fun hu => k312 hu
    let p14 := of_not_ne (fun hu => k85 p12 p13 hu)
    let p15 := fun hu => k212 hu p14
    let p16 := of_not_ne (fun hu => k35 hu p9 p15)
    let p17 := fun hu => k265 p3 hu
    let p18 := fun hu => k59 hu p3
    let p19 := fun hu => k317 hu a7 p17 p18
    let p20 := of_not_ne (fun hu => k574 hu p16 p19)
    let p21 := fun hu => k114 p20 hu
    let p22 := fun hu => k497 hu a2 a1 p17 p6
    let p23 := fun hu => k117 p20 hu
    let p24 := of_not_ne (fun hu => k82 p23 hu p17)
    let p25 := fun hu => k232 hu p24
    let p26 := of_not_ne (fun hu => k38 p22 p25 hu)
    let p27 := fun hu => k227 p26 hu
    let p28 := of_not_ne (fun hu => k62 p21 hu p27)
    let p29 := fun hu => k244 hu p28
    let p30 := fun hu => k209 p16 hu
    let p31 := fun hu => k309 hu
    let p32 := of_not_ne (fun hu => k68 p30 p31 hu)
    let p33 := fun hu => k247 hu p32
    let p34 := of_not_ne (fun hu => k47 hu p29 p33)
    let p35 := fun hu => k248 p34 hu
    let p36 := fun hu => k310 hu
    let p37 := fun hu => k306 hu
    let p38 := fun hu => k274 p28 hu
    let p39 := of_not_ne (fun hu => k64 p37 p38 hu)
    let p40 := fun hu => k276 p39 hu
    k69 p35 p36 p40
  have k576 : c 26 = 1 → c 19 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k244 hu a0
    let p1 := of_not_ne (fun hu => k47 hu p0 a1)
    let p2 := fun hu => k248 p1 hu
    let p3 := fun hu => k310 hu
    let p4 := fun hu => k306 hu
    let p5 := fun hu => k274 a0 hu
    let p6 := of_not_ne (fun hu => k64 p4 p5 hu)
    let p7 := fun hu => k276 p6 hu
    k69 p2 p3 p7
  have k577 : c 26 = 2 → c 16 ≠ 1 → c 36 ≠ 2 → c 17 ≠ 0 → c 5 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k432 a0 a1 hu)
    let p1 := fun hu => k215 hu p0
    let p2 := of_not_ne (fun hu => k36 a5 hu p1)
    let p3 := fun hu => k227 hu a0
    let p4 := of_not_ne (fun hu => k38 hu a1 p3)
    let p5 := of_not_ne (fun hu => k497 p4 a4 a3 a2 hu)
    k217 p2 p5
  have k578 : c 26 ≠ 2 → c 14 ≠ 2 → c 36 ≠ 2 → c 23 ≠ 1 → c 20 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k396 hu a5 a3 a2 a0
    let p1 := of_not_ne (fun hu => k48 a4 hu p0)
    let p2 := fun hu => k207 hu p1
    let p3 := of_not_ne (fun hu => k35 hu p2 a1)
    let p4 := of_not_ne (fun hu => k320 a5 hu a0 a2 a3 a1)
    let p5 := fun hu => k175 hu p4
    let p6 := of_not_ne (fun hu => k531 p3 p5 hu)
    let p7 := fun hu => k114 p6 hu
    let p8 := fun hu => k209 p3 hu
    let p9 := fun hu => k309 hu
    let p10 := of_not_ne (fun hu => k68 p8 p9 hu)
    let p11 := fun hu => k247 hu p10
    let p12 := fun hu => k576 hu p11
    k62 p7 p12 a0
  have k579 : c 26 = 2 → c 2 ≠ 1 → c 36 ≠ 2 → c 17 ≠ 0 → c 5 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k116 hu a0
    let p1 := of_not_ne (fun hu => k5 hu a1 p0)
    let p2 := fun hu => k117 p1 hu
    let p3 := of_not_ne (fun hu => k577 a0 hu a2 a3 a4 a5)
    let p4 := fun hu => k232 p3 hu
    k82 p2 p4 a2
  have k580 : c 5 ≠ 2 → c 35 ≠ 2 → c 20 ≠ 0 → c 8 ≠ 1 → c 1 ≠ 2 → c 6 ≠ 0 → c 3 ≠ 0 → c 28 ≠ 1 → c 5 ≠ 1 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k13 hu a8 a0)
    let p1 := fun hu => k140 p0 hu
    let p2 := fun hu => k575 hu p1 a0 a1 a2 a4 a5 a6 a7 a9
    let p3 := of_not_ne (fun hu => k19 hu a3 p2)
    let p4 := fun hu => k99 hu p3
    let p5 := of_not_ne (fun hu => k2 p4 hu a4)
    let p6 := fun hu => k106 p5 hu
    let p7 := of_not_ne (fun hu => k381 p5 a7 a5 hu)
    let p8 := fun hu => k265 p7 hu
    let p9 := fun hu => k317 hu a6 p8 p6
    let p10 := fun hu => k579 hu p9 p8 p1 a0 a9
    let p11 := fun hu => k396 hu a6 p6 p8 p10
    let p12 := of_not_ne (fun hu => k48 a2 hu p11)
    let p13 := fun hu => k253 p12 hu
    let p14 := of_not_ne (fun hu => k81 hu p13 a1)
    let p15 := fun hu => k312 hu
    let p16 := of_not_ne (fun hu => k578 p10 hu p8 p6 a2 a6)
    let p17 := fun hu => k212 p16 hu
    let p18 := of_not_ne (fun hu => k85 hu p15 p17)
    k299 p14 p18
  have k581 : c 38 = 1 → c 41 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k569 hu a0 a1)
    let p1 := fun hu => k281 hu a0
    let p2 := fun hu => k88 a0 hu
    let p3 := fun hu => k181 hu a1
    let p4 := of_not_ne (fun hu => k519 p0 p1 p2 hu p3)
    let p5 := fun hu => k137 p4 hu
    let p6 := of_not_ne (fun hu => k465 p0 p1 p2 hu)
    let p7 := fun hu => k188 hu p6
    let p8 := fun hu => k286 hu a0
    let p9 := fun hu => k532 hu p5 p7 p8
    let p10 := fun hu => k540 hu a0 a1
    let p11 := fun hu => k573 hu p5 p7
    let p12 := fun hu => k154 p0 hu
    let p13 := of_not_ne (fun hu => k25 p3 hu p12)
    let p14 := fun hu => k165 hu p13
    let p15 := fun hu => k98 hu p0
    let p16 := fun hu => k16 hu p0
    let p17 := fun hu => k150 hu a0
    let p18 := fun hu => k219 hu a1
    let p19 := of_not_ne (fun hu => k580 hu p11 p9 p14 p15 p16 p10 p1 p17 p18)
    let p20 := fun hu => k145 p19 hu
    let p21 := fun hu => k570 hu p9 p14 p15 p16 p10 p8 p1 p17
    let p22 := fun hu => k390 hu p20 p21 p10
    let p23 := of_not_ne (fun hu => k572 hu p22 p15 p16 p10 p1)
    let p24 := fun hu => k59 hu p23
    let p25 := fun hu => k265 p23 hu
    let p26 := fun hu => k160 p0 hu
    let p27 := of_not_ne (fun hu => k65 hu p1 p26)
    let p28 := fun hu => k277 p27 hu
    let p29 := fun hu => k148 p19 hu
    let p30 := of_not_ne (fun hu => k74 p28 hu p29)
    let p31 := fun hu => k297 p30 hu
    let p32 := of_not_ne (fun hu => k82 hu p31 p25)
    let p33 := fun hu => k117 hu p32
    let p34 := fun hu => k317 hu p10 p25 p24
    let p35 := of_not_ne (fun hu => k5 p33 p34 hu)
    let p36 := fun hu => k116 p35 hu
    let p37 := fun hu => k396 hu p10 p24 p25 p36
    let p38 := of_not_ne (fun hu => k48 p9 hu p37)
    let p39 := fun hu => k253 p38 hu
    let p40 := of_not_ne (fun hu => k81 hu p39 p11)
    let p41 := fun hu => k312 hu
    let p42 := of_not_ne (fun hu => k578 p36 hu p25 p24 p9 p10)
    let p43 := fun hu => k212 p42 hu
    let p44 := of_not_ne (fun hu => k85 hu p41 p43)
    k299 p40 p44
  have k582 : c 12 ≠ 1 → c 3 ≠ 0 → c 23 = 2 → c 5 = 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k581 hu a4
    let p1 := fun hu => k151 a3 hu
    let p2 := of_not_ne (fun hu => k86 hu p0 p1)
    let p3 := fun hu => k280 hu p2
    let p4 := fun hu => k262 a2 hu
    let p5 := of_not_ne (fun hu => k65 p3 hu p4)
    let p6 := fun hu => k278 p5 hu
    let p7 := fun hu => k148 a3 hu
    let p8 := of_not_ne (fun hu => k74 hu p6 p7)
    let p9 := fun hu => k266 hu p2
    let p10 := fun hu => k501 a2 hu p1 a0 p9
    let p11 := fun hu => k59 hu a2
    let p12 := fun hu => k466 hu a3 a0 p1 p9 a4
    let p13 := fun hu => k219 hu a4
    let p14 := of_not_ne (fun hu => k479 p10 hu a1 p11 p12 a3 a0 p1 p9 p13)
    k296 p8 p14
  have k583 : c 8 ≠ 2 → c 35 ≠ 0 → c 2 ≠ 2 → c 8 ≠ 1 → c 13 ≠ 1 → c 20 ≠ 2 → c 3 ≠ 0 → c 2 ≠ 1 → c 5 = 2 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k19 hu a3 a0)
    let p1 := fun hu => k170 p0 hu
    k562 a2 a9 a7 p1 a8 a4 a5 a1 a0 a6
  have k584 : c 14 = 2 → c 8 ≠ 1 → c 13 ≠ 1 → c 20 ≠ 2 → c 3 ≠ 0 → c 33 = 0 → c 5 = 2 → c 36 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k312 hu
    let p1 := fun hu => k212 a0 hu
    let p2 := of_not_ne (fun hu => k85 hu p0 p1)
    let p3 := fun hu => k299 hu p2
    let p4 := fun hu => k296 a5 hu
    let p5 := of_not_ne (fun hu => k82 p4 hu a7)
    let p6 := fun hu => k118 hu p5
    let p7 := fun hu => k142 a6 hu
    let p8 := fun hu => k76 a5 hu
    let p9 := of_not_ne (fun hu => k542 hu p6 p7 p8 a1 p4 a8)
    let p10 := fun hu => k7 p9 hu
    let p11 := of_not_ne (fun hu => k583 hu p3 p10 a1 a2 a3 a4 p6 a6 a7)
    let p12 := fun hu => k169 p11 hu
    let p13 := of_not_ne (fun hu => k36 a8 hu p12)
    let p14 := fun hu => k217 p13 hu
    let p15 := of_not_ne (fun hu => k486 a5 hu a7 p14)
    let p16 := of_not_ne (fun hu => k445 p9 a0 hu)
    let p17 := fun hu => k214 p13 hu
    let p18 := of_not_ne (fun hu => k504 p16 hu p17)
    k40 p15 p18
  have k585 : c 3 ≠ 0 → c 23 = 2 → c 5 = 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k582 hu a0 a1 a2 a5)
    let p1 := fun hu => k192 p0 hu
    let p2 := fun hu => k581 hu a5
    let p3 := fun hu => k151 a2 hu
    let p4 := of_not_ne (fun hu => k86 hu p2 p3)
    let p5 := fun hu => k262 a1 hu
    let p6 := fun hu => k189 p0 hu
    let p7 := of_not_ne (fun hu => k400 p4 p5 p6 hu)
    let p8 := fun hu => k96 hu p7
    let p9 := fun hu => k107 hu a1
    let p10 := of_not_ne (fun hu => k2 p8 hu p9)
    let p11 := fun hu => k100 p10 hu
    let p12 := fun hu => k128 hu a1
    let p13 := of_not_ne (fun hu => k8 a0 hu p12)
    let p14 := fun hu => k121 p13 hu
    let p15 := fun hu => k59 hu a1
    let p16 := fun hu => k396 hu a0 p15 a3 a4
    let p17 := fun hu => k280 hu p4
    let p18 := of_not_ne (fun hu => k65 p17 hu p5)
    let p19 := fun hu => k278 p18 hu
    let p20 := fun hu => k148 a2 hu
    let p21 := of_not_ne (fun hu => k74 hu p19 p20)
    let p22 := fun hu => k219 hu a5
    let p23 := fun hu => k584 hu p11 p14 p16 a0 p21 a2 a3 p22
    let p24 := fun hu => k317 hu a0 a3 p15
    let p25 := fun hu => k142 a2 hu
    let p26 := fun hu => k296 p21 hu
    let p27 := of_not_ne (fun hu => k542 hu p24 p25 p20 p11 p26 p22)
    let p28 := fun hu => k111 p27 hu
    let p29 := fun hu => k266 hu p4
    let p30 := of_not_ne (fun hu => k60 p29 p6 hu)
    let p31 := fun hu => k134 hu p30
    let p32 := fun hu => k181 hu a5
    let p33 := fun hu => k92 a5 hu
    let p34 := fun hu => k513 hu p31 p32 p33
    let p35 := fun hu => k198 p0 hu
    let p36 := of_not_ne (fun hu => k89 p34 p35 hu)
    k367 p1 p23 p28 p14 p36
  have k586 : c 23 = 2 → c 5 = 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k581 hu a4
    let p1 := fun hu => k151 a1 hu
    let p2 := of_not_ne (fun hu => k86 hu p0 p1)
    let p3 := fun hu => k262 a0 hu
    let p4 := of_not_ne (fun hu => k585 hu a0 a1 a2 a3 a4)
    let p5 := fun hu => k108 hu p4
    let p6 := fun hu => k280 hu p2
    let p7 := of_not_ne (fun hu => k65 p6 hu p3)
    let p8 := fun hu => k278 p7 hu
    let p9 := fun hu => k148 a1 hu
    let p10 := of_not_ne (fun hu => k74 hu p8 p9)
    let p11 := fun hu => k296 p10 hu
    let p12 := of_not_ne (fun hu => k82 p11 hu a2)
    let p13 := fun hu => k118 hu p12
    let p14 := fun hu => k142 a1 hu
    let p15 := fun hu => k219 hu a4
    let p16 := of_not_ne (fun hu => k542 p5 p13 p14 p9 hu p11 p15)
    let p17 := fun hu => k100 hu p16
    let p18 := fun hu => k107 hu a0
    let p19 := of_not_ne (fun hu => k2 hu p17 p18)
    let p20 := fun hu => k96 p19 hu
    let p21 := fun hu => k165 p16 hu
    let p22 := fun hu => k181 hu a4
    let p23 := of_not_ne (fun hu => k25 p22 p21 hu)
    let p24 := fun hu => k131 hu p23
    let p25 := fun hu => k325 hu p20 p21 p24
    k400 p2 p3 p25 p20
  have k587 : c 3 = 0 → c 23 ≠ 2 → c 5 = 2 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k126 a0 hu
    let p1 := of_not_ne (fun hu => k56 p0 hu a1)
    let p2 := fun hu => k261 p1 hu
    let p3 := fun hu => k151 a2 hu
    let p4 := fun hu => k540 a0 hu a4
    let p5 := of_not_ne (fun hu => k86 hu p4 p3)
    let p6 := fun hu => k266 hu p5
    let p7 := fun hu => k463 p2 a3 hu a2 p3 p6 a4
    let p8 := fun hu => k106 hu p1
    let p9 := fun hu => k148 a2 hu
    let p10 := fun hu => k142 a2 hu
    let p11 := fun hu => k123 a0 hu
    let p12 := fun hu => k108 hu a0
    let p13 := fun hu => k219 hu a4
    let p14 := fun hu => k535 hu p9 p10 p0 p11 p12 p2 p13
    k2 p7 p8 p14
  have k588 : c 23 = 1 → c 28 ≠ 1 → c 1 = 2 → c 2 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k148 a5 hu
    let p1 := fun hu => k142 a5 hu
    let p2 := fun hu => k57 hu a0
    let p3 := fun hu => k219 hu a6
    let p4 := of_not_ne (fun hu => k535 a2 p0 p1 p2 hu a3 a1 p3)
    let p5 := fun hu => k45 p4 hu
    let p6 := fun hu => k145 a5 hu
    let p7 := fun hu => k443 hu p5 p6 a4
    let p8 := fun hu => k127 hu a0
    let p9 := of_not_ne (fun hu => k8 a4 p8 hu)
    let p10 := fun hu => k110 hu p9
    let p11 := of_not_ne (fun hu => k5 a3 hu p10)
    let p12 := fun hu => k115 p11 hu
    let p13 := fun hu => k446 hu p7 p12 a4 p10
    let p14 := fun hu => k151 a5 hu
    let p15 := fun hu => k581 hu a6
    let p16 := of_not_ne (fun hu => k86 hu p15 p14)
    let p17 := fun hu => k266 hu p16
    let p18 := of_not_ne (fun hu => k480 p7 p13 p10 a4 p6 p14 hu p17)
    let p19 := fun hu => k198 p18 hu
    let p20 := fun hu => k104 a2 hu
    let p21 := fun hu => k234 hu p4
    let p22 := fun hu => k354 a5 p20 p11 p21 hu
    let p23 := of_not_ne (fun hu => k89 hu p19 p22)
    let p24 := fun hu => k189 p18 hu
    let p25 := of_not_ne (fun hu => k60 p17 p24 hu)
    let p26 := fun hu => k134 hu p25
    let p27 := fun hu => k181 hu a6
    let p28 := fun hu => k92 a6 hu
    k513 p23 p26 p27 p28
  have k589 : c 23 ≠ 1 → c 18 ≠ 2 → c 2 ≠ 0 → c 3 ≠ 0 → c 23 ≠ 2 → c 33 ≠ 2 → c 17 ≠ 2 → c 36 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k317 hu a3 a7 a0
    let p1 := of_not_ne (fun hu => k56 hu a0 a4)
    let p2 := fun hu => k263 p1 hu
    let p3 := of_not_ne (fun hu => k542 a2 p0 a6 a5 hu p2 a8)
    let p4 := fun hu => k171 p3 hu
    let p5 := of_not_ne (fun hu => k41 hu p4 a6)
    let p6 := fun hu => k234 p5 hu
    let p7 := of_not_ne (fun hu => k5 a2 p0 hu)
    let p8 := fun hu => k110 p7 hu
    let p9 := of_not_ne (fun hu => k8 a3 hu p8)
    let p10 := fun hu => k124 p9 hu
    k44 p6 p10 a1
  have k590 : c 1 = 2 → c 2 ≠ 0 → c 23 ≠ 2 → c 5 = 2 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k104 a0 hu
    let p1 := fun hu => k587 hu a2 a3 a4 a5
    let p2 := fun hu => k148 a3 hu
    let p3 := fun hu => k142 a3 hu
    let p4 := fun hu => k219 hu a5
    let p5 := of_not_ne (fun hu => k589 hu p0 a1 p1 a2 p2 p3 a4 p4)
    let p6 := fun hu => k261 p5 hu
    k588 p5 p6 a0 a1 p1 a3 a5
  have k591 : c 1 = 0 → c 23 ≠ 2 → c 5 = 2 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k105 a0 hu
    let p1 := of_not_ne (fun hu => k56 p0 hu a1)
    let p2 := fun hu => k261 p1 hu
    let p3 := fun hu => k151 a2 hu
    let p4 := fun hu => k581 hu a4
    let p5 := of_not_ne (fun hu => k86 hu p4 p3)
    let p6 := fun hu => k266 hu p5
    k463 p2 a3 a0 a2 p3 p6 a4
  have k592 : c 2 ≠ 0 → c 23 ≠ 2 → c 5 = 2 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k587 hu a1 a2 a3 a4
    let p1 := fun hu => k591 hu a1 a2 a3 a4
    let p2 := fun hu => k590 hu a0 a1 a2 a3 a4
    let p3 := of_not_ne (fun hu => k2 p1 hu p2)
    let p4 := fun hu => k106 p3 hu
    let p5 := fun hu => k317 hu p0 a3 p4
    let p6 := fun hu => k100 p3 hu
    let p7 := fun hu => k219 hu a4
    let p8 := fun hu => k563 hu p5 a1 p6 a2 p0 p7
    k5 a0 p5 p8
  have k593 : c 5 = 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k309 hu
    let p1 := fun hu => k586 hu a0 a1 a2 a3
    let p2 := of_not_ne (fun hu => k592 hu p1 a0 a1 a3)
    let p3 := fun hu => k114 p2 hu
    let p4 := of_not_ne (fun hu => k62 p3 hu a2)
    let p5 := of_not_ne (fun hu => k576 p4 hu)
    let p6 := fun hu => k247 p5 hu
    let p7 := of_not_ne (fun hu => k68 hu p0 p6)
    let p8 := fun hu => k209 hu p7
    let p9 := fun hu => k111 p2 hu
    let p10 := fun hu => k180 hu p5
    let p11 := of_not_ne (fun hu => k23 p9 hu p10)
    let p12 := fun hu => k177 p11 hu
    let p13 := of_not_ne (fun hu => k35 p8 p12 hu)
    let p14 := fun hu => k6 p2 hu
    let p15 := fun hu => k587 hu p1 a0 a1 a3
    let p16 := fun hu => k338 hu p10 p14 p15
    let p17 := fun hu => k117 p2 hu
    let p18 := of_not_ne (fun hu => k82 p17 hu a1)
    let p19 := fun hu => k264 hu p18
    let p20 := fun hu => k396 hu p15 p19 a1 a2
    let p21 := fun hu => k297 hu p18
    let p22 := fun hu => k148 a0 hu
    let p23 := of_not_ne (fun hu => k74 hu p21 p22)
    let p24 := fun hu => k219 hu a3
    let p25 := of_not_ne (fun hu => k584 p13 hu p16 p20 p15 p23 a0 a1 p24)
    let p26 := fun hu => k22 p25 hu
    let p27 := fun hu => k142 a0 hu
    let p28 := fun hu => k293 p23 hu
    let p29 := fun hu => k168 p25 hu
    let p30 := of_not_ne (fun hu => k391 hu p26 p27 p28 p29)
    let p31 := fun hu => k234 p30 hu
    let p32 := fun hu => k145 a0 hu
    let p33 := fun hu => k390 hu p32 p16 p15
    let p34 := fun hu => k591 hu p1 a0 a1 a3
    let p35 := fun hu => k100 hu p25
    let p36 := of_not_ne (fun hu => k2 p34 p35 hu)
    let p37 := fun hu => k104 p36 hu
    k44 p31 p33 p37
  have k594 : c 11 ≠ 1 → c 11 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k28 hu a0 a1)
    k305 p0
  have k595 : c 32 ≠ 0 → c 32 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k73 a0 hu a1)
    k311 p0
  have k596 : c 37 ≠ 0 → c 37 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k85 a0 hu a1)
    k312 p0
  have k597 : c 5 ≠ 0 → c 23 ≠ 1 → c 1 = 2 → c 5 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k104 a2 hu
    let p1 := fun hu => k4 hu a2
    let p2 := fun hu => k321 hu p0 a1 p1
    let p3 := fun hu => k101 a2 hu
    let p4 := of_not_ne (fun hu => k414 a3 p2 a1 p3 a0 p1 a4 a5 hu)
    let p5 := fun hu => k282 hu p4
    let p6 := of_not_ne (fun hu => k331 a2 hu a1 p5)
    let p7 := of_not_ne (fun hu => k13 a0 hu a3)
    let p8 := fun hu => k144 p7 hu
    let p9 := of_not_ne (fun hu => k431 a5 p0 p8 p2 a1 a4 p1 hu)
    let p10 := fun hu => k189 p9 hu
    let p11 := fun hu => k268 hu p4
    let p12 := of_not_ne (fun hu => k60 hu p10 p11)
    k155 p6 p12
  have k598 : c 23 ≠ 1 → c 1 = 2 → c 23 ≠ 2 → c 5 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 38 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k597 hu a0 a1 a3 a4 a5)
    let p1 := fun hu => k146 p0 hu
    let p2 := of_not_ne (fun hu => k56 hu a0 a2)
    let p3 := fun hu => k263 p2 hu
    let p4 := of_not_ne (fun hu => k82 p3 hu a4)
    let p5 := fun hu => k297 hu p4
    let p6 := of_not_ne (fun hu => k74 p1 p5 hu)
    let p7 := fun hu => k279 hu p6
    let p8 := of_not_ne (fun hu => k331 a1 hu a0 p7)
    let p9 := fun hu => k155 p8 hu
    let p10 := fun hu => k126 hu p2
    let p11 := fun hu => k149 p0 hu
    let p12 := of_not_ne (fun hu => k86 p11 a6 hu)
    let p13 := fun hu => k287 hu p12
    let p14 := fun hu => k4 hu a1
    let p15 := fun hu => k101 a1 hu
    let p16 := of_not_ne (fun hu => k434 a5 p10 a0 p13 a3 a4 p14 p15 hu)
    let p17 := fun hu => k189 p16 hu
    let p18 := fun hu => k268 hu p12
    k60 p9 p17 p18
  have k599 : c 38 = 2 → c 24 ≠ 0 → c 28 ≠ 1 → c 6 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k282 hu a0
    let p1 := of_not_ne (fun hu => k65 hu a2 p0)
    let p2 := fun hu => k158 hu p1
    let p3 := fun hu => k268 hu a0
    let p4 := of_not_ne (fun hu => k60 a1 hu p3)
    let p5 := fun hu => k156 hu p4
    k15 p2 p5 a3
  have k600 : c 38 ≠ 2 → c 2 = 1 → c 3 ≠ 0 → c 33 ≠ 0 → c 5 ≠ 2 → c 38 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k86 hu a5 a0)
    let p1 := fun hu => k149 hu p0
    let p2 := fun hu => k356 hu a2 a1 a3 a0
    k13 p1 p2 a4
  have k601 : c 3 ≠ 0 → c 2 ≠ 0 → c 33 ≠ 0 → c 28 ≠ 1 → c 3 ≠ 1 → c 6 ≠ 2 → c 5 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k8 a0 a4 hu)
    let p1 := fun hu => k110 hu p0
    let p2 := of_not_ne (fun hu => k5 a1 hu p1)
    let p3 := fun hu => k581 hu a7
    let p4 := of_not_ne (fun hu => k600 hu p2 a0 a2 a6 p3)
    let p5 := of_not_ne (fun hu => k599 p4 hu a3 a5)
    let p6 := fun hu => k188 hu p5
    let p7 := fun hu => k181 hu a7
    let p8 := fun hu => k155 hu p5
    let p9 := of_not_ne (fun hu => k15 p8 hu a5)
    let p10 := fun hu => k153 p9 hu
    let p11 := of_not_ne (fun hu => k25 p7 p10 hu)
    let p12 := fun hu => k131 hu p11
    let p13 := fun hu => k92 a7 hu
    let p14 := fun hu => k513 hu p12 p7 p13
    let p15 := fun hu => k132 hu p5
    let p16 := of_not_ne (fun hu => k12 p15 hu p12)
    let p17 := fun hu => k136 p16 hu
    let p18 := of_not_ne (fun hu => k89 p14 p17 hu)
    let p19 := fun hu => k199 hu p18
    let p20 := of_not_ne (fun hu => k29 p6 hu p19)
    let p21 := fun hu => k287 hu p4
    let p22 := of_not_ne (fun hu => k353 p21 hu p0 a1 p18)
    k192 p20 p22
  have k602 : c 24 = 0 → c 3 ≠ 2 → c 3 ≠ 1 → c 18 ≠ 2 → c 6 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k8 hu a2 a1)
    let p1 := fun hu => k123 p0 hu
    let p2 := of_not_ne (fun hu => k44 p1 hu a3)
    let p3 := fun hu => k188 hu a0
    let p4 := fun hu => k181 hu a5
    let p5 := fun hu => k155 hu a0
    let p6 := of_not_ne (fun hu => k15 p5 hu a4)
    let p7 := fun hu => k153 p6 hu
    let p8 := of_not_ne (fun hu => k25 p4 p7 hu)
    let p9 := fun hu => k131 hu p8
    let p10 := fun hu => k92 a5 hu
    let p11 := fun hu => k513 hu p9 p4 p10
    let p12 := fun hu => k132 hu a0
    let p13 := of_not_ne (fun hu => k12 p12 hu p9)
    let p14 := fun hu => k136 p13 hu
    let p15 := of_not_ne (fun hu => k89 p11 p14 hu)
    let p16 := fun hu => k199 hu p15
    let p17 := of_not_ne (fun hu => k29 p3 hu p16)
    let p18 := fun hu => k266 a0 hu
    let p19 := fun hu => k540 p0 hu a5
    let p20 := of_not_ne (fun hu => k86 p18 p19 hu)
    let p21 := fun hu => k287 hu p20
    let p22 := fun hu => k292 hu p15
    let p23 := of_not_ne (fun hu => k595 hu p22)
    let p24 := fun hu => k288 p23 hu
    let p25 := of_not_ne (fun hu => k326 p17 hu p21 p24)
    let p26 := fun hu => k201 hu p25
    let p27 := fun hu => k192 p17 hu
    let p28 := of_not_ne (fun hu => k70 hu p27 p21)
    let p29 := fun hu => k257 hu p28
    k336 p2 a1 p26 p29
  have k603 : c 1 = 2 → c 23 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k593 hu a2 a3 a4
    let p1 := fun hu => k581 hu a4
    let p2 := of_not_ne (fun hu => k598 hu a0 a1 p0 a2 a3 p1)
    let p3 := fun hu => k261 p2 hu
    let p4 := fun hu => k57 hu p2
    let p5 := fun hu => k404 hu p3 p4 a2
    let p6 := fun hu => k264 p2 hu
    let p7 := of_not_ne (fun hu => k82 hu p6 a2)
    let p8 := fun hu => k117 hu p7
    let p9 := fun hu => k127 hu p2
    let p10 := fun hu => k98 a0 hu
    let p11 := of_not_ne (fun hu => k601 hu p8 p5 p3 p9 p10 p0 a4)
    let p12 := fun hu => k10 p11 hu
    let p13 := fun hu => k104 a0 hu
    let p14 := fun hu => k602 hu p12 p9 p13 p10 a4
    let p15 := fun hu => k599 hu p14 p3 p10
    let p16 := of_not_ne (fun hu => k86 hu p1 p15)
    let p17 := fun hu => k149 hu p16
    let p18 := of_not_ne (fun hu => k13 p17 hu p0)
    let p19 := fun hu => k147 p18 hu
    let p20 := fun hu => k280 hu p16
    let p21 := of_not_ne (fun hu => k65 p20 p3 hu)
    let p22 := fun hu => k279 p21 hu
    k74 p5 p19 p22
  have k604 : c 23 ≠ 0 → c 33 ≠ 1 → c 28 ≠ 0 → c 23 ≠ 2 → c 36 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k56 a0 hu a3)
    let p1 := fun hu => k261 p0 hu
    let p2 := of_not_ne (fun hu => k65 a2 p1 hu)
    let p3 := fun hu => k404 hu p1 a0 a4
    let p4 := of_not_ne (fun hu => k74 p3 a1 hu)
    k279 p2 p4
  have k605 : c 38 ≠ 2 → c 24 ≠ 0 → c 23 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k581 hu a5
    let p1 := of_not_ne (fun hu => k86 hu p0 a0)
    let p2 := fun hu => k149 hu p1
    let p3 := fun hu => k593 hu a3 a4 a5
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k147 p4 hu
    let p6 := fun hu => k280 hu p1
    let p7 := of_not_ne (fun hu => k604 hu p5 p6 a2 a3)
    let p8 := fun hu => k126 hu p7
    let p9 := fun hu => k57 p7 hu
    let p10 := fun hu => k317 hu p8 a3 p9
    let p11 := fun hu => k105 hu p7
    let p12 := of_not_ne (fun hu => k414 p3 p8 p9 hu p2 p11 a3 a4 a0)
    let p13 := fun hu => k172 p12 hu
    let p14 := fun hu => k141 p4 hu
    let p15 := of_not_ne (fun hu => k41 hu p14 p13)
    let p16 := fun hu => k237 p15 hu
    let p17 := fun hu => k219 hu a5
    let p18 := fun hu => k169 p12 hu
    let p19 := of_not_ne (fun hu => k36 p17 hu p18)
    let p20 := fun hu => k217 p19 hu
    let p21 := of_not_ne (fun hu => k78 p16 p20 hu)
    let p22 := fun hu => k295 hu p21
    let p23 := fun hu => k22 hu p12
    let p24 := fun hu => k263 p7 hu
    let p25 := of_not_ne (fun hu => k542 hu p10 p13 p22 p23 p24 p17)
    let p26 := fun hu => k230 hu p21
    let p27 := fun hu => k214 p19 hu
    let p28 := fun hu => k504 hu p26 p27
    let p29 := of_not_ne (fun hu => k62 hu p28 a4)
    k114 p25 p29
  have k606 : c 16 ≠ 2 → c 21 ≠ 1 → c 16 ≠ 1 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k38 hu a2 a0)
    let p1 := fun hu => k225 p0 hu
    let p2 := fun hu => k504 hu a0 a1
    k62 p1 p2 a3
  have k607 : c 31 = 1 → c 13 ≠ 1 → c 17 ≠ 0 → c 20 ≠ 2 → c 3 ≠ 0 → c 5 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k258 hu a0
    let p1 := fun hu => k315 hu a2 p0 a5
    let p2 := fun hu => k71 hu a0
    k438 a1 p1 p2 p0 a3 a4
  have k608 : c 31 = 0 → c 23 ≠ 1 → c 3 ≠ 0 → c 12 ≠ 1 → c 36 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k396 hu a2 a1 a4 a5
    let p1 := of_not_ne (fun hu => k430 a0 hu p0 a3)
    let p2 := fun hu => k299 p1 hu
    let p3 := fun hu => k249 hu a0
    let p4 := of_not_ne (fun hu => k578 a5 hu a4 a1 p3 a2)
    let p5 := fun hu => k212 p4 hu
    k596 p2 p5
  have k609 : c 23 ≠ 1 → c 3 ≠ 0 → c 12 ≠ 1 → c 31 ≠ 2 → c 23 ≠ 2 → c 5 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k608 hu a0 a1 a2 a6 a7
    let p1 := of_not_ne (fun hu => k70 p0 hu a3)
    let p2 := fun hu => k258 hu p1
    let p3 := of_not_ne (fun hu => k56 hu a0 a4)
    let p4 := fun hu => k105 hu p3
    let p5 := of_not_ne (fun hu => k431 a7 hu p2 a1 a0 a6 p4 a2)
    let p6 := of_not_ne (fun hu => k315 p5 hu p2 a5)
    let p7 := fun hu => k237 p6 hu
    let p8 := of_not_ne (fun hu => k434 a7 a1 a0 a3 a5 a6 p4 hu a2)
    let p9 := fun hu => k169 p8 hu
    let p10 := of_not_ne (fun hu => k36 a8 hu p9)
    let p11 := fun hu => k217 p10 hu
    let p12 := fun hu => k214 p10 hu
    let p13 := fun hu => k263 p3 hu
    let p14 := of_not_ne (fun hu => k82 p13 hu a6)
    let p15 := fun hu => k232 hu p14
    let p16 := of_not_ne (fun hu => k606 hu p12 p15 a7)
    let p17 := fun hu => k230 p16 hu
    k78 p7 p11 p17
  have k610 : c 3 ≠ 0 → c 24 ≠ 0 → c 23 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k605 hu a1 a2 a3 a4 a5)
    let p1 := fun hu => k268 hu p0
    let p2 := of_not_ne (fun hu => k60 a1 hu p1)
    let p3 := fun hu => k189 hu p2
    let p4 := fun hu => k287 hu p0
    let p5 := fun hu => k593 hu a3 a4 a5
    let p6 := fun hu => k219 hu a5
    let p7 := of_not_ne (fun hu => k609 hu a0 p3 p4 a2 p5 a3 a4 p6)
    let p8 := fun hu => k261 p7 hu
    let p9 := fun hu => k57 hu p7
    let p10 := fun hu => k404 hu p8 p9 a3
    let p11 := fun hu => k106 hu p7
    let p12 := fun hu => k603 hu a2 a3 a4 a5
    let p13 := of_not_ne (fun hu => k2 hu p11 p12)
    let p14 := of_not_ne (fun hu => k394 p13 a2 hu a0)
    let p15 := fun hu => k235 hu p14
    let p16 := fun hu => k99 p13 hu
    let p17 := fun hu => k181 hu a5
    let p18 := of_not_ne (fun hu => k599 p0 a1 p8 hu)
    let p19 := fun hu => k154 p18 hu
    let p20 := of_not_ne (fun hu => k25 p17 hu p19)
    let p21 := fun hu => k165 hu p20
    let p22 := of_not_ne (fun hu => k19 p16 p21 hu)
    let p23 := fun hu => k172 p22 hu
    let p24 := of_not_ne (fun hu => k41 hu p15 p23)
    let p25 := fun hu => k140 hu p24
    let p26 := of_not_ne (fun hu => k13 p25 hu p5)
    let p27 := fun hu => k147 p26 hu
    let p28 := fun hu => k237 p24 hu
    let p29 := fun hu => k169 p22 hu
    let p30 := of_not_ne (fun hu => k36 p6 hu p29)
    let p31 := fun hu => k217 p30 hu
    let p32 := of_not_ne (fun hu => k78 p28 p31 hu)
    let p33 := fun hu => k295 hu p32
    k74 p10 p27 p33
  have k611 : c 17 = 0 → c 34 ≠ 1 → c 33 ≠ 0 → c 5 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k140 hu a0
    let p1 := of_not_ne (fun hu => k13 p0 hu a3)
    let p2 := fun hu => k147 p1 hu
    let p3 := fun hu => k237 a0 hu
    let p4 := of_not_ne (fun hu => k78 p3 a1 hu)
    let p5 := fun hu => k295 hu p4
    k74 a2 p2 p5
  have k612 : c 24 ≠ 0 → c 23 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k610 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k123 p0 hu
    let p2 := fun hu => k219 hu a4
    let p3 := fun hu => k126 p0 hu
    let p4 := of_not_ne (fun hu => k56 p3 hu a1)
    let p5 := fun hu => k106 hu p4
    let p6 := fun hu => k603 hu a1 a2 a3 a4
    let p7 := of_not_ne (fun hu => k2 hu p5 p6)
    let p8 := fun hu => k99 p7 hu
    let p9 := fun hu => k181 hu a4
    let p10 := of_not_ne (fun hu => k605 hu a0 a1 a2 a3 a4)
    let p11 := fun hu => k261 p4 hu
    let p12 := of_not_ne (fun hu => k599 p10 a0 p11 hu)
    let p13 := fun hu => k154 p12 hu
    let p14 := of_not_ne (fun hu => k25 p9 hu p13)
    let p15 := fun hu => k165 hu p14
    let p16 := of_not_ne (fun hu => k19 p8 p15 hu)
    let p17 := fun hu => k169 p16 hu
    let p18 := of_not_ne (fun hu => k36 p2 hu p17)
    let p19 := fun hu => k217 p18 hu
    let p20 := fun hu => k404 hu p11 p3 a2
    let p21 := fun hu => k593 hu a2 a3 a4
    let p22 := fun hu => k611 hu p19 p20 p21
    let p23 := fun hu => k172 p16 hu
    let p24 := of_not_ne (fun hu => k41 p22 hu p23)
    let p25 := fun hu => k235 p24 hu
    let p26 := of_not_ne (fun hu => k44 p1 p25 hu)
    let p27 := of_not_ne (fun hu => k315 p26 p22 hu p21)
    let p28 := fun hu => k258 p27 hu
    let p29 := fun hu => k287 hu p10
    let p30 := of_not_ne (fun hu => k70 hu p28 p29)
    let p31 := fun hu => k249 hu p30
    let p32 := fun hu => k242 p26 hu
    let p33 := fun hu => k120 p0 hu
    let p34 := fun hu => k537 hu p32 p33 p28
    let p35 := of_not_ne (fun hu => k48 p31 hu p34)
    let p36 := of_not_ne (fun hu => k536 p35 hu p0)
    let p37 := fun hu => k268 hu p10
    let p38 := of_not_ne (fun hu => k60 a0 hu p37)
    let p39 := fun hu => k189 hu p38
    let p40 := of_not_ne (fun hu => k430 p30 hu p34 p39)
    let p41 := fun hu => k299 p40 hu
    let p42 := of_not_ne (fun hu => k596 p41 hu)
    k212 p36 p42
  have k613 : c 23 ≠ 0 → c 8 ≠ 1 → c 17 ≠ 0 → c 12 ≠ 0 → c 4 ≠ 0 → c 1 ≠ 2 → c 23 ≠ 2 → c 5 ≠ 2 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k56 a0 hu a6)
    let p1 := fun hu => k261 p0 hu
    let p2 := of_not_ne (fun hu => k518 hu a5 a1 p1 a0 a8)
    let p3 := fun hu => k154 p2 hu
    let p4 := of_not_ne (fun hu => k25 a8 hu p3)
    let p5 := fun hu => k130 hu p4
    let p6 := of_not_ne (fun hu => k12 a4 p5 hu)
    let p7 := fun hu => k137 p6 hu
    let p8 := fun hu => k106 hu p0
    let p9 := of_not_ne (fun hu => k2 hu p8 a5)
    let p10 := fun hu => k102 p9 hu
    let p11 := fun hu => k99 p9 hu
    let p12 := of_not_ne (fun hu => k19 p11 a1 hu)
    let p13 := fun hu => k172 p12 hu
    let p14 := of_not_ne (fun hu => k41 a2 hu p13)
    let p15 := fun hu => k235 p14 hu
    let p16 := of_not_ne (fun hu => k44 p10 p15 hu)
    let p17 := of_not_ne (fun hu => k315 p16 a2 hu a7)
    let p18 := fun hu => k258 p17 hu
    let p19 := fun hu => k532 hu p7 a3 p18
    let p20 := fun hu => k242 p16 hu
    let p21 := of_not_ne (fun hu => k394 p9 a6 p15 hu)
    let p22 := fun hu => k120 p21 hu
    let p23 := fun hu => k537 hu p20 p22 p18
    let p24 := of_not_ne (fun hu => k48 p19 hu p23)
    let p25 := fun hu => k253 p24 hu
    let p26 := fun hu => k573 hu p7 a3
    let p27 := of_not_ne (fun hu => k81 hu p25 p26)
    let p28 := fun hu => k299 p27 hu
    let p29 := of_not_ne (fun hu => k536 p24 hu p21)
    let p30 := fun hu => k212 p29 hu
    k596 p28 p30
  have k614 : c 23 = 0 → c 23 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k57 a0 hu
    let p1 := fun hu => k126 hu a0
    let p2 := of_not_ne (fun hu => k612 hu a1 a2 a3 a4)
    let p3 := fun hu => k266 p2 hu
    let p4 := fun hu => k581 hu a4
    let p5 := of_not_ne (fun hu => k86 p3 p4 hu)
    let p6 := fun hu => k287 hu p5
    let p7 := fun hu => k593 hu a2 a3 a4
    let p8 := fun hu => k219 hu a4
    let p9 := of_not_ne (fun hu => k609 p0 p1 hu p6 a1 p7 a2 a3 p8)
    let p10 := fun hu => k195 p9 hu
    let p11 := fun hu => k132 hu p2
    let p12 := fun hu => k181 hu a4
    let p13 := fun hu => k155 hu p2
    let p14 := fun hu => k105 hu a0
    let p15 := fun hu => k598 p0 hu a1 p7 a2 a3 p4
    let p16 := of_not_ne (fun hu => k2 p14 hu p15)
    let p17 := fun hu => k97 p16 hu
    let p18 := of_not_ne (fun hu => k15 p13 p17 hu)
    let p19 := fun hu => k154 p18 hu
    let p20 := of_not_ne (fun hu => k25 p12 hu p19)
    let p21 := fun hu => k130 hu p20
    let p22 := of_not_ne (fun hu => k12 p11 p21 hu)
    let p23 := fun hu => k137 p22 hu
    let p24 := fun hu => k188 hu p2
    let p25 := fun hu => k573 hu p23 p24
    let p26 := of_not_ne (fun hu => k81 hu p10 p25)
    let p27 := fun hu => k299 p26 hu
    let p28 := fun hu => k192 p9 hu
    let p29 := of_not_ne (fun hu => k70 hu p28 p6)
    let p30 := fun hu => k249 hu p29
    let p31 := of_not_ne (fun hu => k578 a3 hu a2 p0 p30 p1)
    let p32 := fun hu => k212 p31 hu
    k596 p27 p32
  have k615 : c 17 ≠ 0 → c 2 ≠ 0 → c 33 ≠ 0 → c 23 ≠ 0 → c 24 = 0 → c 1 ≠ 2 → c 23 ≠ 2 → c 5 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k56 a3 hu a6)
    let p1 := fun hu => k261 p0 hu
    let p2 := fun hu => k127 hu p0
    let p3 := fun hu => k181 hu a8
    let p4 := fun hu => k188 hu a4
    let p5 := fun hu => k132 hu a4
    let p6 := of_not_ne (fun hu => k613 a3 hu a0 p4 p5 a5 a6 a7 p3)
    let p7 := fun hu => k165 p6 hu
    let p8 := of_not_ne (fun hu => k25 p3 p7 hu)
    let p9 := fun hu => k154 hu p8
    let p10 := of_not_ne (fun hu => k601 hu a1 a2 p1 p2 p9 a7 a8)
    let p11 := fun hu => k171 p6 hu
    let p12 := of_not_ne (fun hu => k41 a0 p11 hu)
    let p13 := fun hu => k236 p12 hu
    let p14 := of_not_ne (fun hu => k602 a4 hu p2 p13 p9 a8)
    k10 p10 p14
  have k616 : c 23 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k614 hu a0 a1 a2 a3
    let p1 := of_not_ne (fun hu => k56 p0 hu a0)
    let p2 := fun hu => k264 p1 hu
    let p3 := of_not_ne (fun hu => k82 hu p2 a1)
    let p4 := fun hu => k117 hu p3
    let p5 := fun hu => k261 p1 hu
    let p6 := fun hu => k404 hu p5 p0 a1
    let p7 := of_not_ne (fun hu => k612 hu a0 a1 a2 a3)
    let p8 := fun hu => k603 hu a0 a1 a2 a3
    let p9 := fun hu => k593 hu a1 a2 a3
    let p10 := of_not_ne (fun hu => k615 hu p4 p6 p0 p7 p8 a0 p9 a3)
    let p11 := fun hu => k127 hu p1
    let p12 := fun hu => k181 hu a3
    let p13 := fun hu => k106 hu p1
    let p14 := of_not_ne (fun hu => k2 hu p13 p8)
    let p15 := fun hu => k99 p14 hu
    let p16 := fun hu => k219 hu a3
    let p17 := of_not_ne (fun hu => k611 p10 hu p6 p9)
    let p18 := fun hu => k217 hu p17
    let p19 := of_not_ne (fun hu => k36 p16 p18 hu)
    let p20 := fun hu => k169 hu p19
    let p21 := of_not_ne (fun hu => k19 p15 hu p20)
    let p22 := fun hu => k165 p21 hu
    let p23 := of_not_ne (fun hu => k25 p12 p22 hu)
    let p24 := fun hu => k154 hu p23
    let p25 := of_not_ne (fun hu => k601 hu p4 p6 p5 p11 p24 p9 a3)
    let p26 := fun hu => k10 p25 hu
    let p27 := of_not_ne (fun hu => k602 p7 p26 p11 hu p24 a3)
    let p28 := fun hu => k46 hu p27
    let p29 := of_not_ne (fun hu => k333 p10 p28 hu p9)
    let p30 := fun hu => k257 p29 hu
    let p31 := fun hu => k188 hu p7
    let p32 := fun hu => k131 hu p23
    let p33 := fun hu => k92 a3 hu
    let p34 := fun hu => k513 hu p32 p12 p33
    let p35 := fun hu => k132 hu p7
    let p36 := of_not_ne (fun hu => k12 p35 hu p32)
    let p37 := fun hu => k136 p36 hu
    let p38 := of_not_ne (fun hu => k89 p34 p37 hu)
    let p39 := fun hu => k199 hu p38
    let p40 := of_not_ne (fun hu => k29 p31 hu p39)
    let p41 := fun hu => k192 p40 hu
    let p42 := fun hu => k266 p7 hu
    let p43 := fun hu => k581 hu a3
    let p44 := of_not_ne (fun hu => k86 p42 p43 hu)
    let p45 := fun hu => k287 hu p44
    k70 p30 p41 p45
  have k617 : c 8 = 1 → c 3 ≠ 1 → c 17 = 0 → c 28 ≠ 2 → c 3 ≠ 2 → c 1 ≠ 2 → c 5 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k100 hu a0
    let p1 := of_not_ne (fun hu => k2 hu p0 a5)
    let p2 := fun hu => k96 p1 hu
    let p3 := fun hu => k165 a0 hu
    let p4 := fun hu => k181 hu a7
    let p5 := of_not_ne (fun hu => k25 p4 p3 hu)
    let p6 := fun hu => k131 hu p5
    let p7 := fun hu => k325 hu p2 p3 p6
    let p8 := fun hu => k400 hu a3 p7 p2
    let p9 := fun hu => k43 a2 hu
    let p10 := of_not_ne (fun hu => k8 hu a1 a4)
    let p11 := fun hu => k108 hu p10
    let p12 := fun hu => k219 hu a7
    let p13 := fun hu => k42 a2 hu
    let p14 := fun hu => k168 a0 hu
    let p15 := fun hu => k126 p10 hu
    let p16 := fun hu => k20 hu a0
    let p17 := fun hu => k522 p9 p11 p12 p13 p14 p15 p16 hu
    let p18 := of_not_ne (fun hu => k86 p8 p17 hu)
    let p19 := fun hu => k154 hu p5
    let p20 := of_not_ne (fun hu => k15 p2 hu p19)
    let p21 := fun hu => k159 p20 hu
    let p22 := of_not_ne (fun hu => k450 p18 p21 hu p3 p6)
    let p23 := fun hu => k188 hu p22
    let p24 := of_not_ne (fun hu => k602 p22 a4 a1 hu p19 a7)
    let p25 := fun hu => k46 hu p24
    let p26 := of_not_ne (fun hu => k333 a2 p25 hu a6)
    let p27 := fun hu => k257 p26 hu
    let p28 := fun hu => k287 hu p18
    let p29 := of_not_ne (fun hu => k70 p27 hu p28)
    let p30 := fun hu => k192 hu p29
    let p31 := fun hu => k92 a7 hu
    let p32 := fun hu => k513 hu p6 p4 p31
    let p33 := fun hu => k132 hu p22
    let p34 := of_not_ne (fun hu => k12 p33 hu p6)
    let p35 := fun hu => k136 p34 hu
    let p36 := of_not_ne (fun hu => k89 p32 p35 hu)
    let p37 := fun hu => k199 hu p36
    k29 p23 p30 p37
  have k618 : c 3 = 0 → c 17 = 0 → c 28 ≠ 2 → c 3 ≠ 2 → c 1 ≠ 2 → c 5 ≠ 2 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k219 hu a7
    let p1 := fun hu => k170 hu a1
    let p2 := fun hu => k9 a0 hu
    let p3 := fun hu => k617 hu p2 a1 a2 a3 a4 a5 a7
    let p4 := of_not_ne (fun hu => k19 p1 p3 hu)
    let p5 := fun hu => k169 p4 hu
    let p6 := of_not_ne (fun hu => k36 p0 hu p5)
    let p7 := fun hu => k217 p6 hu
    let p8 := fun hu => k108 hu a0
    let p9 := fun hu => k500 hu p8 a6 p6
    k611 a1 p7 p9 a5
  have k619 : c 15 = 1 → c 17 = 0 → c 5 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k217 a0 hu
    let p1 := of_not_ne (fun hu => k611 a1 p0 hu a2)
    let p2 := of_not_ne (fun hu => k486 p1 hu a3 p0)
    let p3 := fun hu => k237 a1 hu
    let p4 := of_not_ne (fun hu => k78 p3 p0 hu)
    let p5 := fun hu => k230 hu p4
    let p6 := fun hu => k214 a0 hu
    let p7 := of_not_ne (fun hu => k606 p5 p6 hu a4)
    k39 p2 p7
  have k620 : c 17 = 0 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k181 hu a3
    let p1 := fun hu => k170 hu a0
    let p2 := fun hu => k219 hu a3
    let p3 := fun hu => k593 hu a1 a2 a3
    let p4 := fun hu => k619 hu a0 p3 a1 a2
    let p5 := of_not_ne (fun hu => k36 p2 p4 hu)
    let p6 := fun hu => k169 hu p5
    let p7 := of_not_ne (fun hu => k19 p1 hu p6)
    let p8 := fun hu => k165 p7 hu
    let p9 := of_not_ne (fun hu => k25 p0 p8 hu)
    let p10 := fun hu => k131 hu p9
    let p11 := fun hu => k92 a3 hu
    let p12 := fun hu => k513 hu p10 p0 p11
    let p13 := of_not_ne (fun hu => k616 hu a1 a2 a3)
    let p14 := fun hu => k262 p13 hu
    let p15 := fun hu => k100 hu p7
    let p16 := fun hu => k107 hu p13
    let p17 := of_not_ne (fun hu => k2 hu p15 p16)
    let p18 := fun hu => k96 p17 hu
    let p19 := fun hu => k325 hu p18 p8 p10
    let p20 := fun hu => k400 hu p14 p19 p18
    let p21 := fun hu => k581 hu a3
    let p22 := of_not_ne (fun hu => k86 p20 p21 hu)
    let p23 := fun hu => k154 hu p9
    let p24 := of_not_ne (fun hu => k15 p18 hu p23)
    let p25 := fun hu => k159 p24 hu
    let p26 := of_not_ne (fun hu => k450 p22 p25 hu p8 p10)
    let p27 := fun hu => k132 hu p26
    let p28 := of_not_ne (fun hu => k12 p27 hu p10)
    let p29 := fun hu => k136 p28 hu
    let p30 := fun hu => k188 hu p26
    let p31 := fun hu => k128 hu p13
    let p32 := fun hu => k618 hu a0 p14 p31 p16 p3 a1 a3
    let p33 := of_not_ne (fun hu => k8 p32 hu p31)
    let p34 := fun hu => k124 p33 hu
    let p35 := of_not_ne (fun hu => k333 a0 p34 hu p3)
    let p36 := fun hu => k257 p35 hu
    let p37 := fun hu => k287 hu p22
    let p38 := of_not_ne (fun hu => k70 p36 hu p37)
    let p39 := fun hu => k192 hu p38
    let p40 := of_not_ne (fun hu => k29 p30 p39 hu)
    let p41 := fun hu => k199 p40 hu
    k89 p12 p29 p41
  have k621 : c 8 = 1 → c 18 ≠ 1 → c 17 ≠ 0 → c 1 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k100 hu a0
    let p1 := of_not_ne (fun hu => k2 hu p0 a3)
    let p2 := fun hu => k102 p1 hu
    let p3 := fun hu => k171 a0 hu
    let p4 := of_not_ne (fun hu => k41 a2 p3 hu)
    let p5 := fun hu => k236 p4 hu
    k44 p2 a1 p5
  have k622 : c 38 ≠ 2 → c 1 ≠ 0 → c 3 ≠ 0 → c 8 ≠ 2 → c 23 ≠ 1 → c 5 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 38 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k86 hu a8 a0)
    let p1 := fun hu => k149 hu p0
    k414 a5 a2 a4 a3 p1 a1 a6 a7 a0
  have k623 : c 3 ≠ 0 → c 8 ≠ 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k616 hu a2 a3 a4)
    let p1 := fun hu => k59 hu p0
    let p2 := fun hu => k128 hu p0
    let p3 := of_not_ne (fun hu => k8 a0 hu p2)
    let p4 := fun hu => k124 p3 hu
    let p5 := fun hu => k620 hu a2 a3 a4
    let p6 := fun hu => k107 hu p0
    let p7 := fun hu => k621 hu p4 p5 p6
    let p8 := of_not_ne (fun hu => k19 hu p7 a1)
    let p9 := fun hu => k99 hu p8
    let p10 := fun hu => k593 hu a2 a3 a4
    let p11 := fun hu => k581 hu a4
    let p12 := of_not_ne (fun hu => k622 hu p9 a0 a1 p1 p10 a2 a3 p11)
    let p13 := fun hu => k287 hu p12
    let p14 := of_not_ne (fun hu => k434 a3 a0 p1 p13 p10 a2 p9 a1 hu)
    let p15 := fun hu => k189 p14 hu
    let p16 := fun hu => k268 hu p12
    let p17 := of_not_ne (fun hu => k60 hu p15 p16)
    let p18 := fun hu => k132 hu p17
    let p19 := fun hu => k181 hu a4
    let p20 := fun hu => k155 hu p17
    let p21 := of_not_ne (fun hu => k2 p9 hu p6)
    let p22 := fun hu => k97 p21 hu
    let p23 := of_not_ne (fun hu => k15 p20 p22 hu)
    let p24 := fun hu => k154 p23 hu
    let p25 := of_not_ne (fun hu => k25 p19 hu p24)
    let p26 := fun hu => k130 hu p25
    let p27 := of_not_ne (fun hu => k12 p18 p26 hu)
    let p28 := fun hu => k121 p3 hu
    let p29 := fun hu => k396 hu a0 p1 a2 a3
    let p30 := fun hu => k607 hu p28 p5 p29 a0 p10
    let p31 := of_not_ne (fun hu => k70 hu p30 p13)
    let p32 := fun hu => k249 hu p31
    let p33 := of_not_ne (fun hu => k578 a3 hu a2 p1 p32 a0)
    let p34 := fun hu => k212 p33 hu
    let p35 := of_not_ne (fun hu => k596 hu p34)
    let p36 := fun hu => k299 hu p35
    let p37 := fun hu => k195 p14 hu
    let p38 := of_not_ne (fun hu => k81 p36 p37 hu)
    let p39 := fun hu => k30 hu p14
    let p40 := of_not_ne (fun hu => k573 p38 hu p39)
    k137 p27 p40
  have k624 : c 1 ≠ 0 → c 3 = 0 → c 21 ≠ 2 → c 8 ≠ 2 → c 17 ≠ 0 → c 1 ≠ 2 → c 23 ≠ 1 → c 5 ≠ 2 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k321 a1 hu a6 a0)
    let p1 := of_not_ne (fun hu => k323 p0 a0 a3 hu a7)
    let p2 := fun hu => k258 p1 hu
    let p3 := fun hu => k144 hu p1
    let p4 := of_not_ne (fun hu => k13 hu p3 a7)
    let p5 := fun hu => k149 p4 hu
    let p6 := fun hu => k540 a1 hu a9
    let p7 := of_not_ne (fun hu => k86 p5 p6 hu)
    let p8 := fun hu => k287 hu p7
    let p9 := of_not_ne (fun hu => k70 hu p2 p8)
    let p10 := fun hu => k249 hu p9
    let p11 := fun hu => k55 p1 hu
    let p12 := fun hu => k120 a1 hu
    let p13 := fun hu => k537 hu p11 p12 p2
    let p14 := of_not_ne (fun hu => k48 p10 hu p13)
    let p15 := of_not_ne (fun hu => k536 p14 hu a1)
    let p16 := fun hu => k212 p15 hu
    let p17 := of_not_ne (fun hu => k596 hu p16)
    let p18 := fun hu => k299 hu p17
    let p19 := of_not_ne (fun hu => k436 a6 p8 a2 a7 a8 a0 a3 hu)
    let p20 := fun hu => k195 p19 hu
    let p21 := of_not_ne (fun hu => k81 p18 p20 hu)
    let p22 := fun hu => k189 p19 hu
    let p23 := fun hu => k268 hu p7
    let p24 := of_not_ne (fun hu => k60 hu p22 p23)
    let p25 := fun hu => k132 hu p24
    let p26 := fun hu => k181 hu a9
    let p27 := fun hu => k155 hu p24
    let p28 := of_not_ne (fun hu => k2 a0 hu a5)
    let p29 := fun hu => k97 p28 hu
    let p30 := of_not_ne (fun hu => k15 p27 p29 hu)
    let p31 := fun hu => k154 p30 hu
    let p32 := of_not_ne (fun hu => k25 p26 hu p31)
    let p33 := fun hu => k130 hu p32
    let p34 := of_not_ne (fun hu => k12 p25 p33 hu)
    let p35 := fun hu => k137 p34 hu
    let p36 := fun hu => k30 hu p19
    k573 p21 p35 p36
  have k625 : c 15 = 2 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k169 hu a0
    let p1 := of_not_ne (fun hu => k623 hu p0 a1 a2 a3)
    let p2 := fun hu => k10 p1 hu
    let p3 := fun hu => k9 p1 hu
    let p4 := fun hu => k215 a0 hu
    let p5 := fun hu => k620 hu a1 a2 a3
    let p6 := of_not_ne (fun hu => k616 hu a1 a2 a3)
    let p7 := fun hu => k107 hu p6
    let p8 := fun hu => k59 hu p6
    let p9 := fun hu => k593 hu a1 a2 a3
    let p10 := of_not_ne (fun hu => k624 hu p1 p4 p0 p5 p7 p8 p9 a1 a3)
    let p11 := fun hu => k99 p10 hu
    let p12 := of_not_ne (fun hu => k19 p11 hu p0)
    let p13 := of_not_ne (fun hu => k621 p12 hu p5 p7)
    let p14 := fun hu => k46 p13 hu
    let p15 := fun hu => k181 hu a3
    let p16 := fun hu => k165 p12 hu
    let p17 := of_not_ne (fun hu => k25 p15 p16 hu)
    let p18 := fun hu => k154 hu p17
    let p19 := fun hu => k602 hu p2 p3 p14 p18 a3
    let p20 := fun hu => k96 p10 hu
    let p21 := fun hu => k131 hu p17
    let p22 := fun hu => k325 hu p20 p16 p21
    let p23 := of_not_ne (fun hu => k60 p19 p22 hu)
    let p24 := fun hu => k262 p6 hu
    let p25 := fun hu => k400 hu p24 p22 p20
    let p26 := fun hu => k581 hu a3
    let p27 := of_not_ne (fun hu => k86 p25 p26 hu)
    k268 p23 p27
  have k626 : c 3 = 0 → c 31 = 0 → c 31 ≠ 1 → c 22 ≠ 2 → c 4 ≠ 1 → c 24 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k249 hu a1
    let p1 := fun hu => k120 a0 hu
    let p2 := fun hu => k537 hu a3 p1 a2
    let p3 := of_not_ne (fun hu => k48 p0 hu p2)
    let p4 := of_not_ne (fun hu => k536 p3 hu a0)
    let p5 := fun hu => k212 p4 hu
    let p6 := of_not_ne (fun hu => k596 hu p5)
    let p7 := fun hu => k299 hu p6
    let p8 := of_not_ne (fun hu => k430 a1 p7 p2 hu)
    let p9 := fun hu => k189 p8 hu
    let p10 := of_not_ne (fun hu => k60 hu p9 a5)
    let p11 := fun hu => k132 hu p10
    let p12 := fun hu => k253 p3 hu
    let p13 := of_not_ne (fun hu => k81 p7 p12 hu)
    let p14 := fun hu => k191 hu a1
    let p15 := of_not_ne (fun hu => k573 p13 hu p14)
    let p16 := fun hu => k137 hu p15
    k12 p11 a4 p16
  have k627 : c 1 = 0 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k616 hu a1 a2 a3)
    let p1 := fun hu => k59 hu p0
    let p2 := fun hu => k102 a0 hu
    let p3 := fun hu => k620 hu a1 a2 a3
    let p4 := fun hu => k99 a0 hu
    let p5 := fun hu => k219 hu a3
    let p6 := fun hu => k625 hu a1 a2 a3
    let p7 := of_not_ne (fun hu => k36 p5 hu p6)
    let p8 := fun hu => k168 hu p7
    let p9 := of_not_ne (fun hu => k19 p4 p8 hu)
    let p10 := fun hu => k172 p9 hu
    let p11 := of_not_ne (fun hu => k41 p3 hu p10)
    let p12 := fun hu => k235 p11 hu
    let p13 := of_not_ne (fun hu => k44 p2 p12 hu)
    let p14 := fun hu => k593 hu a1 a2 a3
    let p15 := of_not_ne (fun hu => k315 p13 p3 hu p14)
    let p16 := fun hu => k258 p15 hu
    let p17 := fun hu => k141 hu p11
    let p18 := of_not_ne (fun hu => k13 hu p17 p14)
    let p19 := fun hu => k149 p18 hu
    let p20 := fun hu => k581 hu a3
    let p21 := of_not_ne (fun hu => k86 p19 p20 hu)
    let p22 := fun hu => k287 hu p21
    let p23 := of_not_ne (fun hu => k70 hu p16 p22)
    let p24 := fun hu => k249 hu p23
    let p25 := fun hu => k242 p13 hu
    let p26 := fun hu => k181 hu a3
    let p27 := of_not_ne (fun hu => k517 a0 hu p8 p26)
    let p28 := fun hu => k154 p27 hu
    let p29 := of_not_ne (fun hu => k25 p26 hu p28)
    let p30 := fun hu => k130 hu p29
    let p31 := fun hu => k157 p27 hu
    let p32 := fun hu => k626 hu p23 p16 p25 p30 p31
    let p33 := of_not_ne (fun hu => k578 a2 hu a1 p1 p24 p32)
    let p34 := fun hu => k212 p33 hu
    let p35 := of_not_ne (fun hu => k596 hu p34)
    let p36 := fun hu => k299 hu p35
    let p37 := of_not_ne (fun hu => k608 p23 p1 p32 hu a1 a2)
    let p38 := fun hu => k195 p37 hu
    let p39 := of_not_ne (fun hu => k81 p36 p38 hu)
    let p40 := fun hu => k189 p37 hu
    let p41 := of_not_ne (fun hu => k60 hu p40 p31)
    let p42 := fun hu => k132 hu p41
    let p43 := of_not_ne (fun hu => k12 p42 p30 hu)
    let p44 := fun hu => k137 p43 hu
    let p45 := fun hu => k191 hu p23
    k573 p39 p44 p45
  have k628 : c 3 ≠ 0 → c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k616 hu a1 a2 a3)
    let p1 := fun hu => k59 hu p0
    let p2 := fun hu => k128 hu p0
    let p3 := of_not_ne (fun hu => k8 a0 hu p2)
    let p4 := fun hu => k121 p3 hu
    let p5 := fun hu => k620 hu a1 a2 a3
    let p6 := fun hu => k396 hu a0 p1 a1 a2
    let p7 := fun hu => k593 hu a1 a2 a3
    let p8 := fun hu => k607 hu p4 p5 p6 a0 p7
    let p9 := of_not_ne (fun hu => k623 a0 hu a1 a2 a3)
    let p10 := fun hu => k172 p9 hu
    let p11 := of_not_ne (fun hu => k41 p5 hu p10)
    let p12 := fun hu => k141 hu p11
    let p13 := of_not_ne (fun hu => k13 hu p12 p7)
    let p14 := fun hu => k149 p13 hu
    let p15 := fun hu => k581 hu a3
    let p16 := of_not_ne (fun hu => k86 p14 p15 hu)
    let p17 := fun hu => k287 hu p16
    let p18 := of_not_ne (fun hu => k70 hu p8 p17)
    let p19 := fun hu => k249 hu p18
    let p20 := of_not_ne (fun hu => k578 a2 hu a1 p1 p19 a0)
    let p21 := fun hu => k212 p20 hu
    let p22 := of_not_ne (fun hu => k596 hu p21)
    let p23 := fun hu => k299 hu p22
    let p24 := of_not_ne (fun hu => k608 p18 p1 a0 hu a1 a2)
    let p25 := fun hu => k195 p24 hu
    let p26 := of_not_ne (fun hu => k81 p23 p25 hu)
    let p27 := fun hu => k189 p24 hu
    let p28 := fun hu => k268 hu p16
    let p29 := of_not_ne (fun hu => k60 hu p27 p28)
    let p30 := fun hu => k132 hu p29
    let p31 := fun hu => k181 hu a3
    let p32 := fun hu => k166 p9 hu
    let p33 := of_not_ne (fun hu => k25 p31 hu p32)
    let p34 := fun hu => k130 hu p33
    let p35 := of_not_ne (fun hu => k12 p30 p34 hu)
    let p36 := fun hu => k137 p35 hu
    let p37 := fun hu => k191 hu p18
    k573 p26 p36 p37
  have k629 : c 36 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k628 hu a0 a1 a2)
    let p1 := of_not_ne (fun hu => k616 hu a0 a1 a2)
    let p2 := fun hu => k59 hu p1
    let p3 := fun hu => k627 hu a0 a1 a2
    let p4 := of_not_ne (fun hu => k321 p0 hu p2 p3)
    let p5 := fun hu => k620 hu a0 a1 a2
    let p6 := fun hu => k593 hu a0 a1 a2
    let p7 := of_not_ne (fun hu => k315 p4 p5 hu p6)
    let p8 := fun hu => k258 p7 hu
    let p9 := fun hu => k236 hu p4
    let p10 := of_not_ne (fun hu => k41 p5 hu p9)
    let p11 := fun hu => k141 hu p10
    let p12 := of_not_ne (fun hu => k13 hu p11 p6)
    let p13 := fun hu => k149 p12 hu
    let p14 := fun hu => k581 hu a2
    let p15 := of_not_ne (fun hu => k86 p13 p14 hu)
    let p16 := fun hu => k287 hu p15
    let p17 := of_not_ne (fun hu => k70 hu p8 p16)
    let p18 := fun hu => k242 p4 hu
    let p19 := fun hu => k268 hu p15
    let p20 := of_not_ne (fun hu => k626 p0 p17 p8 p18 hu p19)
    let p21 := fun hu => k133 p20 hu
    let p22 := of_not_ne (fun hu => k60 hu p21 p19)
    let p23 := fun hu => k155 hu p22
    let p24 := fun hu => k107 hu p1
    let p25 := of_not_ne (fun hu => k2 p3 hu p24)
    let p26 := fun hu => k97 p25 hu
    let p27 := fun hu => k181 hu a2
    let p28 := fun hu => k130 p20 hu
    let p29 := of_not_ne (fun hu => k25 p27 p28 hu)
    let p30 := fun hu => k154 hu p29
    k15 p23 p26 p30
  have k630 : c 24 = 0 → c 6 ≠ 2 → c 28 ≠ 1 → c 23 ≠ 0 → c 3 ≠ 2 → c 3 ≠ 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k602 a0 a4 a5 hu a1 a6)
    let p1 := fun hu => k104 hu p0
    let p2 := fun hu => k181 hu a6
    let p3 := of_not_ne (fun hu => k518 a1 p1 hu a2 a3 p2)
    let p4 := fun hu => k46 hu p0
    let p5 := fun hu => k266 a0 hu
    let p6 := of_not_ne (fun hu => k8 hu a5 a4)
    let p7 := fun hu => k540 p6 hu a6
    let p8 := of_not_ne (fun hu => k86 p5 p7 hu)
    let p9 := fun hu => k282 hu p8
    let p10 := fun hu => k151 hu p8
    let p11 := fun hu => k617 p3 a5 hu p9 a4 p1 p10 a6
    k621 p3 p4 p11 p1
  have k631 : c 5 ≠ 2 → c 38 = 0 → c 8 ≠ 2 → c 4 ≠ 2 → c 10 ≠ 1 → c 34 ≠ 1 → c 3 = 0 → c 33 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k149 hu a1
    let p1 := of_not_ne (fun hu => k13 p0 hu a0)
    let p2 := of_not_ne (fun hu => k510 p1 hu a7 a5)
    let p3 := fun hu => k170 hu p2
    let p4 := fun hu => k361 a1 a0 a6 hu a4 a3
    let p5 := of_not_ne (fun hu => k78 p4 a5 hu)
    let p6 := fun hu => k218 hu p5
    let p7 := of_not_ne (fun hu => k36 a8 hu p6)
    let p8 := fun hu => k168 hu p7
    k19 p3 p8 a2
  have k632 : c 10 ≠ 1 → c 34 ≠ 1 → c 28 ≠ 1 → c 1 ≠ 1 → c 3 = 0 → c 33 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k540 a4 hu a6
    let p1 := fun hu => k181 hu a6
    let p2 := of_not_ne (fun hu => k25 p1 a0 hu)
    let p3 := fun hu => k154 hu p2
    let p4 := fun hu => k126 a4 hu
    let p5 := fun hu => k10 a4 hu
    let p6 := fun hu => k9 a4 hu
    let p7 := fun hu => k630 hu p3 a2 p4 p5 p6 a6
    let p8 := fun hu => k131 hu p2
    let p9 := fun hu => k450 hu a2 p7 a0 p8
    let p10 := of_not_ne (fun hu => k86 hu p0 p9)
    let p11 := fun hu => k166 hu p2
    let p12 := fun hu => k219 hu a6
    let p13 := of_not_ne (fun hu => k631 hu p10 p11 p8 a0 a1 a4 a5 p12)
    let p14 := fun hu => k142 p13 hu
    let p15 := fun hu => k123 a4 hu
    let p16 := fun hu => k108 hu a4
    let p17 := fun hu => k535 hu a5 p14 p4 p15 p16 a2 p12
    let p18 := of_not_ne (fun hu => k2 hu a3 p17)
    let p19 := of_not_ne (fun hu => k517 p18 p3 hu p1)
    let p20 := fun hu => k99 p18 hu
    let p21 := of_not_ne (fun hu => k462 hu a1 p20 p14 p12)
    k168 p19 p21
  have k633 : c 5 = 2 → c 8 ≠ 1 → c 28 ≠ 1 → c 23 ≠ 0 → c 18 ≠ 0 → c 2 ≠ 0 → c 33 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k151 a0 hu
    let p1 := fun hu => k581 hu a7
    let p2 := of_not_ne (fun hu => k86 hu p1 p0)
    let p3 := fun hu => k266 hu p2
    let p4 := fun hu => k465 hu a2 p0 p3
    let p5 := fun hu => k142 a0 hu
    let p6 := fun hu => k219 hu a7
    let p7 := fun hu => k535 hu a6 p5 a3 a4 a5 a2 p6
    let p8 := fun hu => k181 hu a7
    k518 p4 p7 a1 a2 a3 p8
  have k634 : c 38 ≠ 2 → c 8 ≠ 1 → c 34 ≠ 1 → c 28 ≠ 1 → c 23 ≠ 0 → c 18 ≠ 0 → c 2 ≠ 0 → c 33 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k581 hu a8
    let p1 := of_not_ne (fun hu => k86 hu p0 a0)
    let p2 := fun hu => k149 hu p1
    let p3 := fun hu => k633 hu a1 a3 a4 a5 a6 a7 a8
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k266 hu p1
    let p6 := fun hu => k465 hu a3 a0 p5
    let p7 := fun hu => k181 hu a8
    let p8 := of_not_ne (fun hu => k518 p6 hu a1 a3 a4 p7)
    let p9 := fun hu => k219 hu a8
    let p10 := of_not_ne (fun hu => k535 p8 a7 hu a4 a5 a6 a3 p9)
    let p11 := fun hu => k43 hu p10
    k510 p4 p11 a7 a2
  have k635 : c 3 = 0 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k123 a0 hu
    let p1 := fun hu => k108 hu a0
    let p2 := of_not_ne (fun hu => k629 hu a1 a2)
    let p3 := fun hu => k119 hu p2
    let p4 := of_not_ne (fun hu => k5 p1 hu p3)
    let p5 := fun hu => k115 p4 hu
    let p6 := of_not_ne (fun hu => k62 hu p5 a1)
    let p7 := fun hu => k225 hu p6
    let p8 := fun hu => k233 hu p2
    let p9 := of_not_ne (fun hu => k38 p7 hu p8)
    let p10 := fun hu => k229 p9 hu
    let p11 := fun hu => k126 a0 hu
    let p12 := fun hu => k265 hu p2
    let p13 := of_not_ne (fun hu => k56 p11 hu p12)
    let p14 := fun hu => k261 p13 hu
    let p15 := fun hu => k106 hu p13
    let p16 := fun hu => k298 hu p2
    let p17 := of_not_ne (fun hu => k632 hu p10 p14 p15 a0 p16 a2)
    let p18 := fun hu => k165 hu p17
    let p19 := of_not_ne (fun hu => k634 hu p18 p10 p14 p11 p0 p1 p16 a2)
    let p20 := fun hu => k282 hu p19
    let p21 := of_not_ne (fun hu => k65 hu p14 p20)
    let p22 := fun hu => k277 p21 hu
    let p23 := fun hu => k633 hu p18 p14 p11 p0 p1 p16 a2
    let p24 := fun hu => k611 hu p10 p22 p23
    let p25 := fun hu => k158 hu p21
    let p26 := fun hu => k153 hu p17
    let p27 := of_not_ne (fun hu => k15 p25 p26 hu)
    let p28 := fun hu => k98 hu p27
    let p29 := of_not_ne (fun hu => k2 hu p15 p28)
    let p30 := fun hu => k99 p29 hu
    let p31 := of_not_ne (fun hu => k19 p30 p18 hu)
    let p32 := fun hu => k172 p31 hu
    let p33 := of_not_ne (fun hu => k41 p24 hu p32)
    let p34 := fun hu => k235 p33 hu
    let p35 := of_not_ne (fun hu => k44 p0 p34 hu)
    let p36 := of_not_ne (fun hu => k315 p35 p24 hu p23)
    let p37 := fun hu => k258 p36 hu
    let p38 := fun hu => k242 p35 hu
    let p39 := fun hu => k130 hu p17
    let p40 := fun hu => k268 hu p19
    let p41 := fun hu => k626 a0 hu p37 p38 p39 p40
    let p42 := fun hu => k287 hu p19
    k70 p41 p37 p42
  have k636 : c 23 = 1 → c 6 ≠ 1 → c 8 ≠ 1 → c 28 ≠ 2 → c 5 ≠ 2 → c 3 ≠ 0 → c 33 ≠ 2 → c 23 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k106 hu a0
    let p1 := fun hu => k261 a0 hu
    let p2 := of_not_ne (fun hu => k65 hu p1 a3)
    let p3 := fun hu => k158 hu p2
    let p4 := of_not_ne (fun hu => k15 p3 a1 hu)
    let p5 := fun hu => k98 hu p4
    let p6 := of_not_ne (fun hu => k2 hu p0 p5)
    let p7 := fun hu => k99 p6 hu
    let p8 := of_not_ne (fun hu => k19 p7 a2 hu)
    let p9 := fun hu => k277 p2 hu
    let p10 := of_not_ne (fun hu => k74 p9 hu a6)
    let p11 := fun hu => k294 p10 hu
    let p12 := fun hu => k611 hu p11 p9 a4
    let p13 := of_not_ne (fun hu => k572 a7 hu p5 p3 a5 p1)
    let p14 := fun hu => k235 hu p13
    let p15 := of_not_ne (fun hu => k41 p12 p14 hu)
    k172 p8 p15
  have k637 : c 17 = 2 → c 18 ≠ 1 → c 5 = 1 → c 4 ≠ 1 → c 24 ≠ 2 → c 3 ≠ 0 → c 36 = 2 → c 26 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k236 a0 hu
    let p1 := of_not_ne (fun hu => k44 hu a1 p0)
    let p2 := fun hu => k240 p1 hu
    let p3 := fun hu => k144 a2 hu
    let p4 := of_not_ne (fun hu => k52 p2 p3 hu)
    let p5 := fun hu => k233 hu a6
    let p6 := fun hu => k43 hu a0
    let p7 := fun hu => k298 hu a6
    let p8 := of_not_ne (fun hu => k510 a2 p6 p7 hu)
    let p9 := fun hu => k229 hu p8
    let p10 := of_not_ne (fun hu => k606 p5 hu p9 a7)
    let p11 := of_not_ne (fun hu => k313 p10 a6 hu)
    let p12 := fun hu => k208 p11 hu
    let p13 := fun hu => k178 hu p11
    let p14 := of_not_ne (fun hu => k38 hu p9 p5)
    let p15 := fun hu => k51 p10 hu
    let p16 := of_not_ne (fun hu => k349 p14 hu p15)
    let p17 := fun hu => k115 hu p16
    let p18 := fun hu => k338 hu p13 p17 a5
    let p19 := of_not_ne (fun hu => k376 p4 hu p12 p18)
    let p20 := fun hu => k212 p11 hu
    let p21 := of_not_ne (fun hu => k596 hu p20)
    let p22 := fun hu => k299 hu p21
    let p23 := of_not_ne (fun hu => k430 p19 p22 p12 hu)
    let p24 := fun hu => k189 p23 hu
    let p25 := of_not_ne (fun hu => k60 hu p24 a4)
    let p26 := fun hu => k132 hu p25
    let p27 := of_not_ne (fun hu => k12 p26 a3 hu)
    let p28 := fun hu => k195 p23 hu
    let p29 := of_not_ne (fun hu => k81 p22 p28 hu)
    let p30 := fun hu => k191 hu p19
    let p31 := of_not_ne (fun hu => k573 p29 hu p30)
    k137 p27 p31
  have k638 : c 17 = 0 → c 1 ≠ 0 → c 8 ≠ 1 → c 3 ≠ 0 → c 16 ≠ 2 → c 2 ≠ 2 → c 26 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := of_not_ne (fun hu => k502 a0 hu a1 a2)
    let p1 := fun hu => k125 hu p0
    let p2 := of_not_ne (fun hu => k8 a3 hu p1)
    let p3 := fun hu => k109 hu p2
    let p4 := of_not_ne (fun hu => k5 hu p3 a5)
    let p5 := fun hu => k170 hu a0
    let p6 := of_not_ne (fun hu => k19 p5 a2 hu)
    let p7 := fun hu => k169 p6 hu
    let p8 := of_not_ne (fun hu => k36 a7 hu p7)
    let p9 := fun hu => k214 p8 hu
    let p10 := fun hu => k504 hu a4 p9
    let p11 := of_not_ne (fun hu => k62 hu p10 a6)
    k114 p4 p11
  have k639 : c 10 = 1 → c 8 ≠ 1 → c 38 = 2 → c 5 ≠ 2 → c 3 ≠ 0 → c 36 = 2 → c 26 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k233 hu a5
    let p1 := fun hu => k153 hu a0
    let p2 := fun hu => k282 hu a2
    let p3 := fun hu => k298 hu a5
    let p4 := fun hu => k265 hu a5
    let p5 := fun hu => k636 hu p1 a1 p2 a3 a4 p3 p4
    let p6 := of_not_ne (fun hu => k56 hu p5 p4)
    let p7 := fun hu => k260 p6 hu
    let p8 := of_not_ne (fun hu => k65 p7 hu p2)
    let p9 := fun hu => k278 p8 hu
    let p10 := of_not_ne (fun hu => k74 hu p9 p3)
    let p11 := fun hu => k146 hu p10
    let p12 := of_not_ne (fun hu => k13 p11 hu a3)
    let p13 := fun hu => k105 hu p6
    let p14 := fun hu => k119 hu a5
    let p15 := fun hu => k638 hu p13 a1 a4 p0 p14 a6 a7
    let p16 := of_not_ne (fun hu => k510 p12 p15 p3 hu)
    let p17 := fun hu => k229 hu p16
    let p18 := of_not_ne (fun hu => k606 p0 hu p17 a6)
    let p19 := of_not_ne (fun hu => k313 p18 a5 hu)
    let p20 := fun hu => k178 hu p19
    let p21 := of_not_ne (fun hu => k38 hu p17 p0)
    let p22 := fun hu => k51 p18 hu
    let p23 := of_not_ne (fun hu => k349 p21 hu p22)
    let p24 := fun hu => k115 hu p23
    let p25 := fun hu => k338 hu p20 p24 a4
    let p26 := fun hu => k293 p10 hu
    let p27 := fun hu => k332 hu p9 p26 a3
    let p28 := of_not_ne (fun hu => k41 p15 p27 hu)
    let p29 := fun hu => k236 p28 hu
    let p30 := fun hu => k144 p12 hu
    let p31 := fun hu => k208 p19 hu
    let p32 := of_not_ne (fun hu => k438 p25 p29 hu p30 p31 a4)
    let p33 := fun hu => k212 p19 hu
    let p34 := of_not_ne (fun hu => k596 hu p33)
    let p35 := fun hu => k299 hu p34
    let p36 := fun hu => k130 hu a0
    let p37 := fun hu => k268 hu a2
    let p38 := of_not_ne (fun hu => k637 p28 hu p12 p36 p37 a4 a5 a6 a7)
    let p39 := fun hu => k103 hu p38
    let p40 := of_not_ne (fun hu => k2 p13 p39 hu)
    let p41 := of_not_ne (fun hu => k331 p40 hu p5 p2)
    let p42 := fun hu => k155 p41 hu
    let p43 := of_not_ne (fun hu => k60 p42 hu p37)
    let p44 := fun hu => k189 hu p43
    k430 p32 p35 p31 p44
  have k640 : c 2 ≠ 1 → c 34 ≠ 2 → c 17 ≠ 0 → c 6 ≠ 2 → c 38 = 2 → c 5 ≠ 2 → c 3 ≠ 0 → c 36 = 2 → c 26 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k119 hu a7
    let p1 := of_not_ne (fun hu => k5 hu a0 p0)
    let p2 := fun hu => k114 p1 hu
    let p3 := of_not_ne (fun hu => k62 p2 hu a8)
    let p4 := fun hu => k226 hu p3
    let p5 := fun hu => k233 hu a7
    let p6 := of_not_ne (fun hu => k38 hu p4 p5)
    let p7 := fun hu => k228 p6 hu
    let p8 := of_not_ne (fun hu => k78 p7 hu a1)
    let p9 := fun hu => k294 hu p8
    let p10 := fun hu => k298 hu a7
    let p11 := of_not_ne (fun hu => k74 hu p9 p10)
    let p12 := fun hu => k277 hu p11
    let p13 := fun hu => k282 hu a4
    let p14 := of_not_ne (fun hu => k65 p12 hu p13)
    let p15 := fun hu => k159 hu p14
    let p16 := of_not_ne (fun hu => k15 hu p15 a3)
    let p17 := of_not_ne (fun hu => k576 p3 hu)
    let p18 := fun hu => k180 hu p17
    let p19 := fun hu => k338 hu p18 a0 a6
    let p20 := of_not_ne (fun hu => k504 p3 p5 hu)
    let p21 := of_not_ne (fun hu => k313 p20 a7 hu)
    let p22 := fun hu => k208 p21 hu
    let p23 := fun hu => k607 hu p19 a2 p22 a6 a5
    let p24 := fun hu => k287 hu a4
    let p25 := of_not_ne (fun hu => k70 hu p23 p24)
    let p26 := fun hu => k212 p21 hu
    let p27 := of_not_ne (fun hu => k596 hu p26)
    let p28 := fun hu => k299 hu p27
    let p29 := of_not_ne (fun hu => k430 p25 p28 p22 hu)
    let p30 := fun hu => k189 p29 hu
    let p31 := fun hu => k268 hu a4
    let p32 := of_not_ne (fun hu => k60 hu p30 p31)
    k155 p16 p32
  have k641 : c 34 ≠ 2 → c 8 ≠ 1 → c 38 = 2 → c 5 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k635 hu a4 a5
    let p1 := fun hu => k181 hu a5
    let p2 := of_not_ne (fun hu => k629 hu a4 a5)
    let p3 := fun hu => k219 hu a5
    let p4 := fun hu => k639 hu a1 a2 a3 p0 p2 a4 p3
    let p5 := of_not_ne (fun hu => k25 p1 p4 hu)
    let p6 := fun hu => k154 hu p5
    let p7 := fun hu => k517 hu p6 a1 p1
    let p8 := fun hu => k233 hu p2
    let p9 := fun hu => k119 hu p2
    let p10 := fun hu => k638 hu p7 a1 p0 p8 p9 a4 p3
    let p11 := of_not_ne (fun hu => k640 hu a0 p10 p6 a2 a3 p0 p2 a4)
    let p12 := fun hu => k6 hu p11
    let p13 := fun hu => k298 hu p2
    let p14 := fun hu => k115 p11 hu
    let p15 := of_not_ne (fun hu => k62 hu p14 a4)
    let p16 := fun hu => k225 hu p15
    let p17 := of_not_ne (fun hu => k38 p16 hu p8)
    let p18 := fun hu => k229 p17 hu
    let p19 := fun hu => k510 hu p10 p13 p18
    let p20 := of_not_ne (fun hu => k13 hu p19 a3)
    let p21 := fun hu => k146 p20 hu
    let p22 := fun hu => k109 p11 hu
    let p23 := of_not_ne (fun hu => k601 p0 p12 p21 hu p22 p6 a3 a5)
    let p24 := of_not_ne (fun hu => k74 p21 hu p13)
    k278 p23 p24
  have k642 : c 8 ≠ 1 → c 38 = 2 → c 5 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k641 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k230 hu p0
    let p2 := fun hu => k219 hu a4
    let p3 := fun hu => k218 hu p0
    let p4 := of_not_ne (fun hu => k36 p2 hu p3)
    let p5 := fun hu => k214 p4 hu
    let p6 := fun hu => k504 hu p1 p5
    let p7 := of_not_ne (fun hu => k62 hu p6 a3)
    let p8 := fun hu => k114 hu p7
    let p9 := fun hu => k239 hu p0
    let p10 := fun hu => k295 hu p0
    let p11 := of_not_ne (fun hu => k629 hu a3 a4)
    let p12 := fun hu => k83 hu p11
    let p13 := of_not_ne (fun hu => k542 p8 hu p9 p10 a0 p12 p2)
    let p14 := fun hu => k635 hu a3 a4
    let p15 := fun hu => k181 hu a4
    let p16 := fun hu => k639 hu a0 a1 a2 p14 p11 a3 p2
    let p17 := of_not_ne (fun hu => k25 p15 p16 hu)
    let p18 := fun hu => k154 hu p17
    let p19 := fun hu => k517 hu p18 a0 p15
    let p20 := fun hu => k119 hu p11
    let p21 := fun hu => k638 hu p19 a0 p14 p1 p20 a3 p2
    let p22 := of_not_ne (fun hu => k41 p21 hu p9)
    let p23 := fun hu => k80 hu p0
    let p24 := of_not_ne (fun hu => k332 p22 hu p23 a2)
    let p25 := fun hu => k75 hu p24
    let p26 := fun hu => k278 hu p24
    let p27 := of_not_ne (fun hu => k601 p14 p8 p25 p26 hu p18 a2 a4)
    k109 p13 p27
  have k643 : c 17 ≠ 2 → c 6 ≠ 2 → c 15 ≠ 1 → c 8 ≠ 2 → c 8 ≠ 0 → c 28 ≠ 2 → c 24 ≠ 2 → c 3 ≠ 0 → c 36 = 2 → c 26 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    let p0 := of_not_ne (fun hu => k462 a2 hu a4 a0 a10)
    let p1 := fun hu => k229 hu p0
    let p2 := fun hu => k233 hu a8
    let p3 := of_not_ne (fun hu => k38 hu p1 p2)
    let p4 := of_not_ne (fun hu => k36 a10 a2 hu)
    let p5 := fun hu => k215 p4 hu
    let p6 := fun hu => k294 hu p0
    let p7 := fun hu => k298 hu a8
    let p8 := of_not_ne (fun hu => k74 hu p6 p7)
    let p9 := fun hu => k277 hu p8
    let p10 := of_not_ne (fun hu => k65 p9 hu a5)
    let p11 := fun hu => k159 hu p10
    let p12 := of_not_ne (fun hu => k15 hu p11 a1)
    let p13 := fun hu => k96 hu p12
    let p14 := of_not_ne (fun hu => k477 p3 a8 p5 a3 a2 a7 p13 a0 hu)
    let p15 := of_not_ne (fun hu => k606 p2 hu p1 a9)
    let p16 := of_not_ne (fun hu => k313 p15 a8 hu)
    let p17 := fun hu => k212 p16 hu
    let p18 := of_not_ne (fun hu => k596 hu p17)
    let p19 := fun hu => k299 hu p18
    let p20 := fun hu => k208 p16 hu
    let p21 := fun hu => k155 p12 hu
    let p22 := of_not_ne (fun hu => k60 p21 hu a6)
    let p23 := fun hu => k189 hu p22
    k430 p14 p19 p20 p23
  have k644 : c 38 = 2 → c 5 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k635 hu a2 a3
    let p1 := fun hu => k219 hu a3
    let p2 := of_not_ne (fun hu => k642 hu a0 a1 a2 a3)
    let p3 := fun hu => k168 p2 hu
    let p4 := of_not_ne (fun hu => k36 p1 p3 hu)
    let p5 := fun hu => k218 p4 hu
    let p6 := fun hu => k181 hu a3
    let p7 := fun hu => k165 p2 hu
    let p8 := of_not_ne (fun hu => k25 p6 p7 hu)
    let p9 := fun hu => k154 hu p8
    let p10 := fun hu => k22 p2 hu
    let p11 := fun hu => k20 hu p2
    let p12 := fun hu => k282 hu a0
    let p13 := fun hu => k268 hu a0
    let p14 := of_not_ne (fun hu => k629 hu a2 a3)
    let p15 := of_not_ne (fun hu => k643 hu p9 p3 p10 p11 p12 p13 p0 p14 a2 p1)
    let p16 := fun hu => k43 hu p15
    let p17 := of_not_ne (fun hu => k640 hu p5 p16 p9 a0 a1 p0 p14 a2)
    let p18 := fun hu => k6 hu p17
    let p19 := fun hu => k298 hu p14
    let p20 := fun hu => k115 p17 hu
    let p21 := fun hu => k215 p4 hu
    let p22 := fun hu => k349 hu p20 p21
    let p23 := fun hu => k233 hu p14
    let p24 := of_not_ne (fun hu => k38 p22 hu p23)
    let p25 := fun hu => k229 p24 hu
    let p26 := fun hu => k510 hu p16 p19 p25
    let p27 := of_not_ne (fun hu => k13 hu p26 a1)
    let p28 := fun hu => k146 p27 hu
    let p29 := fun hu => k109 p17 hu
    let p30 := of_not_ne (fun hu => k601 p0 p18 p28 hu p29 p9 a1 a3)
    let p31 := of_not_ne (fun hu => k74 p28 hu p19)
    k278 p30 p31
  have k645 : c 17 = 2 → c 5 = 1 → c 38 ≠ 2 → c 5 ≠ 2 → c 3 ≠ 0 → c 36 = 2 → c 26 ≠ 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k43 hu a0
    let p1 := fun hu => k172 hu a0
    let p2 := fun hu => k298 hu a5
    let p3 := fun hu => k233 hu a5
    let p4 := of_not_ne (fun hu => k510 a1 p0 p2 hu)
    let p5 := fun hu => k229 hu p4
    let p6 := of_not_ne (fun hu => k606 p3 hu p5 a6)
    let p7 := of_not_ne (fun hu => k313 p6 a5 hu)
    let p8 := fun hu => k208 p7 hu
    let p9 := fun hu => k178 hu p7
    let p10 := of_not_ne (fun hu => k38 hu p5 p3)
    let p11 := fun hu => k51 p6 hu
    let p12 := of_not_ne (fun hu => k349 p10 hu p11)
    let p13 := fun hu => k115 hu p12
    let p14 := fun hu => k338 hu p9 p13 a4
    let p15 := fun hu => k79 hu p4
    let p16 := fun hu => k217 hu p4
    k377 p0 p1 p2 a3 p8 p14 a4 p15 a2 p16
  have k646 : c 34 = 1 → c 17 ≠ 2 → c 31 ≠ 0 → c 3 ≠ 0 → c 36 = 2 → c 15 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k229 hu a0
    let p1 := fun hu => k233 hu a4
    let p2 := of_not_ne (fun hu => k38 hu p0 p1)
    let p3 := fun hu => k217 hu a0
    let p4 := of_not_ne (fun hu => k36 a5 p3 hu)
    let p5 := fun hu => k215 p4 hu
    let p6 := fun hu => k169 hu p4
    let p7 := of_not_ne (fun hu => k477 p2 a4 p5 p6 p3 a3 hu a1 a2)
    let p8 := fun hu => k265 hu a4
    let p9 := of_not_ne (fun hu => k473 p2 a4 p5 p3 a3 hu p6 a2 a1)
    let p10 := fun hu => k46 hu p9
    k394 p7 p8 p10 a3
  have k647 : c 5 ≠ 2 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k581 hu a2
    let p1 := fun hu => k644 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k86 hu p0 p1)
    let p3 := fun hu => k149 hu p2
    let p4 := of_not_ne (fun hu => k13 p3 hu a0)
    let p5 := fun hu => k141 p4 hu
    let p6 := fun hu => k635 hu a1 a2
    let p7 := of_not_ne (fun hu => k629 hu a1 a2)
    let p8 := fun hu => k219 hu a2
    let p9 := fun hu => k645 hu p4 p1 a0 p6 p7 a1 p8
    let p10 := of_not_ne (fun hu => k41 hu p5 p9)
    let p11 := fun hu => k285 hu p2
    let p12 := fun hu => k646 hu p9 p11 p6 p7 p8
    let p13 := fun hu => k170 hu p10
    let p14 := of_not_ne (fun hu => k462 hu p12 p13 p9 p8)
    let p15 := fun hu => k168 hu p14
    let p16 := fun hu => k233 hu p7
    let p17 := fun hu => k119 hu p7
    let p18 := of_not_ne (fun hu => k638 p10 hu p15 p6 p16 p17 a1 p8)
    let p19 := fun hu => k105 p18 hu
    let p20 := fun hu => k265 hu p7
    let p21 := of_not_ne (fun hu => k56 p19 hu p20)
    let p22 := fun hu => k234 p10 hu
    let p23 := fun hu => k214 p14 hu
    let p24 := fun hu => k504 hu p16 p23
    let p25 := of_not_ne (fun hu => k62 hu p24 a1)
    let p26 := fun hu => k114 hu p25
    let p27 := fun hu => k298 hu p7
    let p28 := of_not_ne (fun hu => k634 p1 p15 p12 hu p19 p22 p26 p27 a2)
    k261 p21 p28
  have k648 : c 1 = 0 → c 15 = 1 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k168 hu a1
    let p1 := fun hu => k181 hu a3
    let p2 := of_not_ne (fun hu => k517 a0 hu p0 p1)
    let p3 := fun hu => k105 a0 hu
    let p4 := of_not_ne (fun hu => k629 hu a2 a3)
    let p5 := fun hu => k265 hu p4
    let p6 := of_not_ne (fun hu => k56 p3 hu p5)
    let p7 := fun hu => k261 p6 hu
    let p8 := of_not_ne (fun hu => k647 hu a2 a3)
    let p9 := fun hu => k151 p8 hu
    let p10 := fun hu => k581 hu a3
    let p11 := of_not_ne (fun hu => k86 hu p10 p9)
    let p12 := fun hu => k266 hu p11
    k465 p2 p7 p9 p12
  have k649 : c 15 = 1 → c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k214 a0 hu
    let p1 := of_not_ne (fun hu => k647 hu a1 a2)
    let p2 := fun hu => k145 p1 hu
    let p3 := of_not_ne (fun hu => k629 hu a1 a2)
    let p4 := fun hu => k648 hu a0 a1 a2
    let p5 := fun hu => k168 hu a0
    let p6 := fun hu => k635 hu a1 a2
    let p7 := fun hu => k233 hu p3
    let p8 := fun hu => k119 hu p3
    let p9 := fun hu => k37 hu a0
    let p10 := fun hu => k638 hu p4 p5 p6 p7 p8 a1 p9
    let p11 := fun hu => k142 p1 hu
    let p12 := of_not_ne (fun hu => k41 p10 hu p11)
    let p13 := fun hu => k235 p12 hu
    let p14 := fun hu => k443 hu p13 p2 p6
    let p15 := fun hu => k581 hu a2
    let p16 := fun hu => k151 p1 hu
    let p17 := of_not_ne (fun hu => k86 hu p15 p16)
    let p18 := fun hu => k266 hu p17
    let p19 := fun hu => k504 hu p7 p0
    let p20 := fun hu => k446 hu p14 p19 p6 p8
    let p21 := of_not_ne (fun hu => k480 p14 p20 p8 p6 p2 p16 hu p18)
    let p22 := fun hu => k192 p21 hu
    let p23 := of_not_ne (fun hu => k558 p0 p2 p3 p14 p8 hu p18 p6 p22 p16)
    let p24 := fun hu => k189 p21 hu
    let p25 := of_not_ne (fun hu => k60 p18 p24 hu)
    let p26 := fun hu => k134 hu p25
    let p27 := fun hu => k181 hu a2
    let p28 := fun hu => k92 a2 hu
    k513 p23 p26 p27 p28
  have k650 : c 26 ≠ 2 → c 41 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k647 hu a0 a1)
    let p1 := fun hu => k142 p0 hu
    let p2 := fun hu => k581 hu a1
    let p3 := fun hu => k151 p0 hu
    let p4 := of_not_ne (fun hu => k86 hu p2 p3)
    let p5 := fun hu => k285 hu p4
    let p6 := fun hu => k635 hu a0 a1
    let p7 := of_not_ne (fun hu => k629 hu a0 a1)
    let p8 := fun hu => k219 hu a1
    let p9 := fun hu => k646 hu p1 p5 p6 p7 p8
    let p10 := fun hu => k649 hu a0 a1
    let p11 := of_not_ne (fun hu => k36 p8 p10 hu)
    let p12 := fun hu => k218 p11 hu
    let p13 := of_not_ne (fun hu => k78 hu p9 p12)
    let p14 := fun hu => k228 hu p13
    let p15 := fun hu => k233 hu p7
    let p16 := of_not_ne (fun hu => k38 p14 hu p15)
    let p17 := fun hu => k223 p16 hu
    let p18 := fun hu => k145 p0 hu
    let p19 := fun hu => k237 hu p13
    let p20 := fun hu => k452 p0 hu p6 p19
    let p21 := fun hu => k119 hu p7
    let p22 := fun hu => k266 hu p4
    let p23 := of_not_ne (fun hu => k403 p13 p1 hu p10)
    let p24 := fun hu => k99 hu p23
    let p25 := of_not_ne (fun hu => k478 p7 p10 p6 p24 p0 hu p3 p22 p8)
    let p26 := fun hu => k192 p25 hu
    let p27 := of_not_ne (fun hu => k558 p17 p18 p7 p20 p21 hu p22 p6 p26 p3)
    let p28 := fun hu => k189 p25 hu
    let p29 := of_not_ne (fun hu => k60 p22 p28 hu)
    let p30 := fun hu => k134 hu p29
    let p31 := fun hu => k181 hu a1
    let p32 := fun hu => k92 a1 hu
    k513 p27 p30 p31 p32
  have k651 : c 3 ≠ 0 → c 5 = 2 → c 17 ≠ 0 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k452 a1 hu a0 a2
    let p1 := of_not_ne (fun hu => k650 hu a3)
    let p2 := fun hu => k63 hu p1
    let p3 := fun hu => k116 hu p1
    let p4 := fun hu => k446 hu p0 p2 a0 p3
    let p5 := fun hu => k145 a1 hu
    let p6 := fun hu => k151 a1 hu
    let p7 := fun hu => k581 hu a3
    let p8 := of_not_ne (fun hu => k86 hu p7 p6)
    let p9 := fun hu => k266 hu p8
    let p10 := of_not_ne (fun hu => k480 p0 p4 p3 a0 p5 p6 hu p9)
    let p11 := fun hu => k198 p10 hu
    let p12 := fun hu => k192 p10 hu
    let p13 := fun hu => k512 hu p0 a0 p3
    let p14 := fun hu => k367 p12 p4 p13 p0 hu
    let p15 := of_not_ne (fun hu => k89 hu p11 p14)
    let p16 := fun hu => k189 p10 hu
    let p17 := of_not_ne (fun hu => k60 p9 p16 hu)
    let p18 := fun hu => k134 hu p17
    let p19 := fun hu => k181 hu a3
    let p20 := fun hu => k92 a3 hu
    k513 p15 p18 p19 p20
  have k652 : c 5 = 2 → c 15 ≠ 1 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k650 hu a2)
    let p1 := fun hu => k219 hu a2
    let p2 := of_not_ne (fun hu => k36 p1 a1 hu)
    let p3 := fun hu => k215 p2 hu
    let p4 := of_not_ne (fun hu => k432 p0 hu p3)
    let p5 := fun hu => k229 p4 hu
    let p6 := fun hu => k218 p2 hu
    let p7 := of_not_ne (fun hu => k78 hu p5 p6)
    let p8 := fun hu => k293 hu p7
    let p9 := fun hu => k148 a0 hu
    let p10 := of_not_ne (fun hu => k74 p8 hu p9)
    let p11 := fun hu => k278 hu p10
    let p12 := fun hu => k151 a0 hu
    let p13 := fun hu => k581 hu a2
    let p14 := of_not_ne (fun hu => k86 hu p13 p12)
    let p15 := fun hu => k266 hu p14
    let p16 := fun hu => k465 hu p11 p12 p15
    let p17 := fun hu => k142 a0 hu
    let p18 := of_not_ne (fun hu => k462 a1 p5 hu p17 p1)
    let p19 := fun hu => k20 p18 hu
    let p20 := fun hu => k170 p18 hu
    let p21 := of_not_ne (fun hu => k651 hu a0 p20 a2)
    let p22 := fun hu => k126 p21 hu
    let p23 := fun hu => k181 hu a2
    let p24 := of_not_ne (fun hu => k518 p16 hu p19 p11 p22 p23)
    let p25 := fun hu => k123 p21 hu
    let p26 := fun hu => k108 hu p21
    k535 p24 p9 p17 p22 p25 p26 p11 p1
  have k653 : c 38 = 0 → c 3 = 0 → c 5 ≠ 2 → c 17 ≠ 0 → c 34 ≠ 1 → c 8 ≠ 2 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k149 hu a0
    let p1 := of_not_ne (fun hu => k13 p0 hu a2)
    let p2 := fun hu => k144 p1 hu
    let p3 := fun hu => k315 hu a3 p2 a2
    let p4 := fun hu => k126 a1 hu
    let p5 := fun hu => k147 p1 hu
    let p6 := fun hu => k280 hu a0
    let p7 := of_not_ne (fun hu => k510 p1 a3 hu a4)
    let p8 := fun hu => k298 p7 hu
    let p9 := of_not_ne (fun hu => k604 p4 p5 p6 hu p8)
    let p10 := fun hu => k59 hu p9
    let p11 := of_not_ne (fun hu => k321 a1 p3 p10 hu)
    let p12 := fun hu => k99 p11 hu
    let p13 := of_not_ne (fun hu => k19 p12 hu a5)
    let p14 := fun hu => k165 p13 hu
    let p15 := fun hu => k96 p11 hu
    let p16 := fun hu => k279 hu p7
    let p17 := of_not_ne (fun hu => k65 p6 hu p16)
    let p18 := fun hu => k159 hu p17
    let p19 := of_not_ne (fun hu => k15 p15 p18 hu)
    let p20 := fun hu => k154 p19 hu
    k25 a6 p14 p20
  have k654 : c 8 ≠ 0 → c 3 = 0 → c 15 ≠ 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k650 hu a3)
    let p1 := fun hu => k219 hu a3
    let p2 := of_not_ne (fun hu => k36 p1 a2 hu)
    let p3 := fun hu => k215 p2 hu
    let p4 := of_not_ne (fun hu => k432 p0 hu p3)
    let p5 := fun hu => k229 p4 hu
    let p6 := of_not_ne (fun hu => k462 a2 p5 a0 hu p1)
    let p7 := fun hu => k236 p6 hu
    let p8 := fun hu => k652 hu a2 a3
    let p9 := fun hu => k218 p2 hu
    let p10 := of_not_ne (fun hu => k78 hu p5 p9)
    let p11 := fun hu => k169 hu p2
    let p12 := of_not_ne (fun hu => k19 a0 hu p11)
    let p13 := fun hu => k165 p12 hu
    let p14 := fun hu => k181 hu a3
    let p15 := of_not_ne (fun hu => k25 p14 p13 hu)
    let p16 := fun hu => k131 hu p15
    let p17 := fun hu => k361 hu p8 a1 p10 p13 p16
    let p18 := fun hu => k540 a1 hu a3
    let p19 := of_not_ne (fun hu => k86 p17 p18 hu)
    let p20 := fun hu => k10 a1 hu
    let p21 := fun hu => k9 a1 hu
    let p22 := fun hu => k154 hu p15
    let p23 := fun hu => k602 hu p20 p21 p7 p22 a3
    let p24 := of_not_ne (fun hu => k450 p19 hu p23 p13 p16)
    let p25 := fun hu => k261 hu p24
    let p26 := of_not_ne (fun hu => k321 a1 p7 p25 hu)
    let p27 := fun hu => k268 hu p19
    let p28 := of_not_ne (fun hu => k60 p23 hu p27)
    let p29 := of_not_ne (fun hu => k325 p28 hu p13 p16)
    k96 p26 p29
  have k655 : c 23 ≠ 1 → c 3 = 0 → c 15 ≠ 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k654 hu a1 a2 a3)
    let p1 := fun hu => k99 hu p0
    let p2 := fun hu => k219 hu a3
    let p3 := of_not_ne (fun hu => k36 p2 a2 hu)
    let p4 := fun hu => k215 p3 hu
    let p5 := fun hu => k21 p0 hu
    let p6 := fun hu => k170 p0 hu
    let p7 := fun hu => k126 a1 hu
    let p8 := of_not_ne (fun hu => k56 p7 a0 hu)
    let p9 := fun hu => k107 hu p8
    let p10 := fun hu => k652 hu a2 a3
    let p11 := fun hu => k265 p8 hu
    k624 p1 a1 p4 p5 p6 p9 a0 p10 p11 a3
  have k656 : c 3 = 0 → c 15 ≠ 1 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k652 hu a1 a2
    let p1 := of_not_ne (fun hu => k654 hu a0 a1 a2)
    let p2 := fun hu => k170 p1 hu
    let p3 := of_not_ne (fun hu => k650 hu a2)
    let p4 := fun hu => k219 hu a2
    let p5 := of_not_ne (fun hu => k36 p4 a1 hu)
    let p6 := fun hu => k215 p5 hu
    let p7 := of_not_ne (fun hu => k432 p3 hu p6)
    let p8 := fun hu => k229 p7 hu
    let p9 := fun hu => k21 p1 hu
    let p10 := fun hu => k181 hu a2
    let p11 := fun hu => k653 hu a0 p0 p2 p8 p9 p10
    let p12 := fun hu => k540 a0 hu a2
    let p13 := of_not_ne (fun hu => k86 p11 p12 hu)
    let p14 := fun hu => k10 a0 hu
    let p15 := fun hu => k9 a0 hu
    let p16 := fun hu => k99 hu p1
    let p17 := of_not_ne (fun hu => k655 hu a0 a1 a2)
    let p18 := fun hu => k106 hu p17
    let p19 := of_not_ne (fun hu => k2 p16 p18 hu)
    let p20 := fun hu => k104 p19 hu
    let p21 := fun hu => k98 p19 hu
    let p22 := fun hu => k602 hu p14 p15 p20 p21 a2
    let p23 := fun hu => k261 p17 hu
    k599 p13 p22 p23 p21
  have k657 : c 23 = 1 → c 1 ≠ 0 → c 28 ≠ 1 → c 15 ≠ 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k650 hu a4)
    let p1 := fun hu => k219 hu a4
    let p2 := of_not_ne (fun hu => k36 p1 a3 hu)
    let p3 := fun hu => k215 p2 hu
    let p4 := of_not_ne (fun hu => k432 p0 hu p3)
    let p5 := fun hu => k229 p4 hu
    let p6 := fun hu => k218 p2 hu
    let p7 := of_not_ne (fun hu => k78 hu p5 p6)
    let p8 := fun hu => k237 hu p7
    let p9 := fun hu => k656 hu a3 a4
    let p10 := fun hu => k293 hu p7
    let p11 := fun hu => k127 hu a0
    let p12 := fun hu => k106 hu a0
    let p13 := of_not_ne (fun hu => k2 a1 p12 hu)
    let p14 := fun hu => k98 p13 hu
    let p15 := fun hu => k652 hu a3 a4
    let p16 := of_not_ne (fun hu => k601 p9 hu p10 a2 p11 p14 p15 a4)
    let p17 := fun hu => k6 p16 hu
    let p18 := of_not_ne (fun hu => k579 p0 p17 hu p8 p15 p1)
    let p19 := fun hu => k298 hu p18
    let p20 := fun hu => k510 hu p8 p19 p5
    let p21 := of_not_ne (fun hu => k13 hu p20 p15)
    let p22 := fun hu => k149 p21 hu
    let p23 := fun hu => k581 hu a4
    let p24 := of_not_ne (fun hu => k86 p22 p23 hu)
    let p25 := of_not_ne (fun hu => k599 p24 hu a2 p14)
    let p26 := fun hu => k188 hu p25
    let p27 := fun hu => k181 hu a4
    let p28 := fun hu => k155 hu p25
    let p29 := of_not_ne (fun hu => k15 p28 hu p14)
    let p30 := fun hu => k153 p29 hu
    let p31 := of_not_ne (fun hu => k25 p27 p30 hu)
    let p32 := fun hu => k131 hu p31
    let p33 := fun hu => k92 a4 hu
    let p34 := fun hu => k513 hu p32 p27 p33
    let p35 := fun hu => k132 hu p25
    let p36 := of_not_ne (fun hu => k12 p35 hu p32)
    let p37 := fun hu => k136 p36 hu
    let p38 := of_not_ne (fun hu => k89 p34 p37 hu)
    let p39 := fun hu => k199 hu p38
    let p40 := of_not_ne (fun hu => k29 p26 hu p39)
    let p41 := fun hu => k287 hu p24
    let p42 := fun hu => k292 hu p38
    let p43 := of_not_ne (fun hu => k595 hu p42)
    let p44 := fun hu => k288 p43 hu
    let p45 := of_not_ne (fun hu => k326 p40 hu p41 p44)
    let p46 := fun hu => k245 hu p0
    let p47 := fun hu => k111 p16 hu
    let p48 := fun hu => k365 hu p46 p47
    k441 p45 p48 p44
  have k658 : c 28 = 2 → c 5 ≠ 2 → c 17 ≠ 0 → c 34 ≠ 1 → c 38 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k279 a0 hu
    let p1 := fun hu => k510 hu a2 p0 a3
    let p2 := of_not_ne (fun hu => k13 hu p1 a1)
    let p3 := fun hu => k282 a0 hu
    let p4 := of_not_ne (fun hu => k86 hu a4 p3)
    k149 p2 p4
  have k659 : c 23 ≠ 1 → c 23 ≠ 0 → c 15 ≠ 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k56 a1 a0 hu)
    let p1 := fun hu => k265 p0 hu
    let p2 := of_not_ne (fun hu => k629 p1 hu a3)
    let p3 := fun hu => k219 hu a3
    let p4 := of_not_ne (fun hu => k36 p3 a2 hu)
    let p5 := fun hu => k215 p4 hu
    let p6 := of_not_ne (fun hu => k432 p2 hu p5)
    let p7 := fun hu => k229 p6 hu
    let p8 := fun hu => k656 hu a2 a3
    let p9 := fun hu => k128 hu p0
    let p10 := of_not_ne (fun hu => k8 p8 hu p9)
    let p11 := fun hu => k109 hu p10
    let p12 := fun hu => k652 hu a2 a3
    let p13 := of_not_ne (fun hu => k579 p2 p11 p1 hu p12 p3)
    let p14 := fun hu => k170 hu p13
    let p15 := fun hu => k43 p13 hu
    k462 a2 p7 p14 p15 p3
  have k660 : c 28 ≠ 1 → c 15 ≠ 1 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k652 hu a1 a2
    let p1 := of_not_ne (fun hu => k650 hu a2)
    let p2 := fun hu => k219 hu a2
    let p3 := of_not_ne (fun hu => k36 p2 a1 hu)
    let p4 := fun hu => k215 p3 hu
    let p5 := of_not_ne (fun hu => k432 p1 hu p4)
    let p6 := fun hu => k229 p5 hu
    let p7 := fun hu => k218 p3 hu
    let p8 := of_not_ne (fun hu => k78 hu p6 p7)
    let p9 := fun hu => k237 hu p8
    let p10 := fun hu => k581 hu a2
    let p11 := fun hu => k658 hu p0 p9 p6 p10
    let p12 := of_not_ne (fun hu => k65 hu a0 p11)
    let p13 := fun hu => k280 p12 hu
    let p14 := of_not_ne (fun hu => k86 p13 p10 hu)
    let p15 := fun hu => k260 hu p12
    let p16 := of_not_ne (fun hu => k659 hu p15 a1 a2)
    let p17 := of_not_ne (fun hu => k657 p16 hu a0 a1 a2)
    let p18 := fun hu => k99 p17 hu
    let p19 := fun hu => k169 hu p3
    let p20 := of_not_ne (fun hu => k19 p18 hu p19)
    let p21 := fun hu => k165 p20 hu
    let p22 := fun hu => k181 hu a2
    let p23 := of_not_ne (fun hu => k25 p22 p21 hu)
    let p24 := fun hu => k131 hu p23
    let p25 := of_not_ne (fun hu => k450 p14 a0 hu p21 p24)
    let p26 := fun hu => k188 hu p25
    let p27 := fun hu => k92 a2 hu
    let p28 := fun hu => k513 hu p24 p22 p27
    let p29 := fun hu => k132 hu p25
    let p30 := of_not_ne (fun hu => k12 p29 hu p24)
    let p31 := fun hu => k136 p30 hu
    let p32 := of_not_ne (fun hu => k89 p28 p31 hu)
    let p33 := fun hu => k199 hu p32
    let p34 := of_not_ne (fun hu => k29 p26 hu p33)
    let p35 := fun hu => k287 hu p14
    let p36 := fun hu => k292 hu p32
    let p37 := of_not_ne (fun hu => k595 hu p36)
    let p38 := fun hu => k288 p37 hu
    let p39 := of_not_ne (fun hu => k326 p34 hu p35 p38)
    let p40 := fun hu => k245 hu p1
    let p41 := fun hu => k656 hu a1 a2
    let p42 := fun hu => k293 hu p8
    let p43 := fun hu => k127 hu p16
    let p44 := fun hu => k154 hu p23
    let p45 := of_not_ne (fun hu => k601 p41 hu p42 a0 p43 p44 p0 a2)
    let p46 := fun hu => k111 p45 hu
    let p47 := fun hu => k365 hu p40 p46
    k441 p39 p47 p38
  have k661 : c 15 ≠ 1 → c 41 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k650 hu a1)
    let p1 := fun hu => k219 hu a1
    let p2 := of_not_ne (fun hu => k36 p1 a0 hu)
    let p3 := fun hu => k215 p2 hu
    let p4 := of_not_ne (fun hu => k432 p0 hu p3)
    let p5 := fun hu => k229 p4 hu
    let p6 := fun hu => k218 p2 hu
    let p7 := of_not_ne (fun hu => k78 hu p5 p6)
    let p8 := fun hu => k293 hu p7
    let p9 := of_not_ne (fun hu => k660 hu a0 a1)
    let p10 := fun hu => k278 p9 hu
    let p11 := fun hu => k261 hu p9
    let p12 := of_not_ne (fun hu => k659 p11 hu a0 a1)
    let p13 := fun hu => k263 p12 hu
    let p14 := fun hu => k232 p4 hu
    let p15 := of_not_ne (fun hu => k82 p13 p14 hu)
    let p16 := fun hu => k298 hu p15
    k74 p8 p10 p16
  have k662 : c 33 ≠ 0 → c 3 ≠ 0 → c 28 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k650 hu a3)
    let p1 := fun hu => k278 a2 hu
    let p2 := of_not_ne (fun hu => k74 a0 p1 hu)
    let p3 := fun hu => k298 p2 hu
    let p4 := fun hu => k261 hu a2
    let p5 := fun hu => k317 hu a1 p3 p4
    let p6 := fun hu => k148 hu p2
    let p7 := fun hu => k219 hu a3
    let p8 := of_not_ne (fun hu => k579 p0 p5 p3 hu p6 p7)
    let p9 := of_not_ne (fun hu => k661 hu a3)
    let p10 := fun hu => k217 p9 hu
    k611 p8 p10 a0 p6
  have k663 : c 5 ≠ 2 → c 14 ≠ 2 → c 2 ≠ 1 → c 36 ≠ 2 → c 23 = 0 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k629 a3 hu a5)
    let p1 := fun hu => k263 a4 hu
    let p2 := of_not_ne (fun hu => k82 p1 hu a3)
    let p3 := fun hu => k232 hu p2
    let p4 := fun hu => k219 hu a5
    let p5 := of_not_ne (fun hu => k577 p0 p3 a3 hu a0 p4)
    let p6 := fun hu => k116 hu p0
    let p7 := of_not_ne (fun hu => k5 hu a2 p6)
    let p8 := fun hu => k105 hu a4
    let p9 := of_not_ne (fun hu => k661 hu a5)
    let p10 := fun hu => k168 hu p9
    let p11 := of_not_ne (fun hu => k502 p5 hu p8 p10)
    let p12 := fun hu => k46 hu p11
    let p13 := fun hu => k242 p11 hu
    let p14 := fun hu => k126 hu a4
    let p15 := fun hu => k443 hu p12 p13 p14
    let p16 := fun hu => k581 hu a5
    let p17 := of_not_ne (fun hu => k333 p5 p12 hu a0)
    let p18 := fun hu => k257 p17 hu
    let p19 := fun hu => k203 hu p17
    let p20 := of_not_ne (fun hu => k32 p19 p15 hu)
    let p21 := fun hu => k202 p20 hu
    let p22 := of_not_ne (fun hu => k444 a1 hu p21 p15 p14 p6)
    let p23 := fun hu => k252 hu p22
    let p24 := of_not_ne (fun hu => k48 p23 hu p21)
    let p25 := fun hu => k250 p24 hu
    let p26 := of_not_ne (fun hu => k70 p18 p25 hu)
    let p27 := fun hu => k287 p26 hu
    let p28 := of_not_ne (fun hu => k86 hu p16 p27)
    let p29 := fun hu => k266 hu p28
    let p30 := of_not_ne (fun hu => k543 p5 p7 p15 p10 a4 hu p29 p14 p25 p27 p4)
    let p31 := fun hu => k194 hu p22
    let p32 := fun hu => k193 hu p26
    let p33 := of_not_ne (fun hu => k29 p31 hu p32)
    let p34 := fun hu => k189 p33 hu
    let p35 := of_not_ne (fun hu => k60 p29 p34 hu)
    let p36 := fun hu => k134 hu p35
    let p37 := fun hu => k181 hu a5
    let p38 := fun hu => k92 a5 hu
    k513 p30 p36 p37 p38
  have k664 : c 36 ≠ 2 → c 33 = 0 → c 23 = 0 → c 23 ≠ 1 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k126 hu a2
    let p1 := of_not_ne (fun hu => k629 a0 hu a4)
    let p2 := fun hu => k245 hu p1
    let p3 := of_not_ne (fun hu => k661 hu a4)
    let p4 := of_not_ne (fun hu => k500 a1 hu a0 p3)
    let p5 := fun hu => k111 p4 hu
    let p6 := fun hu => k365 hu p2 p5
    let p7 := fun hu => k317 hu p0 a0 a3
    let p8 := of_not_ne (fun hu => k663 hu p6 p7 a0 a2 a4)
    let p9 := of_not_ne (fun hu => k651 p0 p8 hu a4)
    let p10 := fun hu => k105 hu a2
    let p11 := fun hu => k168 hu p3
    let p12 := of_not_ne (fun hu => k502 p9 hu p10 p11)
    let p13 := fun hu => k46 hu p12
    let p14 := fun hu => k145 p8 hu
    let p15 := fun hu => k443 hu p13 p14 p0
    let p16 := fun hu => k581 hu a4
    let p17 := fun hu => k151 p8 hu
    let p18 := of_not_ne (fun hu => k86 hu p16 p17)
    let p19 := fun hu => k266 hu p18
    let p20 := of_not_ne (fun hu => k492 a2 a0 p3 p17 hu p19)
    let p21 := fun hu => k192 p20 hu
    let p22 := fun hu => k219 hu a4
    let p23 := of_not_ne (fun hu => k543 p9 p4 p15 p11 a2 hu p19 p0 p21 p17 p22)
    let p24 := fun hu => k189 p20 hu
    let p25 := of_not_ne (fun hu => k60 p19 p24 hu)
    let p26 := fun hu => k134 hu p25
    let p27 := fun hu => k181 hu a4
    let p28 := fun hu => k92 a4 hu
    k513 p23 p26 p27 p28
  have k665 : c 5 = 2 → c 36 = 2 → c 3 ≠ 0 → c 1 ≠ 0 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k651 a2 a0 hu a4)
    let p1 := fun hu => k170 hu p0
    let p2 := of_not_ne (fun hu => k661 hu a4)
    let p3 := fun hu => k168 hu p2
    let p4 := of_not_ne (fun hu => k19 p1 p3 hu)
    let p5 := fun hu => k151 a0 hu
    let p6 := fun hu => k581 hu a4
    let p7 := of_not_ne (fun hu => k86 hu p6 p5)
    let p8 := fun hu => k266 hu p7
    let p9 := of_not_ne (fun hu => k502 p0 hu a3 p3)
    let p10 := fun hu => k46 hu p9
    let p11 := fun hu => k145 a0 hu
    let p12 := fun hu => k443 hu p10 p11 a2
    k509 p4 a3 p5 p8 p12 a2 a1 p2
  have k666 : c 23 = 0 → c 28 = 1 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k126 hu a0
    let p1 := of_not_ne (fun hu => k662 hu p0 a1 a2)
    let p2 := fun hu => k146 hu p1
    let p3 := fun hu => k57 a0 hu
    let p4 := of_not_ne (fun hu => k664 hu p1 a0 p3 a2)
    let p5 := fun hu => k105 hu a0
    let p6 := fun hu => k665 hu p4 p0 p5 a2
    let p7 := of_not_ne (fun hu => k13 p2 hu p6)
    let p8 := fun hu => k76 p1 hu
    let p9 := of_not_ne (fun hu => k661 hu a2)
    let p10 := fun hu => k217 p9 hu
    let p11 := of_not_ne (fun hu => k510 p7 hu p8 p10)
    let p12 := fun hu => k168 hu p9
    let p13 := of_not_ne (fun hu => k502 p11 hu p5 p12)
    let p14 := fun hu => k46 hu p13
    let p15 := fun hu => k242 p13 hu
    let p16 := fun hu => k443 hu p14 p15 p0
    let p17 := of_not_ne (fun hu => k650 hu a2)
    let p18 := fun hu => k63 hu p17
    let p19 := fun hu => k116 hu p17
    let p20 := fun hu => k446 hu p16 p18 p0 p19
    let p21 := of_not_ne (fun hu => k333 p11 p14 hu p6)
    let p22 := fun hu => k203 hu p21
    let p23 := of_not_ne (fun hu => k32 p22 p16 hu)
    let p24 := fun hu => k202 p23 hu
    let p25 := of_not_ne (fun hu => k444 p20 hu p24 p16 p0 p19)
    let p26 := fun hu => k288 hu p25
    let p27 := of_not_ne (fun hu => k595 p26 hu)
    let p28 := fun hu => k292 p27 hu
    let p29 := fun hu => k257 p21 hu
    let p30 := fun hu => k252 hu p25
    let p31 := of_not_ne (fun hu => k48 p30 hu p24)
    let p32 := fun hu => k250 p31 hu
    let p33 := of_not_ne (fun hu => k70 p29 p32 hu)
    let p34 := fun hu => k287 p33 hu
    let p35 := of_not_ne (fun hu => k505 hu p28 p16 p34 p15 p4 p19 a0 p9)
    let p36 := fun hu => k281 a1 hu
    let p37 := of_not_ne (fun hu => k86 hu p36 p34)
    k266 p35 p37
  have k667 : c 3 ≠ 0 → c 5 ≠ 2 → c 28 = 1 → c 41 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k650 hu a3)
    let p1 := fun hu => k245 hu p0
    let p2 := of_not_ne (fun hu => k662 hu a0 a2 a3)
    let p3 := fun hu => k666 hu a2 a3
    let p4 := fun hu => k261 hu a2
    let p5 := of_not_ne (fun hu => k56 p3 p4 hu)
    let p6 := fun hu => k265 p5 hu
    let p7 := of_not_ne (fun hu => k661 hu a3)
    let p8 := of_not_ne (fun hu => k500 p2 hu p6 p7)
    let p9 := fun hu => k111 p8 hu
    let p10 := fun hu => k365 hu p1 p9
    let p11 := fun hu => k217 p7 hu
    let p12 := of_not_ne (fun hu => k486 p2 hu p6 p11)
    let p13 := of_not_ne (fun hu => k497 p12 a1 hu p6 p11)
    let p14 := fun hu => k128 hu p5
    let p15 := of_not_ne (fun hu => k8 a0 hu p14)
    let p16 := fun hu => k124 p15 hu
    let p17 := of_not_ne (fun hu => k333 p13 p16 hu a1)
    let p18 := fun hu => k203 hu p17
    let p19 := fun hu => k121 p15 hu
    let p20 := of_not_ne (fun hu => k32 p18 p19 hu)
    let p21 := fun hu => k202 p20 hu
    let p22 := fun hu => k116 hu p0
    let p23 := of_not_ne (fun hu => k444 p10 hu p21 p19 a0 p22)
    let p24 := fun hu => k194 hu p23
    let p25 := fun hu => k257 p17 hu
    let p26 := fun hu => k252 hu p23
    let p27 := of_not_ne (fun hu => k48 p26 hu p21)
    let p28 := fun hu => k250 p27 hu
    let p29 := of_not_ne (fun hu => k70 p25 p28 hu)
    let p30 := fun hu => k193 hu p29
    let p31 := of_not_ne (fun hu => k29 p24 hu p30)
    let p32 := fun hu => k198 p31 hu
    let p33 := fun hu => k288 hu p23
    let p34 := of_not_ne (fun hu => k595 p33 hu)
    let p35 := fun hu => k292 p34 hu
    let p36 := of_not_ne (fun hu => k89 hu p32 p35)
    let p37 := fun hu => k281 a2 hu
    let p38 := fun hu => k287 p29 hu
    let p39 := of_not_ne (fun hu => k86 hu p37 p38)
    let p40 := fun hu => k266 hu p39
    let p41 := fun hu => k189 p31 hu
    let p42 := of_not_ne (fun hu => k60 p40 p41 hu)
    let p43 := fun hu => k134 hu p42
    let p44 := fun hu => k181 hu a3
    let p45 := fun hu => k92 a3 hu
    k513 p36 p43 p44 p45
  have k668 : c 38 = 0 → c 17 ≠ 0 → c 3 = 0 → c 5 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k661 hu a4)
    let p1 := fun hu => k217 p0 hu
    let p2 := fun hu => k181 hu a4
    let p3 := of_not_ne (fun hu => k653 a0 a2 a3 a1 p1 hu p2)
    let p4 := fun hu => k149 hu a0
    let p5 := of_not_ne (fun hu => k13 p4 hu a3)
    let p6 := fun hu => k141 p5 hu
    let p7 := of_not_ne (fun hu => k41 a1 p6 hu)
    k172 p3 p7
  have k669 : c 8 = 2 → c 31 ≠ 2 → c 24 ≠ 2 → c 17 ≠ 0 → c 3 = 0 → c 5 ≠ 2 → c 10 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k123 a4 hu
    let p1 := fun hu => k172 a0 hu
    let p2 := of_not_ne (fun hu => k41 a3 hu p1)
    let p3 := fun hu => k235 p2 hu
    let p4 := of_not_ne (fun hu => k44 p0 p3 hu)
    let p5 := of_not_ne (fun hu => k315 p4 a3 hu a5)
    let p6 := fun hu => k258 p5 hu
    let p7 := fun hu => k242 p4 hu
    let p8 := fun hu => k166 a0 hu
    let p9 := of_not_ne (fun hu => k25 a6 hu p8)
    let p10 := fun hu => k130 hu p9
    let p11 := fun hu => k626 a4 hu p6 p7 p10 a2
    k70 p11 p6 a1
  have k670 : c 5 ≠ 2 → c 28 = 1 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k667 hu a0 a1 a2)
    let p1 := fun hu => k261 hu a1
    let p2 := of_not_ne (fun hu => k661 hu a2)
    let p3 := fun hu => k168 hu p2
    let p4 := fun hu => k217 p2 hu
    let p5 := fun hu => k108 hu p0
    let p6 := fun hu => k666 hu a1 a2
    let p7 := of_not_ne (fun hu => k56 p6 p1 hu)
    let p8 := fun hu => k265 p7 hu
    let p9 := fun hu => k500 hu p5 p8 p2
    let p10 := fun hu => k611 hu p4 p9 a0
    let p11 := fun hu => k668 hu p10 p0 a0 a2
    let p12 := fun hu => k281 a1 hu
    let p13 := of_not_ne (fun hu => k86 p11 p12 hu)
    let p14 := fun hu => k287 hu p13
    let p15 := fun hu => k268 hu p13
    let p16 := fun hu => k181 hu a2
    let p17 := fun hu => k669 hu p14 p15 p10 p0 a0 p16
    let p18 := of_not_ne (fun hu => k19 hu p3 p17)
    let p19 := fun hu => k99 hu p18
    let p20 := of_not_ne (fun hu => k321 p0 hu p1 p19)
    let p21 := of_not_ne (fun hu => k323 p20 p19 p17 hu a0)
    let p22 := fun hu => k258 p21 hu
    let p23 := of_not_ne (fun hu => k70 hu p22 p14)
    let p24 := fun hu => k55 p21 hu
    let p25 := of_not_ne (fun hu => k626 p0 p23 p22 p24 hu p15)
    let p26 := fun hu => k133 p25 hu
    let p27 := of_not_ne (fun hu => k60 hu p26 p15)
    let p28 := fun hu => k155 hu p27
    let p29 := fun hu => k159 hu a1
    let p30 := fun hu => k130 p25 hu
    let p31 := of_not_ne (fun hu => k25 p16 p30 hu)
    let p32 := fun hu => k154 hu p31
    k15 p28 p29 p32
  have k671 : c 28 = 1 → c 41 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k281 a0 hu
    let p1 := of_not_ne (fun hu => k670 hu a0 a1)
    let p2 := fun hu => k151 p1 hu
    let p3 := of_not_ne (fun hu => k86 hu p0 p2)
    let p4 := fun hu => k266 hu p3
    let p5 := fun hu => k666 hu a0 a1
    let p6 := fun hu => k261 hu a0
    let p7 := of_not_ne (fun hu => k56 p5 p6 hu)
    let p8 := of_not_ne (fun hu => k661 hu a1)
    let p9 := of_not_ne (fun hu => k501 p7 p8 p2 hu p4)
    let p10 := fun hu => k189 p9 hu
    let p11 := of_not_ne (fun hu => k60 p4 p10 hu)
    let p12 := fun hu => k134 hu p11
    let p13 := fun hu => k181 hu a1
    let p14 := fun hu => k92 a1 hu
    let p15 := fun hu => k513 hu p12 p13 p14
    let p16 := fun hu => k198 p9 hu
    let p17 := fun hu => k192 p9 hu
    let p18 := of_not_ne (fun hu => k650 hu a1)
    let p19 := fun hu => k245 hu p18
    let p20 := fun hu => k278 a0 hu
    let p21 := fun hu => k148 p1 hu
    let p22 := of_not_ne (fun hu => k74 hu p20 p21)
    let p23 := fun hu => k265 p7 hu
    let p24 := of_not_ne (fun hu => k500 p22 hu p23 p8)
    let p25 := fun hu => k111 p24 hu
    let p26 := fun hu => k365 hu p19 p25
    let p27 := fun hu => k108 p24 hu
    let p28 := fun hu => k128 hu p7
    let p29 := of_not_ne (fun hu => k8 p27 hu p28)
    let p30 := fun hu => k121 p29 hu
    let p31 := fun hu => k367 p17 p26 p25 p30 hu
    k89 p15 p16 p31
  have k672 : c 5 = 2 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k671 hu a2
    let p1 := fun hu => k151 a0 hu
    let p2 := fun hu => k581 hu a2
    let p3 := of_not_ne (fun hu => k86 hu p2 p1)
    let p4 := fun hu => k266 hu p3
    let p5 := fun hu => k465 hu p0 p1 p4
    let p6 := fun hu => k280 hu p3
    let p7 := of_not_ne (fun hu => k65 p6 p0 hu)
    let p8 := fun hu => k262 hu p7
    let p9 := fun hu => k587 hu p8 a0 a1 a2
    let p10 := of_not_ne (fun hu => k651 p9 a0 hu a2)
    let p11 := fun hu => k170 hu p10
    let p12 := of_not_ne (fun hu => k661 hu a2)
    let p13 := fun hu => k168 hu p12
    let p14 := of_not_ne (fun hu => k19 p11 p13 hu)
    let p15 := fun hu => k101 hu p14
    let p16 := fun hu => k181 hu a2
    let p17 := of_not_ne (fun hu => k518 p5 p15 p13 p0 hu p16)
    let p18 := of_not_ne (fun hu => k592 hu p8 a0 a1 a2)
    let p19 := fun hu => k117 p18 hu
    let p20 := of_not_ne (fun hu => k82 p19 hu a1)
    let p21 := fun hu => k264 hu p20
    let p22 := fun hu => k664 a1 hu p17 p21 a2
    let p23 := fun hu => k297 hu p20
    let p24 := fun hu => k148 a0 hu
    k74 p22 p23 p24
  have k673 : c 38 ≠ 2 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k581 hu a2
    let p1 := of_not_ne (fun hu => k86 hu p0 a0)
    let p2 := fun hu => k149 hu p1
    let p3 := fun hu => k672 hu a1 a2
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k147 p4 hu
    let p6 := fun hu => k280 hu p1
    let p7 := fun hu => k671 hu a2
    let p8 := of_not_ne (fun hu => k65 p6 p7 hu)
    let p9 := fun hu => k262 hu p8
    let p10 := of_not_ne (fun hu => k604 hu p5 p6 p9 a1)
    let p11 := fun hu => k279 p8 hu
    let p12 := of_not_ne (fun hu => k661 hu a2)
    let p13 := fun hu => k217 p12 hu
    let p14 := of_not_ne (fun hu => k510 p4 hu p11 p13)
    let p15 := of_not_ne (fun hu => k611 p14 p13 hu p3)
    let p16 := of_not_ne (fun hu => k664 a1 p15 p10 hu a2)
    k57 p10 p16
  have k674 : c 23 ≠ 1 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k629 a1 hu a2)
    let p1 := of_not_ne (fun hu => k661 hu a2)
    let p2 := fun hu => k217 p1 hu
    let p3 := fun hu => k671 hu a2
    let p4 := of_not_ne (fun hu => k673 hu a1 a2)
    let p5 := fun hu => k282 hu p4
    let p6 := of_not_ne (fun hu => k65 hu p3 p5)
    let p7 := fun hu => k277 p6 hu
    let p8 := fun hu => k672 hu a1 a2
    let p9 := fun hu => k611 hu p2 p7 p8
    let p10 := fun hu => k219 hu a2
    let p11 := of_not_ne (fun hu => k579 p0 hu a1 p9 p8 p10)
    let p12 := of_not_ne (fun hu => k317 p11 hu a1 a0)
    let p13 := fun hu => k168 hu p1
    let p14 := fun hu => k287 hu p4
    let p15 := fun hu => k268 hu p4
    let p16 := fun hu => k181 hu a2
    let p17 := fun hu => k669 hu p14 p15 p9 p12 p8 p16
    let p18 := of_not_ne (fun hu => k19 hu p13 p17)
    let p19 := fun hu => k99 hu p18
    let p20 := of_not_ne (fun hu => k321 p12 hu a0 p19)
    let p21 := of_not_ne (fun hu => k323 p20 p19 p17 hu p8)
    let p22 := fun hu => k258 p21 hu
    let p23 := fun hu => k55 p21 hu
    let p24 := fun hu => k158 hu p6
    let p25 := fun hu => k331 hu p24 a0 p5
    let p26 := fun hu => k260 hu p6
    let p27 := of_not_ne (fun hu => k518 hu p25 p13 p3 p26 p16)
    let p28 := fun hu => k154 p27 hu
    let p29 := of_not_ne (fun hu => k25 p16 hu p28)
    let p30 := fun hu => k130 hu p29
    let p31 := fun hu => k626 p12 hu p22 p23 p30 p15
    k70 p31 p22 p14
  have k675 : c 1 = 2 → c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k673 hu a1 a2)
    let p1 := fun hu => k671 hu a2
    let p2 := fun hu => k98 a0 hu
    let p3 := of_not_ne (fun hu => k599 p0 hu p1 p2)
    let p4 := of_not_ne (fun hu => k674 hu a1 a2)
    let p5 := fun hu => k127 hu p4
    let p6 := fun hu => k104 a0 hu
    let p7 := of_not_ne (fun hu => k602 p3 hu p5 p6 p2 a2)
    let p8 := fun hu => k10 hu p7
    let p9 := of_not_ne (fun hu => k629 a1 hu a2)
    let p10 := fun hu => k4 hu a0
    let p11 := of_not_ne (fun hu => k661 hu a2)
    let p12 := fun hu => k168 hu p11
    let p13 := fun hu => k502 hu p6 p10 p12
    let p14 := fun hu => k672 hu a1 a2
    let p15 := fun hu => k219 hu a2
    let p16 := of_not_ne (fun hu => k579 p9 hu a1 p13 p14 p15)
    let p17 := fun hu => k6 hu p16
    let p18 := fun hu => k57 hu p4
    let p19 := fun hu => k404 hu p1 p18 a1
    k601 p8 p17 p19 p1 p5 p2 p14 a2
  have k676 : c 36 ≠ 2 → c 41 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k674 hu a0 a1)
    let p1 := fun hu => k106 hu p0
    let p2 := fun hu => k675 hu a0 a1
    let p3 := of_not_ne (fun hu => k2 hu p1 p2)
    let p4 := fun hu => k59 p0 hu
    let p5 := of_not_ne (fun hu => k661 hu a1)
    let p6 := fun hu => k217 p5 hu
    let p7 := fun hu => k671 hu a1
    let p8 := fun hu => k57 hu p0
    let p9 := fun hu => k404 hu p7 p8 a0
    let p10 := fun hu => k672 hu a0 a1
    let p11 := fun hu => k611 hu p6 p9 p10
    let p12 := fun hu => k99 p3 hu
    let p13 := fun hu => k168 hu p5
    let p14 := of_not_ne (fun hu => k19 p12 p13 hu)
    let p15 := fun hu => k172 p14 hu
    let p16 := of_not_ne (fun hu => k41 p11 hu p15)
    let p17 := fun hu => k235 p16 hu
    let p18 := of_not_ne (fun hu => k673 hu a0 a1)
    let p19 := fun hu => k287 hu p18
    let p20 := fun hu => k268 hu p18
    let p21 := fun hu => k181 hu a1
    let p22 := fun hu => k669 p14 p19 p20 p11 hu p10 p21
    k394 p3 p4 p17 p22
  have k677 : c 1 = 0 → c 5 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k99 a0 hu
    let p1 := of_not_ne (fun hu => k661 hu a2)
    let p2 := fun hu => k168 hu p1
    let p3 := of_not_ne (fun hu => k19 p0 p2 hu)
    let p4 := fun hu => k181 hu a2
    let p5 := of_not_ne (fun hu => k517 a0 hu p2 p4)
    let p6 := fun hu => k157 p5 hu
    let p7 := fun hu => k217 p1 hu
    let p8 := fun hu => k671 hu a2
    let p9 := fun hu => k160 p5 hu
    let p10 := of_not_ne (fun hu => k65 hu p8 p9)
    let p11 := fun hu => k277 p10 hu
    let p12 := fun hu => k611 hu p7 p11 a1
    let p13 := fun hu => k105 a0 hu
    let p14 := of_not_ne (fun hu => k676 hu a2)
    let p15 := fun hu => k265 hu p14
    let p16 := of_not_ne (fun hu => k56 p13 hu p15)
    let p17 := fun hu => k17 hu p5
    let p18 := fun hu => k298 hu p14
    let p19 := of_not_ne (fun hu => k636 p16 p17 p2 p9 a1 hu p18 p15)
    let p20 := of_not_ne (fun hu => k669 p3 hu p6 p12 p19 a1 p4)
    let p21 := fun hu => k102 a0 hu
    let p22 := fun hu => k108 hu p19
    let p23 := of_not_ne (fun hu => k634 hu p2 p7 p8 p13 p21 p22 p18 a2)
    k287 p20 p23
  have k678 : c 3 = 0 → c 1 ≠ 0 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k661 hu a2)
    let p1 := fun hu => k168 hu p0
    let p2 := fun hu => k217 p0 hu
    let p3 := fun hu => k671 hu a2
    let p4 := fun hu => k126 a0 hu
    let p5 := fun hu => k123 a0 hu
    let p6 := fun hu => k108 hu a0
    let p7 := of_not_ne (fun hu => k676 hu a2)
    let p8 := fun hu => k298 hu p7
    let p9 := of_not_ne (fun hu => k634 hu p1 p2 p3 p4 p5 p6 p8 a2)
    let p10 := fun hu => k265 hu p7
    let p11 := of_not_ne (fun hu => k56 p4 hu p10)
    let p12 := fun hu => k106 hu p11
    let p13 := of_not_ne (fun hu => k2 a1 p12 hu)
    let p14 := fun hu => k98 p13 hu
    let p15 := of_not_ne (fun hu => k599 p9 hu p3 p14)
    let p16 := fun hu => k10 a0 hu
    let p17 := fun hu => k9 a0 hu
    let p18 := fun hu => k104 p13 hu
    k602 p15 p16 p17 p18 p14 a2
  have k679 : c 38 = 2 → c 5 ≠ 2 → c 41 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k671 hu a2
    let p1 := fun hu => k677 hu a1 a2
    let p2 := fun hu => k282 hu a0
    let p3 := of_not_ne (fun hu => k65 hu p0 p2)
    let p4 := fun hu => k158 hu p3
    let p5 := of_not_ne (fun hu => k676 hu a2)
    let p6 := fun hu => k265 hu p5
    let p7 := fun hu => k381 hu p0 p4 p6
    let p8 := of_not_ne (fun hu => k2 p1 p7 hu)
    let p9 := fun hu => k98 p8 hu
    let p10 := of_not_ne (fun hu => k599 a0 hu p0 p9)
    let p11 := fun hu => k188 hu p10
    let p12 := fun hu => k181 hu a2
    let p13 := fun hu => k260 hu p3
    let p14 := of_not_ne (fun hu => k56 p13 hu p6)
    let p15 := of_not_ne (fun hu => k661 hu a2)
    let p16 := fun hu => k168 hu p15
    let p17 := fun hu => k678 hu p1 a2
    let p18 := fun hu => k298 hu p5
    let p19 := of_not_ne (fun hu => k636 p14 hu p16 p2 a1 p17 p18 p6)
    let p20 := fun hu => k153 p19 hu
    let p21 := of_not_ne (fun hu => k25 p12 p20 hu)
    let p22 := fun hu => k131 hu p21
    let p23 := fun hu => k92 a2 hu
    let p24 := fun hu => k513 hu p22 p12 p23
    let p25 := fun hu => k132 hu p10
    let p26 := of_not_ne (fun hu => k12 p25 hu p22)
    let p27 := fun hu => k136 p26 hu
    let p28 := of_not_ne (fun hu => k89 p24 p27 hu)
    let p29 := fun hu => k199 hu p28
    let p30 := of_not_ne (fun hu => k29 p11 hu p29)
    let p31 := fun hu => k287 hu a0
    let p32 := fun hu => k292 hu p28
    let p33 := of_not_ne (fun hu => k595 hu p32)
    let p34 := fun hu => k288 p33 hu
    let p35 := of_not_ne (fun hu => k326 p30 hu p31 p34)
    let p36 := of_not_ne (fun hu => k650 hu a2)
    let p37 := fun hu => k245 hu p36
    let p38 := fun hu => k277 p3 hu
    let p39 := fun hu => k127 hu p14
    let p40 := of_not_ne (fun hu => k601 p17 hu p38 p0 p39 p9 a1 a2)
    let p41 := fun hu => k111 p40 hu
    let p42 := fun hu => k365 hu p37 p41
    k441 p35 p42 p34
  have k680 : c 5 ≠ 2 → c 41 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k581 hu a1
    let p1 := fun hu => k679 hu a0 a1
    let p2 := of_not_ne (fun hu => k86 hu p0 p1)
    let p3 := fun hu => k149 hu p2
    let p4 := of_not_ne (fun hu => k13 p3 hu a0)
    let p5 := of_not_ne (fun hu => k676 hu a1)
    let p6 := fun hu => k298 hu p5
    let p7 := of_not_ne (fun hu => k661 hu a1)
    let p8 := fun hu => k217 p7 hu
    let p9 := of_not_ne (fun hu => k510 p4 hu p6 p8)
    let p10 := fun hu => k170 hu p9
    let p11 := fun hu => k168 hu p7
    let p12 := of_not_ne (fun hu => k19 p10 p11 hu)
    let p13 := fun hu => k677 hu a0 a1
    let p14 := fun hu => k266 hu p2
    let p15 := of_not_ne (fun hu => k502 p9 hu p13 p11)
    let p16 := fun hu => k46 hu p15
    let p17 := fun hu => k242 p15 hu
    let p18 := fun hu => k678 hu p13 a1
    let p19 := fun hu => k443 hu p16 p17 p18
    k509 p12 p13 p1 p14 p19 p18 p5 p7
  have k681 : c 41 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k680 hu a0)
    let p1 := of_not_ne (fun hu => k676 hu a0)
    let p2 := fun hu => k671 hu a0
    let p3 := fun hu => k151 p0 hu
    let p4 := fun hu => k581 hu a0
    let p5 := of_not_ne (fun hu => k86 hu p4 p3)
    let p6 := fun hu => k266 hu p5
    let p7 := fun hu => k465 hu p2 p3 p6
    let p8 := of_not_ne (fun hu => k661 hu a0)
    let p9 := fun hu => k168 hu p8
    let p10 := fun hu => k181 hu a0
    let p11 := fun hu => k517 hu p7 p9 p10
    let p12 := of_not_ne (fun hu => k665 p0 p1 hu p11 a0)
    k678 p12 p11 a0
  have k682 : c 10 ≠ 0 → c 36 = 2 → c 13 ≠ 1 → c 10 ≠ 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k265 hu a1
    let p1 := fun hu => k145 a6 hu
    let p2 := fun hu => k390 hu p1 a2 a5
    let p3 := fun hu => k394 hu p0 p2 a5
    let p4 := fun hu => k665 a6 a1 a5 p3 hu
    let p5 := of_not_ne (fun hu => k25 a0 hu a3)
    let p6 := fun hu => k182 p5 hu
    let p7 := of_not_ne (fun hu => k91 p4 p6 hu)
    let p8 := fun hu => k187 hu p7
    let p9 := of_not_ne (fun hu => k594 hu p8)
    let p10 := fun hu => k184 p9 hu
    let p11 := fun hu => k119 hu a1
    let p12 := fun hu => k151 a6 hu
    let p13 := of_not_ne (fun hu => k503 hu a4 a2 p12 p1 a1 p11 a5 p10)
    let p14 := fun hu => k192 p13 hu
    let p15 := of_not_ne (fun hu => k558 p10 p1 a1 a2 p11 hu a4 a5 p14 p12)
    let p16 := fun hu => k189 p13 hu
    let p17 := of_not_ne (fun hu => k60 a4 p16 hu)
    let p18 := fun hu => k134 hu p17
    k513 p15 p18 a0 p6
  have k683 : c 41 = 1 → False := fun a0 =>
    let p0 := fun hu => k303 a0 hu
    k521 a0 p0
  have k684 : c 41 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k681 hu
    let p1 := fun hu => k683 hu
    k91 p0 p1 a0
  have k685 : c 10 = 2 → False := fun a0 =>
    let p0 := fun hu => k183 a0 hu
    k684 p0
  have k686 : c 11 = 2 → False := fun a0 =>
    let p0 := fun hu => k187 a0 hu
    k684 p0
  have k687 : c 15 = 2 → False := fun a0 =>
    let p0 := fun hu => k221 a0 hu
    k684 p0
  have k688 : c 42 = 2 → False := fun a0 =>
    let p0 := fun hu => k304 hu a0
    k684 p0
  have k689 : c 21 = 1 → False := fun a0 =>
    let p0 := fun hu => k184 hu a0
    let p1 := of_not_ne (fun hu => k594 p0 hu)
    k686 p1
  have k690 : c 18 ≠ 1 → c 36 = 2 → c 1 ≠ 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k145 a5 hu
    let p1 := fun hu => k443 hu a0 p0 a4
    let p2 := fun hu => k685 hu
    let p3 := of_not_ne (fun hu => k682 hu a1 p1 p2 a3 a4 a5)
    let p4 := fun hu => k152 hu p3
    let p5 := fun hu => k265 hu a1
    let p6 := fun hu => k394 hu p5 a0 a4
    let p7 := of_not_ne (fun hu => k2 p6 hu a2)
    let p8 := fun hu => k97 p7 hu
    let p9 := of_not_ne (fun hu => k15 p4 p8 hu)
    let p10 := fun hu => k151 a5 hu
    let p11 := fun hu => k119 hu a1
    let p12 := fun hu => k689 hu
    let p13 := of_not_ne (fun hu => k503 hu a3 p1 p10 p0 a1 p11 a4 p12)
    let p14 := fun hu => k189 p13 hu
    let p15 := of_not_ne (fun hu => k60 a3 p14 hu)
    k157 p9 p15
  have k691 : c 36 = 2 → c 8 = 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k101 hu a1
    let p1 := of_not_ne (fun hu => k690 hu a0 p0 a2 a3 a4)
    let p2 := fun hu => k145 a4 hu
    let p3 := of_not_ne (fun hu => k390 p1 p2 hu a3)
    let p4 := of_not_ne (fun hu => k452 a4 p3 a3 hu)
    let p5 := fun hu => k46 p1 hu
    let p6 := fun hu => k22 hu a1
    let p7 := of_not_ne (fun hu => k502 p4 p5 hu p6)
    let p8 := fun hu => k105 p7 hu
    let p9 := fun hu => k265 hu a0
    let p10 := of_not_ne (fun hu => k56 p8 hu p9)
    let p11 := fun hu => k261 p10 hu
    let p12 := fun hu => k151 a4 hu
    let p13 := fun hu => k465 hu p11 p12 a2
    let p14 := of_not_ne (fun hu => k517 p7 p13 p6 hu)
    let p15 := fun hu => k129 hu p14
    let p16 := of_not_ne (fun hu => k482 p3 p8 a3 p6 a4 p12 hu a2)
    let p17 := fun hu => k189 p16 hu
    let p18 := of_not_ne (fun hu => k60 a2 p17 hu)
    let p19 := fun hu => k134 hu p18
    let p20 := of_not_ne (fun hu => k12 p15 hu p19)
    let p21 := fun hu => k96 p7 hu
    let p22 := fun hu => k192 p16 hu
    let p23 := fun hu => k14 hu a4
    let p24 := of_not_ne (fun hu => k570 p3 hu p6 p0 p21 a3 p22 p11 p23)
    let p25 := fun hu => k30 hu p16
    let p26 := of_not_ne (fun hu => k532 p24 hu p25 p22)
    let p27 := fun hu => k90 hu p26
    let p28 := fun hu => k688 hu
    k483 p20 p27 p28
  have k692 : c 18 = 1 → c 8 = 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k145 a4 hu
    let p1 := of_not_ne (fun hu => k390 a0 p0 hu a3)
    let p2 := of_not_ne (fun hu => k452 a4 p1 a3 hu)
    let p3 := fun hu => k46 a0 hu
    let p4 := fun hu => k22 hu a1
    let p5 := of_not_ne (fun hu => k502 p2 p3 hu p4)
    let p6 := fun hu => k105 p5 hu
    let p7 := fun hu => k124 hu a0
    let p8 := of_not_ne (fun hu => k8 a3 p7 hu)
    let p9 := fun hu => k128 p8 hu
    let p10 := of_not_ne (fun hu => k56 p6 hu p9)
    let p11 := fun hu => k261 p10 hu
    let p12 := fun hu => k151 a4 hu
    let p13 := fun hu => k465 hu p11 p12 a2
    let p14 := of_not_ne (fun hu => k517 p5 p13 p4 hu)
    let p15 := fun hu => k129 hu p14
    let p16 := of_not_ne (fun hu => k482 p1 p6 a3 p4 a4 p12 hu a2)
    let p17 := fun hu => k189 p16 hu
    let p18 := of_not_ne (fun hu => k60 a2 p17 hu)
    let p19 := fun hu => k134 hu p18
    let p20 := of_not_ne (fun hu => k12 p15 hu p19)
    let p21 := fun hu => k101 hu a1
    let p22 := fun hu => k96 p5 hu
    let p23 := fun hu => k192 p16 hu
    let p24 := fun hu => k14 hu a4
    let p25 := of_not_ne (fun hu => k570 p1 hu p4 p21 p22 a3 p23 p11 p24)
    let p26 := fun hu => k30 hu p16
    let p27 := of_not_ne (fun hu => k532 p25 hu p26 p23)
    let p28 := fun hu => k90 hu p27
    let p29 := fun hu => k688 hu
    k483 p20 p28 p29
  have k693 : c 12 = 1 → c 4 ≠ 0 → c 6 ≠ 0 → c 18 ≠ 1 → c 36 ≠ 2 → c 1 ≠ 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k189 a0 hu
    let p1 := of_not_ne (fun hu => k60 a6 p0 hu)
    let p2 := fun hu => k157 hu p1
    let p3 := of_not_ne (fun hu => k15 a2 hu p2)
    let p4 := fun hu => k159 p3 hu
    let p5 := of_not_ne (fun hu => k572 hu a3 a5 a2 a7 p4)
    let p6 := fun hu => k58 hu p5
    let p7 := fun hu => k404 hu p4 p6 a4
    let p8 := of_not_ne (fun hu => k74 p7 hu a8)
    let p9 := fun hu => k297 p8 hu
    let p10 := of_not_ne (fun hu => k82 hu p9 a4)
    let p11 := fun hu => k117 hu p10
    let p12 := fun hu => k59 hu p5
    let p13 := fun hu => k317 hu a7 a4 p12
    let p14 := of_not_ne (fun hu => k5 p11 p13 hu)
    let p15 := fun hu => k195 a0 hu
    let p16 := fun hu => k134 hu p1
    let p17 := of_not_ne (fun hu => k12 a1 hu p16)
    let p18 := fun hu => k688 hu
    let p19 := of_not_ne (fun hu => k483 p17 hu p18)
    let p20 := fun hu => k90 p19 hu
    let p21 := fun hu => k30 hu a0
    let p22 := fun hu => k573 hu p20 p21
    let p23 := of_not_ne (fun hu => k81 hu p15 p22)
    let p24 := fun hu => k299 p23 hu
    let p25 := of_not_ne (fun hu => k596 p24 hu)
    let p26 := fun hu => k212 hu p25
    let p27 := fun hu => k192 a0 hu
    let p28 := fun hu => k532 hu p20 p21 p27
    let p29 := of_not_ne (fun hu => k578 hu p26 a4 p12 p28 a7)
    k116 p14 p29
  have k694 : c 12 ≠ 1 → c 6 ≠ 0 → c 8 = 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k692 hu a2 a3 a4 a5
    let p1 := fun hu => k145 a5 hu
    let p2 := fun hu => k443 hu p0 p1 a4
    let p3 := fun hu => k689 hu
    let p4 := fun hu => k151 a5 hu
    let p5 := fun hu => k484 hu p2 a4 p3 p1 p4 a0 a3
    let p6 := fun hu => k688 hu
    let p7 := fun hu => k166 a2 hu
    let p8 := fun hu => k485 hu p6 p7 a0 a3
    let p9 := of_not_ne (fun hu => k15 a1 p8 hu)
    let p10 := of_not_ne (fun hu => k465 p9 hu p4 a3)
    let p11 := fun hu => k278 p10 hu
    let p12 := fun hu => k148 a5 hu
    let p13 := of_not_ne (fun hu => k74 hu p11 p12)
    let p14 := fun hu => k691 hu a2 a3 a4 a5
    let p15 := of_not_ne (fun hu => k486 p13 p5 p14 hu)
    let p16 := fun hu => k229 hu p15
    let p17 := fun hu => k496 a4 p11 p14 hu p4 a0 a3
    let p18 := fun hu => k169 a2 hu
    let p19 := of_not_ne (fun hu => k36 hu p17 p18)
    let p20 := fun hu => k213 p19 hu
    let p21 := of_not_ne (fun hu => k50 p20 p3 hu)
    let p22 := fun hu => k224 hu p21
    k38 p5 p16 p22
  have k695 : c 6 ≠ 0 → c 8 = 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k694 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k189 p0 hu
    let p2 := of_not_ne (fun hu => k60 a2 p1 hu)
    let p3 := fun hu => k157 hu p2
    let p4 := fun hu => k22 hu a1
    let p5 := fun hu => k692 hu a1 a2 a3 a4
    let p6 := fun hu => k691 hu a1 a2 a3 a4
    let p7 := fun hu => k101 hu a1
    let p8 := fun hu => k148 a4 hu
    let p9 := of_not_ne (fun hu => k693 p0 hu a0 p5 p6 p7 a2 a3 p8)
    let p10 := fun hu => k129 p9 hu
    let p11 := fun hu => k517 hu p3 p4 p10
    let p12 := of_not_ne (fun hu => k2 p11 hu p7)
    let p13 := of_not_ne (fun hu => k15 a0 hu p3)
    k97 p12 p13
  have k696 : c 16 ≠ 2 → c 16 ≠ 1 → c 20 ≠ 2 → c 35 ≠ 0 → c 13 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k689 hu
    let p1 := of_not_ne (fun hu => k606 a0 p0 a1 hu)
    let p2 := fun hu => k116 hu p1
    let p3 := of_not_ne (fun hu => k444 hu a3 a2 a4 a5 p2)
    let p4 := fun hu => k504 hu a0 p0
    k446 p3 a4 p4 a5 p2
  have k697 : c 33 = 0 → c 20 ≠ 2 → c 35 ≠ 0 → c 13 ≠ 1 → c 36 ≠ 2 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k689 hu
    let p1 := fun hu => k296 a0 hu
    let p2 := of_not_ne (fun hu => k82 p1 hu a4)
    let p3 := fun hu => k232 hu p2
    let p4 := of_not_ne (fun hu => k696 hu p3 a1 a2 a3 a5)
    let p5 := fun hu => k224 p4 hu
    let p6 := of_not_ne (fun hu => k50 hu p0 p5)
    let p7 := fun hu => k213 hu p6
    let p8 := fun hu => k40 hu p4
    let p9 := of_not_ne (fun hu => k486 a0 p8 a4 hu)
    let p10 := fun hu => k217 hu p9
    let p11 := fun hu => k687 hu
    k36 p7 p10 p11
  have k698 : c 33 = 1 → c 10 ≠ 0 → c 6 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 2 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k278 hu a0
    let p1 := of_not_ne (fun hu => k518 a2 a4 a5 p0 hu a1)
    let p2 := fun hu => k297 a0 hu
    let p3 := of_not_ne (fun hu => k82 hu p2 a3)
    k263 p1 p3
  have k699 : c 21 = 0 → c 33 = 0 → c 36 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k213 hu a0
    let p1 := fun hu => k687 hu
    let p2 := of_not_ne (fun hu => k36 p0 hu p1)
    let p3 := fun hu => k222 hu a0
    let p4 := of_not_ne (fun hu => k486 a1 p3 a2 hu)
    k217 p2 p4
  have k700 : c 8 = 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k692 hu a0 a1 a2 a3
    let p1 := fun hu => k145 a3 hu
    let p2 := fun hu => k443 hu p0 p1 a2
    let p3 := of_not_ne (fun hu => k695 hu a0 a1 a2 a3)
    let p4 := fun hu => k152 p3 hu
    let p5 := fun hu => k16 p3 hu
    let p6 := fun hu => k691 hu a0 a1 a2 a3
    let p7 := fun hu => k101 hu a0
    let p8 := fun hu => k22 hu a0
    let p9 := fun hu => k698 hu p4 p5 p6 p7 p8
    let p10 := fun hu => k148 a3 hu
    let p11 := of_not_ne (fun hu => k74 hu p9 p10)
    let p12 := fun hu => k699 hu p11 p6
    let p13 := fun hu => k689 hu
    let p14 := of_not_ne (fun hu => k50 p12 p13 hu)
    let p15 := fun hu => k224 hu p14
    let p16 := fun hu => k504 hu p15 p13
    let p17 := fun hu => k296 p11 hu
    let p18 := of_not_ne (fun hu => k82 p17 hu p6)
    let p19 := fun hu => k232 hu p18
    let p20 := of_not_ne (fun hu => k606 p15 p13 p19 hu)
    let p21 := fun hu => k116 hu p20
    let p22 := fun hu => k446 hu p2 p16 a2 p21
    let p23 := fun hu => k151 a3 hu
    let p24 := of_not_ne (fun hu => k480 p2 p22 p21 a2 p1 p23 hu a1)
    let p25 := fun hu => k198 p24 hu
    let p26 := fun hu => k192 p24 hu
    let p27 := fun hu => k512 hu p2 a2 p21
    let p28 := fun hu => k367 p26 p22 p27 p2 hu
    let p29 := of_not_ne (fun hu => k89 hu p25 p28)
    let p30 := fun hu => k189 p24 hu
    let p31 := of_not_ne (fun hu => k60 a1 p30 hu)
    let p32 := fun hu => k134 hu p31
    let p33 := fun hu => k683 hu
    k513 p29 p32 p4 p33
  have k701 : c 10 ≠ 0 → c 33 = 0 → c 36 ≠ 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k296 a1 hu
    let p1 := of_not_ne (fun hu => k82 p0 hu a2)
    let p2 := fun hu => k232 hu p1
    let p3 := fun hu => k699 hu a1 a2
    let p4 := fun hu => k689 hu
    let p5 := of_not_ne (fun hu => k50 p3 p4 hu)
    let p6 := fun hu => k224 hu p5
    let p7 := of_not_ne (fun hu => k38 hu p2 p6)
    let p8 := fun hu => k685 hu
    let p9 := of_not_ne (fun hu => k25 a0 hu p8)
    let p10 := fun hu => k165 hu p9
    let p11 := fun hu => k700 hu a3 a4 a5
    let p12 := of_not_ne (fun hu => k19 hu p10 p11)
    let p13 := fun hu => k170 p12 hu
    let p14 := fun hu => k452 a5 hu a4 p13
    let p15 := fun hu => k145 a5 hu
    let p16 := fun hu => k151 a5 hu
    let p17 := of_not_ne (fun hu => k484 p7 p14 a4 p4 p15 p16 hu a3)
    let p18 := fun hu => k198 p17 hu
    let p19 := fun hu => k192 p17 hu
    let p20 := of_not_ne (fun hu => k606 p6 p4 p2 hu)
    let p21 := fun hu => k245 hu p20
    let p22 := fun hu => k116 hu p20
    let p23 := fun hu => k512 hu p14 a4 p22
    let p24 := fun hu => k365 hu p21 p23
    let p25 := fun hu => k367 p19 p24 p23 p14 hu
    let p26 := of_not_ne (fun hu => k89 hu p18 p25)
    let p27 := fun hu => k189 p17 hu
    let p28 := of_not_ne (fun hu => k60 a3 p27 hu)
    let p29 := fun hu => k134 hu p28
    let p30 := fun hu => k683 hu
    k513 p26 p29 a0 p30
  have k702 : c 13 ≠ 1 → c 33 = 0 → c 36 ≠ 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k700 hu a3 a4 a5
    let p1 := fun hu => k142 a5 hu
    let p2 := fun hu => k293 a1 hu
    let p3 := of_not_ne (fun hu => k701 hu a1 a2 a3 a4 a5)
    let p4 := fun hu => k164 hu p3
    let p5 := of_not_ne (fun hu => k19 p4 hu p0)
    let p6 := fun hu => k168 p5 hu
    let p7 := of_not_ne (fun hu => k391 hu p0 p1 p2 p6)
    let p8 := fun hu => k234 p7 hu
    let p9 := fun hu => k145 a5 hu
    let p10 := fun hu => k390 hu p9 a0 a4
    let p11 := fun hu => k699 hu a1 a2
    let p12 := fun hu => k689 hu
    let p13 := of_not_ne (fun hu => k50 p11 p12 hu)
    let p14 := fun hu => k224 hu p13
    let p15 := fun hu => k504 hu p14 p12
    let p16 := fun hu => k296 a1 hu
    let p17 := of_not_ne (fun hu => k82 p16 hu a2)
    let p18 := fun hu => k232 hu p17
    let p19 := of_not_ne (fun hu => k606 p14 p12 p18 hu)
    let p20 := fun hu => k116 hu p19
    let p21 := fun hu => k446 hu a0 p15 a4 p20
    let p22 := fun hu => k151 a5 hu
    let p23 := of_not_ne (fun hu => k480 a0 p21 p20 a4 p9 p22 hu a3)
    let p24 := fun hu => k129 hu p3
    let p25 := fun hu => k152 hu p3
    let p26 := fun hu => k76 a1 hu
    let p27 := of_not_ne (fun hu => k693 p23 p24 p25 p10 a2 hu a3 a4 p26)
    let p28 := fun hu => k104 p27 hu
    k44 p8 p10 p28
  have k703 : c 33 = 0 → c 36 ≠ 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k701 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k129 hu p0
    let p2 := fun hu => k152 hu p0
    let p3 := fun hu => k75 a0 hu
    let p4 := fun hu => k277 hu a0
    let p5 := of_not_ne (fun hu => k702 hu a0 a1 a2 a3 a4)
    let p6 := fun hu => k121 hu p5
    let p7 := of_not_ne (fun hu => k8 a3 p6 hu)
    let p8 := fun hu => k128 p7 hu
    let p9 := of_not_ne (fun hu => k604 hu p3 p4 p8 a1)
    let p10 := fun hu => k105 hu p9
    let p11 := fun hu => k164 hu p0
    let p12 := fun hu => k700 hu a2 a3 a4
    let p13 := of_not_ne (fun hu => k19 p11 hu p12)
    let p14 := fun hu => k100 hu p13
    let p15 := of_not_ne (fun hu => k2 p10 p14 hu)
    let p16 := fun hu => k98 p15 hu
    let p17 := of_not_ne (fun hu => k15 p2 hu p16)
    let p18 := fun hu => k156 p17 hu
    let p19 := of_not_ne (fun hu => k60 a2 p18 hu)
    let p20 := fun hu => k134 hu p19
    let p21 := of_not_ne (fun hu => k12 p1 hu p20)
    let p22 := fun hu => k688 hu
    let p23 := of_not_ne (fun hu => k483 p21 hu p22)
    let p24 := fun hu => k201 p5 hu
    let p25 := fun hu => k145 a4 hu
    let p26 := fun hu => k33 hu p5
    let p27 := fun hu => k685 hu
    let p28 := of_not_ne (fun hu => k485 p17 p22 p27 hu a2)
    let p29 := fun hu => k192 p28 hu
    let p30 := fun hu => k537 hu p25 p26 p29
    let p31 := of_not_ne (fun hu => k48 hu p24 p30)
    let p32 := fun hu => k30 hu p28
    let p33 := of_not_ne (fun hu => k532 p31 hu p32 p29)
    k90 p23 p33
  have k704 : c 13 = 1 → c 20 ≠ 0 → c 31 ≠ 1 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k201 a0 hu
    let p1 := fun hu => k33 hu a0
    let p2 := fun hu => k537 hu a3 p1 a2
    k48 a1 p0 p2
  have k705 : c 6 ≠ 0 → c 36 ≠ 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k703 hu a1 a2 a3 a4
    let p1 := fun hu => k148 a4 hu
    let p2 := of_not_ne (fun hu => k74 p0 hu p1)
    let p3 := fun hu => k278 hu p2
    let p4 := fun hu => k151 a4 hu
    let p5 := fun hu => k465 hu p3 p4 a2
    let p6 := of_not_ne (fun hu => k15 a0 hu p5)
    let p7 := fun hu => k688 hu
    let p8 := fun hu => k685 hu
    let p9 := of_not_ne (fun hu => k485 p6 p7 p8 hu a2)
    let p10 := fun hu => k153 p6 hu
    let p11 := of_not_ne (fun hu => k25 hu p10 p8)
    let p12 := fun hu => k129 hu p11
    let p13 := fun hu => k145 a4 hu
    let p14 := fun hu => k156 p6 hu
    let p15 := of_not_ne (fun hu => k60 a2 p14 hu)
    let p16 := fun hu => k134 hu p15
    let p17 := of_not_ne (fun hu => k12 p12 hu p16)
    let p18 := of_not_ne (fun hu => k483 p17 hu p7)
    let p19 := fun hu => k90 p18 hu
    let p20 := fun hu => k30 hu p9
    let p21 := fun hu => k192 p9 hu
    let p22 := fun hu => k532 hu p19 p20 p21
    let p23 := fun hu => k704 hu p22 p21 p13
    let p24 := fun hu => k390 hu p13 p23 a3
    let p25 := of_not_ne (fun hu => k693 p9 p12 a0 p24 a1 hu a2 a3 p1)
    let p26 := fun hu => k164 hu p11
    let p27 := fun hu => k700 hu a2 a3 a4
    let p28 := of_not_ne (fun hu => k19 p26 hu p27)
    let p29 := fun hu => k171 p28 hu
    let p30 := fun hu => k142 a4 hu
    let p31 := of_not_ne (fun hu => k41 hu p29 p30)
    let p32 := fun hu => k234 p31 hu
    let p33 := of_not_ne (fun hu => k44 p32 p24 hu)
    k104 p25 p33
  have k706 : c 36 ≠ 2 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k703 hu a0 a1 a2 a3
    let p1 := fun hu => k148 a3 hu
    let p2 := of_not_ne (fun hu => k74 p0 hu p1)
    let p3 := fun hu => k278 hu p2
    let p4 := fun hu => k297 p2 hu
    let p5 := of_not_ne (fun hu => k82 hu p4 a0)
    let p6 := fun hu => k263 hu p5
    let p7 := of_not_ne (fun hu => k705 hu a0 a1 a2 a3)
    let p8 := fun hu => k152 p7 hu
    let p9 := fun hu => k685 hu
    let p10 := of_not_ne (fun hu => k25 p8 hu p9)
    let p11 := fun hu => k165 hu p10
    let p12 := fun hu => k700 hu a1 a2 a3
    let p13 := of_not_ne (fun hu => k19 hu p11 p12)
    let p14 := fun hu => k167 p13 hu
    let p15 := fun hu => k687 hu
    let p16 := of_not_ne (fun hu => k36 p14 hu p15)
    let p17 := fun hu => k145 a3 hu
    let p18 := fun hu => k170 p13 hu
    let p19 := fun hu => k452 a3 hu a2 p18
    let p20 := fun hu => k151 a3 hu
    let p21 := of_not_ne (fun hu => k489 p3 p6 a0 p16 p17 p19 a2 p20 hu a1)
    let p22 := fun hu => k198 p21 hu
    let p23 := fun hu => k16 p7 hu
    let p24 := of_not_ne (fun hu => k518 p23 hu p11 p3 p6 p8)
    let p25 := fun hu => k104 p24 hu
    let p26 := fun hu => k117 hu p5
    let p27 := fun hu => k96 hu p7
    let p28 := fun hu => k369 hu p23 p27 p3
    let p29 := of_not_ne (fun hu => k56 p6 hu p28)
    let p30 := fun hu => k127 hu p29
    let p31 := of_not_ne (fun hu => k8 a2 p30 hu)
    let p32 := fun hu => k110 hu p31
    let p33 := of_not_ne (fun hu => k5 p26 hu p32)
    let p34 := fun hu => k354 a3 p25 p33 p18 hu
    let p35 := of_not_ne (fun hu => k89 hu p22 p34)
    let p36 := fun hu => k189 p21 hu
    let p37 := of_not_ne (fun hu => k60 a1 p36 hu)
    let p38 := fun hu => k134 hu p37
    let p39 := fun hu => k683 hu
    k513 p35 p38 p8 p39
  have k707 : c 13 ≠ 1 → c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k145 a3 hu
    let p1 := fun hu => k390 hu p0 a0 a2
    let p2 := of_not_ne (fun hu => k706 hu a1 a2 a3)
    let p3 := of_not_ne (fun hu => k690 p1 p2 hu a1 a2 a3)
    let p4 := fun hu => k104 p3 hu
    let p5 := of_not_ne (fun hu => k44 hu p1 p4)
    let p6 := fun hu => k234 hu p5
    let p7 := fun hu => k700 hu a1 a2 a3
    let p8 := fun hu => k142 a3 hu
    let p9 := fun hu => k685 hu
    let p10 := of_not_ne (fun hu => k682 hu p2 a0 p9 a1 a2 a3)
    let p11 := fun hu => k164 hu p10
    let p12 := of_not_ne (fun hu => k19 p11 hu p7)
    let p13 := fun hu => k168 p12 hu
    let p14 := of_not_ne (fun hu => k391 p6 p7 p8 hu p13)
    k403 p14 p8 p11 p13
  have k708 : c 6 = 1 → c 4 ≠ 0 → c 13 = 1 → c 24 ≠ 0 → c 22 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k688 hu
    let p1 := fun hu => k685 hu
    let p2 := of_not_ne (fun hu => k485 a0 p0 p1 hu a3)
    let p3 := fun hu => k192 p2 hu
    let p4 := of_not_ne (fun hu => k704 a2 hu p3 a4)
    let p5 := fun hu => k156 a0 hu
    let p6 := of_not_ne (fun hu => k60 a3 p5 hu)
    let p7 := fun hu => k134 hu p6
    let p8 := of_not_ne (fun hu => k12 a1 hu p7)
    let p9 := of_not_ne (fun hu => k483 p8 hu p0)
    let p10 := fun hu => k90 p9 hu
    let p11 := fun hu => k30 hu p2
    k532 p4 p10 p11 p3
  have k709 : c 24 ≠ 0 → c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k707 hu a0 a1 a2)
    let p1 := fun hu => k145 a2 hu
    let p2 := of_not_ne (fun hu => k443 p0 hu p1 a1)
    let p3 := fun hu => k103 hu p2
    let p4 := of_not_ne (fun hu => k452 a2 p0 a1 hu)
    let p5 := fun hu => k170 hu p4
    let p6 := fun hu => k700 hu a0 a1 a2
    let p7 := of_not_ne (fun hu => k19 p5 hu p6)
    let p8 := fun hu => k165 p7 hu
    let p9 := fun hu => k685 hu
    let p10 := of_not_ne (fun hu => k25 hu p8 p9)
    let p11 := fun hu => k152 hu p10
    let p12 := fun hu => k129 hu p10
    let p13 := fun hu => k708 hu p12 p0 a0 p1
    let p14 := of_not_ne (fun hu => k15 p11 p13 hu)
    let p15 := fun hu => k98 hu p14
    let p16 := of_not_ne (fun hu => k2 hu p3 p15)
    let p17 := fun hu => k105 p16 hu
    let p18 := fun hu => k151 a2 hu
    let p19 := of_not_ne (fun hu => k465 p14 hu p18 a0)
    let p20 := fun hu => k261 hu p19
    let p21 := of_not_ne (fun hu => k706 hu a0 a1 a2)
    let p22 := fun hu => k265 hu p21
    k56 p17 p20 p22
  have k710 : c 40 = 2 → c 4 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k137 hu a0
    let p1 := of_not_ne (fun hu => k12 a1 hu p0)
    let p2 := fun hu => k90 hu a0
    let p3 := fun hu => k688 hu
    k483 p1 p2 p3
  have k711 : c 6 = 2 → c 18 ≠ 1 → c 20 ≠ 0 → c 35 ≠ 2 → c 28 ≠ 1 → c 6 ≠ 0 → c 3 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k98 hu a0
    let p1 := of_not_ne (fun hu => k572 hu a1 p0 a5 a6 a4)
    let p2 := fun hu => k59 hu p1
    let p3 := fun hu => k265 p1 hu
    let p4 := fun hu => k160 a0 hu
    let p5 := of_not_ne (fun hu => k65 hu a4 p4)
    let p6 := fun hu => k277 p5 hu
    let p7 := of_not_ne (fun hu => k74 p6 hu a7)
    let p8 := fun hu => k297 p7 hu
    let p9 := of_not_ne (fun hu => k82 hu p8 p3)
    let p10 := fun hu => k117 hu p9
    let p11 := fun hu => k317 hu a6 p3 p2
    let p12 := of_not_ne (fun hu => k5 p10 p11 hu)
    let p13 := fun hu => k116 p12 hu
    let p14 := fun hu => k396 hu a6 p2 p3 p13
    let p15 := of_not_ne (fun hu => k48 a2 hu p14)
    let p16 := fun hu => k253 p15 hu
    let p17 := of_not_ne (fun hu => k81 hu p16 a3)
    let p18 := of_not_ne (fun hu => k578 p13 hu p3 p2 a2 a6)
    let p19 := fun hu => k212 p18 hu
    let p20 := of_not_ne (fun hu => k596 hu p19)
    k299 p17 p20
  have k712 : c 23 = 2 → c 36 ≠ 2 → c 20 ≠ 0 → c 35 ≠ 2 → c 28 ≠ 1 → c 3 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k59 hu a0
    let p1 := fun hu => k58 hu a0
    let p2 := fun hu => k404 hu a4 p1 a1
    let p3 := of_not_ne (fun hu => k74 p2 hu a6)
    let p4 := fun hu => k297 p3 hu
    let p5 := of_not_ne (fun hu => k82 hu p4 a1)
    let p6 := fun hu => k117 hu p5
    let p7 := fun hu => k317 hu a5 a1 p0
    let p8 := of_not_ne (fun hu => k5 p6 p7 hu)
    let p9 := fun hu => k116 p8 hu
    let p10 := fun hu => k396 hu a5 p0 a1 p9
    let p11 := of_not_ne (fun hu => k48 a2 hu p10)
    let p12 := fun hu => k253 p11 hu
    let p13 := of_not_ne (fun hu => k81 hu p12 a3)
    let p14 := of_not_ne (fun hu => k578 p9 hu a1 p0 a2 a5)
    let p15 := fun hu => k212 p14 hu
    let p16 := of_not_ne (fun hu => k596 hu p15)
    k299 p13 p16
  have k713 : c 1 = 2 → c 8 ≠ 0 → c 18 ≠ 1 → c 17 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k104 a0 hu
    let p1 := of_not_ne (fun hu => k44 hu a2 p0)
    let p2 := fun hu => k234 hu p1
    let p3 := fun hu => k101 a0 hu
    let p4 := of_not_ne (fun hu => k19 a1 hu p3)
    let p5 := fun hu => k168 p4 hu
    let p6 := of_not_ne (fun hu => k391 p2 p3 a3 hu p5)
    k403 p6 a3 a1 p5
  have k714 : c 23 = 2 → c 20 ≠ 0 → c 35 ≠ 2 → c 28 ≠ 1 → c 3 ≠ 0 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k265 a0 hu
    k712 a0 p0 a1 a2 a3 a4 a5
  have k715 : c 3 ≠ 0 → c 5 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k709 hu a0 a1)
    let p1 := fun hu => k132 hu p0
    let p2 := fun hu => k710 hu p1
    let p3 := fun hu => k188 hu p0
    let p4 := fun hu => k266 p0 hu
    let p5 := fun hu => k151 a1 hu
    let p6 := of_not_ne (fun hu => k86 p4 hu p5)
    let p7 := fun hu => k286 hu p6
    let p8 := fun hu => k532 hu p2 p3 p7
    let p9 := fun hu => k573 hu p2 p3
    let p10 := fun hu => k281 hu p6
    let p11 := fun hu => k148 a1 hu
    let p12 := fun hu => k714 hu p8 p9 p10 a0 p11
    let p13 := fun hu => k145 a1 hu
    let p14 := fun hu => k704 hu p8 p7 p13
    let p15 := fun hu => k390 hu p13 p14 a0
    let p16 := fun hu => k155 hu p0
    let p17 := of_not_ne (fun hu => k572 p12 p15 hu p16 a0 p10)
    let p18 := fun hu => k142 a1 hu
    let p19 := of_not_ne (fun hu => k713 p17 hu p15 p18)
    let p20 := fun hu => k164 p19 hu
    let p21 := fun hu => k711 hu p15 p8 p9 p10 p16 a0 p11
    let p22 := of_not_ne (fun hu => k15 p16 hu p21)
    let p23 := fun hu => k153 p22 hu
    let p24 := fun hu => k685 hu
    k25 p20 p23 p24
  have k716 : c 12 ≠ 0 → c 12 ≠ 2 → c 20 ≠ 2 → c 31 ≠ 1 → c 40 ≠ 2 → c 3 = 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k532 hu a4 a0 a3
    let p1 := of_not_ne (fun hu => k48 p0 hu a2)
    let p2 := of_not_ne (fun hu => k536 p1 hu a5)
    let p3 := of_not_ne (fun hu => k29 a0 hu a1)
    let p4 := fun hu => k195 p3 hu
    let p5 := fun hu => k573 hu a4 a0
    let p6 := of_not_ne (fun hu => k81 hu p4 p5)
    let p7 := fun hu => k299 p6 hu
    let p8 := of_not_ne (fun hu => k596 p7 hu)
    k212 p2 p8
  have k717 : c 12 = 0 → c 6 = 1 → False := fun a0 a1 =>
    let p0 := fun hu => k688 hu
    let p1 := fun hu => k685 hu
    let p2 := fun hu => k30 a0 hu
    let p3 := fun hu => k188 a0 hu
    k485 a1 p0 p1 p2 p3
  have k718 : c 31 ≠ 1 → c 12 ≠ 0 → c 40 ≠ 2 → c 31 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k70 a3 a0 hu)
    let p1 := fun hu => k193 hu p0
    let p2 := fun hu => k251 hu p0
    let p3 := of_not_ne (fun hu => k715 hu a4)
    k716 a1 p1 p2 a0 a2 p3
  have k719 : c 28 = 1 → c 5 = 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k715 hu a1)
    let p1 := fun hu => k108 hu p0
    let p2 := fun hu => k278 a0 hu
    let p3 := fun hu => k148 a1 hu
    let p4 := of_not_ne (fun hu => k74 hu p2 p3)
    let p5 := fun hu => k296 p4 hu
    let p6 := fun hu => k126 p0 hu
    let p7 := fun hu => k261 hu a0
    let p8 := of_not_ne (fun hu => k56 p6 p7 hu)
    let p9 := fun hu => k265 p8 hu
    let p10 := of_not_ne (fun hu => k82 p5 hu p9)
    let p11 := fun hu => k118 hu p10
    let p12 := of_not_ne (fun hu => k5 p1 p11 hu)
    let p13 := fun hu => k699 hu p4 p9
    let p14 := fun hu => k689 hu
    let p15 := of_not_ne (fun hu => k50 p13 p14 hu)
    let p16 := fun hu => k224 hu p15
    let p17 := fun hu => k232 hu p10
    let p18 := of_not_ne (fun hu => k606 p16 p14 p17 hu)
    k116 p12 p18
  have k720 : c 24 ≠ 0 → c 40 ≠ 2 → c 6 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k719 hu a3
    let p1 := fun hu => k151 a3 hu
    let p2 := fun hu => k465 hu p0 p1 a0
    let p3 := of_not_ne (fun hu => k15 a2 hu p2)
    let p4 := fun hu => k717 hu p3
    let p5 := fun hu => k688 hu
    let p6 := fun hu => k685 hu
    let p7 := of_not_ne (fun hu => k485 p3 p5 p6 hu a0)
    let p8 := fun hu => k31 p7 hu
    let p9 := fun hu => k145 a3 hu
    let p10 := of_not_ne (fun hu => k715 hu a3)
    let p11 := fun hu => k120 p10 hu
    let p12 := fun hu => k192 p7 hu
    let p13 := fun hu => k537 hu p9 p11 p12
    k716 p4 p8 p13 p12 a1 p10
  have k721 : c 40 ≠ 2 → c 6 ≠ 0 → c 5 = 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k720 hu a0 a1 a2)
    let p1 := fun hu => k266 p0 hu
    let p2 := fun hu => k151 a2 hu
    let p3 := of_not_ne (fun hu => k86 p1 hu p2)
    let p4 := fun hu => k286 hu p3
    let p5 := fun hu => k188 hu p0
    let p6 := of_not_ne (fun hu => k718 p4 p5 a0 hu a2)
    let p7 := fun hu => k145 a2 hu
    let p8 := of_not_ne (fun hu => k715 hu a2)
    let p9 := fun hu => k120 p8 hu
    let p10 := fun hu => k537 hu p7 p9 p4
    let p11 := of_not_ne (fun hu => k716 p5 hu p10 p4 a0 p8)
    let p12 := fun hu => k31 hu p11
    let p13 := of_not_ne (fun hu => k430 p6 hu p10 p12)
    let p14 := fun hu => k299 p13 hu
    let p15 := fun hu => k532 hu a0 p5 p4
    let p16 := of_not_ne (fun hu => k48 p15 hu p10)
    let p17 := of_not_ne (fun hu => k536 p16 hu p8)
    let p18 := fun hu => k212 p17 hu
    k596 p14 p18
  have k722 : c 6 ≠ 0 → c 5 = 2 → False := fun a0 a1 =>
    let p0 := fun hu => k719 hu a1
    let p1 := fun hu => k151 a1 hu
    let p2 := of_not_ne (fun hu => k721 hu a0 a1)
    let p3 := of_not_ne (fun hu => k710 p2 hu)
    let p4 := fun hu => k132 p3 hu
    let p5 := fun hu => k465 hu p0 p1 p4
    let p6 := of_not_ne (fun hu => k15 a0 hu p5)
    let p7 := fun hu => k129 p3 hu
    let p8 := fun hu => k685 hu
    let p9 := of_not_ne (fun hu => k25 p7 hu p8)
    k153 p6 p9
  have k723 : c 5 = 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k722 hu a0)
    let p1 := fun hu => k16 p0 hu
    let p2 := fun hu => k152 p0 hu
    let p3 := fun hu => k685 hu
    let p4 := of_not_ne (fun hu => k25 p2 hu p3)
    let p5 := fun hu => k165 hu p4
    let p6 := fun hu => k719 hu a0
    let p7 := of_not_ne (fun hu => k715 hu a0)
    let p8 := fun hu => k126 p7 hu
    let p9 := of_not_ne (fun hu => k518 p1 hu p5 p6 p8 p2)
    let p10 := fun hu => k101 p9 hu
    let p11 := fun hu => k142 a0 hu
    let p12 := fun hu => k148 a0 hu
    let p13 := fun hu => k123 p7 hu
    let p14 := fun hu => k108 hu p7
    let p15 := of_not_ne (fun hu => k535 p9 p12 p11 p8 p13 p14 p6 hu)
    let p16 := fun hu => k216 p15 hu
    let p17 := fun hu => k37 p15 hu
    let p18 := of_not_ne (fun hu => k391 hu p10 p11 p16 p17)
    let p19 := fun hu => k104 p9 hu
    let p20 := fun hu => k96 hu p0
    k502 p18 p19 p20 p5
  have k724 : c 23 ≠ 0 → c 28 ≠ 1 → c 6 = 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k16 a2 hu
    let p1 := fun hu => k152 a2 hu
    let p2 := fun hu => k685 hu
    let p3 := of_not_ne (fun hu => k25 p1 hu p2)
    let p4 := fun hu => k165 hu p3
    let p5 := of_not_ne (fun hu => k518 p0 hu p4 a1 a0 p1)
    let p6 := fun hu => k104 p5 hu
    let p7 := fun hu => k158 a2 hu
    let p8 := of_not_ne (fun hu => k65 p7 a1 hu)
    let p9 := fun hu => k723 hu
    let p10 := fun hu => k96 hu a2
    let p11 := fun hu => k502 hu p6 p10 p4
    let p12 := fun hu => k101 p5 hu
    let p13 := of_not_ne (fun hu => k19 hu p4 p12)
    let p14 := fun hu => k167 p13 hu
    let p15 := fun hu => k687 hu
    let p16 := of_not_ne (fun hu => k36 p14 hu p15)
    let p17 := fun hu => k217 p16 hu
    let p18 := of_not_ne (fun hu => k658 p8 p9 p11 p17 hu)
    let p19 := fun hu => k362 p6 p18 p9 hu a3
    let p20 := fun hu => k279 p8 hu
    let p21 := fun hu => k510 hu p11 p20 p17
    let p22 := of_not_ne (fun hu => k13 hu p21 p9)
    let p23 := fun hu => k146 p22 hu
    let p24 := fun hu => k357 p19 p9 hu p23 a4 a3
    let p25 := fun hu => k369 hu p0 p10 a1
    let p26 := of_not_ne (fun hu => k56 a0 hu p25)
    let p27 := fun hu => k127 hu p26
    let p28 := of_not_ne (fun hu => k8 p19 p27 hu)
    let p29 := fun hu => k110 hu p28
    let p30 := of_not_ne (fun hu => k5 hu p24 p29)
    let p31 := fun hu => k264 p26 hu
    let p32 := fun hu => k90 hu a3
    let p33 := fun hu => k143 p22 hu
    let p34 := fun hu => k155 a2 hu
    let p35 := fun hu => k515 hu p32 p18 p33 p9 p34
    let p36 := fun hu => k286 hu p18
    let p37 := fun hu => k560 hu p35 p11 p29 p12 p32 p34 p19 p36 p21 a4
    let p38 := of_not_ne (fun hu => k82 hu p31 p37)
    k117 p30 p38
  have k725 : c 1 = 2 → c 23 = 0 → c 28 = 2 → c 1 ≠ 0 → c 40 = 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k710 a4 hu)
    let p1 := fun hu => k129 p0 hu
    let p2 := fun hu => k685 hu
    let p3 := of_not_ne (fun hu => k25 p1 hu p2)
    let p4 := fun hu => k165 hu p3
    let p5 := fun hu => k101 a0 hu
    let p6 := of_not_ne (fun hu => k19 hu p4 p5)
    let p7 := fun hu => k167 p6 hu
    let p8 := fun hu => k687 hu
    let p9 := of_not_ne (fun hu => k36 p7 hu p8)
    let p10 := fun hu => k126 hu a1
    let p11 := fun hu => k715 p10 hu
    let p12 := fun hu => k104 a0 hu
    let p13 := fun hu => k502 hu p12 a3 p4
    let p14 := fun hu => k90 hu a4
    let p15 := fun hu => k132 p0 hu
    let p16 := fun hu => k548 p11 a1 p14 p15 p10 hu p7
    let p17 := of_not_ne (fun hu => k658 a2 p11 p13 hu p16)
    k217 p9 p17
  have k726 : c 17 ≠ 0 → c 17 ≠ 1 → c 38 ≠ 1 → c 28 = 2 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k41 a0 a1 hu)
    let p1 := fun hu => k172 hu p0
    let p2 := of_not_ne (fun hu => k19 hu a4 p1)
    let p3 := fun hu => k167 p2 hu
    let p4 := fun hu => k142 hu p0
    let p5 := of_not_ne (fun hu => k658 a3 p4 a0 hu a2)
    let p6 := fun hu => k217 hu p5
    let p7 := fun hu => k687 hu
    k36 p3 p6 p7
  have k727 : c 38 ≠ 1 → c 28 ≠ 1 → c 6 = 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k86 hu a0 a4)
    let p1 := fun hu => k149 hu p0
    let p2 := fun hu => k723 hu
    let p3 := of_not_ne (fun hu => k13 p1 hu p2)
    let p4 := fun hu => k141 p3 hu
    let p5 := fun hu => k158 a2 hu
    let p6 := of_not_ne (fun hu => k65 p5 a1 hu)
    let p7 := fun hu => k152 a2 hu
    let p8 := fun hu => k685 hu
    let p9 := of_not_ne (fun hu => k25 p7 hu p8)
    let p10 := fun hu => k165 hu p9
    let p11 := of_not_ne (fun hu => k726 hu p4 a0 p6 p10)
    let p12 := fun hu => k96 hu a2
    let p13 := of_not_ne (fun hu => k502 p11 hu p12 p10)
    let p14 := fun hu => k16 a2 hu
    let p15 := of_not_ne (fun hu => k724 hu a1 a2 a3 a4)
    let p16 := fun hu => k725 hu p15 p6 p12 a3
    let p17 := of_not_ne (fun hu => k2 p12 hu p16)
    let p18 := fun hu => k103 p17 hu
    let p19 := of_not_ne (fun hu => k333 p11 p18 hu p2)
    let p20 := fun hu => k54 p19 hu
    let p21 := fun hu => k126 hu p15
    let p22 := fun hu => k125 hu p13
    let p23 := of_not_ne (fun hu => k8 p21 hu p22)
    let p24 := fun hu => k109 hu p23
    let p25 := fun hu => k147 p3 hu
    let p26 := fun hu => k279 p6 hu
    let p27 := of_not_ne (fun hu => k74 hu p25 p26)
    let p28 := fun hu => k203 hu p19
    let p29 := fun hu => k443 hu p18 p20 p21
    let p30 := of_not_ne (fun hu => k32 p28 p29 hu)
    let p31 := fun hu => k202 p30 hu
    let p32 := fun hu => k292 hu a3
    let p33 := of_not_ne (fun hu => k595 hu p32)
    let p34 := fun hu => k288 p33 hu
    let p35 := of_not_ne (fun hu => k697 p27 p31 p34 p29 hu p21)
    let p36 := fun hu => k84 hu p35
    let p37 := of_not_ne (fun hu => k368 p13 p14 p12 a1 p20 p21 p24 p36 hu a3)
    let p38 := fun hu => k233 hu p35
    let p39 := fun hu => k689 hu
    k504 p37 p38 p39
  have k728 : c 28 ≠ 1 → c 6 = 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k723 hu
    let p1 := fun hu => k90 hu a2
    let p2 := fun hu => k155 a1 hu
    let p3 := of_not_ne (fun hu => k727 hu a0 a1 a2 a3)
    let p4 := fun hu => k555 p0 hu p1 p2 p3
    let p5 := of_not_ne (fun hu => k724 hu a0 a1 a2 a3)
    let p6 := fun hu => k126 hu p5
    let p7 := fun hu => k286 hu p3
    let p8 := fun hu => k150 hu p3
    let p9 := of_not_ne (fun hu => k13 hu p8 p0)
    let p10 := fun hu => k146 p9 hu
    let p11 := of_not_ne (fun hu => k548 p0 p5 p1 p2 p6 p3 hu)
    let p12 := fun hu => k213 p11 hu
    let p13 := fun hu => k689 hu
    let p14 := of_not_ne (fun hu => k50 p12 p13 hu)
    let p15 := fun hu => k224 hu p14
    let p16 := fun hu => k504 hu p15 p13
    let p17 := of_not_ne (fun hu => k514 p4 p6 p1 p7 p10 p0 a3 p2 p16 hu)
    let p18 := fun hu => k158 a1 hu
    let p19 := of_not_ne (fun hu => k65 p18 a0 hu)
    let p20 := fun hu => k279 p19 hu
    let p21 := of_not_ne (fun hu => k74 p10 hu p20)
    let p22 := fun hu => k152 a1 hu
    let p23 := fun hu => k16 a1 hu
    let p24 := fun hu => k96 hu a1
    let p25 := fun hu => k725 hu p5 p19 p24 a2
    let p26 := fun hu => k685 hu
    let p27 := of_not_ne (fun hu => k25 p22 hu p26)
    let p28 := fun hu => k165 hu p27
    let p29 := of_not_ne (fun hu => k698 p21 p22 p23 hu p25 p28)
    k119 p17 p29
  have k729 : c 17 ≠ 0 → c 33 ≠ 2 → c 5 = 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k141 a2 hu
    let p1 := of_not_ne (fun hu => k41 a0 p0 hu)
    let p2 := fun hu => k172 hu p1
    let p3 := of_not_ne (fun hu => k19 hu a3 p2)
    let p4 := of_not_ne (fun hu => k510 a2 a0 a1 hu)
    let p5 := fun hu => k217 hu p4
    let p6 := fun hu => k687 hu
    let p7 := of_not_ne (fun hu => k36 hu p5 p6)
    k167 p3 p7
  have k730 : c 22 ≠ 2 → c 36 = 2 → c 38 ≠ 2 → c 2 ≠ 2 → c 13 ≠ 1 → c 40 ≠ 0 → c 3 ≠ 0 → c 24 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k689 hu
    let p1 := of_not_ne (fun hu => k503 hu a7 a4 a2 a0 a1 a3 a6 p0)
    let p2 := of_not_ne (fun hu => k558 p0 a0 a1 a4 a3 a5 a7 a6 hu a2)
    k192 p1 p2
  have k731 : c 36 = 2 → c 18 = 2 → c 3 ≠ 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k710 a3 hu)
    let p1 := fun hu => k242 a1 hu
    let p2 := fun hu => k119 hu a0
    let p3 := fun hu => k46 hu a1
    let p4 := fun hu => k443 hu p3 p1 a2
    let p5 := fun hu => k90 hu a3
    let p6 := of_not_ne (fun hu => k730 p1 a0 a4 p2 p4 p5 a2 hu)
    k132 p0 p6
  have k732 : c 33 ≠ 2 → c 3 ≠ 0 → c 6 = 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k728 hu a2 a3 a4)
    let p1 := fun hu => k278 p0 hu
    let p2 := of_not_ne (fun hu => k74 hu p1 a0)
    let p3 := fun hu => k146 hu p2
    let p4 := fun hu => k715 a1 hu
    let p5 := of_not_ne (fun hu => k13 p3 hu p4)
    let p6 := fun hu => k152 a2 hu
    let p7 := fun hu => k685 hu
    let p8 := of_not_ne (fun hu => k25 p6 hu p7)
    let p9 := fun hu => k165 hu p8
    let p10 := of_not_ne (fun hu => k729 hu a0 p5 p9)
    let p11 := fun hu => k96 hu a2
    let p12 := of_not_ne (fun hu => k502 p10 hu p11 p9)
    let p13 := fun hu => k46 hu p12
    let p14 := of_not_ne (fun hu => k333 p10 p13 hu p4)
    let p15 := fun hu => k203 hu p14
    let p16 := fun hu => k242 p12 hu
    let p17 := fun hu => k443 hu p13 p16 a1
    let p18 := fun hu => k292 hu a3
    let p19 := of_not_ne (fun hu => k595 hu p18)
    let p20 := fun hu => k288 p19 hu
    let p21 := fun hu => k731 hu p12 a1 a3 a4
    let p22 := of_not_ne (fun hu => k697 p2 hu p20 p17 p21 a1)
    let p23 := fun hu => k202 hu p22
    k32 p15 p17 p23
  have k733 : c 18 = 2 → c 33 ≠ 0 → c 3 ≠ 0 → c 22 ≠ 1 → c 35 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k715 a2 hu
    let p1 := of_not_ne (fun hu => k315 a0 hu a3 p0)
    let p2 := of_not_ne (fun hu => k611 p1 hu a1 p0)
    let p3 := fun hu => k217 hu p2
    let p4 := fun hu => k687 hu
    let p5 := of_not_ne (fun hu => k36 hu p3 p4)
    let p6 := fun hu => k213 p5 hu
    let p7 := fun hu => k689 hu
    let p8 := fun hu => k229 hu p2
    let p9 := fun hu => k242 a0 hu
    let p10 := of_not_ne (fun hu => k52 hu a3 p9)
    let p11 := fun hu => k203 hu p10
    let p12 := fun hu => k46 hu a0
    let p13 := fun hu => k443 hu p12 p9 a2
    let p14 := of_not_ne (fun hu => k32 p11 p13 hu)
    let p15 := fun hu => k202 p14 hu
    let p16 := of_not_ne (fun hu => k696 hu p8 p15 a4 p13 a2)
    let p17 := fun hu => k224 p16 hu
    k50 p6 p7 p17
  have k734 : c 3 ≠ 0 → c 6 = 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k152 a1 hu
    let p1 := fun hu => k685 hu
    let p2 := of_not_ne (fun hu => k25 p0 hu p1)
    let p3 := fun hu => k165 hu p2
    let p4 := of_not_ne (fun hu => k732 hu a0 a1 a2 a3)
    let p5 := fun hu => k76 hu p4
    let p6 := of_not_ne (fun hu => k728 hu a1 a2 a3)
    let p7 := fun hu => k281 p6 hu
    let p8 := of_not_ne (fun hu => k86 hu p7 a3)
    let p9 := fun hu => k149 hu p8
    let p10 := fun hu => k715 a0 hu
    let p11 := of_not_ne (fun hu => k13 p9 hu p10)
    let p12 := fun hu => k144 p11 hu
    let p13 := fun hu => k292 hu a2
    let p14 := of_not_ne (fun hu => k595 hu p13)
    let p15 := fun hu => k288 p14 hu
    let p16 := fun hu => k733 hu p5 a0 p12 p15
    let p17 := fun hu => k96 hu a1
    let p18 := fun hu => k502 hu p16 p17 p3
    let p19 := fun hu => k141 p11 hu
    let p20 := of_not_ne (fun hu => k41 p18 p19 hu)
    let p21 := fun hu => k172 hu p20
    let p22 := of_not_ne (fun hu => k19 hu p3 p21)
    let p23 := fun hu => k261 hu p6
    let p24 := fun hu => k298 p4 hu
    let p25 := of_not_ne (fun hu => k414 p10 a0 p23 p21 p9 p17 p24 hu a3)
    let p26 := fun hu => k317 hu a0 p24 p23
    let p27 := of_not_ne (fun hu => k579 p25 p26 p24 p18 p10 hu)
    k167 p22 p27
  have k735 : c 34 = 1 → c 36 ≠ 2 → c 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k217 hu a0
    let p1 := fun hu => k687 hu
    let p2 := of_not_ne (fun hu => k36 hu p0 p1)
    let p3 := fun hu => k213 p2 hu
    let p4 := fun hu => k689 hu
    let p5 := of_not_ne (fun hu => k50 p3 p4 hu)
    let p6 := fun hu => k224 hu p5
    let p7 := fun hu => k229 hu a0
    let p8 := of_not_ne (fun hu => k606 p6 p4 p7 hu)
    let p9 := fun hu => k116 hu p8
    let p10 := of_not_ne (fun hu => k5 a2 hu p9)
    let p11 := of_not_ne (fun hu => k38 hu p7 p6)
    let p12 := fun hu => k231 p11 hu
    let p13 := of_not_ne (fun hu => k82 p12 hu a1)
    k118 p10 p13
  have k736 : c 6 = 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k734 hu a0 a1 a2)
    let p1 := fun hu => k108 hu p0
    let p2 := of_not_ne (fun hu => k728 hu a0 a1 a2)
    let p3 := fun hu => k261 hu p2
    let p4 := fun hu => k96 hu a0
    let p5 := of_not_ne (fun hu => k321 p0 hu p3 p4)
    let p6 := fun hu => k281 p2 hu
    let p7 := of_not_ne (fun hu => k86 hu p6 a2)
    let p8 := fun hu => k149 hu p7
    let p9 := fun hu => k723 hu
    let p10 := of_not_ne (fun hu => k13 p8 hu p9)
    let p11 := fun hu => k144 p10 hu
    let p12 := of_not_ne (fun hu => k315 p5 hu p11 p9)
    let p13 := fun hu => k126 p0 hu
    let p14 := of_not_ne (fun hu => k56 p13 p3 hu)
    let p15 := fun hu => k265 p14 hu
    let p16 := fun hu => k735 hu p15 p1
    let p17 := of_not_ne (fun hu => k611 p12 p16 hu p9)
    let p18 := fun hu => k296 p17 hu
    let p19 := of_not_ne (fun hu => k82 p18 hu p15)
    let p20 := fun hu => k118 hu p19
    let p21 := of_not_ne (fun hu => k5 p1 p20 hu)
    let p22 := fun hu => k699 hu p17 p15
    let p23 := fun hu => k689 hu
    let p24 := of_not_ne (fun hu => k50 p22 p23 hu)
    let p25 := fun hu => k224 hu p24
    let p26 := of_not_ne (fun hu => k486 p17 hu p15 p16)
    let p27 := fun hu => k39 p26 hu
    let p28 := of_not_ne (fun hu => k606 p25 p23 p27 hu)
    k116 p21 p28
  have k737 : c 3 = 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k108 hu a0
    let p1 := of_not_ne (fun hu => k710 a1 hu)
    let p2 := fun hu => k132 p1 hu
    let p3 := fun hu => k736 hu a1 a2
    let p4 := fun hu => k129 p1 hu
    let p5 := fun hu => k685 hu
    let p6 := of_not_ne (fun hu => k25 p4 hu p5)
    let p7 := fun hu => k153 hu p6
    let p8 := of_not_ne (fun hu => k15 p3 p7 hu)
    let p9 := fun hu => k157 p8 hu
    let p10 := of_not_ne (fun hu => k60 p2 hu p9)
    let p11 := fun hu => k267 p10 hu
    let p12 := of_not_ne (fun hu => k86 hu p11 a2)
    let p13 := fun hu => k149 hu p12
    let p14 := fun hu => k723 hu
    let p15 := of_not_ne (fun hu => k13 p13 hu p14)
    let p16 := fun hu => k126 a0 hu
    let p17 := of_not_ne (fun hu => k465 p8 hu a2 p2)
    let p18 := fun hu => k261 hu p17
    let p19 := of_not_ne (fun hu => k56 p16 p18 hu)
    let p20 := fun hu => k189 hu p10
    let p21 := fun hu => k501 p19 hu a2 p20 p2
    let p22 := fun hu => k687 hu
    let p23 := of_not_ne (fun hu => k36 hu p21 p22)
    let p24 := fun hu => k216 p23 hu
    let p25 := fun hu => k265 p19 hu
    let p26 := fun hu => k735 hu p25 p0
    let p27 := of_not_ne (fun hu => k78 p24 p26 hu)
    let p28 := fun hu => k295 hu p27
    let p29 := of_not_ne (fun hu => k510 p15 hu p28 p26)
    let p30 := of_not_ne (fun hu => k611 p29 p26 hu p14)
    let p31 := fun hu => k296 p30 hu
    let p32 := of_not_ne (fun hu => k82 p31 hu p25)
    let p33 := fun hu => k118 hu p32
    let p34 := of_not_ne (fun hu => k5 p0 p33 hu)
    let p35 := fun hu => k213 p23 hu
    let p36 := fun hu => k689 hu
    let p37 := of_not_ne (fun hu => k50 p35 p36 hu)
    let p38 := fun hu => k224 hu p37
    let p39 := of_not_ne (fun hu => k486 p30 hu p25 p26)
    let p40 := fun hu => k39 p39 hu
    let p41 := of_not_ne (fun hu => k606 p38 p36 p40 hu)
    k116 p34 p41
  have k738 : c 3 = 1 → c 16 = 0 → c 18 ≠ 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k121 a0 hu
    let p1 := fun hu => k9 hu a0
    let p2 := fun hu => k689 hu
    let p3 := fun hu => k124 a0 hu
    let p4 := of_not_ne (fun hu => k44 a2 p3 hu)
    let p5 := fun hu => k242 p4 hu
    let p6 := of_not_ne (fun hu => k710 a3 hu)
    let p7 := fun hu => k132 p6 hu
    let p8 := of_not_ne (fun hu => k484 a1 p0 p1 p2 p5 a4 hu p7)
    let p9 := fun hu => k40 a1 hu
    let p10 := fun hu => k39 a1 hu
    let p11 := fun hu => k292 hu a3
    let p12 := of_not_ne (fun hu => k595 hu p11)
    let p13 := fun hu => k288 p12 hu
    let p14 := of_not_ne (fun hu => k696 p9 p10 hu p13 p0 p1)
    let p15 := fun hu => k49 hu p14
    let p16 := fun hu => k251 p14 hu
    k326 p8 p15 p16 p13
  have k739 : c 3 = 2 → c 17 = 0 → c 23 ≠ 1 → c 8 ≠ 1 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k125 a0 hu
    let p1 := of_not_ne (fun hu => k502 a1 p0 hu a3)
    let p2 := fun hu => k128 a0 hu
    let p3 := of_not_ne (fun hu => k56 hu a2 p2)
    k105 p1 p3
  have k740 : c 33 = 0 → c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k76 a0 hu
    let p1 := fun hu => k146 hu a0
    let p2 := fun hu => k723 hu
    let p3 := of_not_ne (fun hu => k13 p1 hu p2)
    let p4 := of_not_ne (fun hu => k710 a1 hu)
    let p5 := fun hu => k129 p4 hu
    let p6 := fun hu => k685 hu
    let p7 := of_not_ne (fun hu => k25 p5 hu p6)
    let p8 := fun hu => k165 hu p7
    let p9 := of_not_ne (fun hu => k729 hu p0 p3 p8)
    let p10 := fun hu => k737 hu a1 a2
    let p11 := fun hu => k736 hu a1 a2
    let p12 := fun hu => k153 hu p7
    let p13 := of_not_ne (fun hu => k15 p11 p12 hu)
    let p14 := fun hu => k132 p4 hu
    let p15 := of_not_ne (fun hu => k465 p13 hu a2 p14)
    let p16 := fun hu => k261 hu p15
    let p17 := fun hu => k739 hu p9 p16 p8
    let p18 := of_not_ne (fun hu => k8 p10 hu p17)
    let p19 := fun hu => k124 p18 hu
    let p20 := of_not_ne (fun hu => k333 p9 p19 hu p2)
    let p21 := fun hu => k203 hu p20
    let p22 := fun hu => k121 p18 hu
    let p23 := of_not_ne (fun hu => k32 p21 p22 hu)
    let p24 := fun hu => k202 p23 hu
    let p25 := fun hu => k292 hu a1
    let p26 := of_not_ne (fun hu => k595 hu p25)
    let p27 := fun hu => k288 p26 hu
    let p28 := fun hu => k234 p9 hu
    let p29 := of_not_ne (fun hu => k44 p28 p19 hu)
    let p30 := fun hu => k731 hu p29 p10 a1 a2
    k697 a0 p24 p27 p22 p30 p10
  have k741 : c 40 = 2 → c 38 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k737 hu a0 a1
    let p1 := fun hu => k736 hu a0 a1
    let p2 := of_not_ne (fun hu => k710 a0 hu)
    let p3 := fun hu => k129 p2 hu
    let p4 := fun hu => k685 hu
    let p5 := of_not_ne (fun hu => k25 p3 hu p4)
    let p6 := fun hu => k153 hu p5
    let p7 := of_not_ne (fun hu => k15 p1 p6 hu)
    let p8 := fun hu => k132 p2 hu
    let p9 := of_not_ne (fun hu => k465 p7 hu a1 p8)
    let p10 := fun hu => k278 p9 hu
    let p11 := fun hu => k740 hu a0 a1
    let p12 := of_not_ne (fun hu => k74 p11 p10 hu)
    let p13 := fun hu => k298 p12 hu
    let p14 := fun hu => k157 p7 hu
    let p15 := of_not_ne (fun hu => k60 p8 hu p14)
    let p16 := fun hu => k189 hu p15
    let p17 := fun hu => k496 p0 p10 p13 hu a1 p16 p8
    let p18 := fun hu => k687 hu
    let p19 := of_not_ne (fun hu => k36 hu p17 p18)
    let p20 := fun hu => k216 p19 hu
    let p21 := fun hu => k295 p12 hu
    let p22 := of_not_ne (fun hu => k78 p20 hu p21)
    let p23 := fun hu => k229 hu p22
    let p24 := fun hu => k213 p19 hu
    let p25 := fun hu => k689 hu
    let p26 := of_not_ne (fun hu => k50 p24 p25 hu)
    let p27 := fun hu => k224 hu p26
    let p28 := of_not_ne (fun hu => k38 hu p23 p27)
    let p29 := fun hu => k267 p15 hu
    let p30 := of_not_ne (fun hu => k86 hu p29 a1)
    let p31 := fun hu => k149 hu p30
    let p32 := fun hu => k723 hu
    let p33 := of_not_ne (fun hu => k13 p31 hu p32)
    let p34 := fun hu => k141 p33 hu
    let p35 := fun hu => k167 hu p19
    let p36 := fun hu => k165 hu p5
    let p37 := of_not_ne (fun hu => k19 p35 p36 hu)
    let p38 := fun hu => k172 p37 hu
    let p39 := of_not_ne (fun hu => k41 hu p34 p38)
    let p40 := fun hu => k234 p39 hu
    let p41 := fun hu => k738 hu p28 p40 a0 a1
    let p42 := fun hu => k261 hu p9
    let p43 := fun hu => k739 hu p39 p42 p36
    k8 p0 p41 p43
  have k742 : c 23 ≠ 1 → c 3 = 2 → c 17 = 0 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k140 hu a2
    let p1 := fun hu => k715 a3 hu
    let p2 := of_not_ne (fun hu => k13 p0 hu p1)
    let p3 := of_not_ne (fun hu => k739 a1 a2 a0 hu)
    let p4 := fun hu => k22 p3 hu
    let p5 := fun hu => k128 a1 hu
    let p6 := of_not_ne (fun hu => k56 hu a0 p5)
    let p7 := fun hu => k105 hu p6
    let p8 := fun hu => k150 p2 hu
    let p9 := of_not_ne (fun hu => k86 hu p8 a4)
    let p10 := fun hu => k285 hu p9
    let p11 := fun hu => k165 p3 hu
    let p12 := fun hu => k685 hu
    let p13 := of_not_ne (fun hu => k25 hu p11 p12)
    let p14 := fun hu => k152 hu p13
    let p15 := fun hu => k100 hu p3
    let p16 := of_not_ne (fun hu => k2 p7 p15 hu)
    let p17 := fun hu => k98 p16 hu
    let p18 := of_not_ne (fun hu => k15 p14 hu p17)
    let p19 := fun hu => k688 hu
    let p20 := fun hu => k266 hu p9
    let p21 := of_not_ne (fun hu => k485 p18 p19 p12 hu p20)
    let p22 := fun hu => k192 p21 hu
    let p23 := of_not_ne (fun hu => k70 p10 p22 hu)
    let p24 := fun hu => k251 hu p23
    let p25 := of_not_ne (fun hu => k386 p2 p4 p7 p1 p24 hu a3 a4)
    let p26 := fun hu => k741 hu a4
    let p27 := fun hu => k717 hu p18
    let p28 := fun hu => k532 hu p26 p27 p22
    let p29 := fun hu => k259 hu p23
    k704 p25 p28 p22 p29
  have k743 : c 6 = 1 → c 18 ≠ 2 → c 31 ≠ 0 → c 24 ≠ 0 → c 22 ≠ 1 → c 3 ≠ 0 → c 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k688 hu
    let p1 := fun hu => k685 hu
    let p2 := of_not_ne (fun hu => k485 a0 p0 p1 hu a3)
    let p3 := fun hu => k192 p2 hu
    let p4 := of_not_ne (fun hu => k70 a2 p3 hu)
    let p5 := fun hu => k251 hu p4
    let p6 := of_not_ne (fun hu => k438 hu a1 a2 a4 p5 a5)
    let p7 := fun hu => k717 hu a0
    let p8 := fun hu => k532 hu a6 p7 p3
    let p9 := fun hu => k259 hu p4
    k704 p6 p8 p3 p9
  have k744 : c 3 = 2 → c 17 = 0 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k125 a0 hu
    let p1 := fun hu => k140 hu a1
    let p2 := fun hu => k715 a2 hu
    let p3 := of_not_ne (fun hu => k13 p1 hu p2)
    let p4 := fun hu => k150 p3 hu
    let p5 := of_not_ne (fun hu => k86 hu p4 a3)
    let p6 := fun hu => k285 hu p5
    let p7 := fun hu => k266 hu p5
    let p8 := fun hu => k144 p3 hu
    let p9 := fun hu => k741 hu a3
    let p10 := fun hu => k743 hu p0 p6 p7 p8 a2 p9
    let p11 := of_not_ne (fun hu => k742 hu a0 a1 a2 a3)
    let p12 := fun hu => k261 p11 hu
    let p13 := fun hu => k465 hu p12 a3 p7
    let p14 := of_not_ne (fun hu => k15 hu p10 p13)
    let p15 := fun hu => k96 hu p14
    let p16 := of_not_ne (fun hu => k502 a1 p0 p15 hu)
    let p17 := fun hu => k152 p14 hu
    let p18 := fun hu => k685 hu
    let p19 := of_not_ne (fun hu => k25 p17 hu p18)
    k165 p16 p19
  have k745 : c 12 = 1 → c 10 ≠ 0 → c 24 ≠ 0 → c 40 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k198 a0 hu
    let p1 := of_not_ne (fun hu => k89 hu p0 a3)
    let p2 := fun hu => k189 a0 hu
    let p3 := of_not_ne (fun hu => k60 a2 p2 hu)
    let p4 := fun hu => k134 hu p3
    let p5 := fun hu => k683 hu
    k513 p1 p4 a1 p5
  have k746 : c 12 ≠ 1 → c 17 = 0 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k744 hu a1 a2 a3
    let p1 := of_not_ne (fun hu => k8 a2 hu p0)
    let p2 := fun hu => k121 p1 hu
    let p3 := fun hu => k689 hu
    let p4 := fun hu => k124 p1 hu
    let p5 := fun hu => k715 a2 hu
    let p6 := of_not_ne (fun hu => k333 a1 p4 hu p5)
    let p7 := fun hu => k54 p6 hu
    let p8 := fun hu => k140 hu a1
    let p9 := of_not_ne (fun hu => k13 p8 hu p5)
    let p10 := fun hu => k150 p9 hu
    let p11 := of_not_ne (fun hu => k86 hu p10 a3)
    let p12 := fun hu => k266 hu p11
    let p13 := fun hu => k484 hu p2 a2 p3 p7 a3 a0 p12
    let p14 := fun hu => k147 p9 hu
    let p15 := fun hu => k203 hu p6
    let p16 := of_not_ne (fun hu => k32 p15 p2 hu)
    let p17 := fun hu => k202 p16 hu
    let p18 := fun hu => k470 hu p17 p2 p3 a2 a0 a3 p12
    let p19 := fun hu => k496 a2 p14 p18 hu a3 a0 p12
    let p20 := fun hu => k687 hu
    let p21 := of_not_ne (fun hu => k36 hu p19 p20)
    let p22 := fun hu => k213 p21 hu
    let p23 := of_not_ne (fun hu => k50 p22 p3 hu)
    let p24 := fun hu => k224 hu p23
    let p25 := of_not_ne (fun hu => k38 p13 hu p24)
    let p26 := fun hu => k229 p25 hu
    let p27 := fun hu => k486 hu p13 p18 p26
    k611 a1 p26 p27 p5
  have k747 : c 17 = 0 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k744 hu a0 a1 a2
    let p1 := of_not_ne (fun hu => k8 a1 hu p0)
    let p2 := fun hu => k124 p1 hu
    let p3 := fun hu => k715 a1 hu
    let p4 := of_not_ne (fun hu => k333 a0 p2 hu p3)
    let p5 := of_not_ne (fun hu => k746 hu a0 a1 a2)
    let p6 := fun hu => k189 p5 hu
    let p7 := fun hu => k140 hu a0
    let p8 := of_not_ne (fun hu => k13 p7 hu p3)
    let p9 := fun hu => k150 p8 hu
    let p10 := of_not_ne (fun hu => k86 hu p9 a2)
    let p11 := fun hu => k266 hu p10
    let p12 := fun hu => k741 hu a2
    let p13 := of_not_ne (fun hu => k745 p5 hu p11 p12)
    let p14 := fun hu => k152 hu p13
    let p15 := fun hu => k170 hu a0
    let p16 := fun hu => k43 a0 hu
    let p17 := fun hu => k713 hu p15 p2 p16
    let p18 := fun hu => k121 p1 hu
    let p19 := of_not_ne (fun hu => k379 p4 p6 p14 p17 hu p3 p18 a1 a2)
    let p20 := of_not_ne (fun hu => k400 p10 hu p6 p14)
    k262 p19 p20
  have k748 : c 38 = 0 → c 6 = 1 → c 24 ≠ 0 → c 17 ≠ 0 → c 3 ≠ 0 → c 40 ≠ 2 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k149 hu a0
    let p1 := fun hu => k715 a4 hu
    let p2 := of_not_ne (fun hu => k13 p0 hu p1)
    let p3 := fun hu => k144 p2 hu
    let p4 := fun hu => k315 hu a3 p3 p1
    let p5 := fun hu => k285 hu a0
    k743 a1 p4 p5 a2 p3 a4 a5
  have k749 : c 17 = 1 → c 1 ≠ 2 → c 5 ≠ 1 → c 28 ≠ 1 → c 20 ≠ 0 → c 35 ≠ 2 → c 6 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 =>
    let p0 := fun hu => k715 a7 hu
    let p1 := fun hu => k171 hu a0
    let p2 := of_not_ne (fun hu => k580 p0 a5 a4 p1 a1 a6 a7 a3 a2 hu)
    let p3 := fun hu => k235 a0 hu
    let p4 := of_not_ne (fun hu => k572 hu p3 a1 a6 a7 a3)
    let p5 := of_not_ne (fun hu => k714 p4 a4 a5 a3 a7 hu)
    let p6 := fun hu => k77 hu p5
    let p7 := of_not_ne (fun hu => k332 a0 p6 hu p0)
    k216 p2 p7
  have k750 : c 1 ≠ 2 → c 13 ≠ 1 → c 5 ≠ 1 → c 28 ≠ 1 → c 1 ≠ 1 → c 20 ≠ 0 → c 35 ≠ 2 → c 10 = 0 → c 17 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := of_not_ne (fun hu => k2 hu a4 a0)
    let p1 := fun hu => k99 p0 hu
    let p2 := fun hu => k96 p0 hu
    let p3 := fun hu => k749 hu a0 a2 a3 a5 a6 p2 a9
    let p4 := of_not_ne (fun hu => k41 a8 p3 hu)
    let p5 := fun hu => k172 hu p4
    let p6 := of_not_ne (fun hu => k19 p1 hu p5)
    let p7 := fun hu => k168 p6 hu
    let p8 := fun hu => k687 hu
    let p9 := of_not_ne (fun hu => k36 hu p7 p8)
    let p10 := fun hu => k216 p9 hu
    let p11 := fun hu => k239 p4 hu
    let p12 := of_not_ne (fun hu => k78 p10 hu p11)
    let p13 := fun hu => k229 hu p12
    let p14 := fun hu => k213 p9 hu
    let p15 := fun hu => k689 hu
    let p16 := of_not_ne (fun hu => k50 p14 p15 hu)
    let p17 := fun hu => k224 hu p16
    let p18 := of_not_ne (fun hu => k38 hu p13 p17)
    let p19 := fun hu => k231 p18 hu
    let p20 := fun hu => k105 p0 hu
    let p21 := fun hu => k102 p0 hu
    let p22 := fun hu => k236 p4 hu
    let p23 := of_not_ne (fun hu => k44 p21 hu p22)
    let p24 := fun hu => k715 a9 hu
    let p25 := of_not_ne (fun hu => k13 hu a2 p24)
    let p26 := fun hu => k143 p25 hu
    let p27 := of_not_ne (fun hu => k336 p23 hu a1 p26)
    let p28 := fun hu => k128 p27 hu
    let p29 := of_not_ne (fun hu => k56 p20 hu p28)
    let p30 := fun hu => k264 p29 hu
    let p31 := fun hu => k146 p25 hu
    let p32 := fun hu => k294 hu p12
    let p33 := of_not_ne (fun hu => k74 p31 p32 hu)
    let p34 := fun hu => k298 p33 hu
    k82 p19 p30 p34
  have k751 : c 1 = 2 → c 33 ≠ 0 → c 10 = 0 → c 17 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k152 hu a2
    let p1 := fun hu => k164 hu a2
    let p2 := fun hu => k101 a0 hu
    let p3 := of_not_ne (fun hu => k19 p1 hu p2)
    let p4 := fun hu => k168 p3 hu
    let p5 := fun hu => k687 hu
    let p6 := of_not_ne (fun hu => k36 hu p4 p5)
    let p7 := fun hu => k216 p6 hu
    let p8 := fun hu => k375 hu a3 p2 p4
    let p9 := of_not_ne (fun hu => k78 p7 hu p8)
    let p10 := fun hu => k294 hu p9
    let p11 := of_not_ne (fun hu => k74 a1 p10 hu)
    let p12 := fun hu => k279 hu p11
    let p13 := of_not_ne (fun hu => k331 a0 p0 hu p12)
    let p14 := fun hu => k229 hu p9
    let p15 := fun hu => k213 p6 hu
    let p16 := fun hu => k689 hu
    let p17 := of_not_ne (fun hu => k50 p15 p16 hu)
    let p18 := fun hu => k224 hu p17
    let p19 := of_not_ne (fun hu => k38 hu p14 p18)
    let p20 := fun hu => k231 p19 hu
    let p21 := fun hu => k298 p11 hu
    let p22 := of_not_ne (fun hu => k82 p20 hu p21)
    k264 p13 p22
  have k752 : c 12 = 1 → c 10 = 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k152 hu a1
    let p1 := fun hu => k189 a0 hu
    let p2 := of_not_ne (fun hu => k60 a2 p1 hu)
    let p3 := fun hu => k157 hu p2
    let p4 := of_not_ne (fun hu => k15 p0 hu p3)
    let p5 := fun hu => k747 hu a3 a4
    let p6 := fun hu => k129 hu a1
    let p7 := fun hu => k710 hu p6
    let p8 := fun hu => k748 hu p4 a2 p5 a3 p7
    let p9 := of_not_ne (fun hu => k86 p8 hu a4)
    let p10 := fun hu => k150 hu p9
    let p11 := fun hu => k715 a3 hu
    let p12 := of_not_ne (fun hu => k13 hu p10 p11)
    let p13 := fun hu => k146 p12 hu
    let p14 := fun hu => k751 hu p13 a1 p5
    let p15 := fun hu => k159 p4 hu
    let p16 := fun hu => k97 hu p4
    let p17 := fun hu => k30 hu a0
    let p18 := fun hu => k192 a0 hu
    let p19 := fun hu => k532 hu p7 p17 p18
    let p20 := fun hu => k573 hu p7 p17
    let p21 := of_not_ne (fun hu => k750 p14 hu p10 p15 p16 p19 p20 a1 p5 a3)
    let p22 := of_not_ne (fun hu => k570 p21 p19 hu p14 p0 a3 p18 p15 p10)
    let p23 := fun hu => k168 p22 hu
    let p24 := fun hu => k687 hu
    let p25 := of_not_ne (fun hu => k36 hu p23 p24)
    let p26 := fun hu => k216 p25 hu
    let p27 := fun hu => k749 hu p14 p10 p15 p19 p20 p0 a3
    let p28 := of_not_ne (fun hu => k41 p5 p27 hu)
    let p29 := fun hu => k239 p28 hu
    let p30 := of_not_ne (fun hu => k78 p26 hu p29)
    let p31 := fun hu => k229 hu p30
    let p32 := fun hu => k213 p25 hu
    let p33 := fun hu => k689 hu
    let p34 := of_not_ne (fun hu => k50 p32 p33 hu)
    let p35 := fun hu => k224 hu p34
    let p36 := of_not_ne (fun hu => k38 hu p31 p35)
    let p37 := fun hu => k231 p36 hu
    let p38 := of_not_ne (fun hu => k2 hu p16 p14)
    let p39 := fun hu => k105 p38 hu
    let p40 := fun hu => k121 hu p21
    let p41 := of_not_ne (fun hu => k8 a3 p40 hu)
    let p42 := fun hu => k128 p41 hu
    let p43 := of_not_ne (fun hu => k56 p39 hu p42)
    let p44 := fun hu => k264 p43 hu
    let p45 := fun hu => k294 hu p30
    let p46 := of_not_ne (fun hu => k74 p13 p45 hu)
    let p47 := fun hu => k298 p46 hu
    k82 p37 p44 p47
  have k753 : c 10 = 0 → c 24 ≠ 0 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k152 hu a0
    let p1 := fun hu => k688 hu
    let p2 := fun hu => k27 a0 hu
    let p3 := fun hu => k752 hu a0 a1 a2 a3
    let p4 := fun hu => k485 hu p1 p2 p3 a1
    let p5 := of_not_ne (fun hu => k15 p0 p4 hu)
    let p6 := fun hu => k157 p5 hu
    let p7 := of_not_ne (fun hu => k60 a1 hu p6)
    let p8 := fun hu => k267 p7 hu
    let p9 := of_not_ne (fun hu => k86 hu p8 a3)
    let p10 := fun hu => k149 hu p9
    let p11 := fun hu => k715 a2 hu
    let p12 := of_not_ne (fun hu => k13 p10 hu p11)
    let p13 := fun hu => k141 p12 hu
    let p14 := of_not_ne (fun hu => k465 p5 hu a3 a1)
    let p15 := fun hu => k261 hu p14
    let p16 := fun hu => k747 hu a2 a3
    let p17 := fun hu => k144 p12 hu
    let p18 := fun hu => k315 hu p16 p17 p11
    let p19 := fun hu => k160 p5 hu
    let p20 := fun hu => k26 a0 hu
    let p21 := of_not_ne (fun hu => k348 p0 p13 p4 hu p15 p18 p19 p20)
    let p22 := fun hu => k102 p21 hu
    let p23 := of_not_ne (fun hu => k44 p22 hu p18)
    let p24 := fun hu => k124 hu p23
    let p25 := fun hu => k105 p21 hu
    let p26 := of_not_ne (fun hu => k56 p25 p15 hu)
    let p27 := fun hu => k128 hu p26
    k8 a2 p24 p27
  have k754 : c 28 = 1 → c 24 ≠ 0 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k753 hu a1 a2 a3
    let p1 := fun hu => k685 hu
    let p2 := of_not_ne (fun hu => k25 p0 hu p1)
    let p3 := fun hu => k165 hu p2
    let p4 := fun hu => k747 hu a2 a3
    let p5 := fun hu => k281 a0 hu
    let p6 := of_not_ne (fun hu => k86 hu p5 a3)
    let p7 := fun hu => k149 hu p6
    let p8 := fun hu => k715 a2 hu
    let p9 := of_not_ne (fun hu => k13 p7 hu p8)
    let p10 := fun hu => k141 p9 hu
    let p11 := of_not_ne (fun hu => k41 p4 p10 hu)
    let p12 := fun hu => k172 hu p11
    let p13 := of_not_ne (fun hu => k19 hu p3 p12)
    let p14 := fun hu => k278 a0 hu
    let p15 := of_not_ne (fun hu => k729 p4 hu p9 p3)
    let p16 := fun hu => k298 p15 hu
    let p17 := fun hu => k741 hu a3
    let p18 := fun hu => k745 hu p0 a1 p17
    let p19 := fun hu => k496 a2 p14 p16 hu a3 p18 a1
    let p20 := fun hu => k687 hu
    let p21 := of_not_ne (fun hu => k36 hu p19 p20)
    k167 p13 p21
  have k755 : c 24 ≠ 0 → c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k754 hu a0 a1 a2
    let p1 := fun hu => k747 hu a1 a2
    let p2 := fun hu => k753 hu a0 a1 a2
    let p3 := fun hu => k685 hu
    let p4 := of_not_ne (fun hu => k25 p2 hu p3)
    let p5 := fun hu => k153 hu p4
    let p6 := fun hu => k465 hu p0 a2 a0
    let p7 := of_not_ne (fun hu => k15 hu p5 p6)
    let p8 := fun hu => k158 p7 hu
    let p9 := of_not_ne (fun hu => k65 p8 p0 hu)
    let p10 := fun hu => k279 p9 hu
    let p11 := fun hu => k165 hu p4
    let p12 := fun hu => k729 p1 p10 hu p11
    let p13 := fun hu => k715 a1 hu
    let p14 := of_not_ne (fun hu => k13 hu p12 p13)
    let p15 := fun hu => k146 p14 hu
    let p16 := of_not_ne (fun hu => k74 p15 hu p10)
    let p17 := fun hu => k297 p16 hu
    let p18 := fun hu => k741 hu a2
    let p19 := fun hu => k745 hu p2 a0 p18
    let p20 := fun hu => k475 hu p19 a2 a0
    let p21 := fun hu => k149 p14 hu
    let p22 := of_not_ne (fun hu => k86 p21 hu a2)
    let p23 := fun hu => k286 hu p22
    let p24 := of_not_ne (fun hu => k70 p20 p23 hu)
    let p25 := fun hu => k251 hu p24
    let p26 := of_not_ne (fun hu => k421 p22 hu p13 a0 p19)
    let p27 := fun hu => k204 hu p26
    let p28 := fun hu => k689 hu
    let p29 := fun hu => k470 hu p25 p27 p28 a1 p19 a2 a0
    let p30 := of_not_ne (fun hu => k82 hu p17 p29)
    let p31 := fun hu => k263 hu p30
    let p32 := fun hu => k55 p26 hu
    let p33 := fun hu => k484 hu p27 a1 p28 p32 a2 p19 a0
    let p34 := fun hu => k517 hu p6 p11 p2
    let p35 := of_not_ne (fun hu => k698 p16 p2 p6 p29 hu p11)
    let p36 := fun hu => k101 p35 hu
    let p37 := of_not_ne (fun hu => k423 p13 p31 p33 a2 p29 p34 p36 p6 a0 p19 hu)
    k489 p0 p31 p29 p37 p32 p27 a1 a2 p19 a0
  have k756 : c 6 = 1 → c 8 ≠ 1 → c 20 ≠ 0 → c 31 ≠ 1 → c 28 ≠ 1 → c 5 ≠ 1 → c 35 ≠ 2 → c 6 ≠ 0 → c 17 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
    let p0 := fun hu => k715 a9 hu
    let p1 := of_not_ne (fun hu => k13 hu a5 p0)
    let p2 := fun hu => k146 p1 hu
    let p3 := fun hu => k153 a0 hu
    let p4 := fun hu => k685 hu
    let p5 := of_not_ne (fun hu => k25 hu p3 p4)
    let p6 := fun hu => k751 hu p2 p5 a8
    let p7 := fun hu => k570 hu a2 a1 p6 a7 a9 a3 a4 a5
    let p8 := fun hu => k97 hu a0
    k750 p6 p7 a5 a4 p8 a2 a6 p5 a8 a9
  have k757 : c 8 ≠ 1 → c 3 ≠ 0 → c 20 ≠ 0 → c 31 ≠ 1 → c 28 ≠ 1 → c 5 ≠ 1 → c 35 ≠ 2 → c 6 ≠ 0 → c 17 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := fun hu => k715 a1 hu
    let p1 := fun hu => k756 hu a0 a2 a3 a4 a5 a6 a7 a8 a1
    let p2 := of_not_ne (fun hu => k15 a7 p1 hu)
    let p3 := fun hu => k98 hu p2
    let p4 := of_not_ne (fun hu => k580 p0 a6 a2 a0 p3 a7 a1 a4 a5 hu)
    let p5 := fun hu => k167 hu p4
    let p6 := fun hu => k749 hu p3 a5 a4 a2 a6 a7 a1
    let p7 := of_not_ne (fun hu => k41 a8 p6 hu)
    let p8 := fun hu => k172 hu p7
    k19 p5 a0 p8
  have k758 : c 3 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k741 hu a1
    let p1 := of_not_ne (fun hu => k755 hu a0 a1)
    let p2 := fun hu => k188 hu p1
    let p3 := fun hu => k266 p1 hu
    let p4 := of_not_ne (fun hu => k86 p3 hu a1)
    let p5 := fun hu => k286 hu p4
    let p6 := fun hu => k532 hu p0 p2 p5
    let p7 := fun hu => k281 hu p4
    let p8 := fun hu => k150 hu p4
    let p9 := fun hu => k573 hu p0 p2
    let p10 := fun hu => k155 hu p1
    let p11 := fun hu => k747 hu a0 a1
    let p12 := of_not_ne (fun hu => k757 hu a0 p6 p5 p7 p8 p9 p10 p11)
    let p13 := fun hu => k100 hu p12
    let p14 := fun hu => k715 a0 hu
    let p15 := of_not_ne (fun hu => k13 hu p8 p14)
    let p16 := fun hu => k146 p15 hu
    let p17 := fun hu => k165 p12 hu
    let p18 := fun hu => k685 hu
    let p19 := of_not_ne (fun hu => k25 hu p17 p18)
    let p20 := fun hu => k751 hu p16 p19 p11
    let p21 := of_not_ne (fun hu => k2 hu p13 p20)
    let p22 := fun hu => k105 p21 hu
    let p23 := fun hu => k168 p12 hu
    let p24 := fun hu => k687 hu
    let p25 := of_not_ne (fun hu => k36 hu p23 p24)
    let p26 := fun hu => k216 p25 hu
    let p27 := fun hu => k22 p12 hu
    let p28 := fun hu => k375 hu p11 p27 p23
    let p29 := of_not_ne (fun hu => k78 p26 hu p28)
    let p30 := fun hu => k229 hu p29
    let p31 := fun hu => k213 p25 hu
    let p32 := fun hu => k689 hu
    let p33 := of_not_ne (fun hu => k50 p31 p32 hu)
    let p34 := fun hu => k224 hu p33
    let p35 := of_not_ne (fun hu => k38 hu p30 p34)
    let p36 := fun hu => k231 p35 hu
    let p37 := fun hu => k294 hu p29
    let p38 := of_not_ne (fun hu => k74 p16 p37 hu)
    let p39 := fun hu => k298 p38 hu
    let p40 := of_not_ne (fun hu => k82 p36 hu p39)
    let p41 := fun hu => k264 hu p40
    let p42 := of_not_ne (fun hu => k750 p20 hu p8 p7 p13 p6 p9 p19 p11 a0)
    let p43 := fun hu => k121 hu p42
    let p44 := of_not_ne (fun hu => k8 a0 p43 hu)
    let p45 := fun hu => k128 p44 hu
    k56 p22 p41 p45
  have k759 : c 34 = 1 → c 6 ≠ 0 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k294 hu a0
    let p1 := of_not_ne (fun hu => k758 hu a2)
    let p2 := fun hu => k108 hu p1
    let p3 := of_not_ne (fun hu => k735 a0 hu p2)
    let p4 := fun hu => k298 hu p3
    let p5 := of_not_ne (fun hu => k74 hu p0 p4)
    let p6 := fun hu => k277 hu p5
    let p7 := fun hu => k126 p1 hu
    let p8 := fun hu => k265 hu p3
    let p9 := of_not_ne (fun hu => k56 p7 hu p8)
    let p10 := fun hu => k261 p9 hu
    let p11 := of_not_ne (fun hu => k65 p6 p10 hu)
    let p12 := fun hu => k160 hu p11
    let p13 := of_not_ne (fun hu => k15 a1 hu p12)
    let p14 := fun hu => k717 hu p13
    let p15 := fun hu => k688 hu
    let p16 := fun hu => k685 hu
    let p17 := fun hu => k146 hu p5
    let p18 := fun hu => k722 a1 hu
    let p19 := of_not_ne (fun hu => k13 p17 hu p18)
    let p20 := fun hu => k150 p19 hu
    let p21 := of_not_ne (fun hu => k86 hu p20 a2)
    let p22 := fun hu => k266 hu p21
    let p23 := of_not_ne (fun hu => k485 p13 p15 p16 hu p22)
    let p24 := fun hu => k31 p23 hu
    let p25 := fun hu => k192 p23 hu
    let p26 := fun hu => k741 hu a2
    let p27 := of_not_ne (fun hu => k716 p14 p24 hu p25 p26 p1)
    let p28 := fun hu => k285 hu p21
    let p29 := of_not_ne (fun hu => k70 p28 p25 hu)
    k251 p27 p29
  have k760 : c 6 = 1 → c 38 = 0 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k717 hu a0
    let p1 := fun hu => k266 hu a1
    let p2 := fun hu => k156 a0 hu
    let p3 := of_not_ne (fun hu => k60 p1 p2 hu)
    let p4 := fun hu => k190 hu p3
    let p5 := fun hu => k688 hu
    let p6 := fun hu => k685 hu
    let p7 := of_not_ne (fun hu => k485 a0 p5 p6 hu p1)
    let p8 := fun hu => k192 p7 hu
    let p9 := fun hu => k741 hu a2
    let p10 := of_not_ne (fun hu => k758 hu a2)
    let p11 := of_not_ne (fun hu => k716 p0 p4 hu p8 p9 p10)
    let p12 := fun hu => k285 hu a1
    let p13 := of_not_ne (fun hu => k70 p12 p8 hu)
    k251 p11 p13
  have k761 : c 8 = 1 → c 38 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k758 hu a1)
    let p1 := fun hu => k108 hu p0
    let p2 := fun hu => k168 a0 hu
    let p3 := fun hu => k687 hu
    let p4 := of_not_ne (fun hu => k36 hu p2 p3)
    let p5 := fun hu => k216 p4 hu
    let p6 := fun hu => k165 a0 hu
    let p7 := fun hu => k685 hu
    let p8 := of_not_ne (fun hu => k25 hu p6 p7)
    let p9 := fun hu => k152 hu p8
    let p10 := fun hu => k759 hu p9 a1
    let p11 := of_not_ne (fun hu => k78 p5 p10 hu)
    let p12 := fun hu => k22 a0 hu
    let p13 := of_not_ne (fun hu => k375 p11 hu p12 p2)
    let p14 := fun hu => k723 hu
    let p15 := of_not_ne (fun hu => k611 p13 p10 hu p14)
    let p16 := fun hu => k296 p15 hu
    let p17 := fun hu => k126 p0 hu
    let p18 := fun hu => k140 hu p13
    let p19 := of_not_ne (fun hu => k13 p18 hu p14)
    let p20 := fun hu => k150 p19 hu
    let p21 := of_not_ne (fun hu => k86 hu p20 a1)
    let p22 := fun hu => k760 hu p21 a1
    let p23 := of_not_ne (fun hu => k15 p9 p22 hu)
    let p24 := fun hu => k266 hu p21
    let p25 := of_not_ne (fun hu => k465 p23 hu a1 p24)
    let p26 := fun hu => k261 hu p25
    let p27 := of_not_ne (fun hu => k56 p17 p26 hu)
    let p28 := fun hu => k265 p27 hu
    let p29 := of_not_ne (fun hu => k82 p16 hu p28)
    let p30 := fun hu => k118 hu p29
    let p31 := of_not_ne (fun hu => k5 p1 p30 hu)
    let p32 := fun hu => k213 p4 hu
    let p33 := fun hu => k689 hu
    let p34 := of_not_ne (fun hu => k50 p32 p33 hu)
    let p35 := fun hu => k224 hu p34
    let p36 := of_not_ne (fun hu => k486 p15 hu p28 p10)
    let p37 := fun hu => k39 p36 hu
    let p38 := of_not_ne (fun hu => k606 p35 p33 p37 hu)
    k116 p31 p38
  have k762 : c 6 ≠ 0 → c 38 = 0 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k758 hu a2)
    let p1 := fun hu => k108 hu p0
    let p2 := fun hu => k149 hu a1
    let p3 := fun hu => k722 a0 hu
    let p4 := of_not_ne (fun hu => k13 p2 hu p3)
    let p5 := fun hu => k126 p0 hu
    let p6 := fun hu => k760 hu a1 a2
    let p7 := of_not_ne (fun hu => k15 a0 p6 hu)
    let p8 := fun hu => k266 hu a1
    let p9 := of_not_ne (fun hu => k465 p7 hu a2 p8)
    let p10 := fun hu => k261 hu p9
    let p11 := of_not_ne (fun hu => k56 p5 p10 hu)
    let p12 := fun hu => k160 p7 hu
    let p13 := of_not_ne (fun hu => k400 a1 p12 hu a0)
    let p14 := fun hu => k189 hu p13
    let p15 := fun hu => k501 p11 hu a2 p14 p8
    let p16 := fun hu => k687 hu
    let p17 := of_not_ne (fun hu => k36 hu p15 p16)
    let p18 := fun hu => k216 p17 hu
    let p19 := fun hu => k759 hu a0 a2
    let p20 := of_not_ne (fun hu => k78 p18 p19 hu)
    let p21 := fun hu => k295 hu p20
    let p22 := of_not_ne (fun hu => k510 p4 hu p21 p19)
    let p23 := of_not_ne (fun hu => k611 p22 p19 hu p3)
    let p24 := fun hu => k296 p23 hu
    let p25 := fun hu => k265 p11 hu
    let p26 := of_not_ne (fun hu => k82 p24 hu p25)
    let p27 := fun hu => k118 hu p26
    let p28 := of_not_ne (fun hu => k5 p1 p27 hu)
    let p29 := fun hu => k213 p17 hu
    let p30 := fun hu => k689 hu
    let p31 := of_not_ne (fun hu => k50 p29 p30 hu)
    let p32 := fun hu => k224 hu p31
    let p33 := of_not_ne (fun hu => k486 p23 hu p25 p19)
    let p34 := fun hu => k39 p33 hu
    let p35 := of_not_ne (fun hu => k606 p32 p30 p34 hu)
    k116 p28 p35
  have k763 : c 23 ≠ 1 → c 1 ≠ 0 → c 22 ≠ 1 → c 3 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k108 hu a3
    let p1 := of_not_ne (fun hu => k321 a3 hu a0 a1)
    let p2 := fun hu => k723 hu
    let p3 := of_not_ne (fun hu => k315 p1 hu a2 p2)
    let p4 := fun hu => k126 a3 hu
    let p5 := of_not_ne (fun hu => k56 p4 a0 hu)
    let p6 := fun hu => k265 p5 hu
    let p7 := fun hu => k735 hu p6 p0
    let p8 := of_not_ne (fun hu => k611 p3 p7 hu p2)
    let p9 := fun hu => k296 p8 hu
    let p10 := of_not_ne (fun hu => k82 p9 hu p6)
    let p11 := fun hu => k118 hu p10
    let p12 := of_not_ne (fun hu => k5 p0 p11 hu)
    let p13 := fun hu => k699 hu p8 p6
    let p14 := fun hu => k689 hu
    let p15 := of_not_ne (fun hu => k50 p13 p14 hu)
    let p16 := fun hu => k224 hu p15
    let p17 := of_not_ne (fun hu => k486 p8 hu p6 p7)
    let p18 := fun hu => k39 p17 hu
    let p19 := of_not_ne (fun hu => k606 p16 p14 p18 hu)
    k116 p12 p19
  have k764 : c 38 ≠ 1 → c 38 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k86 hu a0 a1)
    let p1 := of_not_ne (fun hu => k762 hu p0 a1)
    let p2 := fun hu => k16 p1 hu
    let p3 := fun hu => k761 hu a1
    let p4 := fun hu => k96 hu p1
    let p5 := fun hu => k149 hu p0
    let p6 := fun hu => k723 hu
    let p7 := of_not_ne (fun hu => k13 p5 hu p6)
    let p8 := fun hu => k144 p7 hu
    let p9 := of_not_ne (fun hu => k758 hu a1)
    let p10 := of_not_ne (fun hu => k763 hu p4 p8 p9)
    let p11 := fun hu => k261 p10 hu
    let p12 := fun hu => k126 p9 hu
    let p13 := fun hu => k152 p1 hu
    let p14 := of_not_ne (fun hu => k518 p2 hu p3 p11 p12 p13)
    let p15 := fun hu => k104 p14 hu
    let p16 := fun hu => k502 hu p15 p4 p3
    let p17 := fun hu => k141 p7 hu
    let p18 := fun hu => k280 hu p0
    let p19 := of_not_ne (fun hu => k65 p18 p11 hu)
    k726 p16 p17 a0 p19 p3
  have k765 : c 6 = 0 → c 38 ≠ 2 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k758 hu a1)
    let p1 := fun hu => k10 p0 hu
    let p2 := fun hu => k16 a0 hu
    let p3 := fun hu => k761 hu a1
    let p4 := of_not_ne (fun hu => k764 hu a1)
    let p5 := fun hu => k281 hu p4
    let p6 := fun hu => k126 p0 hu
    let p7 := fun hu => k152 a0 hu
    let p8 := of_not_ne (fun hu => k518 p2 hu p3 p5 p6 p7)
    let p9 := fun hu => k104 p8 hu
    let p10 := fun hu => k723 hu
    let p11 := fun hu => k155 a0 hu
    let p12 := fun hu => k741 hu a1
    let p13 := fun hu => k745 hu p7 p11 p12
    let p14 := of_not_ne (fun hu => k421 p4 hu p10 p11 p13)
    let p15 := fun hu => k53 hu p14
    let p16 := fun hu => k204 hu p14
    let p17 := fun hu => k9 p0 hu
    k340 p1 p9 p15 p16 p17
  have k766 : c 24 ≠ 0 → c 20 ≠ 2 → c 38 ≠ 2 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k764 hu a2)
    let p1 := fun hu => k267 hu p0
    let p2 := of_not_ne (fun hu => k60 a0 p1 hu)
    let p3 := fun hu => k190 hu p2
    let p4 := fun hu => k286 hu p0
    let p5 := fun hu => k741 hu a2
    let p6 := of_not_ne (fun hu => k758 hu a2)
    let p7 := of_not_ne (fun hu => k716 hu p3 a1 p4 p5 p6)
    let p8 := fun hu => k765 hu a2
    let p9 := fun hu => k281 hu p0
    let p10 := fun hu => k465 hu p9 a2 a0
    let p11 := of_not_ne (fun hu => k15 p8 hu p10)
    k717 p7 p11
  have k767 : c 20 ≠ 2 → c 38 ≠ 2 → False := fun a0 a1 =>
    let p0 := fun hu => k741 hu a1
    let p1 := of_not_ne (fun hu => k766 hu a0 a1)
    let p2 := fun hu => k188 hu p1
    let p3 := of_not_ne (fun hu => k764 hu a1)
    let p4 := fun hu => k286 hu p3
    let p5 := fun hu => k532 hu p0 p2 p4
    let p6 := of_not_ne (fun hu => k48 p5 hu a0)
    let p7 := fun hu => k253 p6 hu
    let p8 := fun hu => k573 hu p0 p2
    let p9 := of_not_ne (fun hu => k81 hu p7 p8)
    let p10 := fun hu => k299 p9 hu
    let p11 := of_not_ne (fun hu => k758 hu a1)
    let p12 := of_not_ne (fun hu => k536 p6 hu p11)
    let p13 := fun hu => k212 p12 hu
    k596 p10 p13
  have k768 : c 38 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k765 hu a0
    let p1 := fun hu => k761 hu a0
    let p2 := of_not_ne (fun hu => k764 hu a0)
    let p3 := fun hu => k150 hu p2
    let p4 := fun hu => k723 hu
    let p5 := of_not_ne (fun hu => k13 hu p3 p4)
    let p6 := fun hu => k140 p5 hu
    let p7 := of_not_ne (fun hu => k758 hu a0)
    let p8 := fun hu => k123 p7 hu
    let p9 := of_not_ne (fun hu => k767 hu a0)
    let p10 := fun hu => k120 p7 hu
    let p11 := fun hu => k286 hu p2
    let p12 := of_not_ne (fun hu => k537 p9 hu p10 p11)
    let p13 := fun hu => k242 hu p12
    let p14 := of_not_ne (fun hu => k44 p8 hu p13)
    let p15 := fun hu => k235 hu p14
    let p16 := of_not_ne (fun hu => k41 p6 p15 hu)
    let p17 := fun hu => k172 hu p16
    let p18 := of_not_ne (fun hu => k19 hu p1 p17)
    let p19 := fun hu => k164 p18 hu
    let p20 := fun hu => k685 hu
    let p21 := of_not_ne (fun hu => k25 p19 hu p20)
    let p22 := fun hu => k153 hu p21
    let p23 := fun hu => k99 hu p18
    let p24 := fun hu => k103 hu p14
    let p25 := of_not_ne (fun hu => k2 p23 p24 hu)
    let p26 := fun hu => k98 p25 hu
    k15 p0 p22 p26
  have k769 : c 24 = 2 → False := fun a0 =>
    let p0 := fun hu => k268 a0 hu
    k768 p0
  have k770 : c 28 = 2 → False := fun a0 =>
    let p0 := fun hu => k282 a0 hu
    k768 p0
  have k771 : c 31 = 2 → False := fun a0 =>
    let p0 := fun hu => k251 hu a0
    let p1 := fun hu => k287 a0 hu
    k767 p0 p1
  have k772 : c 34 = 1 → c 33 ≠ 0 → c 2 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k294 hu a0
    let p1 := of_not_ne (fun hu => k74 a1 p0 hu)
    let p2 := of_not_ne (fun hu => k735 a0 hu a2)
    k298 p1 p2
  have k773 : c 8 = 0 → c 1 ≠ 1 → c 6 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k164 a0 hu
    let p1 := fun hu => k685 hu
    let p2 := of_not_ne (fun hu => k25 p0 hu p1)
    let p3 := fun hu => k153 hu p2
    let p4 := fun hu => k99 hu a0
    let p5 := of_not_ne (fun hu => k2 p4 a1 hu)
    let p6 := fun hu => k98 p5 hu
    k15 a2 p3 p6
  have k774 : c 33 ≠ 0 → c 8 ≠ 0 → c 17 ≠ 1 → c 2 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k772 hu a0 a3
    let p1 := fun hu => k723 hu
    let p2 := fun hu => k611 hu p0 a0 p1
    let p3 := of_not_ne (fun hu => k41 p2 a2 hu)
    let p4 := fun hu => k239 p3 hu
    let p5 := of_not_ne (fun hu => k78 hu p0 p4)
    let p6 := fun hu => k216 hu p5
    let p7 := fun hu => k172 hu p3
    let p8 := of_not_ne (fun hu => k19 a1 hu p7)
    let p9 := fun hu => k168 p8 hu
    let p10 := fun hu => k687 hu
    k36 p6 p9 p10
  have k775 : c 33 = 0 → c 3 = 0 → False := fun a0 a1 =>
    let p0 := fun hu => k108 hu a1
    let p1 := fun hu => k296 a0 hu
    let p2 := fun hu => k126 a1 hu
    let p3 := fun hu => k277 hu a0
    let p4 := fun hu => k770 hu
    let p5 := of_not_ne (fun hu => k65 p3 hu p4)
    let p6 := fun hu => k261 hu p5
    let p7 := of_not_ne (fun hu => k56 p2 p6 hu)
    let p8 := fun hu => k265 p7 hu
    let p9 := of_not_ne (fun hu => k82 p1 hu p8)
    let p10 := fun hu => k118 hu p9
    let p11 := of_not_ne (fun hu => k5 p0 p10 hu)
    let p12 := fun hu => k699 hu a0 p8
    let p13 := fun hu => k689 hu
    let p14 := of_not_ne (fun hu => k50 p12 p13 hu)
    let p15 := fun hu => k224 hu p14
    let p16 := fun hu => k232 hu p9
    let p17 := of_not_ne (fun hu => k606 p15 p13 p16 hu)
    k116 p11 p17
  have k776 : c 20 ≠ 2 → c 31 ≠ 1 → c 3 = 0 → c 24 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k771 hu
    let p1 := of_not_ne (fun hu => k70 hu a1 p0)
    let p2 := fun hu => k249 hu p1
    let p3 := of_not_ne (fun hu => k48 p2 hu a0)
    let p4 := of_not_ne (fun hu => k536 p3 hu a2)
    let p5 := fun hu => k188 hu a3
    let p6 := fun hu => k132 hu a3
    let p7 := fun hu => k710 hu p6
    let p8 := of_not_ne (fun hu => k716 p5 hu a0 a1 p7 a2)
    let p9 := fun hu => k31 hu p8
    let p10 := of_not_ne (fun hu => k430 p1 hu a0 p9)
    let p11 := fun hu => k299 p10 hu
    let p12 := of_not_ne (fun hu => k596 p11 hu)
    k212 p4 p12
  have k777 : c 18 = 1 → c 3 = 0 → c 6 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k103 hu a0
    let p1 := fun hu => k773 hu p0 a2
    let p2 := fun hu => k235 hu a0
    let p3 := fun hu => k108 hu a1
    let p4 := of_not_ne (fun hu => k774 hu p1 p2 p3)
    k775 p4 a1
  have k778 : c 3 = 0 → c 13 ≠ 0 → c 24 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k123 a0 hu
    let p1 := fun hu => k155 hu a2
    let p2 := fun hu => k777 hu a0 p1
    let p3 := of_not_ne (fun hu => k44 p0 p2 hu)
    let p4 := fun hu => k242 p3 hu
    let p5 := fun hu => k775 hu a0
    let p6 := fun hu => k108 hu a0
    let p7 := fun hu => k772 hu p5 p6
    let p8 := fun hu => k722 p1 hu
    let p9 := fun hu => k611 hu p7 p5 p8
    let p10 := of_not_ne (fun hu => k315 p3 p9 hu p8)
    let p11 := fun hu => k258 p10 hu
    let p12 := fun hu => k537 hu p4 a1 p11
    k776 p12 p11 a0 a2
  have k779 : c 18 = 2 → c 17 ≠ 0 → c 2 ≠ 0 → c 13 ≠ 0 → c 24 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k132 hu a4
    let p1 := fun hu => k710 hu p0
    let p2 := fun hu => k188 hu a4
    let p3 := fun hu => k155 hu a4
    let p4 := fun hu => k722 p3 hu
    let p5 := of_not_ne (fun hu => k315 a0 a1 hu p4)
    let p6 := fun hu => k258 p5 hu
    let p7 := fun hu => k532 hu p1 p2 p6
    let p8 := fun hu => k778 hu a3 a4
    let p9 := fun hu => k125 hu a0
    let p10 := of_not_ne (fun hu => k8 p8 hu p9)
    let p11 := fun hu => k121 p10 hu
    let p12 := of_not_ne (fun hu => k32 a3 p11 hu)
    let p13 := fun hu => k202 p12 hu
    let p14 := of_not_ne (fun hu => k48 p7 hu p13)
    let p15 := fun hu => k253 p14 hu
    let p16 := fun hu => k573 hu p1 p2
    let p17 := of_not_ne (fun hu => k81 hu p15 p16)
    let p18 := fun hu => k109 hu p10
    let p19 := of_not_ne (fun hu => k5 a2 p18 hu)
    let p20 := fun hu => k116 p19 hu
    let p21 := fun hu => k119 p19 hu
    let p22 := fun hu => k127 p10 hu
    let p23 := of_not_ne (fun hu => k578 p20 hu p21 p22 p7 p8)
    let p24 := fun hu => k212 p23 hu
    let p25 := of_not_ne (fun hu => k596 hu p24)
    k299 p17 p25
  have k780 : c 20 = 1 → c 2 ≠ 0 → c 13 ≠ 0 → c 35 ≠ 2 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k201 hu a0
    let p1 := of_not_ne (fun hu => k32 a2 p0 hu)
    let p2 := fun hu => k175 hu p1
    let p3 := fun hu => k531 hu p2 a1
    let p4 := fun hu => k207 hu a0
    let p5 := of_not_ne (fun hu => k35 p3 p4 hu)
    let p6 := fun hu => k253 a0 hu
    let p7 := of_not_ne (fun hu => k81 hu p6 a3)
    let p8 := fun hu => k299 p7 hu
    let p9 := of_not_ne (fun hu => k596 p8 hu)
    k212 p5 p9
  have k781 : c 1 ≠ 1 → c 1 ≠ 0 → c 18 ≠ 1 → c 33 ≠ 0 → c 2 ≠ 0 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k773 hu a0 a5
    let p1 := of_not_ne (fun hu => k2 a1 a0 hu)
    let p2 := fun hu => k101 p1 hu
    let p3 := of_not_ne (fun hu => k19 p0 hu p2)
    let p4 := of_not_ne (fun hu => k774 a3 p0 hu a4)
    k171 p3 p4
  have k782 : c 20 = 2 → c 1 = 1 → c 33 ≠ 0 → c 2 ≠ 0 → c 3 ≠ 0 → c 13 ≠ 0 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k202 hu a0
    let p1 := of_not_ne (fun hu => k32 a5 hu p0)
    let p2 := fun hu => k121 hu p1
    let p3 := of_not_ne (fun hu => k8 a4 p2 hu)
    let p4 := fun hu => k128 p3 hu
    let p5 := of_not_ne (fun hu => k381 a1 hu a6 p4)
    let p6 := fun hu => k278 p5 hu
    let p7 := of_not_ne (fun hu => k74 a2 p6 hu)
    let p8 := fun hu => k110 hu p3
    let p9 := of_not_ne (fun hu => k5 a3 hu p8)
    let p10 := fun hu => k106 a1 hu
    let p11 := of_not_ne (fun hu => k317 p9 a4 hu p10)
    k298 p7 p11
  have k783 : c 1 = 1 → c 33 ≠ 0 → c 2 ≠ 0 → c 13 ≠ 0 → c 24 = 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k155 hu a4
    let p1 := fun hu => k778 hu a3 a4
    let p2 := fun hu => k132 hu a4
    let p3 := fun hu => k710 hu p2
    let p4 := fun hu => k188 hu a4
    let p5 := fun hu => k573 hu p3 p4
    let p6 := fun hu => k780 hu a2 a3 p5
    let p7 := fun hu => k782 hu a0 a1 a2 p1 a3 p0
    let p8 := of_not_ne (fun hu => k48 hu p6 p7)
    let p9 := of_not_ne (fun hu => k532 p8 p3 p4 hu)
    let p10 := fun hu => k772 hu a1 a2
    let p11 := fun hu => k722 p0 hu
    let p12 := fun hu => k611 hu p10 a1 p11
    let p13 := of_not_ne (fun hu => k607 p9 hu p12 p7 p1 p11)
    let p14 := fun hu => k121 hu p13
    let p15 := of_not_ne (fun hu => k8 p1 p14 hu)
    let p16 := fun hu => k128 p15 hu
    let p17 := of_not_ne (fun hu => k381 a0 hu p0 p16)
    let p18 := fun hu => k278 p17 hu
    let p19 := of_not_ne (fun hu => k74 a1 p18 hu)
    let p20 := fun hu => k110 hu p15
    let p21 := of_not_ne (fun hu => k5 a2 hu p20)
    let p22 := fun hu => k106 a0 hu
    let p23 := of_not_ne (fun hu => k317 p21 p1 hu p22)
    k298 p19 p23
  have k784 : c 33 ≠ 0 → c 2 ≠ 0 → c 13 ≠ 0 → c 24 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k783 hu a0 a1 a2 a3
    let p1 := fun hu => k155 hu a3
    let p2 := fun hu => k773 hu p0 p1
    let p3 := of_not_ne (fun hu => k774 a0 p2 hu a1)
    let p4 := fun hu => k235 p3 hu
    let p5 := of_not_ne (fun hu => k781 p0 hu p4 a0 a1 p1)
    let p6 := fun hu => k772 hu a0 a1
    let p7 := fun hu => k722 p1 hu
    let p8 := fun hu => k611 hu p6 a0 p7
    let p9 := fun hu => k779 hu p8 a1 a2 a3
    let p10 := of_not_ne (fun hu => k44 hu p4 p9)
    k102 p5 p10
  have k785 : c 36 ≠ 2 → c 33 = 0 → c 2 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k296 a1 hu
    let p1 := of_not_ne (fun hu => k82 p0 hu a0)
    let p2 := fun hu => k118 hu p1
    let p3 := of_not_ne (fun hu => k5 a2 p2 hu)
    let p4 := fun hu => k699 hu a1 a0
    let p5 := fun hu => k689 hu
    let p6 := of_not_ne (fun hu => k50 p4 p5 hu)
    let p7 := fun hu => k224 hu p6
    let p8 := fun hu => k232 hu p1
    let p9 := of_not_ne (fun hu => k606 p7 p5 p8 hu)
    k116 p3 p9
  have k786 : c 8 ≠ 1 → c 3 = 2 → c 23 ≠ 1 → c 5 = 1 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k729 hu a4 a3 a0)
    k739 a1 p0 a2 a0
  have k787 : c 2 ≠ 0 → c 13 ≠ 0 → c 24 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k784 hu a0 a1 a2)
    let p1 := fun hu => k277 hu p0
    let p2 := fun hu => k770 hu
    let p3 := of_not_ne (fun hu => k65 p1 hu p2)
    let p4 := fun hu => k261 hu p3
    let p5 := fun hu => k778 hu a1 a2
    let p6 := of_not_ne (fun hu => k785 hu p0 a0 p5)
    let p7 := fun hu => k265 hu p6
    let p8 := of_not_ne (fun hu => k56 hu p4 p7)
    let p9 := fun hu => k105 hu p8
    let p10 := fun hu => k155 hu a2
    let p11 := fun hu => k331 hu p10 p4 p2
    let p12 := of_not_ne (fun hu => k2 p9 hu p11)
    let p13 := fun hu => k119 hu p6
    let p14 := of_not_ne (fun hu => k5 a0 hu p13)
    let p15 := fun hu => k109 p14 hu
    let p16 := of_not_ne (fun hu => k8 p5 p15 hu)
    let p17 := fun hu => k146 hu p0
    let p18 := fun hu => k722 p10 hu
    let p19 := of_not_ne (fun hu => k13 p17 hu p18)
    let p20 := fun hu => k76 p0 hu
    let p21 := of_not_ne (fun hu => k786 hu p16 p4 p19 p20)
    k100 p12 p21
  have k788 : c 3 = 2 → c 1 ≠ 2 → c 23 ≠ 1 → c 5 = 1 → c 33 ≠ 2 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k128 a0 hu
    let p1 := of_not_ne (fun hu => k56 hu a2 p0)
    let p2 := fun hu => k105 hu p1
    let p3 := of_not_ne (fun hu => k786 hu a0 a2 a3 a4)
    let p4 := fun hu => k100 hu p3
    k2 p2 p4 a1
  have k789 : c 33 = 0 → c 9 ≠ 0 → c 2 ≠ 2 → c 3 ≠ 0 → c 13 ≠ 0 → c 6 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k277 hu a0
    let p1 := fun hu => k770 hu
    let p2 := of_not_ne (fun hu => k65 p0 hu p1)
    let p3 := fun hu => k261 hu p2
    let p4 := fun hu => k331 hu a5 p3 p1
    let p5 := fun hu => k146 hu a0
    let p6 := fun hu => k715 a3 hu
    let p7 := of_not_ne (fun hu => k13 p5 hu p6)
    let p8 := fun hu => k76 a0 hu
    let p9 := fun hu => k788 hu p4 p3 p7 p8
    let p10 := of_not_ne (fun hu => k8 a3 hu p9)
    let p11 := fun hu => k109 hu p10
    let p12 := of_not_ne (fun hu => k5 hu p11 a2)
    let p13 := fun hu => k144 p7 hu
    let p14 := fun hu => k121 p10 hu
    let p15 := of_not_ne (fun hu => k32 a4 p14 hu)
    let p16 := fun hu => k205 p15 hu
    let p17 := of_not_ne (fun hu => k52 hu p13 p16)
    let p18 := fun hu => k257 p17 hu
    let p19 := fun hu => k771 hu
    let p20 := of_not_ne (fun hu => k70 p18 hu p19)
    let p21 := fun hu => k250 hu p20
    let p22 := fun hu => k202 p15 hu
    let p23 := of_not_ne (fun hu => k48 hu p21 p22)
    let p24 := fun hu => k252 p23 hu
    let p25 := of_not_ne (fun hu => k444 hu p24 p22 p14 a3 a2)
    let p26 := of_not_ne (fun hu => k445 p12 p25 hu)
    let p27 := fun hu => k689 hu
    let p28 := of_not_ne (fun hu => k504 p26 hu p27)
    let p29 := of_not_ne (fun hu => k697 a0 p22 p24 p14 hu a3)
    k233 p28 p29
  have k790 : c 22 ≠ 1 → c 22 ≠ 2 → c 20 ≠ 2 → c 18 ≠ 1 → c 33 ≠ 0 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := of_not_ne (fun hu => k52 hu a0 a1)
    let p1 := fun hu => k257 p0 hu
    let p2 := fun hu => k771 hu
    let p3 := of_not_ne (fun hu => k70 p1 hu p2)
    let p4 := fun hu => k250 hu p3
    let p5 := of_not_ne (fun hu => k48 hu p4 a2)
    let p6 := fun hu => k240 hu p0
    let p7 := of_not_ne (fun hu => k44 p6 a3 hu)
    let p8 := of_not_ne (fun hu => k733 p7 a4 a5 a0 hu)
    k252 p5 p8
  have k791 : c 33 ≠ 1 → c 14 ≠ 2 → c 8 ≠ 1 → c 20 ≠ 0 → c 17 ≠ 0 → c 23 ≠ 1 → c 33 ≠ 0 → c 2 ≠ 1 → c 3 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let p0 := of_not_ne (fun hu => k74 a6 a0 hu)
    let p1 := fun hu => k298 p0 hu
    let p2 := of_not_ne (fun hu => k578 hu a1 p1 a5 a3 a8)
    let p3 := fun hu => k148 hu p0
    let p4 := of_not_ne (fun hu => k579 p2 a7 p1 a4 p3 hu)
    let p5 := fun hu => k167 hu p4
    let p6 := of_not_ne (fun hu => k19 p5 a2 hu)
    let p7 := fun hu => k216 p4 hu
    let p8 := fun hu => k332 hu a0 p7 p3
    let p9 := of_not_ne (fun hu => k41 a4 p8 hu)
    k172 p6 p9
  have k792 : c 3 = 1 → c 23 ≠ 1 → c 13 ≠ 0 → c 24 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k132 hu a3
    let p1 := fun hu => k710 hu p0
    let p2 := fun hu => k188 hu a3
    let p3 := fun hu => k121 a0 hu
    let p4 := of_not_ne (fun hu => k32 a2 p3 hu)
    let p5 := fun hu => k205 p4 hu
    let p6 := fun hu => k202 p4 hu
    let p7 := fun hu => k124 a0 hu
    let p8 := of_not_ne (fun hu => k787 hu a2 a3)
    let p9 := fun hu => k111 p8 hu
    let p10 := fun hu => k7 p8 hu
    let p11 := fun hu => k9 hu a0
    let p12 := fun hu => k155 hu a3
    let p13 := fun hu => k789 hu p9 p10 p11 a2 p12
    let p14 := of_not_ne (fun hu => k790 hu p5 p6 p7 p13 p11)
    let p15 := fun hu => k258 p14 hu
    let p16 := fun hu => k532 hu p1 p2 p15
    let p17 := of_not_ne (fun hu => k48 p16 hu p6)
    let p18 := fun hu => k253 p17 hu
    let p19 := fun hu => k573 hu p1 p2
    let p20 := of_not_ne (fun hu => k81 hu p18 p19)
    let p21 := fun hu => k299 p20 hu
    let p22 := fun hu => k53 hu p14
    let p23 := fun hu => k715 p11 hu
    let p24 := fun hu => k333 hu p7 p22 p23
    let p25 := fun hu => k770 hu
    let p26 := fun hu => k331 hu p12 a1 p25
    let p27 := fun hu => k621 hu p7 p24 p26
    let p28 := fun hu => k144 hu p14
    let p29 := of_not_ne (fun hu => k757 p27 p11 p16 p15 hu p28 p19 p12 p24)
    let p30 := fun hu => k278 p29 hu
    let p31 := fun hu => k109 hu a0
    let p32 := of_not_ne (fun hu => k791 p30 hu p27 p16 p24 a1 p13 p31 p11)
    let p33 := fun hu => k212 p32 hu
    k596 p21 p33
  have k793 : c 23 ≠ 1 → c 13 ≠ 0 → c 24 = 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k778 hu a1 a2
    let p1 := fun hu => k792 hu a0 a1 a2
    let p2 := of_not_ne (fun hu => k8 p0 p1 hu)
    let p3 := fun hu => k122 p2 hu
    let p4 := of_not_ne (fun hu => k32 a1 hu p3)
    let p5 := of_not_ne (fun hu => k787 hu a1 a2)
    let p6 := fun hu => k6 p5 hu
    let p7 := of_not_ne (fun hu => k338 p4 hu p6 p0)
    let p8 := fun hu => k180 p7 hu
    let p9 := of_not_ne (fun hu => k319 p8 p6 p0 p3 hu)
    let p10 := fun hu => k111 p5 hu
    let p11 := fun hu => k7 p5 hu
    let p12 := fun hu => k155 hu a2
    let p13 := fun hu => k789 hu p10 p11 p0 a1 p12
    let p14 := fun hu => k128 p2 hu
    let p15 := of_not_ne (fun hu => k56 hu a0 p14)
    let p16 := fun hu => k260 p15 hu
    let p17 := fun hu => k770 hu
    let p18 := of_not_ne (fun hu => k65 p16 hu p17)
    let p19 := fun hu => k278 p18 hu
    let p20 := of_not_ne (fun hu => k74 p13 p19 hu)
    let p21 := fun hu => k295 p20 hu
    let p22 := fun hu => k298 p20 hu
    let p23 := fun hu => k105 hu p15
    let p24 := fun hu => k204 p4 hu
    let p25 := fun hu => k178 p7 hu
    let p26 := fun hu => k722 p12 hu
    let p27 := fun hu => k316 hu p21 p22 a0 p23 p24 p25 p26
    let p28 := fun hu => k125 p2 hu
    let p29 := fun hu => k331 hu p12 a0 p17
    let p30 := of_not_ne (fun hu => k2 p23 hu p29)
    let p31 := fun hu => k100 p30 hu
    let p32 := fun hu => k502 hu p28 p23 p31
    let p33 := of_not_ne (fun hu => k577 p9 p27 p22 p32 p26 hu)
    let p34 := fun hu => k167 hu p33
    let p35 := of_not_ne (fun hu => k19 p34 p31 hu)
    let p36 := fun hu => k216 p33 hu
    let p37 := fun hu => k332 hu p19 p36 p26
    let p38 := of_not_ne (fun hu => k41 p32 p37 hu)
    k172 p35 p38
  have k794 : c 17 = 2 → c 34 ≠ 1 → c 8 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k239 a0 hu
    let p1 := of_not_ne (fun hu => k78 hu a1 p0)
    let p2 := fun hu => k216 hu p1
    let p3 := fun hu => k172 hu a0
    let p4 := of_not_ne (fun hu => k19 a2 hu p3)
    let p5 := fun hu => k168 p4 hu
    let p6 := fun hu => k687 hu
    k36 p2 p5 p6
  have k795 : c 13 ≠ 0 → c 24 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k793 hu a0 a1)
    let p1 := fun hu => k59 p0 hu
    let p2 := of_not_ne (fun hu => k787 hu a0 a1)
    let p3 := fun hu => k111 p2 hu
    let p4 := fun hu => k7 p2 hu
    let p5 := fun hu => k778 hu a0 a1
    let p6 := fun hu => k155 hu a1
    let p7 := fun hu => k789 hu p3 p4 p5 a0 p6
    let p8 := fun hu => k117 p2 hu
    let p9 := fun hu => k264 p0 hu
    let p10 := of_not_ne (fun hu => k82 p8 p9 hu)
    let p11 := fun hu => k298 hu p10
    let p12 := of_not_ne (fun hu => k74 p7 hu p11)
    let p13 := fun hu => k294 p12 hu
    let p14 := fun hu => k722 p6 hu
    let p15 := fun hu => k611 hu p13 p7 p14
    let p16 := fun hu => k106 hu p0
    let p17 := fun hu => k773 hu p16 p6
    let p18 := fun hu => k794 hu p13 p17
    let p19 := of_not_ne (fun hu => k41 p15 hu p18)
    let p20 := fun hu => k235 p19 hu
    let p21 := fun hu => k261 p0 hu
    let p22 := of_not_ne (fun hu => k572 p1 p20 hu p6 p5 p21)
    k713 p22 p17 p20 p18
  have k796 : c 33 = 1 → c 24 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k795 hu a1)
    let p1 := fun hu => k200 p0 hu
    let p2 := fun hu => k132 hu a1
    let p3 := fun hu => k710 hu p2
    let p4 := fun hu => k188 hu a1
    let p5 := fun hu => k573 hu p3 p4
    let p6 := fun hu => k278 hu a0
    let p7 := fun hu => k120 hu p0
    let p8 := fun hu => k77 a0 hu
    let p9 := fun hu => k714 hu p1 p5 p6 p7 p8
    let p10 := fun hu => k147 hu a0
    let p11 := fun hu => k155 hu a1
    let p12 := fun hu => k722 p11 hu
    let p13 := of_not_ne (fun hu => k13 hu p10 p12)
    let p14 := fun hu => k140 p13 hu
    let p15 := fun hu => k294 a0 hu
    let p16 := fun hu => k770 hu
    let p17 := of_not_ne (fun hu => k65 hu p6 p16)
    let p18 := fun hu => k260 hu p17
    let p19 := of_not_ne (fun hu => k56 p18 hu p9)
    let p20 := fun hu => k106 hu p19
    let p21 := fun hu => k773 hu p20 p11
    let p22 := fun hu => k794 hu p15 p21
    let p23 := of_not_ne (fun hu => k41 p14 hu p22)
    let p24 := fun hu => k235 p23 hu
    let p25 := of_not_ne (fun hu => k572 p9 p24 hu p11 p7 p6)
    k713 p25 p21 p24 p22
  have k797 : c 14 = 2 → c 24 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k795 hu a1)
    let p1 := fun hu => k200 p0 hu
    let p2 := fun hu => k208 a0 hu
    let p3 := of_not_ne (fun hu => k48 p1 hu p2)
    let p4 := fun hu => k212 a0 hu
    let p5 := of_not_ne (fun hu => k596 hu p4)
    let p6 := fun hu => k299 hu p5
    let p7 := fun hu => k132 hu a1
    let p8 := fun hu => k710 hu p7
    let p9 := fun hu => k188 hu a1
    let p10 := fun hu => k573 hu p8 p9
    let p11 := of_not_ne (fun hu => k81 p6 hu p10)
    k253 p3 p11
  have k798 : c 23 ≠ 1 → c 33 ≠ 0 → c 17 ≠ 0 → c 24 = 0 → False := fun a0 a1 a2 a3 =>
    let p0 := fun hu => k796 hu a3
    let p1 := fun hu => k797 hu a3
    let p2 := of_not_ne (fun hu => k795 hu a3)
    let p3 := fun hu => k200 p2 hu
    let p4 := fun hu => k120 hu p2
    let p5 := of_not_ne (fun hu => k74 a1 p0 hu)
    let p6 := fun hu => k298 p5 hu
    let p7 := fun hu => k317 hu p4 p6 a0
    let p8 := of_not_ne (fun hu => k791 p0 p1 hu p3 a2 a0 a1 p7 p4)
    let p9 := fun hu => k155 hu a3
    let p10 := fun hu => k770 hu
    let p11 := fun hu => k331 hu p9 a0 p10
    let p12 := of_not_ne (fun hu => k621 p8 hu a2 p11)
    let p13 := fun hu => k33 p2 hu
    let p14 := fun hu => k203 p2 hu
    let p15 := of_not_ne (fun hu => k336 p12 hu p13 p14)
    let p16 := fun hu => k100 hu p8
    let p17 := of_not_ne (fun hu => k2 hu p16 p11)
    let p18 := fun hu => k105 p17 hu
    let p19 := of_not_ne (fun hu => k56 p18 a0 hu)
    k128 p15 p19
  have k799 : c 33 ≠ 0 → c 17 ≠ 0 → c 24 = 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k798 hu a0 a1 a2)
    let p1 := fun hu => k59 p0 hu
    let p2 := fun hu => k106 hu p0
    let p3 := fun hu => k155 hu a2
    let p4 := fun hu => k773 hu p2 p3
    let p5 := fun hu => k264 p0 hu
    let p6 := fun hu => k796 hu a2
    let p7 := of_not_ne (fun hu => k74 a0 p6 hu)
    let p8 := fun hu => k298 p7 hu
    let p9 := of_not_ne (fun hu => k82 hu p5 p8)
    let p10 := fun hu => k117 hu p9
    let p11 := of_not_ne (fun hu => k774 a0 p4 hu p10)
    let p12 := fun hu => k235 p11 hu
    let p13 := of_not_ne (fun hu => k795 hu a2)
    let p14 := fun hu => k120 hu p13
    let p15 := fun hu => k261 p0 hu
    let p16 := of_not_ne (fun hu => k572 p1 p12 hu p3 p14 p15)
    let p17 := fun hu => k735 hu p8 p10
    let p18 := fun hu => k794 hu p17 p4
    k713 p16 p4 p12 p18
  have k800 : c 17 ≠ 0 → c 24 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k799 hu a0 a1)
    let p1 := fun hu => k76 p0 hu
    let p2 := fun hu => k146 hu p0
    let p3 := fun hu => k155 hu a1
    let p4 := fun hu => k722 p3 hu
    let p5 := of_not_ne (fun hu => k13 p2 hu p4)
    let p6 := of_not_ne (fun hu => k729 a0 p1 p5 hu)
    let p7 := of_not_ne (fun hu => k795 hu a1)
    let p8 := fun hu => k120 hu p7
    let p9 := fun hu => k277 hu p0
    let p10 := fun hu => k770 hu
    let p11 := of_not_ne (fun hu => k65 p9 hu p10)
    let p12 := fun hu => k261 hu p11
    let p13 := fun hu => k331 hu p3 p12 p10
    let p14 := fun hu => k788 hu p13 p12 p5 p1
    let p15 := of_not_ne (fun hu => k8 p8 hu p14)
    let p16 := fun hu => k124 p15 hu
    k621 p6 p16 a0 p13
  have k801 : c 33 = 0 → c 24 = 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k800 hu a1)
    let p1 := of_not_ne (fun hu => k795 hu a1)
    let p2 := fun hu => k203 p1 hu
    let p3 := fun hu => k155 hu a1
    let p4 := fun hu => k722 p3 hu
    let p5 := of_not_ne (fun hu => k333 p0 hu p2 p4)
    let p6 := fun hu => k33 p1 hu
    let p7 := of_not_ne (fun hu => k336 p5 hu p6 p2)
    let p8 := fun hu => k277 hu a0
    let p9 := fun hu => k770 hu
    let p10 := of_not_ne (fun hu => k65 p8 hu p9)
    let p11 := fun hu => k261 hu p10
    let p12 := fun hu => k331 hu p3 p11 p9
    let p13 := fun hu => k146 hu a0
    let p14 := of_not_ne (fun hu => k13 p13 hu p4)
    let p15 := fun hu => k76 a0 hu
    k788 p7 p12 p11 p14 p15
  have k802 : c 24 = 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k800 hu a0)
    let p1 := of_not_ne (fun hu => k795 hu a0)
    let p2 := fun hu => k203 p1 hu
    let p3 := fun hu => k155 hu a0
    let p4 := fun hu => k722 p3 hu
    let p5 := of_not_ne (fun hu => k333 p0 hu p2 p4)
    let p6 := fun hu => k103 hu p5
    let p7 := fun hu => k801 hu a0
    let p8 := of_not_ne (fun hu => k611 p0 hu p7 p4)
    let p9 := fun hu => k796 hu a0
    let p10 := of_not_ne (fun hu => k74 p7 p9 hu)
    let p11 := fun hu => k298 p10 hu
    let p12 := of_not_ne (fun hu => k735 p8 p11 hu)
    let p13 := fun hu => k117 p12 hu
    let p14 := of_not_ne (fun hu => k82 p13 hu p11)
    let p15 := fun hu => k264 hu p14
    let p16 := fun hu => k770 hu
    let p17 := fun hu => k331 hu p3 p15 p16
    let p18 := of_not_ne (fun hu => k2 hu p6 p17)
    let p19 := fun hu => k33 p1 hu
    let p20 := of_not_ne (fun hu => k336 p5 hu p19 p2)
    let p21 := fun hu => k128 p20 hu
    let p22 := of_not_ne (fun hu => k56 hu p15 p21)
    k105 p18 p22
  have k803 : c 24 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k802 hu
    let p1 := fun hu => k769 hu
    k60 p0 a0 p1
  have k804 : c 4 = 1 → False := fun a0 =>
    let p0 := fun hu => k133 a0 hu
    k803 p0
  have k805 : c 6 = 1 → False := fun a0 =>
    let p0 := fun hu => k156 a0 hu
    k803 p0
  have k806 : c 12 = 1 → False := fun a0 =>
    let p0 := fun hu => k189 a0 hu
    k803 p0
  have k807 : c 3 = 2 → c 5 = 1 → c 36 ≠ 2 → c 1 ≠ 2 → c 23 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k125 a0 hu
    let p1 := fun hu => k144 a1 hu
    let p2 := fun hu => k10 hu a0
    let p3 := fun hu => k128 a0 hu
    let p4 := of_not_ne (fun hu => k56 hu a4 p3)
    let p5 := fun hu => k105 hu p4
    let p6 := fun hu => k806 hu
    let p7 := of_not_ne (fun hu => k431 hu p0 p1 p2 a4 a2 p5 p6)
    let p8 := fun hu => k317 hu p2 a2 a4
    let p9 := fun hu => k110 hu a0
    let p10 := of_not_ne (fun hu => k5 hu p8 p9)
    let p11 := fun hu => k117 p10 hu
    let p12 := of_not_ne (fun hu => k82 p11 hu a2)
    let p13 := fun hu => k232 hu p12
    let p14 := of_not_ne (fun hu => k2 p5 hu a3)
    let p15 := fun hu => k100 p14 hu
    let p16 := fun hu => k502 hu p0 p5 p15
    let p17 := fun hu => k14 a1 hu
    let p18 := of_not_ne (fun hu => k577 p7 p13 a2 p16 p17 hu)
    let p19 := fun hu => k167 hu p18
    let p20 := fun hu => k141 a1 hu
    let p21 := of_not_ne (fun hu => k41 p16 p20 hu)
    let p22 := fun hu => k172 hu p21
    k19 p19 p15 p22
  have k808 : c 8 = 0 → c 17 ≠ 0 → c 22 ≠ 1 → c 36 ≠ 2 → c 23 ≠ 1 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k723 hu
    let p1 := fun hu => k315 hu a1 a2 p0
    let p2 := fun hu => k99 hu a0
    let p3 := fun hu => k763 a4 p2 a2 hu
    let p4 := fun hu => k806 hu
    let p5 := of_not_ne (fun hu => k431 hu p1 a2 p3 a4 a3 p2 p4)
    let p6 := fun hu => k317 hu p3 a3 a4
    let p7 := fun hu => k167 a0 hu
    k579 p5 p6 a3 a1 p0 p7
  have k809 : c 17 ≠ 0 → c 5 = 1 → c 36 ≠ 2 → c 1 ≠ 2 → c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k144 a1 hu
    let p1 := fun hu => k808 hu a0 p0 a2 a4
    let p2 := fun hu => k141 a1 hu
    let p3 := of_not_ne (fun hu => k774 a5 p1 p2 hu)
    let p4 := fun hu => k108 p3 hu
    let p5 := fun hu => k807 hu a1 a2 a3 a4
    let p6 := of_not_ne (fun hu => k8 p4 hu p5)
    let p7 := of_not_ne (fun hu => k41 a0 p2 hu)
    let p8 := fun hu => k172 hu p7
    let p9 := of_not_ne (fun hu => k19 p1 hu p8)
    let p10 := of_not_ne (fun hu => k621 p9 hu a0 a3)
    k124 p6 p10
  have k810 : c 5 = 1 → c 36 ≠ 2 → c 1 ≠ 2 → c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := of_not_ne (fun hu => k809 hu a0 a1 a2 a3 a4)
    let p1 := fun hu => k14 a0 hu
    let p2 := of_not_ne (fun hu => k611 p0 hu a4 p1)
    let p3 := of_not_ne (fun hu => k735 p2 a1 hu)
    let p4 := fun hu => k108 p3 hu
    let p5 := fun hu => k807 hu a0 a1 a2 a3
    let p6 := of_not_ne (fun hu => k8 p4 hu p5)
    let p7 := fun hu => k124 p6 hu
    let p8 := of_not_ne (fun hu => k333 p0 p7 hu p1)
    let p9 := fun hu => k203 hu p8
    let p10 := fun hu => k121 p6 hu
    let p11 := of_not_ne (fun hu => k32 p9 p10 hu)
    let p12 := fun hu => k144 a0 hu
    let p13 := fun hu => k54 p8 hu
    let p14 := of_not_ne (fun hu => k790 p12 p13 hu p7 a4 p4)
    k202 p11 p14
  have k811 : c 3 = 1 → c 22 ≠ 1 → c 3 ≠ 0 → c 33 ≠ 1 → c 1 ≠ 2 → c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := of_not_ne (fun hu => k74 a6 a3 hu)
    let p1 := fun hu => k298 p0 hu
    let p2 := fun hu => k810 hu p1 a4 a5 a6
    let p3 := fun hu => k148 hu p0
    let p4 := of_not_ne (fun hu => k13 hu p2 p3)
    let p5 := fun hu => k140 p4 hu
    let p6 := fun hu => k808 hu p5 a1 p1 a5
    let p7 := fun hu => k124 a0 hu
    let p8 := fun hu => k621 hu p7 p5 a4
    let p9 := of_not_ne (fun hu => k19 p6 p8 hu)
    let p10 := fun hu => k172 p9 hu
    let p11 := of_not_ne (fun hu => k41 p5 hu p10)
    let p12 := fun hu => k315 hu p5 a1 p3
    let p13 := of_not_ne (fun hu => k44 hu p7 p12)
    let p14 := fun hu => k102 hu p13
    let p15 := fun hu => k806 hu
    let p16 := of_not_ne (fun hu => k431 hu p12 a1 a2 a5 p1 p14 p15)
    let p17 := fun hu => k109 hu a0
    let p18 := of_not_ne (fun hu => k579 p16 p17 p1 p5 p3 hu)
    let p19 := fun hu => k216 p18 hu
    k332 p11 a3 p19 p3
  have k812 : c 22 ≠ 1 → c 8 ≠ 0 → c 3 ≠ 0 → c 33 ≠ 1 → c 1 ≠ 2 → c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 a6 =>
    let p0 := fun hu => k811 hu a0 a2 a3 a4 a5 a6
    let p1 := of_not_ne (fun hu => k8 a2 p0 hu)
    let p2 := fun hu => k128 p1 hu
    let p3 := of_not_ne (fun hu => k56 hu a5 p2)
    let p4 := fun hu => k105 hu p3
    let p5 := of_not_ne (fun hu => k2 p4 hu a4)
    let p6 := fun hu => k100 p5 hu
    let p7 := of_not_ne (fun hu => k19 a1 p6 hu)
    let p8 := of_not_ne (fun hu => k74 a6 a3 hu)
    let p9 := fun hu => k298 p8 hu
    let p10 := fun hu => k810 hu p9 a4 a5 a6
    let p11 := fun hu => k148 hu p8
    let p12 := of_not_ne (fun hu => k13 hu p10 p11)
    let p13 := fun hu => k140 p12 hu
    let p14 := fun hu => k125 p1 hu
    let p15 := fun hu => k806 hu
    let p16 := of_not_ne (fun hu => k431 hu p14 a0 a2 a5 p9 p4 p15)
    let p17 := fun hu => k317 hu a2 p9 a5
    let p18 := of_not_ne (fun hu => k579 p16 p17 p9 p13 p11 hu)
    let p19 := fun hu => k216 p18 hu
    let p20 := fun hu => k332 hu a3 p19 p11
    let p21 := of_not_ne (fun hu => k41 p13 p20 hu)
    k172 p7 p21
  have k813 : c 22 = 1 → c 3 ≠ 0 → c 33 ≠ 1 → c 1 ≠ 2 → c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 a5 =>
    let p0 := fun hu => k241 hu a0
    let p1 := fun hu => k53 hu a0
    let p2 := of_not_ne (fun hu => k74 a5 a2 hu)
    let p3 := fun hu => k148 hu p2
    let p4 := fun hu => k333 hu p0 p1 p3
    let p5 := fun hu => k621 hu p0 p4 a3
    let p6 := fun hu => k258 a0 hu
    let p7 := fun hu => k771 hu
    let p8 := of_not_ne (fun hu => k70 hu p6 p7)
    let p9 := fun hu => k249 hu p8
    let p10 := fun hu => k298 p2 hu
    let p11 := fun hu => k317 hu a1 p10 a4
    let p12 := of_not_ne (fun hu => k791 a2 hu p5 p9 p4 a4 a5 p11 a1)
    let p13 := fun hu => k204 hu a0
    let p14 := fun hu => k806 hu
    let p15 := of_not_ne (fun hu => k608 p8 a4 a1 p14 p10 hu)
    let p16 := fun hu => k63 hu p15
    let p17 := fun hu => k116 hu p15
    k446 p12 p13 p16 a1 p17
  have k814 : c 3 ≠ 0 → c 33 ≠ 1 → c 1 ≠ 2 → c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 a4 =>
    let p0 := fun hu => k813 hu a0 a1 a2 a3 a4
    let p1 := of_not_ne (fun hu => k74 a4 a1 hu)
    let p2 := fun hu => k298 p1 hu
    let p3 := fun hu => k810 hu p2 a2 a3 a4
    let p4 := fun hu => k148 hu p1
    let p5 := of_not_ne (fun hu => k13 hu p3 p4)
    let p6 := fun hu => k140 p5 hu
    let p7 := fun hu => k808 hu p6 p0 p2 a3
    k812 p0 p7 a0 a1 a2 a3 a4
  have k815 : c 33 ≠ 1 → c 6 ≠ 0 → c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k74 a3 a0 hu)
    let p1 := fun hu => k279 hu p0
    let p2 := fun hu => k331 hu a1 a2 p1
    let p3 := of_not_ne (fun hu => k814 hu a0 p2 a2 a3)
    let p4 := fun hu => k123 p3 hu
    let p5 := fun hu => k777 hu p3 a1
    let p6 := of_not_ne (fun hu => k44 p4 p5 hu)
    let p7 := fun hu => k298 p0 hu
    let p8 := fun hu => k810 hu p7 p2 a2 a3
    let p9 := fun hu => k148 hu p0
    let p10 := of_not_ne (fun hu => k13 hu p8 p9)
    let p11 := fun hu => k140 p10 hu
    let p12 := of_not_ne (fun hu => k315 p6 p11 hu p9)
    let p13 := fun hu => k258 p12 hu
    let p14 := fun hu => k242 p6 hu
    let p15 := fun hu => k804 hu
    let p16 := fun hu => k769 hu
    let p17 := fun hu => k626 p3 hu p13 p14 p15 p16
    let p18 := fun hu => k771 hu
    k70 p17 p13 p18
  have k816 : c 3 = 0 → c 17 ≠ 0 → c 6 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := fun hu => k123 a0 hu
    let p1 := fun hu => k777 hu a0 a2
    let p2 := of_not_ne (fun hu => k44 p0 p1 hu)
    let p3 := fun hu => k722 a2 hu
    let p4 := of_not_ne (fun hu => k315 p2 a1 hu p3)
    let p5 := fun hu => k258 p4 hu
    let p6 := fun hu => k242 p2 hu
    let p7 := fun hu => k804 hu
    let p8 := fun hu => k769 hu
    let p9 := fun hu => k626 a0 hu p5 p6 p7 p8
    let p10 := fun hu => k771 hu
    k70 p9 p5 p10
  have k817 : c 6 ≠ 0 → c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k815 hu a0 a1 a2)
    let p1 := fun hu => k294 p0 hu
    let p2 := fun hu => k722 a0 hu
    let p3 := fun hu => k611 hu p1 a2 p2
    let p4 := fun hu => k816 hu p3 a0
    let p5 := fun hu => k278 hu p0
    let p6 := fun hu => k770 hu
    let p7 := of_not_ne (fun hu => k65 hu p5 p6)
    let p8 := fun hu => k260 hu p7
    let p9 := of_not_ne (fun hu => k56 p8 a1 hu)
    let p10 := fun hu => k128 hu p9
    let p11 := of_not_ne (fun hu => k8 p4 hu p10)
    let p12 := fun hu => k121 p11 hu
    let p13 := fun hu => k571 p9 hu p1 p3 p2 p4
    let p14 := fun hu => k607 hu p12 p3 p13 p4 p2
    let p15 := fun hu => k771 hu
    let p16 := of_not_ne (fun hu => k70 hu p14 p15)
    let p17 := fun hu => k806 hu
    let p18 := fun hu => k265 p9 hu
    let p19 := fun hu => k297 p0 hu
    let p20 := of_not_ne (fun hu => k82 hu p19 p18)
    let p21 := fun hu => k117 hu p20
    let p22 := fun hu => k317 hu p4 p18 a1
    let p23 := of_not_ne (fun hu => k5 p21 p22 hu)
    let p24 := fun hu => k116 p23 hu
    k608 p16 a1 p4 p17 p18 p24
  have k818 : c 3 ≠ 0 → c 17 ≠ 0 → c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 a2 a3 =>
    let p0 := of_not_ne (fun hu => k817 hu a2 a3)
    let p1 := fun hu => k152 p0 hu
    let p2 := fun hu => k685 hu
    let p3 := of_not_ne (fun hu => k25 p1 hu p2)
    let p4 := fun hu => k165 hu p3
    let p5 := of_not_ne (fun hu => k758 a0 hu)
    let p6 := fun hu => k800 a1 hu
    let p7 := fun hu => k16 p0 hu
    let p8 := of_not_ne (fun hu => k599 p5 p6 hu p7)
    let p9 := fun hu => k278 p8 hu
    let p10 := of_not_ne (fun hu => k814 a0 p9 hu a2 a3)
    let p11 := fun hu => k101 p10 hu
    let p12 := of_not_ne (fun hu => k19 hu p4 p11)
    let p13 := fun hu => k771 hu
    let p14 := fun hu => k715 a0 hu
    let p15 := of_not_ne (fun hu => k74 a3 p9 hu)
    let p16 := fun hu => k298 p15 hu
    let p17 := fun hu => k96 hu p0
    let p18 := fun hu => k806 hu
    let p19 := of_not_ne (fun hu => k434 hu a0 a2 p13 p14 p16 p17 p11 p18)
    let p20 := fun hu => k317 hu a0 p16 a2
    let p21 := of_not_ne (fun hu => k579 p19 p20 p16 a1 p14 hu)
    k167 p12 p21
  have k819 : c 3 = 0 → c 23 ≠ 1 → c 1 ≠ 0 → False := fun a0 a1 a2 =>
    let p0 := of_not_ne (fun hu => k763 a1 a2 hu a0)
    let p1 := fun hu => k258 p0 hu
    let p2 := fun hu => k55 p0 hu
    let p3 := fun hu => k804 hu
    let p4 := fun hu => k769 hu
    let p5 := fun hu => k626 a0 hu p1 p2 p3 p4
    let p6 := fun hu => k771 hu
    k70 p5 p1 p6
  have k820 : c 23 ≠ 1 → c 33 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k817 hu a0 a1)
    let p1 := fun hu => k96 hu p0
    let p2 := fun hu => k819 hu a0 p1
    let p3 := of_not_ne (fun hu => k818 p2 hu a0 a1)
    let p4 := of_not_ne (fun hu => k768 hu)
    let p5 := fun hu => k802 hu
    let p6 := fun hu => k16 p0 hu
    let p7 := of_not_ne (fun hu => k599 p4 p5 hu p6)
    let p8 := fun hu => k278 p7 hu
    let p9 := of_not_ne (fun hu => k814 p2 p8 hu a0 a1)
    let p10 := fun hu => k104 p9 hu
    let p11 := fun hu => k152 p0 hu
    let p12 := fun hu => k685 hu
    let p13 := of_not_ne (fun hu => k25 p11 hu p12)
    let p14 := fun hu => k165 hu p13
    k502 p3 p10 p1 p14
  have k821 : c 3 ≠ 0 → c 33 ≠ 0 → False := fun a0 a1 =>
    let p0 := of_not_ne (fun hu => k820 hu a1)
    let p1 := fun hu => k106 hu p0
    let p2 := of_not_ne (fun hu => k758 a0 hu)
    let p3 := fun hu => k802 hu
    let p4 := fun hu => k261 p0 hu
    let p5 := of_not_ne (fun hu => k599 p2 p3 p4 hu)
    let p6 := fun hu => k16 hu p5
    let p7 := fun hu => k773 hu p1 p6
    let p8 := fun hu => k59 p0 hu
    let p9 := fun hu => k98 hu p5
    let p10 := of_not_ne (fun hu => k572 p8 hu p9 p6 a0 p4)
    let p11 := fun hu => k235 hu p10
    let p12 := of_not_ne (fun hu => k774 a1 p7 p11 hu)
    let p13 := fun hu => k117 p12 hu
    let p14 := fun hu => k264 p0 hu
    let p15 := of_not_ne (fun hu => k82 p13 p14 hu)
    let p16 := fun hu => k298 hu p15
    let p17 := of_not_ne (fun hu => k74 a1 hu p16)
    let p18 := fun hu => k294 p17 hu
    let p19 := fun hu => k715 a0 hu
    let p20 := fun hu => k611 hu p18 a1 p19
    let p21 := fun hu => k794 hu p18 p7
    k41 p20 p11 p21
  have k822 : c 33 ≠ 0 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k821 hu a0)
    let p1 := fun hu => k108 hu p0
    let p2 := fun hu => k772 hu a0 p1
    let p3 := fun hu => k723 hu
    let p4 := fun hu => k611 hu p2 a0 p3
    let p5 := of_not_ne (fun hu => k768 hu)
    let p6 := fun hu => k802 hu
    let p7 := of_not_ne (fun hu => k820 hu a0)
    let p8 := fun hu => k261 p7 hu
    let p9 := of_not_ne (fun hu => k599 p5 p6 p8 hu)
    let p10 := fun hu => k16 hu p9
    k816 p0 p4 p10
  have k823 : c 33 = 2 → False := fun a0 =>
    let p0 := fun hu => k76 hu a0
    k822 p0
  have k824 : c 5 = 0 → False := fun a0 =>
    let p0 := fun hu => k146 a0 hu
    k822 p0
  have k825 : c 28 = 0 → False := fun a0 =>
    let p0 := fun hu => k277 a0 hu
    k822 p0
  have k826 : c 3 = 0 → False := fun a0 =>
    let p0 := fun hu => k775 hu a0
    k822 p0
  have k827 : c 5 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k824 hu
    let p1 := fun hu => k723 hu
    k13 p0 a0 p1
  have k828 : c 28 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k825 hu
    let p1 := fun hu => k770 hu
    k65 p0 a0 p1
  have k829 : c 22 = 1 → False := fun a0 =>
    let p0 := fun hu => k144 hu a0
    k827 p0
  have k830 : c 23 = 1 → False := fun a0 =>
    let p0 := fun hu => k261 a0 hu
    k828 p0
  have k831 : c 22 = 0 → c 6 ≠ 0 → False := fun a0 a1 =>
    let p0 := fun hu => k257 a0 hu
    let p1 := fun hu => k771 hu
    let p2 := of_not_ne (fun hu => k70 p0 hu p1)
    let p3 := fun hu => k250 hu p2
    let p4 := fun hu => k203 hu a0
    let p5 := fun hu => k826 hu
    let p6 := fun hu => k805 hu
    let p7 := of_not_ne (fun hu => k15 a1 p6 hu)
    let p8 := fun hu => k98 hu p7
    let p9 := fun hu => k830 hu
    let p10 := of_not_ne (fun hu => k827 hu)
    let p11 := fun hu => k823 hu
    let p12 := fun hu => k788 hu p8 p9 p10 p11
    let p13 := of_not_ne (fun hu => k8 p5 hu p12)
    let p14 := fun hu => k121 p13 hu
    let p15 := of_not_ne (fun hu => k32 p4 p14 hu)
    let p16 := fun hu => k202 p15 hu
    let p17 := of_not_ne (fun hu => k48 hu p3 p16)
    let p18 := fun hu => k252 p17 hu
    let p19 := of_not_ne (fun hu => k822 hu)
    let p20 := of_not_ne (fun hu => k697 p19 p16 p18 p14 hu p5)
    let p21 := fun hu => k119 hu p20
    let p22 := of_not_ne (fun hu => k444 hu p18 p16 p14 p5 p21)
    let p23 := of_not_ne (fun hu => k446 p22 p14 hu p5 p21)
    let p24 := fun hu => k233 hu p20
    let p25 := fun hu => k689 hu
    k504 p23 p24 p25
  have k832 : c 6 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k826 hu
    let p1 := fun hu => k805 hu
    let p2 := of_not_ne (fun hu => k15 a0 p1 hu)
    let p3 := fun hu => k98 hu p2
    let p4 := fun hu => k830 hu
    let p5 := of_not_ne (fun hu => k827 hu)
    let p6 := fun hu => k823 hu
    let p7 := fun hu => k788 hu p3 p4 p5 p6
    let p8 := of_not_ne (fun hu => k8 p0 hu p7)
    let p9 := fun hu => k124 p8 hu
    let p10 := fun hu => k831 hu a0
    let p11 := fun hu => k722 a0 hu
    let p12 := fun hu => k333 hu p9 p10 p11
    let p13 := fun hu => k621 hu p9 p12 p3
    k729 p12 p6 p5 p13
  have k833 : c 1 = 0 → False := fun a0 =>
    let p0 := fun hu => k96 a0 hu
    k832 p0
  have k834 : c 10 = 0 → False := fun a0 =>
    let p0 := fun hu => k152 hu a0
    k832 p0
  have k835 : c 10 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k834 hu
    let p1 := fun hu => k685 hu
    k25 p0 a0 p1
  have k836 : c 8 = 1 → False := fun a0 =>
    let p0 := fun hu => k165 a0 hu
    k835 p0
  have k837 : c 3 = 2 → False := fun a0 =>
    let p0 := fun hu => k125 a0 hu
    let p1 := fun hu => k833 hu
    let p2 := fun hu => k836 hu
    let p3 := fun hu => k502 hu p0 p1 p2
    let p4 := fun hu => k823 hu
    let p5 := of_not_ne (fun hu => k827 hu)
    k729 p3 p4 p5 p2
  have k838 : c 17 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k823 hu
    let p1 := of_not_ne (fun hu => k827 hu)
    let p2 := fun hu => k836 hu
    k729 a0 p0 p1 p2
  have k839 : c 3 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k826 hu
    let p1 := fun hu => k837 hu
    k8 p0 a0 p1
  have k840 : c 18 = 0 → False := fun a0 =>
    let p0 := fun hu => k234 hu a0
    k838 p0
  have k841 : c 18 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k839 hu)
    let p1 := fun hu => k840 hu
    let p2 := of_not_ne (fun hu => k44 p1 hu a0)
    k124 p0 p2
  have k842 : c 2 = 1 → False := fun a0 =>
    let p0 := fun hu => k109 a0 hu
    k839 p0
  have k843 : c 13 = 1 → False := fun a0 =>
    let p0 := fun hu => k121 hu a0
    k839 p0
  have k844 : c 22 = 2 → False := fun a0 =>
    let p0 := fun hu => k242 hu a0
    k841 p0
  have k845 : c 22 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k829 hu
    let p1 := fun hu => k844 hu
    k52 a0 p0 p1
  have k846 : c 13 = 0 → False := fun a0 =>
    let p0 := fun hu => k203 a0 hu
    k845 p0
  have k847 : c 31 = 0 → False := fun a0 =>
    let p0 := fun hu => k257 hu a0
    k845 p0
  have k848 : c 13 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k846 hu
    let p1 := fun hu => k843 hu
    k32 p0 p1 a0
  have k849 : c 31 ≠ 1 → False := fun a0 =>
    let p0 := fun hu => k847 hu
    let p1 := fun hu => k771 hu
    k70 p0 a0 p1
  have k850 : c 9 = 2 → False := fun a0 =>
    let p0 := fun hu => k175 a0 hu
    k848 p0
  have k851 : c 20 = 2 → False := fun a0 =>
    let p0 := fun hu => k202 hu a0
    k848 p0
  have k852 : c 20 = 1 → False := fun a0 =>
    let p0 := fun hu => k250 a0 hu
    k849 p0
  have k853 : c 20 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k852 hu
    let p1 := fun hu => k851 hu
    k48 a0 p0 p1
  have k854 : c 14 = 0 → False := fun a0 =>
    let p0 := fun hu => k206 a0 hu
    k853 p0
  have k855 : c 35 = 0 → False := fun a0 =>
    let p0 := fun hu => k252 hu a0
    k853 p0
  have k856 : c 36 ≠ 2 → False := fun a0 =>
    let p0 := of_not_ne (fun hu => k822 hu)
    let p1 := fun hu => k851 hu
    let p2 := fun hu => k855 hu
    let p3 := fun hu => k843 hu
    let p4 := fun hu => k826 hu
    k697 p0 p1 p2 p3 a0 p4
  have k857 : c 2 = 2 → False := fun a0 =>
    let p0 := fun hu => k119 a0 hu
    k856 p0
  have k858 : c 16 = 2 → False := fun a0 =>
    let p0 := fun hu => k233 a0 hu
    k856 p0
  have k859 : c 2 ≠ 0 → False := fun a0 =>
    let p0 := fun hu => k842 hu
    let p1 := fun hu => k857 hu
    k5 a0 p0 p1
  have k860 : c 9 = 0 → False := fun a0 =>
    let p0 := fun hu => k111 hu a0
    k859 p0
  have k861 : c 14 ≠ 2 → False := fun a0 =>
    let p0 := fun hu => k860 hu
    let p1 := fun hu => k850 hu
    let p2 := of_not_ne (fun hu => k23 p0 hu p1)
    let p3 := fun hu => k854 hu
    let p4 := of_not_ne (fun hu => k35 p3 hu a0)
    k177 p2 p4
  have k862 : c 26 = 1 → False := fun a0 =>
    let p0 := fun hu => k858 hu
    let p1 := fun hu => k689 hu
    k504 a0 p0 p1
  have k863 : c 26 = 0 → False := fun a0 =>
    let p0 := fun hu => k114 hu a0
    k859 p0
  have k864 : False := 
    let p0 := of_not_ne (fun hu => k861 hu)
    let p1 := fun hu => k863 hu
    let p2 := fun hu => k862 hu
    let p3 := of_not_ne (fun hu => k62 p1 p2 hu)
    let p4 := fun hu => k245 hu p3
    let p5 := fun hu => k860 hu
    k365 p0 p4 p5
  exact k864
