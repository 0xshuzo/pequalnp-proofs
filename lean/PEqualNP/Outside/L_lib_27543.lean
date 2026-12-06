import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27543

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

end PEqualNP.Outside.L_lib_27543

open PEqualNP.Outside.L_lib_27543 in
theorem PEqualNP.Outside.L_lib_27543 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 1), (0, 9), (0, 10), (0, 13), (0, 21), (0, 23), (0, 24), (0, 32), (0, 34), (0, 40), (0, 41), (1, 16), (1, 28), (1, 39), (2, 9), (2, 14), (2, 21), (2, 29), (3, 5), (3, 25), (3, 33), (3, 38), (4, 12), (4, 15), (4, 30), (4, 44), (5, 17), (5, 22), (5, 30), (6, 10), (6, 23), (6, 31), (6, 37), (7, 19), (7, 25), (7, 27), (7, 38), (8, 14), (8, 21), (8, 33), (8, 34), (9, 42), (10, 19), (11, 20), (11, 31), (11, 35), (11, 36), (12, 28), (12, 35), (12, 42), (13, 28), (13, 42), (14, 20), (14, 43), (15, 25), (15, 27), (15, 28), (16, 23), (16, 31), (16, 36), (17, 18), (17, 32), (17, 40), (18, 30), (18, 39), (18, 44), (19, 37), (19, 41), (20, 26), (20, 29), (22, 33), (22, 34), (22, 40), (24, 27), (24, 28), (25, 30), (26, 31), (26, 37), (26, 43), (27, 36), (27, 41), (29, 35), (29, 42), (32, 39), (33, 43), (35, 44), (36, 39), (36, 44), (37, 38), (38, 43)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have ⟨_, h0_cur⟩ := peel h0_cur
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 0) (col0 24) (col0 n)
  have h : ∀ e ∈ [(0, 1), (0, 9), (0, 10), (0, 13), (0, 21), (0, 23), (0, 24), (0, 32), (0, 34), (0, 40), (0, 41), (1, 16), (1, 28), (1, 39), (2, 9), (2, 14), (2, 21), (2, 29), (3, 5), (3, 25), (3, 33), (3, 38), (4, 12), (4, 15), (4, 30), (4, 44), (5, 17), (5, 22), (5, 30), (6, 10), (6, 23), (6, 31), (6, 37), (7, 19), (7, 25), (7, 27), (7, 38), (8, 14), (8, 21), (8, 33), (8, 34), (9, 42), (10, 19), (11, 20), (11, 31), (11, 35), (11, 36), (12, 28), (12, 35), (12, 42), (13, 28), (13, 42), (14, 20), (14, 43), (15, 25), (15, 27), (15, 28), (16, 23), (16, 31), (16, 36), (17, 18), (17, 32), (17, 40), (18, 30), (18, 39), (18, 44), (19, 37), (19, 41), (20, 26), (20, 29), (22, 33), (22, 34), (22, 40), (24, 27), (24, 28), (25, 30), (26, 31), (26, 37), (26, 43), (27, 36), (27, 41), (29, 35), (29, 42), (32, 39), (33, 43), (35, 44), (36, 39), (36, 44), (37, 38), (38, 43)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 24) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 0 = 0 := perm_left (col0 0) (col0 24)
  have cv0 : c 24 = 1 := perm_right (col0 0) (col0 24) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have e89 := (peel h).1
  have k0 : c 0 ≠ 0 → False := fun h => h cu0
  have k1 : c 24 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k4 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 3 = 0 → c 3 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k9 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k10 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k11 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k12 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k13 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k14 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k15 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k16 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k17 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k18 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k19 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k20 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k21 : c 11 = 0 → c 11 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k22 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k23 : c 12 = 0 → c 12 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k24 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k25 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k26 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k27 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k28 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k29 : c 15 = 0 → c 15 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k30 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k31 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k32 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k33 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k34 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k35 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k36 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k37 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k38 : c 19 = 1 → c 19 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k39 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k40 : c 20 = 1 → c 20 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k41 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k42 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k43 : c 22 = 1 → c 22 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k44 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k45 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k46 : c 25 = 0 → c 25 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k47 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k48 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k49 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k50 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k51 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k52 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k53 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k54 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k55 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k56 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k58 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k59 : c 33 = 0 → c 33 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k60 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k61 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k62 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k63 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k64 : c 35 = 1 → c 35 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k65 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k66 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k67 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k68 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k69 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k70 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k71 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k72 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k73 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k74 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k75 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k76 : c 43 = 0 → c 43 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k77 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k78 : c 6 = 1 → c 23 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k79 : c 6 = 2 → c 23 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k80 : c 2 = 0 → c 14 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k81 : c 2 = 1 → c 14 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k82 : c 2 = 2 → c 14 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k83 : c 16 = 1 → c 23 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k84 : c 16 = 2 → c 23 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k85 : c 24 = 1 → c 28 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k86 : c 0 = 0 → c 9 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k87 : c 1 = 1 → c 16 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k88 : c 1 = 2 → c 16 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k89 : c 12 = 0 → c 28 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k90 : c 12 = 2 → c 28 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k91 : c 9 = 1 → c 42 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k92 : c 9 = 2 → c 42 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k93 : c 6 = 0 → c 31 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k94 : c 6 = 1 → c 31 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k95 : c 6 = 2 → c 31 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k96 : c 27 = 0 → c 41 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k97 : c 27 = 2 → c 41 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k98 : c 15 = 0 → c 28 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k99 : c 15 = 2 → c 28 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k100 : c 5 = 0 → c 17 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k101 : c 5 = 1 → c 17 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k102 : c 5 = 2 → c 17 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k103 : c 19 = 1 → c 41 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k104 : c 19 = 2 → c 41 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k105 : c 19 = 0 → c 37 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k106 : c 19 = 1 → c 37 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k107 : c 19 = 2 → c 37 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k108 : c 29 = 0 → c 42 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k109 : c 29 = 2 → c 42 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k110 : c 11 = 0 → c 20 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k111 : c 11 = 1 → c 20 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k112 : c 11 = 2 → c 20 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k113 : c 24 = 1 → c 27 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k114 : c 35 = 0 → c 44 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k115 : c 35 = 1 → c 44 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k116 : c 35 = 2 → c 44 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k117 : c 3 = 0 → c 5 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k118 : c 3 = 1 → c 5 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k119 : c 3 = 2 → c 5 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k120 : c 0 = 0 → c 23 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k121 : c 14 = 0 → c 43 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k122 : c 14 = 1 → c 43 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k123 : c 14 = 2 → c 43 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k124 : c 29 = 0 → c 35 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k125 : c 29 = 1 → c 35 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k126 : c 29 = 2 → c 35 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k127 : c 17 = 1 → c 32 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k128 : c 17 = 2 → c 32 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k129 : c 8 = 0 → c 14 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k130 : c 8 = 1 → c 14 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k131 : c 8 = 2 → c 14 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k132 : c 2 = 0 → c 29 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k133 : c 2 = 1 → c 29 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k134 : c 2 = 2 → c 29 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k135 : c 0 = 0 → c 40 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k136 : c 33 = 0 → c 43 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k137 : c 33 = 1 → c 43 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k138 : c 33 = 2 → c 43 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k139 : c 8 = 1 → c 34 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k140 : c 8 = 2 → c 34 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k141 : c 0 = 0 → c 41 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k142 : c 1 = 1 → c 39 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k143 : c 1 = 2 → c 39 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k144 : c 12 = 0 → c 42 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k145 : c 12 = 1 → c 42 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k146 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k147 : c 20 = 0 → c 29 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k148 : c 20 = 1 → c 29 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k149 : c 20 = 2 → c 29 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k150 : c 14 = 0 → c 20 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k151 : c 14 = 1 → c 20 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k152 : c 14 = 2 → c 20 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k153 : c 3 = 0 → c 25 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k154 : c 3 = 1 → c 25 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k155 : c 3 = 2 → c 25 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k156 : c 22 = 0 → c 33 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k157 : c 22 = 1 → c 33 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k158 : c 22 = 2 → c 33 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k159 : c 15 = 0 → c 27 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k160 : c 15 = 2 → c 27 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k161 : c 3 = 0 → c 38 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k162 : c 3 = 1 → c 38 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k163 : c 3 = 2 → c 38 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k164 : c 37 = 0 → c 38 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k165 : c 37 = 1 → c 38 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k166 : c 37 = 2 → c 38 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k167 : c 22 = 1 → c 40 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k168 : c 22 = 2 → c 40 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k169 : c 4 = 0 → c 15 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k170 : c 4 = 1 → c 15 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k171 : c 4 = 2 → c 15 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k172 : c 38 = 0 → c 43 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k173 : c 38 = 1 → c 43 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k174 : c 38 = 2 → c 43 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k175 : c 7 = 0 → c 25 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k176 : c 7 = 1 → c 25 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k177 : c 7 = 2 → c 25 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k178 : c 18 = 0 → c 30 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k179 : c 18 = 1 → c 30 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k180 : c 18 = 2 → c 30 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k181 : c 0 = 0 → c 1 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k182 : c 15 = 0 → c 25 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k183 : c 15 = 1 → c 25 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k184 : c 15 = 2 → c 25 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k185 : c 11 = 0 → c 35 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k186 : c 11 = 1 → c 35 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k187 : c 11 = 2 → c 35 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k188 : c 17 = 1 → c 40 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k189 : c 17 = 2 → c 40 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k190 : c 2 = 1 → c 21 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k191 : c 2 = 2 → c 21 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k192 : c 1 = 2 → c 28 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k193 : c 7 = 0 → c 38 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k194 : c 7 = 1 → c 38 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k195 : c 7 = 2 → c 38 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k196 : c 26 = 0 → c 43 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k197 : c 26 = 1 → c 43 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k198 : c 26 = 2 → c 43 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k199 : c 0 = 0 → c 32 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k200 : c 6 = 0 → c 37 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k201 : c 6 = 1 → c 37 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k202 : c 6 = 2 → c 37 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k203 : c 36 = 0 → c 44 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k204 : c 36 = 1 → c 44 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k205 : c 36 = 2 → c 44 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k206 : c 16 = 0 → c 36 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k207 : c 16 = 1 → c 36 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k208 : c 16 = 2 → c 36 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k209 : c 3 = 0 → c 33 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k210 : c 3 = 1 → c 33 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k211 : c 3 = 2 → c 33 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k212 : c 13 = 2 → c 28 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k213 : c 11 = 0 → c 36 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k214 : c 11 = 1 → c 36 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k215 : c 11 = 2 → c 36 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k216 : c 18 = 0 → c 39 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k217 : c 18 = 1 → c 39 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k218 : c 18 = 2 → c 39 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k219 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k220 : c 5 = 1 → c 22 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k221 : c 5 = 2 → c 22 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k222 : c 8 = 1 → c 21 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k223 : c 8 = 2 → c 21 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k224 : c 0 = 0 → c 10 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k225 : c 22 = 1 → c 34 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k226 : c 22 = 2 → c 34 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k227 : c 4 = 0 → c 12 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k228 : c 4 = 1 → c 12 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k229 : c 4 = 2 → c 12 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k230 : c 7 = 0 → c 19 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k231 : c 7 = 1 → c 19 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k232 : c 7 = 2 → c 19 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k233 : c 2 = 1 → c 9 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k234 : c 2 = 2 → c 9 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k235 : c 27 = 0 → c 36 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k236 : c 27 = 2 → c 36 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k237 : c 26 = 0 → c 31 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k238 : c 26 = 1 → c 31 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k239 : c 26 = 2 → c 31 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k240 : c 20 = 0 → c 26 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k241 : c 20 = 1 → c 26 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k242 : c 20 = 2 → c 26 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k243 : c 26 = 0 → c 37 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k244 : c 26 = 1 → c 37 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k245 : c 26 = 2 → c 37 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k246 : c 18 = 0 → c 44 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k247 : c 18 = 1 → c 44 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k248 : c 18 = 2 → c 44 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k249 : c 32 = 1 → c 39 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k250 : c 32 = 2 → c 39 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k251 : c 25 = 0 → c 30 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k252 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k253 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k254 : c 0 = 0 → c 34 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k255 : c 7 = 0 → c 27 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k256 : c 7 = 2 → c 27 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k257 : c 10 = 1 → c 19 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k258 : c 10 = 2 → c 19 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k259 : c 13 = 1 → c 42 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k260 : c 4 = 0 → c 30 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k261 : c 4 = 1 → c 30 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k262 : c 4 = 2 → c 30 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k263 : c 0 = 0 → c 13 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k264 : c 36 = 0 → c 39 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k265 : c 36 = 1 → c 39 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k266 : c 36 = 2 → c 39 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k267 : c 6 = 1 → c 10 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k268 : c 6 = 2 → c 10 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k269 : c 8 = 0 → c 33 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k270 : c 8 = 1 → c 33 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k271 : c 8 = 2 → c 33 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k272 : c 11 = 0 → c 31 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k273 : c 11 = 1 → c 31 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k274 : c 11 = 2 → c 31 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k275 : c 16 = 0 → c 31 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k276 : c 16 = 1 → c 31 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k277 : c 16 = 2 → c 31 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k278 : c 4 = 0 → c 44 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k279 : c 4 = 1 → c 44 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k280 : c 4 = 2 → c 44 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k281 : c 5 = 0 → c 30 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k282 : c 5 = 1 → c 30 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k283 : c 5 = 2 → c 30 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k284 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k285 : c 17 = 1 → c 18 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k286 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k287 : c 0 = 0 → c 21 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k288 : c 12 = 0 → c 35 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k289 : c 12 = 1 → c 35 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k290 : c 12 = 2 → c 35 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k291:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k85 p0 a0
  have k292:c 9 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k86 p0 a0
  have k293:c 27 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k113 p0 a0
  have k294:c 23 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k120 p0 a0
  have k295:c 40 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k135 p0 a0
  have k296:c 41 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k141 p0 a0
  have k297:c 1 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k181 p0 a0
  have k298:c 32 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k199 p0 a0
  have k299:c 10 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k224 p0 a0
  have k300:c 34 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k254 p0 a0
  have k301:c 13 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k263 p0 a0
  have k302:c 21 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k287 p0 a0
  have k303:c 12 = 0 → c 15 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k227 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a2)
   let p2:=fun hu=>k170 p1 hu
   let p3:=fun hu=>k89 a0 hu
   let p4:=fun hu=>k291 hu
   let p5:=nn (fun hu=>k50 p3 p4 hu)
   let p6:=fun hu=>k99 hu p5
   k28 a1 p2 p6
  have k304:c 41 = 2 → c 42 = 2 → c 26 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k97 hu a0
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k159 hu p2
   let p4:=fun hu=>k280 hu a3
   let p5:=fun hu=>k303 hu p3 p4
   let p6:=fun hu=>k146 hu a1
   let p7:=nn (fun hu=>k22 p5 hu p6)
   let p8:=fun hu=>k289 p7 hu
   let p9:=fun hu=>k116 hu a3
   let p10:=nn (fun hu=>k62 hu p8 p9)
   let p11:=fun hu=>k124 hu p10
   let p12:=fun hu=>k109 hu a1
   let p13:=nn (fun hu=>k51 p11 hu p12)
   let p14:=fun hu=>k148 hu p13
   let p15:=fun hu=>k185 hu p10
   let p16:=fun hu=>k235 p2 hu
   let p17:=fun hu=>k205 hu a3
   let p18:=nn (fun hu=>k65 p16 hu p17)
   let p19:=fun hu=>k214 hu p18
   let p20:=nn (fun hu=>k20 p15 p19 hu)
   let p21:=fun hu=>k112 p20 hu
   let p22:=nn (fun hu=>k39 hu p14 p21)
   let p23:=fun hu=>k240 p22 hu
   let p24:=nn (fun hu=>k48 p23 hu a2)
   let p25:=fun hu=>k244 p24 hu
   let p26:=fun hu=>k238 p24 hu
   let p27:=fun hu=>k274 p20 hu
   let p28:=nn (fun hu=>k55 hu p26 p27)
   let p29:=fun hu=>k93 hu p28
   let p30:=fun hu=>k294 hu
   let p31:=fun hu=>k275 hu p28
   let p32:=fun hu=>k207 hu p18
   let p33:=nn (fun hu=>k30 p31 p32 hu)
   let p34:=fun hu=>k84 p33 hu
   let p35:=nn (fun hu=>k44 p30 hu p34)
   let p36:=fun hu=>k78 hu p35
   let p37:=nn (fun hu=>k14 p29 p36 hu)
   let p38:=fun hu=>k202 p37 hu
   let p39:=nn (fun hu=>k67 hu p25 p38)
   let p40:=fun hu=>k105 hu p39
   let p41:=fun hu=>k299 hu
   let p42:=fun hu=>k268 p37 hu
   let p43:=nn (fun hu=>k19 p41 hu p42)
   let p44:=fun hu=>k257 p43 hu
   let p45:=fun hu=>k104 hu a0
   k36 p40 p44 p45
  have k305:c 27 = 0 → c 42 = 2 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 hu a0
   let p1:=fun hu=>k159 hu a0
   let p2:=fun hu=>k280 hu a3
   let p3:=fun hu=>k303 hu p1 p2
   let p4:=fun hu=>k146 hu a1
   let p5:=nn (fun hu=>k22 p3 hu p4)
   let p6:=fun hu=>k289 p5 hu
   let p7:=fun hu=>k116 hu a3
   let p8:=nn (fun hu=>k62 hu p6 p7)
   let p9:=fun hu=>k124 hu p8
   let p10:=fun hu=>k109 hu a1
   let p11:=nn (fun hu=>k51 p9 hu p10)
   let p12:=fun hu=>k148 hu p11
   let p13:=fun hu=>k185 hu p8
   let p14:=fun hu=>k235 a0 hu
   let p15:=fun hu=>k205 hu a3
   let p16:=nn (fun hu=>k65 p14 hu p15)
   let p17:=fun hu=>k214 hu p16
   let p18:=nn (fun hu=>k20 p13 p17 hu)
   let p19:=fun hu=>k112 p18 hu
   let p20:=nn (fun hu=>k39 hu p12 p19)
   let p21:=fun hu=>k240 p20 hu
   let p22:=fun hu=>k198 hu a2
   let p23:=nn (fun hu=>k48 p21 hu p22)
   let p24:=fun hu=>k244 p23 hu
   let p25:=fun hu=>k238 p23 hu
   let p26:=fun hu=>k274 p18 hu
   let p27:=nn (fun hu=>k55 hu p25 p26)
   let p28:=fun hu=>k93 hu p27
   let p29:=fun hu=>k294 hu
   let p30:=fun hu=>k275 hu p27
   let p31:=fun hu=>k207 hu p16
   let p32:=nn (fun hu=>k30 p30 p31 hu)
   let p33:=fun hu=>k84 p32 hu
   let p34:=nn (fun hu=>k44 p29 hu p33)
   let p35:=fun hu=>k78 hu p34
   let p36:=nn (fun hu=>k14 p28 p35 hu)
   let p37:=fun hu=>k202 p36 hu
   let p38:=nn (fun hu=>k67 hu p24 p37)
   let p39:=fun hu=>k164 p38 hu
   let p40:=fun hu=>k174 hu a2
   let p41:=nn (fun hu=>k68 p39 hu p40)
   let p42:=fun hu=>k194 hu p41
   let p43:=fun hu=>k105 hu p38
   let p44:=fun hu=>k96 a0 hu
   let p45:=fun hu=>k304 hu a1 p22 a3
   let p46:=nn (fun hu=>k73 p44 hu p45)
   let p47:=fun hu=>k103 hu p46
   let p48:=nn (fun hu=>k36 p43 p47 hu)
   let p49:=fun hu=>k232 hu p48
   k15 p0 p42 p49
  have k306:c 37 = 0 → c 30 ≠ 0 → c 25 ≠ 1 → c 7 ≠ 2 → c 19 ≠ 1 → c 43 = 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k298 hu
   let p1:=fun hu=>k164 a0 hu
   let p2:=fun hu=>k174 hu a5
   let p3:=nn (fun hu=>k68 p1 hu p2)
   let p4:=fun hu=>k194 hu p3
   let p5:=nn (fun hu=>k15 hu p4 a3)
   let p6:=fun hu=>k175 p5 hu
   let p7:=nn (fun hu=>k45 p6 a2 hu)
   let p8:=fun hu=>k253 p7 hu
   let p9:=nn (fun hu=>k53 a1 hu p8)
   let p10:=fun hu=>k179 hu p9
   let p11:=nn (fun hu=>k32 hu p10 a6)
   let p12:=fun hu=>k284 hu p11
   let p13:=fun hu=>k162 hu p3
   let p14:=fun hu=>k155 hu p7
   let p15:=nn (fun hu=>k6 hu p13 p14)
   let p16:=fun hu=>k117 p15 hu
   let p17:=fun hu=>k282 hu p9
   let p18:=nn (fun hu=>k13 p16 p17 hu)
   let p19:=fun hu=>k102 p18 hu
   let p20:=nn (fun hu=>k31 p12 hu p19)
   let p21:=fun hu=>k127 p20 hu
   let p22:=nn (fun hu=>k57 p0 p21 hu)
   let p23:=fun hu=>k216 p11 hu
   let p24:=fun hu=>k297 hu
   let p25:=fun hu=>k243 hu a0
   let p26:=fun hu=>k198 hu a5
   let p27:=nn (fun hu=>k48 p25 hu p26)
   let p28:=fun hu=>k238 p27 hu
   let p29:=fun hu=>k200 hu a0
   let p30:=fun hu=>k299 hu
   let p31:=fun hu=>k105 hu a0
   let p32:=nn (fun hu=>k36 p31 a4 hu)
   let p33:=fun hu=>k258 hu p32
   let p34:=nn (fun hu=>k19 p30 hu p33)
   let p35:=fun hu=>k267 hu p34
   let p36:=nn (fun hu=>k14 p29 p35 hu)
   let p37:=fun hu=>k95 p36 hu
   let p38:=nn (fun hu=>k55 hu p28 p37)
   let p39:=fun hu=>k275 hu p38
   let p40:=fun hu=>k294 hu
   let p41:=fun hu=>k79 p36 hu
   let p42:=nn (fun hu=>k44 p40 hu p41)
   let p43:=fun hu=>k83 hu p42
   let p44:=nn (fun hu=>k30 p39 p43 hu)
   let p45:=fun hu=>k88 hu p44
   let p46:=nn (fun hu=>k2 p24 hu p45)
   let p47:=fun hu=>k142 p46 hu
   let p48:=nn (fun hu=>k70 p23 p47 hu)
   k250 p22 p48
  have k307:c 8 = 1 → c 2 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k25 hu p0 a2)
   let p2:=fun hu=>k80 hu p1
   let p3:=fun hu=>k302 hu
   let p4:=fun hu=>k222 a0 hu
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k191 hu p5
   k3 p2 a1 p6
  have k308:c 33 = 1 → c 22 ≠ 2 → c 5 ≠ 1 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 hu a0
   let p1:=nn (fun hu=>k42 hu p0 a1)
   let p2:=fun hu=>k219 hu p1
   let p3:=fun hu=>k210 hu a0
   let p4:=nn (fun hu=>k6 a3 p3 hu)
   let p5:=fun hu=>k119 p4 hu
   k13 p2 a2 p5
  have k309:c 37 = 1 → c 20 ≠ 1 → c 11 ≠ 0 → c 8 ≠ 1 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k295 hu
   let p2:=fun hu=>k244 hu a0
   let p3:=fun hu=>k198 hu a4
   let p4:=nn (fun hu=>k48 hu p2 p3)
   let p5:=fun hu=>k240 hu p4
   let p6:=nn (fun hu=>k39 p5 a1 hu)
   let p7:=fun hu=>k112 hu p6
   let p8:=nn (fun hu=>k20 a2 hu p7)
   let p9:=fun hu=>k214 p8 hu
   let p10:=fun hu=>k205 hu a5
   let p11:=nn (fun hu=>k65 hu p9 p10)
   let p12:=fun hu=>k264 p11 hu
   let p13:=fun hu=>k297 hu
   let p14:=fun hu=>k206 hu p11
   let p15:=fun hu=>k237 p4 hu
   let p16:=fun hu=>k273 p8 hu
   let p17:=nn (fun hu=>k55 p15 p16 hu)
   let p18:=fun hu=>k277 hu p17
   let p19:=nn (fun hu=>k30 p14 hu p18)
   let p20:=fun hu=>k87 hu p19
   let p21:=nn (fun hu=>k2 p13 p20 hu)
   let p22:=fun hu=>k143 p21 hu
   let p23:=nn (fun hu=>k70 p12 hu p22)
   let p24:=fun hu=>k217 hu p23
   let p25:=fun hu=>k248 hu a5
   let p26:=nn (fun hu=>k32 hu p24 p25)
   let p27:=fun hu=>k284 hu p26
   let p28:=fun hu=>k298 hu
   let p29:=fun hu=>k249 hu p23
   let p30:=nn (fun hu=>k57 p28 p29 hu)
   let p31:=fun hu=>k128 hu p30
   let p32:=nn (fun hu=>k31 p27 hu p31)
   let p33:=fun hu=>k188 p32 hu
   let p34:=nn (fun hu=>k72 p1 p33 hu)
   let p35:=fun hu=>k168 hu p34
   let p36:=fun hu=>k101 hu p32
   let p37:=fun hu=>k165 a0 hu
   let p38:=fun hu=>k174 hu a4
   let p39:=nn (fun hu=>k68 hu p37 p38)
   let p40:=fun hu=>k161 hu p39
   let p41:=fun hu=>k308 hu p35 p36 p40
   let p42:=fun hu=>k138 hu a4
   let p43:=nn (fun hu=>k58 hu p41 p42)
   let p44:=fun hu=>k156 hu p43
   let p45:=nn (fun hu=>k42 p44 hu p35)
   let p46:=fun hu=>k225 p45 hu
   let p47:=fun hu=>k269 hu p43
   let p48:=nn (fun hu=>k17 p47 a3 hu)
   let p49:=fun hu=>k140 p48 hu
   k61 p0 p46 p49
  have k310:c 17 = 1 → c 3 ≠ 0 → c 8 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k295 hu
   let p2:=fun hu=>k188 a0 hu
   let p3:=nn (fun hu=>k72 p1 p2 hu)
   let p4:=fun hu=>k168 hu p3
   let p5:=fun hu=>k101 hu a0
   let p6:=fun hu=>k308 hu p4 p5 a1
   let p7:=nn (fun hu=>k58 hu p6 a3)
   let p8:=fun hu=>k156 hu p7
   let p9:=nn (fun hu=>k42 p8 hu p4)
   let p10:=fun hu=>k225 p9 hu
   let p11:=fun hu=>k269 hu p7
   let p12:=nn (fun hu=>k17 p11 a2 hu)
   let p13:=fun hu=>k140 p12 hu
   k61 p0 p10 p13
  have k311:c 17 = 0 → c 5 ≠ 1 → c 30 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 a0 hu
   let p1:=nn (fun hu=>k32 p0 hu a3)
   let p2:=fun hu=>k179 p1 hu
   let p3:=fun hu=>k100 hu a0
   let p4:=nn (fun hu=>k13 p3 a1 hu)
   let p5:=fun hu=>k283 p4 hu
   k53 a2 p2 p5
  have k312:c 31 = 2 → c 39 ≠ 1 → c 11 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k297 hu
   let p1:=fun hu=>k274 hu a0
   let p2:=nn (fun hu=>k20 a2 hu p1)
   let p3:=fun hu=>k214 p2 hu
   let p4:=nn (fun hu=>k65 hu p3 a3)
   let p5:=fun hu=>k206 hu p4
   let p6:=fun hu=>k277 hu a0
   let p7:=nn (fun hu=>k30 p5 hu p6)
   let p8:=fun hu=>k87 hu p7
   let p9:=fun hu=>k264 p4 hu
   let p10:=nn (fun hu=>k70 p9 a1 hu)
   let p11:=fun hu=>k143 hu p10
   k2 p0 p8 p11
  have k313:c 16 = 1 → c 39 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k207 a0 hu
   let p1:=nn (fun hu=>k65 hu p0 a2)
   let p2:=fun hu=>k264 p1 hu
   let p3:=fun hu=>k297 hu
   let p4:=fun hu=>k87 hu a0
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k143 p5 hu
   k70 p2 a1 p6
  have k314:c 16 = 0 → c 31 ≠ 2 → c 20 ≠ 1 → c 11 ≠ 0 → c 26 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k275 a0 hu
   let p1:=nn (fun hu=>k55 p0 hu a1)
   let p2:=fun hu=>k238 hu p1
   let p3:=nn (fun hu=>k48 hu p2 a4)
   let p4:=fun hu=>k240 hu p3
   let p5:=fun hu=>k206 a0 hu
   let p6:=nn (fun hu=>k65 p5 hu a5)
   let p7:=fun hu=>k214 hu p6
   let p8:=nn (fun hu=>k20 a3 p7 hu)
   let p9:=fun hu=>k112 p8 hu
   k39 p4 a2 p9
  have k315:c 31 = 1 → c 20 ≠ 1 → c 11 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a3)
   let p2:=fun hu=>k240 hu p1
   let p3:=fun hu=>k273 hu a0
   let p4:=nn (fun hu=>k20 a2 p3 hu)
   let p5:=fun hu=>k112 p4 hu
   k39 p2 a1 p5
  have k316:c 39 = 1 → c 17 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 hu a0
   let p1:=nn (fun hu=>k32 hu p0 a2)
   let p2:=fun hu=>k284 hu p1
   let p3:=fun hu=>k298 hu
   let p4:=fun hu=>k249 hu a0
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k128 hu p5
   k31 p2 a1 p6
  have k317:c 15 ≠ 0 → c 42 = 2 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k280 hu a3
   let p1:=fun hu=>k303 hu a0 p0
   let p2:=fun hu=>k146 hu a1
   let p3:=nn (fun hu=>k22 p1 hu p2)
   let p4:=fun hu=>k289 p3 hu
   let p5:=fun hu=>k116 hu a3
   let p6:=nn (fun hu=>k62 hu p4 p5)
   let p7:=fun hu=>k124 hu p6
   let p8:=fun hu=>k109 hu a1
   let p9:=nn (fun hu=>k51 p7 hu p8)
   let p10:=fun hu=>k148 hu p9
   let p11:=fun hu=>k185 hu p6
   let p12:=fun hu=>k198 hu a2
   let p13:=fun hu=>k315 hu p10 p11 p12
   let p14:=fun hu=>k296 hu
   let p15:=fun hu=>k304 hu a1 p12 a3
   let p16:=nn (fun hu=>k73 p14 hu p15)
   let p17:=fun hu=>k103 hu p16
   let p18:=fun hu=>k228 hu p3
   let p19:=nn (fun hu=>k10 hu p18 p0)
   let p20:=fun hu=>k260 p19 hu
   let p21:=fun hu=>k305 hu a1 a2 a3
   let p22:=fun hu=>k293 hu
   let p23:=nn (fun hu=>k49 p21 p22 hu)
   let p24:=fun hu=>k160 hu p23
   let p25:=nn (fun hu=>k28 a0 hu p24)
   let p26:=fun hu=>k183 p25 hu
   let p27:=fun hu=>k256 hu p23
   let p28:=fun hu=>k248 hu a3
   let p29:=fun hu=>k306 hu p20 p26 p27 p17 a2 p28
   let p30:=fun hu=>k292 hu
   let p31:=fun hu=>k92 hu a1
   let p32:=nn (fun hu=>k18 p30 hu p31)
   let p33:=fun hu=>k233 hu p32
   let p34:=fun hu=>k123 hu a2
   let p35:=fun hu=>k307 hu p33 p34
   let p36:=fun hu=>k309 hu p10 p11 p35 a2 a3
   let p37:=nn (fun hu=>k67 p29 p36 hu)
   let p38:=fun hu=>k107 hu p37
   let p39:=nn (fun hu=>k36 hu p17 p38)
   let p40:=fun hu=>k230 hu p39
   let p41:=nn (fun hu=>k15 p40 hu p27)
   let p42:=fun hu=>k194 p41 hu
   let p43:=fun hu=>k174 hu a2
   let p44:=nn (fun hu=>k68 hu p42 p43)
   let p45:=fun hu=>k161 hu p44
   let p46:=fun hu=>k138 hu a2
   let p47:=fun hu=>k310 hu p45 p35 p46
   let p48:=fun hu=>k316 hu p47 p28
   let p49:=fun hu=>k205 hu a3
   let p50:=fun hu=>k312 hu p48 p11 p49
   let p51:=nn (fun hu=>k55 hu p13 p50)
   let p52:=fun hu=>k93 hu p51
   let p53:=fun hu=>k202 hu p37
   let p54:=nn (fun hu=>k14 p52 hu p53)
   let p55:=fun hu=>k294 hu
   let p56:=fun hu=>k314 hu p50 p10 p11 p12 p49
   let p57:=fun hu=>k313 hu p48 p49
   let p58:=nn (fun hu=>k30 p56 p57 hu)
   let p59:=fun hu=>k84 p58 hu
   let p60:=nn (fun hu=>k44 p55 hu p59)
   k78 p54 p60
  have k318:c 7 = 0 → c 37 ≠ 0 → c 19 ≠ 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k193 a0 hu
   let p1:=nn (fun hu=>k68 p0 hu a3)
   let p2:=fun hu=>k165 hu p1
   let p3:=fun hu=>k230 a0 hu
   let p4:=nn (fun hu=>k36 p3 a2 hu)
   let p5:=fun hu=>k107 p4 hu
   k67 a1 p2 p5
  have k319:c 20 = 1 → c 3 ≠ 0 → c 30 ≠ 1 → c 25 ≠ 0 → c 8 ≠ 1 → c 7 ≠ 2 → c 19 ≠ 1 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=fun hu=>k198 hu a7
   let p2:=nn (fun hu=>k48 hu p0 p1)
   let p3:=fun hu=>k243 p2 hu
   let p4:=fun hu=>k174 hu a7
   let p5:=fun hu=>k318 hu p3 a6 p4
   let p6:=nn (fun hu=>k15 p5 hu a5)
   let p7:=fun hu=>k176 p6 hu
   let p8:=nn (fun hu=>k45 a3 p7 hu)
   let p9:=fun hu=>k155 hu p8
   let p10:=nn (fun hu=>k6 a1 hu p9)
   let p11:=fun hu=>k210 p10 hu
   let p12:=fun hu=>k138 hu a7
   let p13:=nn (fun hu=>k58 hu p11 p12)
   let p14:=fun hu=>k156 hu p13
   let p15:=fun hu=>k300 hu
   let p16:=fun hu=>k151 hu a0
   let p17:=fun hu=>k123 hu a7
   let p18:=nn (fun hu=>k25 hu p16 p17)
   let p19:=fun hu=>k129 hu p18
   let p20:=nn (fun hu=>k17 p19 a4 hu)
   let p21:=fun hu=>k140 p20 hu
   let p22:=nn (fun hu=>k61 p15 hu p21)
   let p23:=fun hu=>k225 hu p22
   let p24:=fun hu=>k253 p8 hu
   let p25:=nn (fun hu=>k53 hu a2 p24)
   let p26:=fun hu=>k281 hu p25
   let p27:=fun hu=>k118 p10 hu
   let p28:=nn (fun hu=>k13 p26 p27 hu)
   let p29:=fun hu=>k221 p28 hu
   k42 p14 p23 p29
  have k320:c 25 = 2 → c 3 ≠ 0 → c 30 ≠ 1 → c 8 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k155 hu a0
   let p2:=nn (fun hu=>k6 a1 hu p1)
   let p3:=fun hu=>k210 p2 hu
   let p4:=nn (fun hu=>k58 hu p3 a4)
   let p5:=fun hu=>k156 hu p4
   let p6:=fun hu=>k253 a0 hu
   let p7:=nn (fun hu=>k53 hu a2 p6)
   let p8:=fun hu=>k281 hu p7
   let p9:=fun hu=>k118 p2 hu
   let p10:=nn (fun hu=>k13 p8 p9 hu)
   let p11:=fun hu=>k221 p10 hu
   let p12:=nn (fun hu=>k42 p5 hu p11)
   let p13:=fun hu=>k225 p12 hu
   let p14:=fun hu=>k269 hu p4
   let p15:=nn (fun hu=>k17 p14 a3 hu)
   let p16:=fun hu=>k140 p15 hu
   k61 p0 p13 p16
  have k321:c 3 ≠ 0 → c 20 ≠ 0 → c 11 ≠ 1 → c 30 ≠ 1 → c 25 ≠ 0 → c 8 ≠ 1 → c 7 ≠ 2 → c 19 ≠ 1 → c 43 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k138 hu a8
   let p1:=fun hu=>k320 hu a0 a3 a5 p0
   let p2:=nn (fun hu=>k45 a4 hu p1)
   let p3:=fun hu=>k176 hu p2
   let p4:=nn (fun hu=>k15 hu p3 a6)
   let p5:=fun hu=>k174 hu a8
   let p6:=nn (fun hu=>k318 p4 hu a7 p5)
   let p7:=fun hu=>k200 hu p6
   let p8:=fun hu=>k299 hu
   let p9:=fun hu=>k230 p4 hu
   let p10:=nn (fun hu=>k36 p9 a7 hu)
   let p11:=fun hu=>k258 hu p10
   let p12:=nn (fun hu=>k19 p8 hu p11)
   let p13:=fun hu=>k267 hu p12
   let p14:=nn (fun hu=>k14 p7 p13 hu)
   let p15:=fun hu=>k319 hu a0 a3 a4 a5 a6 a7 a8
   let p16:=nn (fun hu=>k39 a1 p15 hu)
   let p17:=fun hu=>k112 hu p16
   let p18:=nn (fun hu=>k20 hu a2 p17)
   let p19:=fun hu=>k272 p18 hu
   let p20:=fun hu=>k243 hu p6
   let p21:=fun hu=>k198 hu a8
   let p22:=nn (fun hu=>k48 p20 hu p21)
   let p23:=fun hu=>k238 p22 hu
   let p24:=nn (fun hu=>k55 p19 p23 hu)
   k95 p14 p24
  have k322:c 42 = 2 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k317 hu a0 a1 a2)
   let p1:=fun hu=>k169 hu p0
   let p2:=fun hu=>k280 hu a2
   let p3:=nn (fun hu=>k10 p1 hu p2)
   let p4:=fun hu=>k228 p3 hu
   let p5:=fun hu=>k146 hu a0
   let p6:=nn (fun hu=>k22 hu p4 p5)
   let p7:=fun hu=>k288 p6 hu
   let p8:=fun hu=>k116 hu a2
   let p9:=nn (fun hu=>k62 p7 hu p8)
   let p10:=fun hu=>k186 hu p9
   let p11:=fun hu=>k125 hu p9
   let p12:=fun hu=>k109 hu a0
   let p13:=nn (fun hu=>k51 hu p11 p12)
   let p14:=fun hu=>k147 hu p13
   let p15:=fun hu=>k261 p3 hu
   let p16:=fun hu=>k182 p0 hu
   let p17:=fun hu=>k292 hu
   let p18:=fun hu=>k92 hu a0
   let p19:=nn (fun hu=>k18 p17 hu p18)
   let p20:=fun hu=>k233 hu p19
   let p21:=fun hu=>k123 hu a1
   let p22:=fun hu=>k307 hu p20 p21
   let p23:=fun hu=>k305 hu a0 a1 a2
   let p24:=fun hu=>k293 hu
   let p25:=nn (fun hu=>k49 p23 p24 hu)
   let p26:=fun hu=>k256 hu p25
   let p27:=fun hu=>k296 hu
   let p28:=fun hu=>k198 hu a1
   let p29:=fun hu=>k304 hu a0 p28 a2
   let p30:=nn (fun hu=>k73 p27 hu p29)
   let p31:=fun hu=>k103 hu p30
   let p32:=nn (fun hu=>k321 hu p14 p10 p15 p16 p22 p26 p31 a1)
   let p33:=fun hu=>k161 p32 hu
   let p34:=fun hu=>k174 hu a1
   let p35:=nn (fun hu=>k68 p33 hu p34)
   let p36:=fun hu=>k194 hu p35
   let p37:=nn (fun hu=>k15 hu p36 p26)
   let p38:=nn (fun hu=>k318 p37 hu p31 p34)
   let p39:=fun hu=>k243 hu p38
   let p40:=nn (fun hu=>k48 p39 hu p28)
   let p41:=fun hu=>k241 hu p40
   let p42:=nn (fun hu=>k39 p14 p41 hu)
   let p43:=fun hu=>k112 hu p42
   let p44:=nn (fun hu=>k20 hu p10 p43)
   let p45:=fun hu=>k238 p40 hu
   let p46:=fun hu=>k200 hu p38
   let p47:=fun hu=>k299 hu
   let p48:=fun hu=>k230 p37 hu
   let p49:=nn (fun hu=>k36 p48 p31 hu)
   let p50:=fun hu=>k258 hu p49
   let p51:=nn (fun hu=>k19 p47 hu p50)
   let p52:=fun hu=>k267 hu p51
   let p53:=nn (fun hu=>k14 p46 p52 hu)
   let p54:=fun hu=>k95 p53 hu
   let p55:=nn (fun hu=>k55 hu p45 p54)
   k272 p44 p55
  have k323:c 28 = 2 → c 12 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k90 hu a0
   let p1:=nn (fun hu=>k22 hu a1 p0)
   let p2:=fun hu=>k144 p1 hu
   let p3:=fun hu=>k301 hu
   let p4:=fun hu=>k212 hu a0
   let p5:=nn (fun hu=>k24 p3 hu p4)
   let p6:=fun hu=>k259 p5 hu
   k74 p2 p6 a2
  have k324:c 29 = 0 → c 2 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 hu
   let p1:=fun hu=>k108 a0 hu
   let p2:=nn (fun hu=>k74 p1 hu a2)
   let p3:=fun hu=>k91 hu p2
   let p4:=fun hu=>k132 hu a0
   let p5:=nn (fun hu=>k3 p4 a1 hu)
   let p6:=fun hu=>k234 p5 hu
   k18 p0 p3 p6
  have k325:c 6 = 2 → c 19 ≠ 2 → c 37 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k202 a0 hu
   let p1:=nn (fun hu=>k67 hu a2 p0)
   let p2:=fun hu=>k105 hu p1
   let p3:=fun hu=>k299 hu
   let p4:=fun hu=>k268 a0 hu
   let p5:=nn (fun hu=>k19 p3 hu p4)
   let p6:=fun hu=>k257 p5 hu
   k36 p2 p6 a1
  have k326:c 11 = 0 → c 29 ≠ 0 → c 2 ≠ 1 → c 14 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k62 p0 hu a4)
   let p2:=fun hu=>k125 hu p1
   let p3:=nn (fun hu=>k51 a1 p2 hu)
   let p4:=fun hu=>k134 hu p3
   let p5:=nn (fun hu=>k3 hu a2 p4)
   let p6:=fun hu=>k80 p5 hu
   let p7:=fun hu=>k110 a0 hu
   let p8:=fun hu=>k149 hu p3
   let p9:=nn (fun hu=>k39 p7 hu p8)
   let p10:=fun hu=>k151 hu p9
   k25 p6 p10 a3
  have k327:c 20 ≠ 1 → c 31 ≠ 2 → c 11 ≠ 0 → c 6 ≠ 2 → c 16 ≠ 1 → c 26 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k315 hu a0 a2 a5
   let p1:=nn (fun hu=>k55 hu p0 a1)
   let p2:=fun hu=>k93 hu p1
   let p3:=nn (fun hu=>k14 p2 hu a3)
   let p4:=fun hu=>k294 hu
   let p5:=fun hu=>k314 hu a1 a0 a2 a5 a6
   let p6:=nn (fun hu=>k30 p5 a4 hu)
   let p7:=fun hu=>k84 p6 hu
   let p8:=nn (fun hu=>k44 p4 hu p7)
   k78 p3 p8
  have k328:c 2 ≠ 1 → c 6 ≠ 2 → c 39 ≠ 1 → c 16 ≠ 1 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k322 hu a4 a5
   let p1:=fun hu=>k324 hu a0 p0
   let p2:=fun hu=>k123 hu a4
   let p3:=fun hu=>k116 hu a5
   let p4:=fun hu=>k326 hu p1 a0 p2 p3
   let p5:=fun hu=>k205 hu a5
   let p6:=fun hu=>k312 hu a2 p4 p5
   let p7:=fun hu=>k198 hu a4
   let p8:=nn (fun hu=>k327 hu p6 p4 a1 a3 p7 p5)
   let p9:=fun hu=>k151 hu p8
   let p10:=nn (fun hu=>k25 hu p9 p2)
   let p11:=fun hu=>k80 hu p10
   let p12:=fun hu=>k148 p8 hu
   let p13:=nn (fun hu=>k51 p1 p12 hu)
   let p14:=fun hu=>k134 hu p13
   k3 p11 a0 p14
  have k329:c 2 = 1 → c 8 ≠ 1 → c 14 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k81 a0 hu
   let p1:=nn (fun hu=>k25 hu p0 a2)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k302 hu
   let p4:=fun hu=>k190 a0 hu
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k223 hu p5
   k17 p2 a1 p6
  have k330:c 4 = 1 → c 15 ≠ 2 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k170 a0 hu
   let p1:=nn (fun hu=>k28 hu p0 a1)
   let p2:=fun hu=>k291 hu
   let p3:=fun hu=>k228 a0 hu
   let p4:=fun hu=>k323 hu p3 a2
   let p5:=nn (fun hu=>k50 hu p2 p4)
   k98 p1 p5
  have k331:c 6 = 2 → c 38 = 1 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 hu a1
   let p1:=fun hu=>k165 hu a1
   let p2:=nn (fun hu=>k325 a0 hu p1)
   let p3:=fun hu=>k232 hu p2
   let p4:=nn (fun hu=>k15 hu p0 p3)
   let p5:=fun hu=>k255 p4 hu
   let p6:=fun hu=>k293 hu
   let p7:=nn (fun hu=>k49 p5 p6 hu)
   let p8:=fun hu=>k160 hu p7
   let p9:=fun hu=>k322 hu a2 a3
   let p10:=fun hu=>k330 hu p8 p9
   let p11:=fun hu=>k280 hu a3
   let p12:=nn (fun hu=>k10 hu p10 p11)
   let p13:=fun hu=>k169 p12 hu
   let p14:=nn (fun hu=>k28 p13 hu p8)
   let p15:=fun hu=>k202 a0 hu
   let p16:=nn (fun hu=>k67 hu p1 p15)
   let p17:=fun hu=>k260 p12 hu
   let p18:=fun hu=>k38 hu p2
   let p19:=fun hu=>k248 hu a3
   let p20:=nn (fun hu=>k306 p16 p17 hu p3 p18 a2 p19)
   k183 p14 p20
  have k332:c 27 = 2 → c 4 = 0 → c 7 ≠ 1 → c 43 = 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k256 hu a0
   let p1:=nn (fun hu=>k15 hu a2 p0)
   let p2:=fun hu=>k260 a1 hu
   let p3:=fun hu=>k169 a1 hu
   let p4:=fun hu=>k160 hu a0
   let p5:=nn (fun hu=>k28 p3 hu p4)
   let p6:=fun hu=>k183 p5 hu
   let p7:=fun hu=>k296 hu
   let p8:=fun hu=>k97 a0 hu
   let p9:=nn (fun hu=>k73 p7 hu p8)
   let p10:=fun hu=>k103 hu p9
   let p11:=fun hu=>k306 hu p2 p6 p0 p10 a3 a4
   let p12:=fun hu=>k174 hu a3
   k318 p1 p11 p10 p12
  have k333:c 36 = 1 → c 3 = 0 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k209 a1 hu
   let p1:=fun hu=>k138 hu a2
   let p2:=nn (fun hu=>k58 p0 hu p1)
   let p3:=fun hu=>k270 hu p2
   let p4:=fun hu=>k123 hu a2
   let p5:=fun hu=>k329 hu p3 p4
   let p6:=fun hu=>k161 a1 hu
   let p7:=fun hu=>k174 hu a2
   let p8:=nn (fun hu=>k68 p6 hu p7)
   let p9:=fun hu=>k331 hu p8 a2 a3
   let p10:=fun hu=>k265 a0 hu
   let p11:=fun hu=>k207 hu a0
   k328 p5 p9 p10 p11 a2 a3
  have k334:c 3 = 0 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k333 hu a0 a1 a2
   let p1:=fun hu=>k205 hu a2
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k235 hu p2
   let p4:=fun hu=>k293 hu
   let p5:=nn (fun hu=>k49 p3 p4 hu)
   let p6:=fun hu=>k161 a0 hu
   let p7:=fun hu=>k174 hu a1
   let p8:=nn (fun hu=>k68 p6 hu p7)
   let p9:=fun hu=>k194 hu p8
   let p10:=fun hu=>k248 hu a2
   let p11:=fun hu=>k332 p5 hu p9 a1 p10
   let p12:=fun hu=>k160 hu p5
   let p13:=fun hu=>k322 hu a1 a2
   let p14:=fun hu=>k330 hu p12 p13
   let p15:=fun hu=>k280 hu a2
   k10 p11 p14 p15
  have k335:c 2 ≠ 1 → c 36 = 0 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k334 hu a2 a3
   let p1:=fun hu=>k123 hu a2
   let p2:=fun hu=>k307 hu a0 p1
   let p3:=fun hu=>k138 hu a2
   let p4:=fun hu=>k310 hu p0 p2 p3
   let p5:=fun hu=>k248 hu a3
   let p6:=fun hu=>k316 hu p4 p5
   let p7:=fun hu=>k66 a1 hu
   let p8:=fun hu=>k313 hu p6 p7
   let p9:=nn (fun hu=>k328 a0 hu p6 p8 a2 a3)
   let p10:=fun hu=>k331 p9 hu a2 a3
   let p11:=fun hu=>k174 hu a2
   let p12:=nn (fun hu=>k68 hu p10 p11)
   let p13:=fun hu=>k164 hu p12
   let p14:=fun hu=>k202 p9 hu
   let p15:=nn (fun hu=>k67 p13 hu p14)
   let p16:=fun hu=>k213 hu a1
   let p17:=nn (fun hu=>k309 p15 hu p16 p2 a2 a3)
   let p18:=fun hu=>k151 hu p17
   let p19:=nn (fun hu=>k25 hu p18 p1)
   let p20:=fun hu=>k80 hu p19
   let p21:=fun hu=>k322 hu a2 a3
   let p22:=fun hu=>k324 hu a0 p21
   let p23:=fun hu=>k148 p17 hu
   let p24:=nn (fun hu=>k51 p22 p23 hu)
   let p25:=fun hu=>k134 hu p24
   k3 p20 a0 p25
  have k336:c 11 = 1 → c 20 ≠ 0 → c 29 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a3)
   let p2:=fun hu=>k124 hu p1
   let p3:=fun hu=>k111 a0 hu
   let p4:=nn (fun hu=>k39 a1 p3 hu)
   let p5:=fun hu=>k149 p4 hu
   k51 p2 a2 p5
  have k337:c 36 = 0 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k297 hu
   let p1:=fun hu=>k206 hu a0
   let p2:=nn (fun hu=>k335 hu a0 a1 a2)
   let p3:=fun hu=>k81 p2 hu
   let p4:=fun hu=>k123 hu a1
   let p5:=nn (fun hu=>k25 hu p3 p4)
   let p6:=fun hu=>k150 p5 hu
   let p7:=fun hu=>k213 hu a0
   let p8:=fun hu=>k133 p2 hu
   let p9:=fun hu=>k116 hu a2
   let p10:=fun hu=>k336 hu p6 p8 p9
   let p11:=nn (fun hu=>k20 p7 p10 hu)
   let p12:=fun hu=>k112 p11 hu
   let p13:=nn (fun hu=>k39 p6 hu p12)
   let p14:=fun hu=>k241 p13 hu
   let p15:=fun hu=>k198 hu a1
   let p16:=nn (fun hu=>k48 hu p14 p15)
   let p17:=fun hu=>k237 p16 hu
   let p18:=fun hu=>k274 p11 hu
   let p19:=nn (fun hu=>k55 p17 hu p18)
   let p20:=fun hu=>k276 hu p19
   let p21:=nn (fun hu=>k30 p1 p20 hu)
   let p22:=fun hu=>k88 hu p21
   let p23:=nn (fun hu=>k2 p0 hu p22)
   let p24:=fun hu=>k264 a0 hu
   let p25:=fun hu=>k298 hu
   let p26:=nn (fun hu=>k329 p2 hu p4)
   let p27:=fun hu=>k270 p26 hu
   let p28:=fun hu=>k138 hu a1
   let p29:=nn (fun hu=>k58 hu p27 p28)
   let p30:=fun hu=>k156 hu p29
   let p31:=fun hu=>k300 hu
   let p32:=fun hu=>k139 p26 hu
   let p33:=nn (fun hu=>k61 p31 p32 hu)
   let p34:=fun hu=>k226 hu p33
   let p35:=nn (fun hu=>k42 p30 hu p34)
   let p36:=fun hu=>k220 hu p35
   let p37:=fun hu=>k235 hu a0
   let p38:=fun hu=>k293 hu
   let p39:=nn (fun hu=>k49 p37 p38 hu)
   let p40:=fun hu=>k160 hu p39
   let p41:=fun hu=>k322 hu a1 a2
   let p42:=fun hu=>k330 hu p40 p41
   let p43:=fun hu=>k280 hu a2
   let p44:=nn (fun hu=>k10 hu p42 p43)
   let p45:=fun hu=>k260 p44 hu
   let p46:=fun hu=>k248 hu a2
   let p47:=fun hu=>k311 hu p36 p45 p46
   let p48:=fun hu=>k295 hu
   let p49:=fun hu=>k167 p35 hu
   let p50:=nn (fun hu=>k72 p48 p49 hu)
   let p51:=fun hu=>k189 hu p50
   let p52:=nn (fun hu=>k31 p47 hu p51)
   let p53:=fun hu=>k127 p52 hu
   let p54:=nn (fun hu=>k57 p25 p53 hu)
   let p55:=fun hu=>k250 p54 hu
   let p56:=nn (fun hu=>k70 p24 hu p55)
   k142 p23 p56
  have k338:c 17 = 1 → c 39 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 a0 hu
   let p1:=nn (fun hu=>k32 hu p0 a2)
   let p2:=fun hu=>k216 p1 hu
   let p3:=fun hu=>k298 hu
   let p4:=fun hu=>k127 a0 hu
   let p5:=nn (fun hu=>k57 p3 p4 hu)
   let p6:=fun hu=>k250 p5 hu
   k70 p2 a1 p6
  have k339:c 22 = 1 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k337 hu a1 a2
   let p1:=fun hu=>k205 hu a2
   let p2:=nn (fun hu=>k65 p0 hu p1)
   let p3:=fun hu=>k265 p2 hu
   let p4:=fun hu=>k248 hu a2
   let p5:=fun hu=>k338 hu p3 p4
   let p6:=fun hu=>k295 hu
   let p7:=fun hu=>k167 a0 hu
   let p8:=nn (fun hu=>k72 p6 p7 hu)
   let p9:=fun hu=>k189 hu p8
   let p10:=nn (fun hu=>k31 hu p5 p9)
   let p11:=fun hu=>k220 hu a0
   let p12:=nn (fun hu=>k311 p10 p11 hu p4)
   let p13:=fun hu=>k260 hu p12
   let p14:=fun hu=>k280 hu a2
   let p15:=nn (fun hu=>k10 p13 hu p14)
   let p16:=fun hu=>k322 hu a1 a2
   let p17:=nn (fun hu=>k330 p15 hu p16)
   let p18:=fun hu=>k251 hu p12
   let p19:=fun hu=>k334 hu a1 a2
   let p20:=fun hu=>k100 hu p10
   let p21:=nn (fun hu=>k13 p20 p11 hu)
   let p22:=fun hu=>k119 hu p21
   let p23:=nn (fun hu=>k6 p19 hu p22)
   let p24:=fun hu=>k154 p23 hu
   let p25:=nn (fun hu=>k45 p18 p24 hu)
   k184 p17 p25
  have k340:c 8 ≠ 1 → c 19 ≠ 2 → c 43 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 hu a2
   let p1:=fun hu=>k329 hu a0 p0
   let p2:=fun hu=>k337 hu a2 a3
   let p3:=fun hu=>k205 hu a3
   let p4:=nn (fun hu=>k65 p2 hu p3)
   let p5:=fun hu=>k265 p4 hu
   let p6:=fun hu=>k207 hu p4
   let p7:=nn (fun hu=>k328 p1 hu p5 p6 a2 a3)
   let p8:=nn (fun hu=>k325 p7 a1 hu)
   let p9:=fun hu=>k322 hu a2 a3
   let p10:=fun hu=>k324 hu p1 p9
   let p11:=fun hu=>k116 hu a3
   let p12:=fun hu=>k326 hu p10 p1 p0 p11
   let p13:=nn (fun hu=>k309 p8 hu p12 a0 a2 a3)
   let p14:=fun hu=>k151 hu p13
   let p15:=nn (fun hu=>k25 hu p14 p0)
   let p16:=fun hu=>k80 hu p15
   let p17:=fun hu=>k148 p13 hu
   let p18:=nn (fun hu=>k51 p10 p17 hu)
   let p19:=fun hu=>k134 hu p18
   k3 p16 p1 p19
  have k341:c 8 = 1 → c 22 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k270 a0 hu
   let p1:=nn (fun hu=>k58 hu p0 a2)
   let p2:=fun hu=>k156 hu p1
   let p3:=fun hu=>k300 hu
   let p4:=fun hu=>k139 a0 hu
   let p5:=nn (fun hu=>k61 p3 p4 hu)
   let p6:=fun hu=>k226 hu p5
   k42 p2 a1 p6
  have k342:c 43 = 2 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k339 hu a0 a1
   let p1:=fun hu=>k138 hu a0
   let p2:=fun hu=>k341 hu p0 p1
   let p3:=fun hu=>k123 hu a0
   let p4:=fun hu=>k329 hu p2 p3
   let p5:=fun hu=>k337 hu a0 a1
   let p6:=fun hu=>k205 hu a1
   let p7:=nn (fun hu=>k65 p5 hu p6)
   let p8:=fun hu=>k265 p7 hu
   let p9:=fun hu=>k207 hu p7
   let p10:=nn (fun hu=>k328 p4 hu p8 p9 a0 a1)
   let p11:=fun hu=>k331 p10 hu a0 a1
   let p12:=fun hu=>k174 hu a0
   let p13:=nn (fun hu=>k68 hu p11 p12)
   let p14:=fun hu=>k164 hu p13
   let p15:=nn (fun hu=>k340 p2 hu a0 a1)
   let p16:=fun hu=>k107 p15 hu
   let p17:=nn (fun hu=>k67 p14 hu p16)
   let p18:=fun hu=>k322 hu a0 a1
   let p19:=fun hu=>k324 hu p4 p18
   let p20:=fun hu=>k116 hu a1
   let p21:=fun hu=>k326 hu p19 p4 p3 p20
   let p22:=nn (fun hu=>k309 p17 hu p21 p2 a0 a1)
   let p23:=fun hu=>k151 hu p22
   let p24:=nn (fun hu=>k25 hu p23 p3)
   let p25:=fun hu=>k80 hu p24
   let p26:=fun hu=>k148 p22 hu
   let p27:=nn (fun hu=>k51 p19 p26 hu)
   let p28:=fun hu=>k134 hu p27
   k3 p25 p4 p28
  have k343:c 14 = 0 → c 29 ≠ 0 → c 2 ≠ 1 → c 39 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=fun hu=>k342 hu a4
   let p2:=nn (fun hu=>k75 p0 hu p1)
   let p3:=fun hu=>k197 hu p2
   let p4:=fun hu=>k150 a0 hu
   let p5:=fun hu=>k80 hu a0
   let p6:=nn (fun hu=>k3 p5 a2 hu)
   let p7:=fun hu=>k134 p6 hu
   let p8:=nn (fun hu=>k51 a1 hu p7)
   let p9:=fun hu=>k148 hu p8
   let p10:=nn (fun hu=>k39 p4 p9 hu)
   let p11:=fun hu=>k242 p10 hu
   let p12:=nn (fun hu=>k48 hu p3 p11)
   let p13:=fun hu=>k26 a0 hu
   let p14:=fun hu=>k116 hu a4
   let p15:=fun hu=>k326 hu a1 a2 p13 p14
   let p16:=fun hu=>k315 hu p9 p15 p11
   let p17:=fun hu=>k205 hu a4
   let p18:=fun hu=>k312 hu a3 p15 p17
   let p19:=nn (fun hu=>k55 hu p16 p18)
   k237 p12 p19
  have k344:c 3 = 0 → c 25 ≠ 1 → c 30 ≠ 0 → c 17 ≠ 1 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k117 a0 hu
   let p1:=fun hu=>k153 a0 hu
   let p2:=nn (fun hu=>k45 p1 a1 hu)
   let p3:=fun hu=>k253 p2 hu
   let p4:=nn (fun hu=>k53 a2 hu p3)
   let p5:=fun hu=>k282 hu p4
   let p6:=nn (fun hu=>k13 p0 p5 hu)
   let p7:=fun hu=>k311 hu p5 a2 a4
   let p8:=nn (fun hu=>k31 p7 a3 hu)
   k102 p6 p8
  have k345:c 15 ≠ 2 → c 3 ≠ 1 → c 38 ≠ 0 → c 17 ≠ 1 → c 42 ≠ 2 → c 7 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k330 hu a0 a4
   let p1:=fun hu=>k280 hu a6
   let p2:=nn (fun hu=>k10 hu p0 p1)
   let p3:=fun hu=>k169 p2 hu
   let p4:=nn (fun hu=>k28 p3 hu a0)
   let p5:=fun hu=>k183 p4 hu
   let p6:=fun hu=>k260 p2 hu
   let p7:=fun hu=>k248 hu a6
   let p8:=fun hu=>k344 hu p5 p6 a3 p7
   let p9:=nn (fun hu=>k6 p8 a1 hu)
   let p10:=fun hu=>k155 p9 hu
   let p11:=nn (fun hu=>k45 hu p5 p10)
   let p12:=fun hu=>k175 hu p11
   let p13:=fun hu=>k163 p9 hu
   let p14:=nn (fun hu=>k68 a2 hu p13)
   let p15:=fun hu=>k194 hu p14
   k15 p12 p15 a5
  have k346:c 3 ≠ 1 → c 38 ≠ 0 → c 44 = 2 → c 17 ≠ 1 → c 42 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k293 hu
   let p1:=nn (fun hu=>k345 hu a0 a1 a3 a4 a5 a2)
   let p2:=fun hu=>k160 p1 hu
   let p3:=nn (fun hu=>k49 hu p0 p2)
   let p4:=fun hu=>k255 hu p3
   let p5:=nn (fun hu=>k15 p4 hu a5)
   let p6:=fun hu=>k176 p5 hu
   let p7:=fun hu=>k184 p1 hu
   let p8:=nn (fun hu=>k45 hu p6 p7)
   let p9:=fun hu=>k153 hu p8
   let p10:=fun hu=>k194 p5 hu
   let p11:=nn (fun hu=>k68 a1 p10 hu)
   let p12:=fun hu=>k163 hu p11
   k6 p9 a0 p12
  have k347:c 43 = 0 → c 17 ≠ 1 → c 42 ≠ 2 → c 33 ≠ 2 → c 7 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k346 hu p0 a5 a1 a2 a4)
   let p2:=fun hu=>k136 hu a0
   let p3:=nn (fun hu=>k58 p2 hu a3)
   k210 p1 p3
  have k348:c 39 ≠ 1 → c 42 ≠ 2 → c 33 ≠ 2 → c 7 ≠ 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k248 hu a5
   let p1:=fun hu=>k338 hu a0 p0
   let p2:=fun hu=>k347 hu p1 a1 a2 a3 a5
   let p3:=fun hu=>k342 hu a5
   let p4:=nn (fun hu=>k75 p2 hu p3)
   let p5:=fun hu=>k122 hu p4
   let p6:=fun hu=>k137 hu p4
   let p7:=nn (fun hu=>k58 hu p6 a2)
   let p8:=fun hu=>k269 hu p7
   let p9:=nn (fun hu=>k17 p8 a4 hu)
   let p10:=fun hu=>k131 p9 hu
   let p11:=nn (fun hu=>k25 hu p5 p10)
   let p12:=fun hu=>k329 hu a4 p10
   let p13:=fun hu=>k324 hu p12 a1
   k343 p11 p13 p12 a0 a5
  have k349:c 39 = 1 → c 33 ≠ 2 → c 19 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k248 hu a4
   let p1:=nn (fun hu=>k316 a0 hu p0)
   let p2:=nn (fun hu=>k310 p1 hu a3 a1)
   let p3:=fun hu=>k209 p2 hu
   let p4:=nn (fun hu=>k58 p3 hu a1)
   let p5:=fun hu=>k137 p4 hu
   let p6:=fun hu=>k342 hu a4
   let p7:=nn (fun hu=>k75 hu p5 p6)
   let p8:=fun hu=>k196 hu p7
   let p9:=fun hu=>k299 hu
   let p10:=fun hu=>k258 hu a2
   let p11:=nn (fun hu=>k19 p9 hu p10)
   let p12:=fun hu=>k267 hu p11
   let p13:=fun hu=>k294 hu
   let p14:=fun hu=>k265 hu a0
   let p15:=fun hu=>k205 hu a4
   let p16:=nn (fun hu=>k65 hu p14 p15)
   let p17:=fun hu=>k206 hu p16
   let p18:=fun hu=>k297 hu
   let p19:=fun hu=>k142 hu a0
   let p20:=nn (fun hu=>k2 p18 p19 hu)
   let p21:=fun hu=>k88 p20 hu
   let p22:=nn (fun hu=>k30 p17 hu p21)
   let p23:=fun hu=>k83 p22 hu
   let p24:=nn (fun hu=>k44 p13 p23 hu)
   let p25:=fun hu=>k79 hu p24
   let p26:=nn (fun hu=>k14 hu p12 p25)
   let p27:=fun hu=>k200 p26 hu
   let p28:=fun hu=>k107 a2 hu
   let p29:=nn (fun hu=>k67 p27 hu p28)
   let p30:=fun hu=>k244 hu p29
   let p31:=fun hu=>k93 p26 hu
   let p32:=fun hu=>k276 p22 hu
   let p33:=nn (fun hu=>k55 p31 p32 hu)
   let p34:=fun hu=>k239 hu p33
   k48 p8 p30 p34
  have k350:c 31 = 2 → c 26 ≠ 0 → c 19 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k299 hu
   let p1:=fun hu=>k258 hu a2
   let p2:=nn (fun hu=>k19 p0 hu p1)
   let p3:=fun hu=>k267 hu p2
   let p4:=fun hu=>k95 hu a0
   let p5:=nn (fun hu=>k14 hu p3 p4)
   let p6:=fun hu=>k239 hu a0
   let p7:=nn (fun hu=>k48 a1 hu p6)
   let p8:=fun hu=>k244 p7 hu
   let p9:=fun hu=>k107 a2 hu
   let p10:=nn (fun hu=>k67 hu p8 p9)
   k200 p5 p10
  have k351:c 4 = 0 → c 3 = 0 → c 17 ≠ 1 → c 7 ≠ 2 → c 18 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k260 a0 hu
   let p1:=nn (fun hu=>k344 a1 hu p0 a2 a4)
   let p2:=fun hu=>k176 hu p1
   let p3:=nn (fun hu=>k15 hu p2 a3)
   let p4:=fun hu=>k255 p3 hu
   let p5:=fun hu=>k293 hu
   let p6:=fun hu=>k169 a0 hu
   let p7:=fun hu=>k183 hu p1
   let p8:=nn (fun hu=>k28 p6 p7 hu)
   let p9:=fun hu=>k160 p8 hu
   k49 p4 p5 p9
  have k352:c 26 = 1 → c 20 ≠ 0 → c 11 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k272 hu p1
   let p3:=fun hu=>k241 hu a0
   let p4:=nn (fun hu=>k39 a1 p3 hu)
   let p5:=fun hu=>k112 hu p4
   k20 p2 a2 p5
  have k353:c 35 = 1 → c 31 ≠ 2 → c 26 ≠ 0 → c 14 ≠ 0 → c 42 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k125 hu a0
   let p1:=fun hu=>k109 hu a4
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k132 hu p2
   let p4:=fun hu=>k292 hu
   let p5:=fun hu=>k92 hu a4
   let p6:=nn (fun hu=>k18 p4 hu p5)
   let p7:=fun hu=>k233 hu p6
   let p8:=nn (fun hu=>k3 p3 p7 hu)
   let p9:=fun hu=>k82 p8 hu
   let p10:=nn (fun hu=>k25 a3 hu p9)
   let p11:=fun hu=>k147 hu p2
   let p12:=fun hu=>k186 hu a0
   let p13:=fun hu=>k352 hu p11 p12 a1
   let p14:=nn (fun hu=>k48 a2 p13 hu)
   let p15:=fun hu=>k242 hu p14
   let p16:=nn (fun hu=>k39 p11 hu p15)
   k151 p10 p16
  have k354:c 43 = 0 → c 42 = 2 → c 17 ≠ 1 → c 33 ≠ 2 → c 19 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k196 hu a0
   let p1:=fun hu=>k350 hu p0 a4
   let p2:=fun hu=>k121 hu a0
   let p3:=fun hu=>k353 hu p1 p0 p2 a1
   let p4:=fun hu=>k116 hu a5
   let p5:=nn (fun hu=>k62 hu p3 p4)
   let p6:=fun hu=>k288 hu p5
   let p7:=fun hu=>k146 hu a1
   let p8:=nn (fun hu=>k22 p6 hu p7)
   let p9:=fun hu=>k228 hu p8
   let p10:=fun hu=>k280 hu a5
   let p11:=nn (fun hu=>k10 hu p9 p10)
   let p12:=fun hu=>k169 p11 hu
   let p13:=fun hu=>k172 hu a0
   let p14:=fun hu=>k232 hu a4
   let p15:=fun hu=>k248 hu a5
   let p16:=fun hu=>k351 p11 hu a2 p14 p15
   let p17:=fun hu=>k136 hu a0
   let p18:=nn (fun hu=>k58 p17 hu a3)
   let p19:=fun hu=>k210 hu p18
   let p20:=nn (fun hu=>k6 p16 p19 hu)
   let p21:=fun hu=>k163 p20 hu
   let p22:=nn (fun hu=>k68 p13 hu p21)
   let p23:=fun hu=>k194 hu p22
   let p24:=nn (fun hu=>k15 hu p23 p14)
   let p25:=fun hu=>k175 p24 hu
   let p26:=fun hu=>k155 p20 hu
   let p27:=nn (fun hu=>k45 p25 hu p26)
   let p28:=fun hu=>k183 hu p27
   let p29:=fun hu=>k255 p24 hu
   let p30:=fun hu=>k293 hu
   let p31:=nn (fun hu=>k49 p29 p30 hu)
   let p32:=fun hu=>k160 hu p31
   k28 p12 p28 p32
  have k355:c 33 ≠ 2 → c 19 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k349 hu a0 a1 a2 a3
   let p1:=fun hu=>k232 hu a1
   let p2:=nn (fun hu=>k348 p0 hu a0 p1 a2 a3)
   let p3:=fun hu=>k248 hu a3
   let p4:=fun hu=>k338 hu p0 p3
   let p5:=fun hu=>k354 hu p2 p4 a0 a1 a3
   let p6:=fun hu=>k342 hu a3
   let p7:=nn (fun hu=>k75 p5 hu p6)
   let p8:=fun hu=>k122 hu p7
   let p9:=fun hu=>k137 hu p7
   let p10:=nn (fun hu=>k58 hu p9 a0)
   let p11:=fun hu=>k269 hu p10
   let p12:=nn (fun hu=>k17 p11 a2 hu)
   let p13:=fun hu=>k131 p12 hu
   let p14:=nn (fun hu=>k25 hu p8 p13)
   let p15:=fun hu=>k292 hu
   let p16:=fun hu=>k92 hu p2
   let p17:=nn (fun hu=>k18 p15 hu p16)
   let p18:=fun hu=>k233 hu p17
   let p19:=nn (fun hu=>k343 p14 hu p18 p0 a3)
   let p20:=fun hu=>k124 p19 hu
   let p21:=fun hu=>k116 hu a3
   let p22:=nn (fun hu=>k62 p20 hu p21)
   let p23:=fun hu=>k289 hu p22
   let p24:=fun hu=>k146 hu p2
   let p25:=nn (fun hu=>k22 hu p23 p24)
   let p26:=fun hu=>k280 hu a3
   let p27:=nn (fun hu=>k303 p25 hu p26)
   let p28:=fun hu=>k182 p27 hu
   let p29:=fun hu=>k209 hu p10
   let p30:=fun hu=>k227 hu p25
   let p31:=nn (fun hu=>k10 p30 hu p26)
   let p32:=fun hu=>k261 p31 hu
   let p33:=fun hu=>k320 hu p29 p32 a2 a0
   let p34:=nn (fun hu=>k45 p28 hu p33)
   let p35:=fun hu=>k176 hu p34
   let p36:=nn (fun hu=>k15 hu p35 p1)
   let p37:=fun hu=>k193 p36 hu
   let p38:=fun hu=>k173 hu p7
   let p39:=fun hu=>k154 hu p34
   let p40:=nn (fun hu=>k6 p29 p39 hu)
   let p41:=fun hu=>k163 p40 hu
   k68 p37 p38 p41
  have k356:c 42 = 2 → c 2 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k109 hu a0
   let p1:=nn (fun hu=>k51 hu a2 p0)
   let p2:=fun hu=>k132 hu p1
   let p3:=fun hu=>k292 hu
   let p4:=fun hu=>k92 hu a0
   let p5:=nn (fun hu=>k18 p3 hu p4)
   let p6:=fun hu=>k233 hu p5
   k3 p2 p6 a1
  have k357:c 3 = 1 → c 42 ≠ 2 → c 17 ≠ 1 → c 5 ≠ 0 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k13 a3 p0 hu)
   let p2:=fun hu=>k102 p1 hu
   let p3:=nn (fun hu=>k31 hu a2 p2)
   let p4:=fun hu=>k248 hu a4
   let p5:=nn (fun hu=>k311 p3 p0 hu p4)
   let p6:=fun hu=>k260 hu p5
   let p7:=fun hu=>k280 hu a4
   let p8:=nn (fun hu=>k10 p6 hu p7)
   let p9:=fun hu=>k251 hu p5
   let p10:=fun hu=>k154 a0 hu
   let p11:=nn (fun hu=>k45 p9 p10 hu)
   let p12:=fun hu=>k184 hu p11
   k330 p8 p12 a1
  have k358:c 42 ≠ 2 → c 17 ≠ 1 → c 5 ≠ 0 → c 3 ≠ 2 → c 7 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k357 hu a0 a1 a2 a5
   let p1:=nn (fun hu=>k6 hu p0 a3)
   let p2:=fun hu=>k161 p1 hu
   k346 p0 p2 a5 a1 a0 a4
  have k359:c 42 = 2 → c 35 = 1 → c 14 ≠ 0 → c 19 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k125 hu a1
   let p1:=nn (fun hu=>k356 a0 hu p0)
   let p2:=fun hu=>k82 p1 hu
   let p3:=nn (fun hu=>k25 a2 hu p2)
   let p4:=fun hu=>k122 p3 hu
   let p5:=nn (fun hu=>k75 hu p4 a4)
   let p6:=fun hu=>k196 hu p5
   let p7:=fun hu=>k350 hu p6 a3
   k353 a1 p7 p6 a2 a0
  have k360:c 35 = 1 → c 5 ≠ 0 → c 14 ≠ 0 → c 3 ≠ 2 → c 19 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k342 hu a5
   let p1:=fun hu=>k359 hu a0 a2 a4 p0
   let p2:=fun hu=>k232 hu a4
   let p3:=nn (fun hu=>k358 p1 hu a1 a3 p2 a5)
   let p4:=fun hu=>k248 hu a5
   let p5:=nn (fun hu=>k338 p3 hu p4)
   let p6:=fun hu=>k265 hu p5
   let p7:=fun hu=>k205 hu a5
   let p8:=nn (fun hu=>k65 hu p6 p7)
   let p9:=fun hu=>k206 hu p8
   let p10:=fun hu=>k297 hu
   let p11:=fun hu=>k142 hu p5
   let p12:=nn (fun hu=>k2 p10 p11 hu)
   let p13:=fun hu=>k88 p12 hu
   let p14:=nn (fun hu=>k30 p9 hu p13)
   let p15:=fun hu=>k276 p14 hu
   let p16:=fun hu=>k213 hu p8
   let p17:=fun hu=>k186 hu a0
   let p18:=nn (fun hu=>k20 p16 p17 hu)
   let p19:=fun hu=>k274 p18 hu
   let p20:=nn (fun hu=>k55 hu p15 p19)
   let p21:=fun hu=>k93 hu p20
   let p22:=fun hu=>k299 hu
   let p23:=fun hu=>k258 hu a4
   let p24:=nn (fun hu=>k19 p22 hu p23)
   let p25:=fun hu=>k267 hu p24
   let p26:=fun hu=>k294 hu
   let p27:=fun hu=>k83 p14 hu
   let p28:=nn (fun hu=>k44 p26 p27 hu)
   let p29:=fun hu=>k79 hu p28
   k14 p21 p25 p29
  have k361:c 31 = 2 → c 11 ≠ 0 → c 14 ≠ 0 → c 19 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k350 a0 hu a3)
   let p1:=fun hu=>k196 p0 hu
   let p2:=nn (fun hu=>k75 p1 hu a4)
   let p3:=fun hu=>k122 hu p2
   let p4:=fun hu=>k240 hu p0
   let p5:=fun hu=>k274 hu a0
   let p6:=nn (fun hu=>k20 a1 hu p5)
   let p7:=fun hu=>k111 p6 hu
   let p8:=nn (fun hu=>k39 p4 p7 hu)
   let p9:=fun hu=>k152 hu p8
   k25 a2 p3 p9
  have k362:c 17 ≠ 1 → c 12 ≠ 0 → c 5 ≠ 0 → c 3 ≠ 2 → c 7 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k358 hu a0 a2 a3 a4 a5)
   let p1:=fun hu=>k146 hu p0
   let p2:=nn (fun hu=>k22 a1 hu p1)
   let p3:=fun hu=>k228 hu p2
   let p4:=fun hu=>k280 hu a5
   let p5:=nn (fun hu=>k10 hu p3 p4)
   let p6:=fun hu=>k248 hu a5
   let p7:=fun hu=>k351 p5 hu a0 a4 p6
   let p8:=nn (fun hu=>k6 p7 hu a3)
   let p9:=fun hu=>k118 p8 hu
   let p10:=nn (fun hu=>k13 a2 p9 hu)
   let p11:=fun hu=>k260 p5 hu
   let p12:=fun hu=>k311 hu p9 p11 p6
   let p13:=nn (fun hu=>k31 p12 a0 hu)
   k102 p10 p13
  have k363:c 5 ≠ 0 → c 14 ≠ 0 → c 3 ≠ 2 → c 19 = 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k360 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k116 hu a4
   let p2:=nn (fun hu=>k62 hu p0 p1)
   let p3:=fun hu=>k288 hu p2
   let p4:=fun hu=>k232 hu a3
   let p5:=nn (fun hu=>k362 hu p3 a0 a2 p4 a4)
   let p6:=fun hu=>k248 hu a4
   let p7:=nn (fun hu=>k338 p5 hu p6)
   let p8:=fun hu=>k265 hu p7
   let p9:=fun hu=>k205 hu a4
   let p10:=nn (fun hu=>k65 hu p8 p9)
   let p11:=fun hu=>k206 hu p10
   let p12:=fun hu=>k297 hu
   let p13:=fun hu=>k142 hu p7
   let p14:=nn (fun hu=>k2 p12 p13 hu)
   let p15:=fun hu=>k88 p14 hu
   let p16:=nn (fun hu=>k30 p11 hu p15)
   let p17:=fun hu=>k276 p16 hu
   let p18:=fun hu=>k185 hu p2
   let p19:=fun hu=>k342 hu a4
   let p20:=fun hu=>k361 hu p18 a1 a3 p19
   let p21:=nn (fun hu=>k55 hu p17 p20)
   let p22:=fun hu=>k93 hu p21
   let p23:=fun hu=>k299 hu
   let p24:=fun hu=>k258 hu a3
   let p25:=nn (fun hu=>k19 p23 hu p24)
   let p26:=fun hu=>k267 hu p25
   let p27:=fun hu=>k294 hu
   let p28:=fun hu=>k83 p16 hu
   let p29:=nn (fun hu=>k44 p27 p28 hu)
   let p30:=fun hu=>k79 hu p29
   k14 p22 p26 p30
  have k364:c 19 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k355 hu a0 a1 a2)
   let p1:=fun hu=>k271 hu p0
   let p2:=nn (fun hu=>k17 hu a1 p1)
   let p3:=fun hu=>k129 p2 hu
   let p4:=fun hu=>k211 hu p0
   let p5:=nn (fun hu=>k363 hu p3 p4 a0 a2)
   let p6:=fun hu=>k100 p5 hu
   let p7:=fun hu=>k295 hu
   let p8:=fun hu=>k219 p5 hu
   let p9:=fun hu=>k158 hu p0
   let p10:=nn (fun hu=>k42 p8 hu p9)
   let p11:=fun hu=>k167 p10 hu
   let p12:=nn (fun hu=>k72 p7 p11 hu)
   let p13:=fun hu=>k189 hu p12
   let p14:=nn (fun hu=>k31 p6 hu p13)
   let p15:=fun hu=>k248 hu a2
   let p16:=nn (fun hu=>k338 p14 hu p15)
   let p17:=fun hu=>k265 hu p16
   let p18:=fun hu=>k205 hu a2
   let p19:=nn (fun hu=>k65 hu p17 p18)
   let p20:=fun hu=>k206 hu p19
   let p21:=fun hu=>k297 hu
   let p22:=fun hu=>k142 hu p16
   let p23:=nn (fun hu=>k2 p21 p22 hu)
   let p24:=fun hu=>k88 p23 hu
   let p25:=nn (fun hu=>k30 p20 hu p24)
   let p26:=fun hu=>k276 p25 hu
   let p27:=fun hu=>k213 hu p19
   let p28:=fun hu=>k342 hu a2
   let p29:=fun hu=>k361 hu p27 p3 a0 p28
   let p30:=nn (fun hu=>k55 hu p26 p29)
   let p31:=fun hu=>k93 hu p30
   let p32:=fun hu=>k299 hu
   let p33:=fun hu=>k258 hu a0
   let p34:=nn (fun hu=>k19 p32 hu p33)
   let p35:=fun hu=>k267 hu p34
   let p36:=fun hu=>k294 hu
   let p37:=fun hu=>k83 p25 hu
   let p38:=nn (fun hu=>k44 p36 p37 hu)
   let p39:=fun hu=>k79 hu p38
   k14 p31 p35 p39
  have k365:c 31 = 0 → c 38 ≠ 1 → c 37 ≠ 0 → c 6 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k93 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a3)
   let p2:=fun hu=>k201 p1 hu
   let p3:=nn (fun hu=>k67 a2 p2 hu)
   let p4:=fun hu=>k166 p3 hu
   let p5:=nn (fun hu=>k68 hu a1 p4)
   let p6:=fun hu=>k172 p5 hu
   let p7:=fun hu=>k237 hu a0
   let p8:=fun hu=>k245 hu p3
   let p9:=nn (fun hu=>k48 p7 hu p8)
   let p10:=fun hu=>k197 p9 hu
   k75 p6 p10 a4
  have k366:c 43 = 1 → c 14 ≠ 0 → c 20 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 hu a0
   let p1:=nn (fun hu=>k48 hu p0 a3)
   let p2:=fun hu=>k240 hu p1
   let p3:=fun hu=>k122 hu a0
   let p4:=nn (fun hu=>k25 a1 p3 hu)
   let p5:=fun hu=>k152 p4 hu
   k39 p2 a2 p5
  have k367:c 43 = 0 → c 26 ≠ 2 → c 38 ≠ 1 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 hu a0
   let p1:=nn (fun hu=>k48 p0 hu a1)
   let p2:=fun hu=>k244 p1 hu
   let p3:=fun hu=>k172 hu a0
   let p4:=nn (fun hu=>k68 p3 a2 hu)
   let p5:=fun hu=>k166 hu p4
   k67 a3 p2 p5
  have k368:c 17 = 1 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k296 hu
   let p1:=fun hu=>k248 hu a2
   let p2:=nn (fun hu=>k338 a0 hu p1)
   let p3:=fun hu=>k265 hu p2
   let p4:=fun hu=>k205 hu a2
   let p5:=nn (fun hu=>k65 hu p3 p4)
   let p6:=fun hu=>k235 hu p5
   let p7:=fun hu=>k293 hu
   let p8:=nn (fun hu=>k49 p6 p7 hu)
   let p9:=fun hu=>k97 p8 hu
   let p10:=nn (fun hu=>k73 p0 hu p9)
   let p11:=fun hu=>k103 hu p10
   let p12:=fun hu=>k364 hu a1 a2
   let p13:=nn (fun hu=>k36 hu p11 p12)
   let p14:=fun hu=>k230 hu p13
   let p15:=fun hu=>k256 hu p8
   let p16:=nn (fun hu=>k15 p14 hu p15)
   let p17:=fun hu=>k194 p16 hu
   let p18:=fun hu=>k105 p13 hu
   let p19:=fun hu=>k294 hu
   let p20:=fun hu=>k206 hu p5
   let p21:=fun hu=>k297 hu
   let p22:=fun hu=>k142 hu p2
   let p23:=nn (fun hu=>k2 p21 p22 hu)
   let p24:=fun hu=>k88 p23 hu
   let p25:=nn (fun hu=>k30 p20 hu p24)
   let p26:=fun hu=>k83 p25 hu
   let p27:=nn (fun hu=>k44 p19 p26 hu)
   let p28:=fun hu=>k79 hu p27
   let p29:=fun hu=>k342 hu a2
   let p30:=fun hu=>k365 hu p17 p18 p28 p29
   let p31:=fun hu=>k276 p25 hu
   let p32:=nn (fun hu=>k55 p30 p31 hu)
   let p33:=fun hu=>k239 hu p32
   let p34:=fun hu=>k367 hu p33 p17 p18
   let p35:=nn (fun hu=>k75 p34 hu p29)
   let p36:=fun hu=>k213 hu p5
   let p37:=fun hu=>k274 hu p32
   let p38:=nn (fun hu=>k20 p36 hu p37)
   let p39:=fun hu=>k111 p38 hu
   let p40:=nn (fun hu=>k366 p35 hu p39 p33)
   let p41:=fun hu=>k129 hu p40
   let p42:=nn (fun hu=>k17 p41 a1 hu)
   let p43:=fun hu=>k271 p42 hu
   let p44:=nn (fun hu=>k310 a0 hu a1 p43)
   let p45:=fun hu=>k137 hu p35
   let p46:=nn (fun hu=>k58 hu p45 p43)
   k209 p44 p46
  have k369:c 14 = 0 → c 25 ≠ 1 → c 33 ≠ 1 → c 11 = 0 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k185 a3 hu
   let p1:=fun hu=>k116 hu a5
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k289 hu p2
   let p4:=fun hu=>k26 a0 hu
   let p5:=fun hu=>k329 hu a4 p4
   let p6:=nn (fun hu=>k326 a3 hu p5 p4 p1)
   let p7:=nn (fun hu=>k324 p6 p5 hu)
   let p8:=fun hu=>k146 hu p7
   let p9:=nn (fun hu=>k22 hu p3 p8)
   let p10:=fun hu=>k280 hu a5
   let p11:=nn (fun hu=>k303 p9 hu p10)
   let p12:=fun hu=>k182 p11 hu
   let p13:=fun hu=>k129 hu a0
   let p14:=nn (fun hu=>k17 p13 a4 hu)
   let p15:=fun hu=>k271 p14 hu
   let p16:=nn (fun hu=>k58 hu a2 p15)
   let p17:=fun hu=>k209 hu p16
   let p18:=fun hu=>k227 hu p9
   let p19:=nn (fun hu=>k10 p18 hu p10)
   let p20:=fun hu=>k261 p19 hu
   let p21:=fun hu=>k320 hu p17 p20 a4 p15
   k45 p12 a1 p21
  have k370:c 7 = 1 → c 43 = 1 → c 11 = 0 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k295 hu
   let p1:=fun hu=>k176 a0 hu
   let p2:=fun hu=>k137 hu a1
   let p3:=fun hu=>k369 hu p1 p2 a2 a3 a4
   let p4:=fun hu=>k122 hu a1
   let p5:=nn (fun hu=>k25 p3 p4 hu)
   let p6:=fun hu=>k82 hu p5
   let p7:=fun hu=>k185 a2 hu
   let p8:=fun hu=>k116 hu a4
   let p9:=nn (fun hu=>k62 p7 hu p8)
   let p10:=fun hu=>k125 hu p9
   let p11:=fun hu=>k356 hu p6 p10
   let p12:=fun hu=>k368 hu a3 a4
   let p13:=fun hu=>k213 a2 hu
   let p14:=fun hu=>k205 hu a4
   let p15:=nn (fun hu=>k65 p13 hu p14)
   let p16:=fun hu=>k265 p15 hu
   let p17:=fun hu=>k16 a0 hu
   let p18:=nn (fun hu=>k348 p16 p11 hu p17 a3 a4)
   let p19:=fun hu=>k211 hu p18
   let p20:=nn (fun hu=>k358 p11 p12 hu p19 p17 a4)
   let p21:=fun hu=>k219 p20 hu
   let p22:=fun hu=>k158 hu p18
   let p23:=nn (fun hu=>k42 p21 hu p22)
   let p24:=fun hu=>k167 p23 hu
   let p25:=fun hu=>k100 p20 hu
   let p26:=nn (fun hu=>k31 p25 p12 hu)
   let p27:=fun hu=>k189 p26 hu
   k72 p0 p24 p27
  have k371:c 7 = 0 → c 37 ≠ 0 → c 38 ≠ 1 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 a0 hu
   let p1:=nn (fun hu=>k36 p0 hu a3)
   let p2:=fun hu=>k106 p1 hu
   let p3:=fun hu=>k193 a0 hu
   let p4:=nn (fun hu=>k68 p3 a2 hu)
   let p5:=fun hu=>k166 hu p4
   k67 a1 p2 p5
  have k372:c 25 = 0 → c 3 ≠ 2 → c 22 ≠ 2 → c 42 ≠ 2 → c 17 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k153 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a1)
   let p2:=nn (fun hu=>k357 p1 a3 a4 hu a5)
   let p3:=fun hu=>k219 p2 hu
   let p4:=nn (fun hu=>k42 p3 hu a2)
   let p5:=fun hu=>k295 hu
   let p6:=fun hu=>k118 p1 hu
   let p7:=fun hu=>k251 a0 hu
   let p8:=fun hu=>k248 hu a5
   let p9:=fun hu=>k311 hu p6 p7 p8
   let p10:=nn (fun hu=>k31 p9 a4 hu)
   let p11:=fun hu=>k189 p10 hu
   let p12:=nn (fun hu=>k72 p5 hu p11)
   k167 p4 p12
  have k373:c 14 = 2 → c 3 ≠ 0 → c 25 ≠ 2 → c 33 ≠ 1 → c 29 ≠ 1 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k131 hu a0
   let p1:=nn (fun hu=>k17 hu a5 p0)
   let p2:=fun hu=>k269 p1 hu
   let p3:=nn (fun hu=>k58 p2 a3 hu)
   let p4:=fun hu=>k211 hu p3
   let p5:=nn (fun hu=>k6 a1 hu p4)
   let p6:=fun hu=>k158 hu p3
   let p7:=fun hu=>k82 hu a0
   let p8:=fun hu=>k356 hu p7 a4
   let p9:=fun hu=>k368 hu a5 a6
   let p10:=fun hu=>k372 hu p4 p6 p8 p9 a6
   let p11:=nn (fun hu=>k45 p10 hu a2)
   k154 p5 p11
  have k374:c 43 = 1 → c 31 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k122 hu a0
   let p1:=fun hu=>k173 hu a0
   let p2:=fun hu=>k197 hu a0
   let p3:=fun hu=>k239 hu a1
   let p4:=nn (fun hu=>k48 hu p2 p3)
   let p5:=fun hu=>k243 p4 hu
   let p6:=fun hu=>k364 hu a2 a3
   let p7:=fun hu=>k371 hu p5 p1 p6
   let p8:=fun hu=>k368 hu a2 a3
   let p9:=fun hu=>k248 hu a3
   let p10:=fun hu=>k316 hu p8 p9
   let p11:=fun hu=>k205 hu a3
   let p12:=nn (fun hu=>k312 a1 p10 hu p11)
   let p13:=fun hu=>k370 hu a0 p12 a2 a3
   let p14:=nn (fun hu=>k15 p7 p13 hu)
   let p15:=fun hu=>k195 p14 hu
   let p16:=nn (fun hu=>k68 hu p1 p15)
   let p17:=fun hu=>k161 hu p16
   let p18:=fun hu=>k177 p14 hu
   let p19:=fun hu=>k137 hu a0
   let p20:=fun hu=>k185 p12 hu
   let p21:=fun hu=>k116 hu a3
   let p22:=nn (fun hu=>k62 p20 hu p21)
   let p23:=fun hu=>k125 hu p22
   let p24:=fun hu=>k373 hu p17 p18 p19 p23 a2 a3
   let p25:=nn (fun hu=>k25 hu p0 p24)
   let p26:=fun hu=>k329 hu a2 p24
   let p27:=nn (fun hu=>k343 p25 hu p26 p10 a3)
   let p28:=fun hu=>k293 hu
   let p29:=fun hu=>k256 p14 hu
   let p30:=nn (fun hu=>k49 hu p28 p29)
   let p31:=fun hu=>k159 hu p30
   let p32:=fun hu=>k280 hu a3
   let p33:=fun hu=>k303 hu p31 p32
   let p34:=fun hu=>k289 hu p22
   let p35:=nn (fun hu=>k22 p33 p34 hu)
   let p36:=fun hu=>k146 p35 hu
   k324 p27 p26 p36
  have k375:c 31 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k296 hu
   let p1:=fun hu=>k368 hu a1 a2
   let p2:=fun hu=>k248 hu a2
   let p3:=fun hu=>k316 hu p1 p2
   let p4:=fun hu=>k205 hu a2
   let p5:=nn (fun hu=>k312 a0 p3 hu p4)
   let p6:=fun hu=>k185 p5 hu
   let p7:=fun hu=>k116 hu a2
   let p8:=nn (fun hu=>k62 p6 hu p7)
   let p9:=fun hu=>k125 hu p8
   let p10:=fun hu=>k110 p5 hu
   let p11:=fun hu=>k374 hu a0 a1 a2
   let p12:=fun hu=>k342 hu a2
   let p13:=nn (fun hu=>k75 hu p11 p12)
   let p14:=fun hu=>k196 hu p13
   let p15:=fun hu=>k239 hu a0
   let p16:=nn (fun hu=>k48 p14 hu p15)
   let p17:=fun hu=>k241 hu p16
   let p18:=nn (fun hu=>k39 p10 p17 hu)
   let p19:=fun hu=>k149 p18 hu
   let p20:=nn (fun hu=>k51 hu p9 p19)
   let p21:=fun hu=>k152 hu p18
   let p22:=fun hu=>k329 hu a1 p21
   let p23:=nn (fun hu=>k324 p20 p22 hu)
   let p24:=fun hu=>k304 hu p23 p15 a2
   let p25:=nn (fun hu=>k73 p0 hu p24)
   let p26:=fun hu=>k103 hu p25
   let p27:=fun hu=>k364 hu a1 a2
   let p28:=nn (fun hu=>k36 hu p26 p27)
   let p29:=fun hu=>k230 hu p28
   let p30:=fun hu=>k105 p28 hu
   let p31:=nn (fun hu=>k367 p13 p15 hu p30)
   let p32:=fun hu=>k194 hu p31
   let p33:=fun hu=>k289 hu p8
   let p34:=fun hu=>k146 hu p23
   let p35:=nn (fun hu=>k22 hu p33 p34)
   let p36:=fun hu=>k280 hu a2
   let p37:=nn (fun hu=>k303 p35 hu p36)
   let p38:=fun hu=>k159 p37 hu
   let p39:=fun hu=>k293 hu
   let p40:=nn (fun hu=>k49 p38 p39 hu)
   let p41:=fun hu=>k256 hu p40
   k15 p29 p32 p41
  have k376:c 43 = 0 → c 35 = 1 → c 42 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k196 hu a0
   let p1:=fun hu=>k121 hu a0
   k353 a1 a3 p0 p1 a2
  have k377:c 29 ≠ 1 → c 42 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k296 hu
   let p1:=fun hu=>k109 hu a1
   let p2:=nn (fun hu=>k51 hu a0 p1)
   let p3:=fun hu=>k124 p2 hu
   let p4:=fun hu=>k116 hu a3
   let p5:=nn (fun hu=>k62 p3 hu p4)
   let p6:=fun hu=>k289 hu p5
   let p7:=fun hu=>k146 hu a1
   let p8:=nn (fun hu=>k22 hu p6 p7)
   let p9:=fun hu=>k280 hu a3
   let p10:=nn (fun hu=>k303 p8 hu p9)
   let p11:=fun hu=>k159 p10 hu
   let p12:=fun hu=>k293 hu
   let p13:=nn (fun hu=>k49 p11 p12 hu)
   let p14:=fun hu=>k97 p13 hu
   let p15:=nn (fun hu=>k73 p0 hu p14)
   let p16:=fun hu=>k103 hu p15
   let p17:=fun hu=>k364 hu a2 a3
   let p18:=nn (fun hu=>k36 hu p16 p17)
   let p19:=fun hu=>k230 hu p18
   let p20:=fun hu=>k182 p10 hu
   let p21:=fun hu=>k375 hu a2 a3
   let p22:=fun hu=>k376 hu p5 a1 p21
   let p23:=fun hu=>k322 a1 hu a3
   let p24:=nn (fun hu=>k75 p22 hu p23)
   let p25:=fun hu=>k137 hu p24
   let p26:=fun hu=>k122 hu p24
   let p27:=nn (fun hu=>k356 a1 hu a0)
   let p28:=fun hu=>k82 p27 hu
   let p29:=nn (fun hu=>k25 hu p26 p28)
   let p30:=fun hu=>k129 hu p29
   let p31:=nn (fun hu=>k17 p30 a2 hu)
   let p32:=fun hu=>k271 p31 hu
   let p33:=nn (fun hu=>k58 hu p25 p32)
   let p34:=fun hu=>k209 hu p33
   let p35:=fun hu=>k227 hu p8
   let p36:=nn (fun hu=>k10 p35 hu p9)
   let p37:=fun hu=>k261 p36 hu
   let p38:=fun hu=>k320 hu p34 p37 a2 p32
   let p39:=nn (fun hu=>k45 p20 hu p38)
   let p40:=fun hu=>k176 hu p39
   let p41:=fun hu=>k256 hu p13
   k15 p19 p40 p41
  have k378:c 5 = 0 → c 22 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k295 hu
   let p1:=fun hu=>k219 a0 hu
   let p2:=nn (fun hu=>k42 p1 hu a1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k100 a0 hu
   let p5:=nn (fun hu=>k31 p4 a2 hu)
   let p6:=fun hu=>k189 p5 hu
   k72 p0 p3 p6
  have k379:c 43 = 1 → c 42 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k377 hu a1 a2 a3)
   let p1:=fun hu=>k52 hu p0
   let p2:=fun hu=>k133 hu p0
   let p3:=fun hu=>k368 hu a2 a3
   let p4:=fun hu=>k248 hu a3
   let p5:=fun hu=>k316 hu p3 p4
   let p6:=fun hu=>k343 hu p1 p2 p5 a3
   let p7:=fun hu=>k122 hu a0
   let p8:=nn (fun hu=>k25 p6 p7 hu)
   let p9:=fun hu=>k131 hu p8
   let p10:=nn (fun hu=>k17 hu a2 p9)
   let p11:=fun hu=>k269 p10 hu
   let p12:=fun hu=>k137 hu a0
   let p13:=nn (fun hu=>k58 p11 p12 hu)
   let p14:=fun hu=>k158 hu p13
   let p15:=fun hu=>k378 hu p14 p3
   let p16:=fun hu=>k173 hu a0
   let p17:=fun hu=>k125 p0 hu
   let p18:=fun hu=>k116 hu a3
   let p19:=nn (fun hu=>k62 hu p17 p18)
   let p20:=fun hu=>k288 hu p19
   let p21:=fun hu=>k211 hu p13
   let p22:=nn (fun hu=>k362 p3 p20 p15 p21 hu a3)
   let p23:=fun hu=>k195 p22 hu
   let p24:=nn (fun hu=>k68 hu p16 p23)
   let p25:=fun hu=>k161 hu p24
   let p26:=nn (fun hu=>k6 p25 hu p21)
   let p27:=fun hu=>k118 p26 hu
   let p28:=nn (fun hu=>k13 p15 p27 hu)
   let p29:=fun hu=>k146 hu a1
   let p30:=nn (fun hu=>k22 p20 hu p29)
   let p31:=fun hu=>k228 hu p30
   let p32:=fun hu=>k280 hu a3
   let p33:=nn (fun hu=>k10 hu p31 p32)
   let p34:=fun hu=>k260 p33 hu
   let p35:=fun hu=>k311 hu p27 p34 p4
   let p36:=nn (fun hu=>k31 p35 p3 hu)
   k102 p28 p36
  have k380:c 6 = 1 → c 31 ≠ 2 → c 16 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k94 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a1)
   let p2:=fun hu=>k275 hu p1
   let p3:=fun hu=>k294 hu
   let p4:=fun hu=>k78 a0 hu
   let p5:=nn (fun hu=>k44 p3 p4 hu)
   let p6:=fun hu=>k84 hu p5
   k30 p2 a2 p6
  have k381:c 38 = 2 → c 33 ≠ 0 → c 4 = 0 → c 12 ≠ 0 → c 17 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k195 hu a0
   let p1:=fun hu=>k248 hu a5
   let p2:=fun hu=>k351 a2 hu a4 p0 p1
   let p3:=fun hu=>k163 hu a0
   let p4:=nn (fun hu=>k6 p2 hu p3)
   let p5:=fun hu=>k210 p4 hu
   let p6:=nn (fun hu=>k362 a4 a3 hu p3 p0 a5)
   let p7:=nn (fun hu=>k378 p6 hu a4)
   let p8:=fun hu=>k158 p7 hu
   k58 a1 p5 p8
  have k382:c 42 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k375 hu a1 a2
   let p1:=fun hu=>k368 hu a1 a2
   let p2:=fun hu=>k248 hu a2
   let p3:=fun hu=>k316 hu p1 p2
   let p4:=fun hu=>k205 hu a2
   let p5:=fun hu=>k313 hu p3 p4
   let p6:=fun hu=>k380 hu p0 p5
   let p7:=fun hu=>k364 hu a1 a2
   let p8:=fun hu=>k379 hu a0 a1 a2
   let p9:=fun hu=>k322 a0 hu a2
   let p10:=nn (fun hu=>k75 hu p8 p9)
   let p11:=fun hu=>k172 hu p10
   let p12:=fun hu=>k136 hu p10
   let p13:=nn (fun hu=>k377 hu a0 a1 a2)
   let p14:=fun hu=>k125 p13 hu
   let p15:=fun hu=>k116 hu a2
   let p16:=nn (fun hu=>k62 hu p14 p15)
   let p17:=fun hu=>k288 hu p16
   let p18:=fun hu=>k146 hu a0
   let p19:=nn (fun hu=>k22 p17 hu p18)
   let p20:=fun hu=>k228 hu p19
   let p21:=fun hu=>k280 hu a2
   let p22:=nn (fun hu=>k10 hu p20 p21)
   let p23:=fun hu=>k381 hu p12 p22 p17 p1 a2
   let p24:=nn (fun hu=>k68 p11 hu p23)
   let p25:=fun hu=>k165 hu p24
   let p26:=fun hu=>k325 hu p7 p25
   let p27:=nn (fun hu=>k14 hu p6 p26)
   let p28:=fun hu=>k200 p27 hu
   let p29:=fun hu=>k148 hu p13
   let p30:=fun hu=>k185 hu p16
   let p31:=nn (fun hu=>k327 p29 p0 p30 p26 p5 hu p4)
   let p32:=fun hu=>k245 p31 hu
   k67 p28 p25 p32
  have k383:c 38 = 1 → c 6 ≠ 1 → c 31 ≠ 2 → c 19 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=nn (fun hu=>k75 hu p0 a4)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k165 hu a0
   let p4:=fun hu=>k325 hu a3 p3
   let p5:=nn (fun hu=>k14 hu a1 p4)
   let p6:=fun hu=>k93 p5 hu
   let p7:=nn (fun hu=>k55 p6 hu a2)
   let p8:=fun hu=>k238 hu p7
   let p9:=fun hu=>k200 p5 hu
   let p10:=nn (fun hu=>k67 p9 p3 hu)
   let p11:=fun hu=>k245 hu p10
   k48 p2 p8 p11
  have k384:c 38 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k69 hu a0
   let p1:=fun hu=>k368 hu a1 a2
   let p2:=fun hu=>k382 hu a1 a2
   let p3:=fun hu=>k195 hu a0
   let p4:=nn (fun hu=>k346 hu p0 a2 p1 p2 p3)
   let p5:=nn (fun hu=>k357 p4 p2 p1 hu a2)
   let p6:=nn (fun hu=>k378 p5 hu p1)
   let p7:=fun hu=>k248 hu a2
   let p8:=fun hu=>k316 hu p1 p7
   let p9:=nn (fun hu=>k348 p8 p2 hu p3 a1 a2)
   k158 p6 p9
  have k385:c 33 = 2 → c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k382 hu a1 a2
   let p1:=fun hu=>k368 hu a1 a2
   let p2:=fun hu=>k158 hu a0
   let p3:=fun hu=>k378 hu p2 p1
   let p4:=fun hu=>k357 hu p0 p1 p3 a2
   let p5:=fun hu=>k211 hu a0
   let p6:=nn (fun hu=>k6 hu p4 p5)
   let p7:=fun hu=>k161 p6 hu
   let p8:=fun hu=>k375 hu a1 a2
   let p9:=fun hu=>k248 hu a2
   let p10:=fun hu=>k316 hu p1 p9
   let p11:=fun hu=>k205 hu a2
   let p12:=fun hu=>k313 hu p10 p11
   let p13:=fun hu=>k380 hu p8 p12
   let p14:=fun hu=>k364 hu a1 a2
   let p15:=fun hu=>k138 a0 hu
   let p16:=fun hu=>k383 hu p13 p8 p14 p15
   let p17:=fun hu=>k384 hu a1 a2
   k68 p7 p16 p17
  have k386:c 8 ≠ 1 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k375 hu a0 a1
   let p1:=fun hu=>k368 hu a0 a1
   let p2:=fun hu=>k248 hu a1
   let p3:=fun hu=>k316 hu p1 p2
   let p4:=fun hu=>k205 hu a1
   let p5:=fun hu=>k313 hu p3 p4
   let p6:=fun hu=>k380 hu p0 p5
   let p7:=fun hu=>k364 hu a0 a1
   let p8:=fun hu=>k342 hu a1
   let p9:=fun hu=>k383 hu p6 p0 p7 p8
   let p10:=fun hu=>k384 hu a0 a1
   let p11:=nn (fun hu=>k68 hu p9 p10)
   let p12:=fun hu=>k172 p11 hu
   let p13:=nn (fun hu=>k75 p12 hu p8)
   let p14:=fun hu=>k122 hu p13
   let p15:=fun hu=>k137 hu p13
   let p16:=fun hu=>k385 hu a0 a1
   let p17:=nn (fun hu=>k58 hu p15 p16)
   let p18:=fun hu=>k269 hu p17
   let p19:=nn (fun hu=>k17 p18 a0 hu)
   let p20:=fun hu=>k131 p19 hu
   let p21:=nn (fun hu=>k25 hu p14 p20)
   let p22:=fun hu=>k329 hu a0 p20
   let p23:=fun hu=>k382 hu a0 a1
   let p24:=fun hu=>k324 hu p22 p23
   k343 p21 p24 p22 p3 a1
  have k387:c 33 ≠ 2 → c 3 ≠ 1 → c 5 ≠ 0 → c 8 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 a3 hu
   let p1:=nn (fun hu=>k58 hu p0 a0)
   let p2:=fun hu=>k209 hu p1
   let p3:=nn (fun hu=>k6 p2 a1 hu)
   let p4:=nn (fun hu=>k341 a3 hu a0)
   let p5:=fun hu=>k220 hu p4
   let p6:=nn (fun hu=>k13 a2 p5 hu)
   k119 p3 p6
  have k388:c 31 ≠ 2 → c 38 = 1 → c 19 ≠ 2 → c 16 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k380 hu a0 a3
   k383 a1 p0 a0 a2 a4
  have k389:c 42 ≠ 2 → c 17 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k300 hu
   let p1:=nn (fun hu=>k386 hu a2)
   let p2:=fun hu=>k139 p1 hu
   let p3:=nn (fun hu=>k61 p0 p2 hu)
   let p4:=fun hu=>k226 hu p3
   let p5:=fun hu=>k378 hu p4 a1
   let p6:=fun hu=>k357 hu a0 a1 p5 a2
   let p7:=nn (fun hu=>k387 hu p6 p5 p1)
   let p8:=fun hu=>k211 hu p7
   let p9:=nn (fun hu=>k6 hu p6 p8)
   let p10:=fun hu=>k161 p9 hu
   let p11:=nn (fun hu=>k358 a0 a1 p5 p8 hu a2)
   let p12:=fun hu=>k195 p11 hu
   let p13:=nn (fun hu=>k68 p10 hu p12)
   let p14:=fun hu=>k232 p11 hu
   let p15:=fun hu=>k248 hu a2
   let p16:=fun hu=>k316 hu a1 p15
   let p17:=fun hu=>k205 hu a2
   let p18:=fun hu=>k313 hu p16 p17
   let p19:=fun hu=>k342 hu a2
   let p20:=nn (fun hu=>k388 hu p13 p14 p18 p19)
   let p21:=nn (fun hu=>k312 p20 p16 hu p17)
   let p22:=fun hu=>k110 p21 hu
   let p23:=fun hu=>k173 p13 hu
   let p24:=nn (fun hu=>k75 hu p23 p19)
   let p25:=fun hu=>k196 hu p24
   let p26:=fun hu=>k239 hu p20
   let p27:=nn (fun hu=>k48 p25 hu p26)
   let p28:=fun hu=>k241 hu p27
   let p29:=fun hu=>k121 hu p24
   let p30:=fun hu=>k130 p1 hu
   let p31:=nn (fun hu=>k25 p29 p30 hu)
   let p32:=fun hu=>k152 p31 hu
   k39 p22 p28 p32
  have k390:c 38 = 1 → c 17 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k173 a0 hu
   let p1:=fun hu=>k342 hu a2
   let p2:=nn (fun hu=>k75 hu p0 p1)
   let p3:=fun hu=>k136 hu p2
   let p4:=nn (fun hu=>k386 hu a2)
   let p5:=fun hu=>k270 p4 hu
   let p6:=nn (fun hu=>k58 p3 p5 hu)
   let p7:=fun hu=>k158 hu p6
   let p8:=fun hu=>k378 hu p7 a1
   let p9:=fun hu=>k121 hu p2
   let p10:=fun hu=>k211 hu p6
   let p11:=fun hu=>k363 p8 p9 p10 hu a2
   let p12:=fun hu=>k248 hu a2
   let p13:=fun hu=>k316 hu a1 p12
   let p14:=fun hu=>k205 hu a2
   let p15:=fun hu=>k313 hu p13 p14
   let p16:=nn (fun hu=>k388 hu a0 p11 p15 p1)
   let p17:=nn (fun hu=>k389 hu a1 a2)
   let p18:=fun hu=>k130 p4 hu
   let p19:=nn (fun hu=>k25 p9 p18 hu)
   let p20:=fun hu=>k82 hu p19
   let p21:=nn (fun hu=>k356 p17 p20 hu)
   let p22:=fun hu=>k148 hu p21
   let p23:=fun hu=>k152 p19 hu
   let p24:=nn (fun hu=>k39 hu p22 p23)
   let p25:=fun hu=>k110 hu p24
   k312 p16 p13 p25 p14
  have k391:c 3 = 2 → c 5 ≠ 0 → c 8 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k211 a0 hu
   let p1:=fun hu=>k9 hu a0
   k387 p0 p1 a1 a2
  have k392:c 17 ≠ 1 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k300 hu
   let p1:=nn (fun hu=>k386 hu a1)
   let p2:=fun hu=>k139 p1 hu
   let p3:=nn (fun hu=>k61 p0 p2 hu)
   let p4:=fun hu=>k226 hu p3
   let p5:=fun hu=>k378 hu p4 a0
   let p6:=fun hu=>k390 hu a0 a1
   let p7:=nn (fun hu=>k389 hu a0 a1)
   let p8:=fun hu=>k302 hu
   let p9:=fun hu=>k222 p1 hu
   let p10:=nn (fun hu=>k41 p8 p9 hu)
   let p11:=fun hu=>k191 hu p10
   let p12:=nn (fun hu=>k356 p7 p11 hu)
   let p13:=fun hu=>k125 p12 hu
   let p14:=fun hu=>k116 hu a1
   let p15:=nn (fun hu=>k62 hu p13 p14)
   let p16:=fun hu=>k288 hu p15
   let p17:=fun hu=>k391 hu p5 p1
   let p18:=nn (fun hu=>k362 a0 p16 p5 p17 hu a1)
   let p19:=fun hu=>k195 p18 hu
   let p20:=nn (fun hu=>k68 hu p6 p19)
   let p21:=fun hu=>k161 hu p20
   let p22:=nn (fun hu=>k6 p21 hu p17)
   let p23:=fun hu=>k118 p22 hu
   let p24:=nn (fun hu=>k13 p5 p23 hu)
   let p25:=fun hu=>k146 hu p7
   let p26:=nn (fun hu=>k22 p16 hu p25)
   let p27:=fun hu=>k228 hu p26
   let p28:=fun hu=>k280 hu a1
   let p29:=nn (fun hu=>k10 hu p27 p28)
   let p30:=fun hu=>k260 p29 hu
   let p31:=fun hu=>k248 hu a1
   let p32:=fun hu=>k311 hu p23 p30 p31
   let p33:=nn (fun hu=>k31 p32 a0 hu)
   k102 p24 p33
  have k393:c 38 = 0 → c 38 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k386 hu a2)
   let p1:=nn (fun hu=>k392 hu a2)
   let p2:=fun hu=>k248 hu a2
   let p3:=nn (fun hu=>k338 p1 hu p2)
   let p4:=fun hu=>k265 hu p3
   let p5:=fun hu=>k205 hu a2
   let p6:=nn (fun hu=>k65 hu p4 p5)
   let p7:=fun hu=>k213 hu p6
   let p8:=fun hu=>k164 hu a0
   let p9:=fun hu=>k294 hu
   let p10:=fun hu=>k206 hu p6
   let p11:=fun hu=>k297 hu
   let p12:=fun hu=>k142 hu p3
   let p13:=nn (fun hu=>k2 p11 p12 hu)
   let p14:=fun hu=>k88 p13 hu
   let p15:=nn (fun hu=>k30 p10 hu p14)
   let p16:=fun hu=>k83 p15 hu
   let p17:=nn (fun hu=>k44 p9 p16 hu)
   let p18:=fun hu=>k79 hu p17
   let p19:=fun hu=>k342 hu a2
   let p20:=fun hu=>k365 hu a1 p8 p18 p19
   let p21:=fun hu=>k276 p15 hu
   let p22:=nn (fun hu=>k55 p20 p21 hu)
   let p23:=fun hu=>k274 hu p22
   let p24:=nn (fun hu=>k20 p7 hu p23)
   let p25:=fun hu=>k172 a0 hu
   let p26:=nn (fun hu=>k75 p25 hu p19)
   let p27:=fun hu=>k197 hu p26
   let p28:=fun hu=>k239 hu p22
   let p29:=nn (fun hu=>k48 hu p27 p28)
   let p30:=fun hu=>k240 hu p29
   let p31:=fun hu=>k116 hu a2
   let p32:=nn (fun hu=>k336 p24 p30 hu p31)
   let p33:=fun hu=>k133 hu p32
   let p34:=fun hu=>k111 p24 hu
   let p35:=nn (fun hu=>k366 p26 hu p34 p28)
   let p36:=fun hu=>k26 p35 hu
   k307 p0 p33 p36
  have k394:c 29 = 1 → c 38 ≠ 1 → c 5 ≠ 0 → c 3 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k148 hu a0
   let p1:=nn (fun hu=>k386 hu a4)
   let p2:=fun hu=>k133 hu a0
   let p3:=nn (fun hu=>k307 p1 p2 hu)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k39 hu p0 p4)
   let p6:=fun hu=>k240 p5 hu
   let p7:=fun hu=>k296 hu
   let p8:=nn (fun hu=>k392 hu a4)
   let p9:=fun hu=>k248 hu a4
   let p10:=nn (fun hu=>k338 p8 hu p9)
   let p11:=fun hu=>k265 hu p10
   let p12:=fun hu=>k205 hu a4
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=fun hu=>k235 hu p13
   let p15:=fun hu=>k293 hu
   let p16:=nn (fun hu=>k49 p14 p15 hu)
   let p17:=fun hu=>k97 p16 hu
   let p18:=nn (fun hu=>k73 p7 hu p17)
   let p19:=fun hu=>k103 hu p18
   let p20:=fun hu=>k26 hu p3
   let p21:=fun hu=>k363 a2 p20 a3 hu a4
   let p22:=nn (fun hu=>k36 hu p19 p21)
   let p23:=fun hu=>k105 p22 hu
   let p24:=fun hu=>k393 hu a1 a4
   let p25:=nn (fun hu=>k68 p24 a1 hu)
   let p26:=fun hu=>k166 hu p25
   let p27:=nn (fun hu=>k67 p23 hu p26)
   let p28:=fun hu=>k244 hu p27
   let p29:=fun hu=>k294 hu
   let p30:=fun hu=>k206 hu p13
   let p31:=fun hu=>k297 hu
   let p32:=fun hu=>k142 hu p10
   let p33:=nn (fun hu=>k2 p31 p32 hu)
   let p34:=fun hu=>k88 p33 hu
   let p35:=nn (fun hu=>k30 p30 hu p34)
   let p36:=fun hu=>k83 p35 hu
   let p37:=nn (fun hu=>k44 p29 p36 hu)
   let p38:=fun hu=>k79 hu p37
   let p39:=fun hu=>k342 hu a4
   let p40:=fun hu=>k365 hu a1 p23 p38 p39
   let p41:=fun hu=>k276 p35 hu
   let p42:=nn (fun hu=>k55 p40 p41 hu)
   let p43:=fun hu=>k239 hu p42
   k48 p6 p28 p43
  have k395:c 31 = 2 → c 38 ≠ 1 → c 5 ≠ 0 → c 3 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k392 hu a4)
   let p1:=fun hu=>k248 hu a4
   let p2:=nn (fun hu=>k338 p0 hu p1)
   let p3:=fun hu=>k265 hu p2
   let p4:=fun hu=>k205 hu a4
   let p5:=nn (fun hu=>k65 hu p3 p4)
   let p6:=fun hu=>k213 hu p5
   let p7:=fun hu=>k274 hu a0
   let p8:=nn (fun hu=>k20 p6 hu p7)
   let p9:=fun hu=>k394 hu a1 a2 a3 a4
   let p10:=fun hu=>k116 hu a4
   let p11:=nn (fun hu=>k336 p8 hu p9 p10)
   let p12:=fun hu=>k150 hu p11
   let p13:=fun hu=>k111 p8 hu
   let p14:=fun hu=>k239 hu a0
   let p15:=fun hu=>k366 hu p12 p13 p14
   let p16:=fun hu=>k342 hu a4
   let p17:=nn (fun hu=>k75 hu p15 p16)
   let p18:=fun hu=>k296 hu
   let p19:=fun hu=>k235 hu p5
   let p20:=fun hu=>k293 hu
   let p21:=nn (fun hu=>k49 p19 p20 hu)
   let p22:=fun hu=>k97 p21 hu
   let p23:=nn (fun hu=>k73 p18 hu p22)
   let p24:=fun hu=>k103 hu p23
   let p25:=fun hu=>k240 p11 hu
   let p26:=fun hu=>k350 a0 p25 hu
   let p27:=nn (fun hu=>k36 hu p24 p26)
   let p28:=fun hu=>k105 p27 hu
   k367 p17 p14 a1 p28
  have k396:c 38 ≠ 1 → c 5 ≠ 0 → c 3 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu
   let p1:=nn (fun hu=>k392 hu a3)
   let p2:=fun hu=>k248 hu a3
   let p3:=nn (fun hu=>k338 p1 hu p2)
   let p4:=fun hu=>k265 hu p3
   let p5:=fun hu=>k205 hu a3
   let p6:=nn (fun hu=>k65 hu p4 p5)
   let p7:=fun hu=>k206 hu p6
   let p8:=fun hu=>k297 hu
   let p9:=fun hu=>k142 hu p3
   let p10:=nn (fun hu=>k2 p8 p9 hu)
   let p11:=fun hu=>k88 p10 hu
   let p12:=nn (fun hu=>k30 p7 hu p11)
   let p13:=fun hu=>k276 p12 hu
   let p14:=fun hu=>k395 hu a0 a1 a2 a3
   let p15:=nn (fun hu=>k55 hu p13 p14)
   let p16:=fun hu=>k93 hu p15
   let p17:=fun hu=>k294 hu
   let p18:=fun hu=>k83 p12 hu
   let p19:=nn (fun hu=>k44 p17 p18 hu)
   let p20:=fun hu=>k79 hu p19
   let p21:=nn (fun hu=>k14 p16 hu p20)
   let p22:=fun hu=>k267 p21 hu
   let p23:=nn (fun hu=>k19 p0 p22 hu)
   let p24:=fun hu=>k342 hu a3
   let p25:=nn (fun hu=>k365 p15 a0 hu p20 p24)
   let p26:=fun hu=>k105 hu p25
   let p27:=fun hu=>k296 hu
   let p28:=fun hu=>k235 hu p6
   let p29:=fun hu=>k293 hu
   let p30:=nn (fun hu=>k49 p28 p29 hu)
   let p31:=fun hu=>k97 p30 hu
   let p32:=nn (fun hu=>k73 p27 hu p31)
   let p33:=fun hu=>k103 hu p32
   let p34:=nn (fun hu=>k36 p26 p33 hu)
   k258 p23 p34
  have k397:c 5 ≠ 0 → c 3 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k396 hu a0 a1 a2)
   let p1:=fun hu=>k194 hu p0
   let p2:=fun hu=>k162 hu p0
   let p3:=nn (fun hu=>k6 hu p2 a1)
   let p4:=fun hu=>k153 p3 hu
   let p5:=nn (fun hu=>k392 hu a2)
   let p6:=fun hu=>k285 p5 hu
   let p7:=fun hu=>k248 hu a2
   let p8:=nn (fun hu=>k32 hu p6 p7)
   let p9:=fun hu=>k178 p8 hu
   let p10:=fun hu=>k101 hu p5
   let p11:=nn (fun hu=>k13 a0 p10 hu)
   let p12:=fun hu=>k283 p11 hu
   let p13:=nn (fun hu=>k53 p9 hu p12)
   let p14:=fun hu=>k252 hu p13
   let p15:=nn (fun hu=>k45 p4 p14 hu)
   let p16:=fun hu=>k177 hu p15
   let p17:=nn (fun hu=>k15 hu p1 p16)
   let p18:=fun hu=>k230 p17 hu
   let p19:=fun hu=>k296 hu
   let p20:=nn (fun hu=>k338 p5 hu p7)
   let p21:=fun hu=>k265 hu p20
   let p22:=fun hu=>k205 hu a2
   let p23:=nn (fun hu=>k65 hu p21 p22)
   let p24:=fun hu=>k235 hu p23
   let p25:=fun hu=>k293 hu
   let p26:=nn (fun hu=>k49 p24 p25 hu)
   let p27:=fun hu=>k97 p26 hu
   let p28:=nn (fun hu=>k73 p19 hu p27)
   let p29:=fun hu=>k103 hu p28
   let p30:=fun hu=>k173 p0 hu
   let p31:=fun hu=>k342 hu a2
   let p32:=nn (fun hu=>k75 hu p30 p31)
   let p33:=fun hu=>k121 hu p32
   let p34:=fun hu=>k363 a0 p33 a1 hu a2
   k36 p18 p29 p34
  have k398:c 37 ≠ 0 → c 38 ≠ 1 → c 44 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k386 hu a2)
   let p1:=nn (fun hu=>k392 hu a2)
   let p2:=fun hu=>k248 hu a2
   let p3:=nn (fun hu=>k338 p1 hu p2)
   let p4:=fun hu=>k265 hu p3
   let p5:=fun hu=>k205 hu a2
   let p6:=nn (fun hu=>k65 hu p4 p5)
   let p7:=fun hu=>k213 hu p6
   let p8:=fun hu=>k294 hu
   let p9:=fun hu=>k206 hu p6
   let p10:=fun hu=>k297 hu
   let p11:=fun hu=>k142 hu p3
   let p12:=nn (fun hu=>k2 p10 p11 hu)
   let p13:=fun hu=>k88 p12 hu
   let p14:=nn (fun hu=>k30 p9 hu p13)
   let p15:=fun hu=>k83 p14 hu
   let p16:=nn (fun hu=>k44 p8 p15 hu)
   let p17:=fun hu=>k79 hu p16
   let p18:=fun hu=>k342 hu a2
   let p19:=fun hu=>k365 hu a1 a0 p17 p18
   let p20:=fun hu=>k276 p14 hu
   let p21:=nn (fun hu=>k55 p19 p20 hu)
   let p22:=fun hu=>k274 hu p21
   let p23:=nn (fun hu=>k20 p7 hu p22)
   let p24:=fun hu=>k393 hu a1 a2
   let p25:=nn (fun hu=>k68 p24 a1 hu)
   let p26:=fun hu=>k166 hu p25
   let p27:=nn (fun hu=>k67 a0 hu p26)
   let p28:=fun hu=>k244 hu p27
   let p29:=fun hu=>k239 hu p21
   let p30:=nn (fun hu=>k48 hu p28 p29)
   let p31:=fun hu=>k240 hu p30
   let p32:=fun hu=>k116 hu a2
   let p33:=nn (fun hu=>k336 p23 p31 hu p32)
   let p34:=fun hu=>k133 hu p33
   let p35:=fun hu=>k367 hu p29 a1 a0
   let p36:=nn (fun hu=>k75 p35 hu p18)
   let p37:=fun hu=>k111 p23 hu
   let p38:=nn (fun hu=>k366 p36 hu p37 p29)
   let p39:=fun hu=>k26 p38 hu
   k307 p0 p34 p39
  have k399:c 37 = 0 → c 44 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k299 hu
   let p1:=fun hu=>k200 hu a0
   let p2:=fun hu=>k294 hu
   let p3:=nn (fun hu=>k392 hu a1)
   let p4:=fun hu=>k248 hu a1
   let p5:=nn (fun hu=>k338 p3 hu p4)
   let p6:=fun hu=>k265 hu p5
   let p7:=fun hu=>k205 hu a1
   let p8:=nn (fun hu=>k65 hu p6 p7)
   let p9:=fun hu=>k206 hu p8
   let p10:=fun hu=>k297 hu
   let p11:=fun hu=>k142 hu p5
   let p12:=nn (fun hu=>k2 p10 p11 hu)
   let p13:=fun hu=>k88 p12 hu
   let p14:=nn (fun hu=>k30 p9 hu p13)
   let p15:=fun hu=>k83 p14 hu
   let p16:=nn (fun hu=>k44 p2 p15 hu)
   let p17:=fun hu=>k79 hu p16
   let p18:=nn (fun hu=>k14 p1 hu p17)
   let p19:=fun hu=>k267 p18 hu
   let p20:=fun hu=>k105 hu a0
   let p21:=fun hu=>k296 hu
   let p22:=fun hu=>k235 hu p8
   let p23:=fun hu=>k293 hu
   let p24:=nn (fun hu=>k49 p22 p23 hu)
   let p25:=fun hu=>k97 p24 hu
   let p26:=nn (fun hu=>k73 p21 hu p25)
   let p27:=fun hu=>k103 hu p26
   let p28:=nn (fun hu=>k36 p20 p27 hu)
   let p29:=fun hu=>k258 hu p28
   k19 p0 p19 p29
  have k400:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k399 hu a0
   let p1:=nn (fun hu=>k398 p0 hu a0)
   let p2:=fun hu=>k162 hu p1
   let p3:=fun hu=>k173 p1 hu
   let p4:=fun hu=>k342 hu a0
   let p5:=nn (fun hu=>k75 hu p3 p4)
   let p6:=fun hu=>k136 hu p5
   let p7:=nn (fun hu=>k386 hu a0)
   let p8:=fun hu=>k270 p7 hu
   let p9:=nn (fun hu=>k58 p6 p8 hu)
   let p10:=fun hu=>k211 hu p9
   let p11:=nn (fun hu=>k6 hu p2 p10)
   let p12:=nn (fun hu=>k397 hu p10 a0)
   k117 p11 p12
  have k401:c 3 = 0 → c 44 = 1 → c 39 ≠ 2 → c 25 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k247 hu a1
   let p1:=fun hu=>k279 hu a1
   let p2:=fun hu=>k153 a0 hu
   let p3:=nn (fun hu=>k45 p2 hu a3)
   let p4:=fun hu=>k183 hu p3
   let p5:=nn (fun hu=>k28 a4 p4 hu)
   let p6:=fun hu=>k171 hu p5
   let p7:=nn (fun hu=>k10 hu p1 p6)
   let p8:=fun hu=>k260 p7 hu
   let p9:=fun hu=>k252 p3 hu
   let p10:=nn (fun hu=>k53 p8 p9 hu)
   let p11:=fun hu=>k180 hu p10
   let p12:=nn (fun hu=>k32 hu p0 p11)
   let p13:=fun hu=>k216 p12 hu
   let p14:=fun hu=>k117 a0 hu
   let p15:=fun hu=>k283 hu p10
   let p16:=nn (fun hu=>k13 p14 hu p15)
   let p17:=fun hu=>k101 p16 hu
   let p18:=fun hu=>k316 hu p17 p11
   k70 p13 p18 a2
  have k402:c 18 ≠ 2 → c 17 ≠ 1 → c 18 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k32 hu a2 a0)
   let p1:=fun hu=>k216 p0 hu
   let p2:=fun hu=>k316 hu a1 a0
   k70 p1 p2 a3
  have k403:c 30 = 0 → c 4 ≠ 1 → c 25 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 hu a0
   let p1:=nn (fun hu=>k45 p0 hu a2)
   let p2:=fun hu=>k183 hu p1
   let p3:=fun hu=>k260 hu a0
   let p4:=nn (fun hu=>k10 p3 a1 hu)
   let p5:=fun hu=>k171 p4 hu
   k28 a3 p2 p5
  have k404:c 44 = 1 → c 8 ≠ 1 → c 39 ≠ 2 → c 25 ≠ 2 → c 15 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k401 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k6 p0 a5 hu)
   let p2:=fun hu=>k211 p1 hu
   let p3:=fun hu=>k310 hu p0 a1 p2
   let p4:=fun hu=>k247 hu a0
   let p5:=nn (fun hu=>k402 hu p3 p4 a2)
   let p6:=fun hu=>k286 hu p5
   let p7:=nn (fun hu=>k31 hu p3 p6)
   let p8:=fun hu=>k100 hu p7
   let p9:=fun hu=>k279 hu a0
   let p10:=fun hu=>k403 hu p9 a3 a4
   let p11:=fun hu=>k180 p5 hu
   let p12:=nn (fun hu=>k53 p10 hu p11)
   let p13:=fun hu=>k282 hu p12
   let p14:=fun hu=>k119 p1 hu
   k13 p8 p13 p14
  have k405:c 8 ≠ 1 → c 35 ≠ 1 → c 12 ≠ 0 → c 39 ≠ 2 → c 25 ≠ 2 → c 15 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k404 hu a0 a3 a4 a5 a6
   let p1:=fun hu=>k386 a0 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k114 hu p2
   let p4:=nn (fun hu=>k62 p3 a1 hu)
   let p5:=fun hu=>k290 hu p4
   let p6:=nn (fun hu=>k22 a2 hu p5)
   let p7:=fun hu=>k228 hu p6
   let p8:=fun hu=>k403 hu p7 a4 a5
   let p9:=fun hu=>k278 hu p2
   let p10:=nn (fun hu=>k10 p9 p7 hu)
   let p11:=fun hu=>k262 p10 hu
   let p12:=nn (fun hu=>k53 p8 hu p11)
   let p13:=fun hu=>k282 hu p12
   let p14:=fun hu=>k171 p10 hu
   let p15:=nn (fun hu=>k28 a5 hu p14)
   let p16:=fun hu=>k183 p15 hu
   let p17:=nn (fun hu=>k45 hu p16 a4)
   let p18:=fun hu=>k153 hu p17
   let p19:=nn (fun hu=>k6 p18 a6 hu)
   let p20:=fun hu=>k119 p19 hu
   let p21:=nn (fun hu=>k13 hu p13 p20)
   let p22:=fun hu=>k211 p19 hu
   let p23:=fun hu=>k310 hu p18 a0 p22
   let p24:=fun hu=>k246 hu p2
   let p25:=fun hu=>k179 hu p12
   let p26:=nn (fun hu=>k32 p24 p25 hu)
   let p27:=fun hu=>k286 hu p26
   let p28:=nn (fun hu=>k31 hu p23 p27)
   k100 p21 p28
  have k406:c 31 ≠ 2 → c 33 ≠ 0 → c 6 = 1 → c 25 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k94 a2 hu
   let p1:=nn (fun hu=>k55 hu p0 a0)
   let p2:=fun hu=>k272 hu p1
   let p3:=nn (fun hu=>k380 a2 a0 hu)
   let p4:=fun hu=>k207 p3 hu
   let p5:=nn (fun hu=>k65 a4 p4 hu)
   let p6:=fun hu=>k215 hu p5
   let p7:=nn (fun hu=>k20 p2 hu p6)
   let p8:=fun hu=>k186 p7 hu
   let p9:=fun hu=>k291 hu
   let p10:=fun hu=>k297 hu
   let p11:=fun hu=>k87 hu p3
   let p12:=nn (fun hu=>k2 p10 p11 hu)
   let p13:=fun hu=>k192 p12 hu
   let p14:=nn (fun hu=>k50 hu p9 p13)
   let p15:=fun hu=>k89 hu p14
   let p16:=fun hu=>k143 p12 hu
   let p17:=nn (fun hu=>k405 hu p8 p15 p16 a3 a5 a6)
   let p18:=fun hu=>k270 p17 hu
   let p19:=nn (fun hu=>k58 a1 p18 hu)
   let p20:=fun hu=>k211 hu p19
   let p21:=nn (fun hu=>k6 hu a6 p20)
   let p22:=fun hu=>k401 p21 hu p16 a3 a5
   let p23:=fun hu=>k400 hu
   let p24:=nn (fun hu=>k77 hu p22 p23)
   let p25:=fun hu=>k278 hu p24
   let p26:=fun hu=>k153 p21 hu
   let p27:=nn (fun hu=>k45 p26 hu a3)
   let p28:=fun hu=>k183 hu p27
   let p29:=nn (fun hu=>k28 a5 p28 hu)
   let p30:=fun hu=>k171 hu p29
   let p31:=nn (fun hu=>k10 p25 hu p30)
   let p32:=fun hu=>k114 hu p24
   let p33:=nn (fun hu=>k62 p32 p8 hu)
   let p34:=fun hu=>k290 hu p33
   let p35:=nn (fun hu=>k22 p15 hu p34)
   k228 p31 p35
  have k407:c 12 = 2 → c 35 ≠ 0 → c 11 ≠ 2 → c 20 ≠ 1 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k290 a0 hu
   let p1:=nn (fun hu=>k62 a1 hu p0)
   let p2:=fun hu=>k125 hu p1
   let p3:=fun hu=>k186 hu p1
   let p4:=nn (fun hu=>k20 hu p3 a2)
   let p5:=fun hu=>k110 p4 hu
   let p6:=nn (fun hu=>k39 p5 a3 hu)
   let p7:=fun hu=>k149 p6 hu
   let p8:=nn (fun hu=>k51 hu p2 p7)
   let p9:=fun hu=>k152 hu p6
   let p10:=nn (fun hu=>k25 a4 hu p9)
   let p11:=fun hu=>k81 hu p10
   let p12:=fun hu=>k146 a0 hu
   k324 p8 p11 p12
  have k408:c 4 = 2 → c 8 ≠ 1 → c 18 ≠ 0 → c 25 ≠ 2 → c 15 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k12 hu a0
   let p1:=fun hu=>k403 hu p0 a3 a4
   let p2:=fun hu=>k262 a0 hu
   let p3:=nn (fun hu=>k53 p1 hu p2)
   let p4:=fun hu=>k282 hu p3
   let p5:=fun hu=>k171 a0 hu
   let p6:=nn (fun hu=>k28 a4 hu p5)
   let p7:=fun hu=>k183 p6 hu
   let p8:=nn (fun hu=>k45 hu p7 a3)
   let p9:=fun hu=>k153 hu p8
   let p10:=nn (fun hu=>k6 p9 a5 hu)
   let p11:=fun hu=>k119 p10 hu
   let p12:=nn (fun hu=>k13 hu p4 p11)
   let p13:=fun hu=>k211 p10 hu
   let p14:=fun hu=>k310 hu p9 a1 p13
   let p15:=fun hu=>k179 hu p3
   let p16:=nn (fun hu=>k32 a2 p15 hu)
   let p17:=fun hu=>k286 hu p16
   let p18:=nn (fun hu=>k31 hu p14 p17)
   k100 p12 p18
  have k409:c 4 ≠ 2 → c 12 ≠ 2 → c 4 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k303 hu a3 a0
   let p1:=nn (fun hu=>k10 a2 hu a0)
   let p2:=fun hu=>k228 p1 hu
   k22 p0 p2 a1
  have k410:c 44 = 0 → c 11 ≠ 2 → c 20 ≠ 1 → c 33 ≠ 0 → c 14 ≠ 0 → c 25 ≠ 2 → c 15 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k114 hu a0
   let p1:=fun hu=>k407 hu p0 a1 a2 a4
   let p2:=fun hu=>k278 hu a0
   let p3:=nn (fun hu=>k409 hu p1 p2 a6)
   let p4:=fun hu=>k171 p3 hu
   let p5:=nn (fun hu=>k28 a6 hu p4)
   let p6:=fun hu=>k183 p5 hu
   let p7:=nn (fun hu=>k45 hu p6 a5)
   let p8:=fun hu=>k153 hu p7
   let p9:=fun hu=>k246 hu a0
   let p10:=nn (fun hu=>k408 p3 hu p9 a5 a6 a7)
   let p11:=fun hu=>k270 p10 hu
   let p12:=nn (fun hu=>k58 a3 p11 hu)
   let p13:=fun hu=>k211 hu p12
   k6 p8 a7 p13
  have k411:c 43 = 0 → c 6 = 1 → c 25 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → c 26 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k136 hu a0
   let p1:=nn (fun hu=>k406 hu p0 a1 a2 a3 a4 a6)
   let p2:=fun hu=>k274 hu p1
   let p3:=fun hu=>k196 hu a0
   let p4:=nn (fun hu=>k48 p3 hu a5)
   let p5:=fun hu=>k241 hu p4
   let p6:=fun hu=>k121 hu a0
   let p7:=fun hu=>k410 hu p2 p5 p0 p6 a2 a4 a6
   let p8:=fun hu=>k400 hu
   let p9:=nn (fun hu=>k77 p7 hu p8)
   let p10:=fun hu=>k204 hu p9
   let p11:=nn (fun hu=>k65 a3 p10 hu)
   let p12:=fun hu=>k266 p11 hu
   let p13:=nn (fun hu=>k404 p9 hu p12 a2 a4 a6)
   let p14:=fun hu=>k270 p13 hu
   let p15:=fun hu=>k401 hu p9 p12 a2 a4
   let p16:=nn (fun hu=>k6 p15 a6 hu)
   let p17:=fun hu=>k211 p16 hu
   k58 p0 p14 p17
  have k412:c 29 = 0 → c 42 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k108 a0 hu
   let p1:=nn (fun hu=>k74 p0 hu a1)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k124 a0 hu
   let p4:=nn (fun hu=>k62 p3 a2 hu)
   let p5:=fun hu=>k290 hu p4
   let p6:=nn (fun hu=>k22 hu p2 p5)
   let p7:=fun hu=>k291 hu
   let p8:=fun hu=>k323 hu p2 a1
   let p9:=nn (fun hu=>k50 hu p7 p8)
   k89 p6 p9
  have k413:c 44 = 1 → c 14 ≠ 2 → c 25 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k65 a3 p0 hu)
   let p2:=fun hu=>k266 p1 hu
   let p3:=nn (fun hu=>k404 a0 hu p2 a2 a4 a5)
   let p4:=fun hu=>k130 p3 hu
   let p5:=nn (fun hu=>k25 hu p4 a1)
   let p6:=fun hu=>k150 p5 hu
   let p7:=nn (fun hu=>k307 p3 hu a1)
   let p8:=fun hu=>k133 p7 hu
   let p9:=fun hu=>k5 p7 hu
   let p10:=fun hu=>k356 hu p9 p8
   let p11:=fun hu=>k115 hu a0
   let p12:=fun hu=>k412 hu p10 p11
   let p13:=nn (fun hu=>k51 p12 p8 hu)
   let p14:=fun hu=>k126 p13 hu
   let p15:=fun hu=>k336 hu p6 p8 p14
   let p16:=fun hu=>k215 hu p1
   let p17:=nn (fun hu=>k20 hu p15 p16)
   let p18:=nn (fun hu=>k62 hu p11 p14)
   k185 p17 p18
  have k414:c 8 = 1 → c 30 ≠ 1 → c 18 ≠ 0 → c 33 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k387 a3 a4 hu a0)
   let p1:=nn (fun hu=>k341 a0 hu a3)
   let p2:=fun hu=>k43 p1 hu
   let p3:=nn (fun hu=>k378 p0 p2 hu)
   let p4:=fun hu=>k285 p3 hu
   let p5:=fun hu=>k281 p0 hu
   let p6:=nn (fun hu=>k53 p5 a1 hu)
   let p7:=fun hu=>k180 hu p6
   k32 a2 p4 p7
  have k415:c 11 = 2 → c 6 = 1 → c 36 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=nn (fun hu=>k380 a1 p0 hu)
   let p2:=fun hu=>k215 a0 hu
   let p3:=nn (fun hu=>k65 a2 hu p2)
   k207 p1 p3
  have k416:c 42 ≠ 2 → c 11 = 0 → c 12 ≠ 1 → c 35 ≠ 2 → c 4 ≠ 0 → c 18 ≠ 0 → c 33 ≠ 2 → c 14 ≠ 2 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k291 hu
   let p1:=fun hu=>k323 hu a2 a0
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k89 hu p2
   let p4:=nn (fun hu=>k22 p3 a2 hu)
   let p5:=fun hu=>k229 hu p4
   let p6:=nn (fun hu=>k10 a4 hu p5)
   let p7:=fun hu=>k261 p6 hu
   let p8:=fun hu=>k414 hu p7 a5 a6 a8
   let p9:=fun hu=>k329 hu p8 a7
   let p10:=fun hu=>k324 hu p9 a0
   k326 a1 p10 p9 a7 a3
  have k417:c 35 ≠ 2 → c 11 ≠ 2 → c 4 ≠ 0 → c 18 ≠ 0 → c 35 ≠ 0 → c 33 ≠ 2 → c 14 ≠ 2 → c 25 ≠ 2 → c 15 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k62 a4 hu a0)
   let p1:=fun hu=>k186 hu p0
   let p2:=nn (fun hu=>k20 hu p1 a1)
   let p3:=fun hu=>k289 hu p0
   let p4:=nn (fun hu=>k416 hu p2 p3 a0 a2 a3 a5 a6 a9)
   let p5:=fun hu=>k146 hu p4
   let p6:=nn (fun hu=>k409 hu p5 a2 a8)
   let p7:=fun hu=>k125 hu p0
   let p8:=nn (fun hu=>k356 p4 hu p7)
   let p9:=fun hu=>k5 hu p8
   let p10:=fun hu=>k307 hu p9 a6
   k408 p6 p10 a3 a7 a8 a9
  have k418:c 11 ≠ 2 → c 4 ≠ 0 → c 3 ≠ 1 → c 18 ≠ 0 → c 35 ≠ 0 → c 33 ≠ 2 → c 14 ≠ 2 → c 25 ≠ 2 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k417 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p1:=fun hu=>k290 hu p0
   let p2:=nn (fun hu=>k409 hu p1 a1 a8)
   let p3:=nn (fun hu=>k408 p2 hu a3 a7 a8 a2)
   let p4:=nn (fun hu=>k307 p3 hu a6)
   let p5:=fun hu=>k5 p4 hu
   let p6:=fun hu=>k133 p4 hu
   let p7:=fun hu=>k356 hu p5 p6
   let p8:=fun hu=>k64 hu p0
   let p9:=fun hu=>k412 hu p7 p8
   let p10:=fun hu=>k126 hu p0
   k51 p9 p6 p10
  have k419:c 6 = 1 → c 25 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → c 26 ≠ 2 → c 38 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k415 hu a0 a2
   let p1:=fun hu=>k162 hu a5
   let p2:=fun hu=>k411 hu a0 a1 a2 a3 a4 p1
   let p3:=fun hu=>k173 a5 hu
   let p4:=nn (fun hu=>k75 p2 p3 hu)
   let p5:=fun hu=>k123 hu p4
   let p6:=fun hu=>k413 hu p5 a1 a2 a3 p1
   let p7:=fun hu=>k400 hu
   let p8:=nn (fun hu=>k77 hu p6 p7)
   let p9:=fun hu=>k278 hu p8
   let p10:=fun hu=>k246 hu p8
   let p11:=fun hu=>k114 hu p8
   let p12:=fun hu=>k138 hu p4
   k418 p0 p9 p1 p10 p11 p12 p5 a1 a3
  have k420:c 14 ≠ 2 → c 18 ≠ 0 → c 33 ≠ 2 → c 11 ≠ 2 → c 25 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k413 hu a0 a4 a5 a6 a7
   let p1:=fun hu=>k400 hu
   let p2:=nn (fun hu=>k77 hu p0 p1)
   let p3:=fun hu=>k278 hu p2
   let p4:=fun hu=>k114 hu p2
   k418 a3 p3 a7 a1 p4 a2 a0 a4 a6
  have k421:c 14 = 2 → c 33 ≠ 2 → c 11 ≠ 2 → c 25 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → c 26 ≠ 2 → c 38 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k173 a7 hu
   let p1:=fun hu=>k123 a0 hu
   let p2:=nn (fun hu=>k75 hu p0 p1)
   let p3:=fun hu=>k196 hu p2
   let p4:=nn (fun hu=>k48 p3 hu a6)
   let p5:=fun hu=>k241 hu p4
   let p6:=fun hu=>k136 hu p2
   let p7:=fun hu=>k26 hu a0
   let p8:=fun hu=>k162 hu a7
   let p9:=fun hu=>k410 hu a2 p5 p6 p7 a3 a5 p8
   let p10:=fun hu=>k400 hu
   let p11:=nn (fun hu=>k77 p9 hu p10)
   let p12:=fun hu=>k204 hu p11
   let p13:=nn (fun hu=>k65 a4 p12 hu)
   let p14:=nn (fun hu=>k58 p6 hu a1)
   let p15:=fun hu=>k270 hu p14
   let p16:=nn (fun hu=>k404 p11 p15 hu a3 a5 p8)
   k266 p13 p16
  have k422:c 33 ≠ 2 → c 11 ≠ 2 → c 25 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → c 26 ≠ 2 → c 38 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k421 hu a0 a1 a2 a3 a4 a5 a6
   let p1:=fun hu=>k162 hu a6
   let p2:=nn (fun hu=>k420 p0 hu a0 a1 a2 a3 a4 p1)
   let p3:=fun hu=>k413 hu p0 a2 a3 a4 p1
   let p4:=fun hu=>k400 hu
   let p5:=nn (fun hu=>k77 hu p3 p4)
   k246 p2 p5
  have k423:c 11 ≠ 2 → c 25 ≠ 2 → c 36 ≠ 0 → c 15 ≠ 0 → c 26 ≠ 2 → c 38 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k173 a5 hu
   let p1:=nn (fun hu=>k422 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k138 p1 hu
   let p3:=nn (fun hu=>k75 hu p0 p2)
   let p4:=fun hu=>k196 hu p3
   let p5:=nn (fun hu=>k48 p4 hu a4)
   let p6:=fun hu=>k241 hu p5
   let p7:=fun hu=>k59 hu p1
   let p8:=fun hu=>k121 hu p3
   let p9:=fun hu=>k162 hu a5
   let p10:=fun hu=>k410 hu a0 p6 p7 p8 a1 a3 p9
   let p11:=fun hu=>k400 hu
   let p12:=nn (fun hu=>k77 p10 hu p11)
   let p13:=fun hu=>k204 hu p12
   let p14:=nn (fun hu=>k65 a2 p13 hu)
   let p15:=fun hu=>k211 hu p1
   let p16:=nn (fun hu=>k6 hu p9 p15)
   let p17:=nn (fun hu=>k401 p16 p12 hu a1 a3)
   k266 p14 p17
  have k424:c 8 ≠ 1 → c 2 ≠ 0 → c 4 ≠ 0 → c 18 ≠ 0 → c 29 ≠ 1 → c 14 ≠ 2 → c 25 ≠ 2 → c 15 ≠ 0 → c 3 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k329 hu a0 a5
   let p1:=fun hu=>k408 hu a0 a3 a6 a7 a8
   let p2:=nn (fun hu=>k409 p1 hu a2 a7)
   let p3:=fun hu=>k146 p2 hu
   let p4:=fun hu=>k324 hu p0 p3
   let p5:=nn (fun hu=>k3 a1 p0 hu)
   let p6:=fun hu=>k134 p5 hu
   k51 p4 a4 p6
  have k425:c 37 = 2 → c 19 ≠ 0 → c 38 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k296 hu
   let p2:=fun hu=>k107 hu a0
   let p3:=nn (fun hu=>k36 a1 hu p2)
   let p4:=fun hu=>k103 p3 hu
   let p5:=nn (fun hu=>k73 p1 p4 hu)
   let p6:=fun hu=>k97 hu p5
   let p7:=nn (fun hu=>k49 hu p0 p6)
   let p8:=fun hu=>k235 p7 hu
   let p9:=fun hu=>k255 hu p7
   let p10:=fun hu=>k194 hu a2
   let p11:=nn (fun hu=>k15 p9 p10 hu)
   let p12:=fun hu=>k177 p11 hu
   let p13:=fun hu=>k159 hu p7
   let p14:=fun hu=>k245 hu a0
   let p15:=nn (fun hu=>k423 hu p12 p8 p13 p14 a2)
   let p16:=fun hu=>k215 p15 hu
   let p17:=nn (fun hu=>k65 p8 hu p16)
   let p18:=fun hu=>k204 p17 hu
   let p19:=fun hu=>k400 hu
   let p20:=nn (fun hu=>k77 hu p18 p19)
   let p21:=fun hu=>k114 hu p20
   let p22:=fun hu=>k187 p15 hu
   let p23:=nn (fun hu=>k62 p21 hu p22)
   let p24:=fun hu=>k289 hu p23
   let p25:=fun hu=>k278 hu p20
   let p26:=fun hu=>k419 hu p12 p8 p13 p14 a2
   let p27:=fun hu=>k202 hu a0
   let p28:=nn (fun hu=>k14 hu p26 p27)
   let p29:=fun hu=>k93 p28 hu
   let p30:=fun hu=>k274 p15 hu
   let p31:=nn (fun hu=>k55 p29 hu p30)
   let p32:=fun hu=>k21 hu p15
   let p33:=nn (fun hu=>k315 p31 hu p32 p14)
   let p34:=fun hu=>k151 hu p33
   let p35:=nn (fun hu=>k383 a2 p26 p30 p2 hu)
   let p36:=fun hu=>k123 hu p35
   let p37:=nn (fun hu=>k25 hu p34 p36)
   let p38:=fun hu=>k80 hu p37
   let p39:=fun hu=>k246 hu p20
   let p40:=fun hu=>k148 p33 hu
   let p41:=fun hu=>k162 hu a2
   let p42:=nn (fun hu=>k424 hu p38 p25 p39 p40 p36 p12 p13 p41)
   let p43:=fun hu=>k138 hu p35
   let p44:=nn (fun hu=>k414 p42 hu p39 p43 p41)
   let p45:=fun hu=>k261 hu p44
   let p46:=nn (fun hu=>k10 p25 p45 hu)
   let p47:=fun hu=>k229 p46 hu
   let p48:=nn (fun hu=>k22 hu p24 p47)
   let p49:=fun hu=>k291 hu
   let p50:=nn (fun hu=>k307 p42 hu p36)
   let p51:=fun hu=>k5 p50 hu
   let p52:=fun hu=>k356 hu p51 p40
   let p53:=fun hu=>k323 hu p24 p52
   let p54:=nn (fun hu=>k50 hu p49 p53)
   k89 p48 p54
  have k426:c 27 = 0 → c 6 ≠ 0 → c 38 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k255 hu a0
   let p1:=fun hu=>k194 hu a2
   let p2:=nn (fun hu=>k15 p0 p1 hu)
   let p3:=fun hu=>k232 p2 hu
   let p4:=fun hu=>k165 hu a2
   let p5:=fun hu=>k325 hu p3 p4
   let p6:=nn (fun hu=>k14 a1 hu p5)
   let p7:=fun hu=>k177 p2 hu
   let p8:=fun hu=>k235 a0 hu
   let p9:=fun hu=>k159 hu a0
   let p10:=nn (fun hu=>k419 p6 p7 p8 p9 hu a2)
   let p11:=fun hu=>k239 p10 hu
   let p12:=fun hu=>k162 hu a2
   let p13:=nn (fun hu=>k406 p11 hu p6 p7 p8 p9 p12)
   let p14:=fun hu=>k173 a2 hu
   let p15:=fun hu=>k198 p10 hu
   let p16:=nn (fun hu=>k75 hu p14 p15)
   k136 p13 p16
  have k427:c 12 ≠ 1 → c 42 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k22 hu a0 a2)
   let p1:=fun hu=>k89 p0 hu
   let p2:=fun hu=>k291 hu
   let p3:=fun hu=>k323 hu a0 a1
   k50 p1 p2 p3
  have k428:c 20 = 1 → c 12 ≠ 2 → c 35 ≠ 0 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=nn (fun hu=>k25 a3 p0 hu)
   let p2:=fun hu=>k82 hu p1
   let p3:=fun hu=>k148 a0 hu
   let p4:=fun hu=>k356 hu p2 p3
   let p5:=nn (fun hu=>k427 hu p4 a1)
   let p6:=fun hu=>k289 p5 hu
   let p7:=fun hu=>k412 hu p4 p6
   let p8:=nn (fun hu=>k51 p7 p3 hu)
   let p9:=nn (fun hu=>k62 a2 p6 hu)
   k126 p8 p9
  have k429:c 35 = 1 → c 12 ≠ 2 → c 14 ≠ 0 → c 43 ≠ 2 → c 19 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k289 hu a0
   let p1:=fun hu=>k359 hu a0 a2 a4 a3
   k427 p0 p1 a1
  have k430:c 36 = 1 → c 14 ≠ 0 → c 43 ≠ 2 → c 4 ≠ 1 → c 19 = 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k214 hu a0
   let p1:=fun hu=>k204 a0 hu
   let p2:=fun hu=>k400 hu
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k114 hu p3
   let p5:=fun hu=>k278 hu p3
   let p6:=nn (fun hu=>k10 p5 a3 hu)
   let p7:=fun hu=>k229 p6 hu
   let p8:=fun hu=>k429 hu p7 a1 a2 a4
   let p9:=nn (fun hu=>k62 p4 p8 hu)
   let p10:=fun hu=>k187 hu p9
   let p11:=nn (fun hu=>k20 hu p0 p10)
   let p12:=fun hu=>k110 p11 hu
   let p13:=fun hu=>k428 hu p7 p4 a1
   let p14:=nn (fun hu=>k39 p12 p13 hu)
   let p15:=fun hu=>k350 hu a5 a4
   let p16:=fun hu=>k352 hu p12 p0 p15
   let p17:=nn (fun hu=>k48 a5 p16 hu)
   k242 p14 p17
  have k431:c 36 = 0 → c 3 = 0 → c 25 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=fun hu=>k117 a1 hu
   let p2:=fun hu=>k8 a1 hu
   let p3:=fun hu=>k397 p1 p2 hu
   let p4:=nn (fun hu=>k77 p0 hu p3)
   let p5:=fun hu=>k247 hu p4
   let p6:=fun hu=>k264 a0 hu
   let p7:=fun hu=>k297 hu
   let p8:=fun hu=>k206 hu a0
   let p9:=nn (fun hu=>k30 p8 a3 hu)
   let p10:=fun hu=>k88 hu p9
   let p11:=nn (fun hu=>k2 p7 hu p10)
   let p12:=fun hu=>k142 p11 hu
   let p13:=nn (fun hu=>k70 p6 p12 hu)
   let p14:=fun hu=>k218 hu p13
   let p15:=nn (fun hu=>k32 hu p5 p14)
   let p16:=fun hu=>k338 hu p12 p14
   let p17:=nn (fun hu=>k344 a1 a2 hu p16 p14)
   k178 p15 p17
  have k432:c 43 ≠ 2 → c 36 = 1 → c 4 ≠ 1 → c 19 = 2 → c 26 ≠ 0 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k75 hu a5 a0)
   let p1:=fun hu=>k121 hu p0
   k430 a1 p1 a0 a2 a3 a4
  have k433:c 15 = 1 → c 19 ≠ 0 → c 38 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k162 hu a2
   let p1:=fun hu=>k194 hu a2
   let p2:=fun hu=>k165 hu a2
   let p3:=fun hu=>k425 hu a1 a2
   let p4:=nn (fun hu=>k67 hu p2 p3)
   let p5:=fun hu=>k200 hu p4
   let p6:=fun hu=>k426 hu p5 a2
   let p7:=fun hu=>k293 hu
   let p8:=nn (fun hu=>k49 p6 p7 hu)
   let p9:=fun hu=>k256 hu p8
   let p10:=nn (fun hu=>k15 hu p1 p9)
   let p11:=fun hu=>k175 p10 hu
   let p12:=fun hu=>k183 a0 hu
   let p13:=nn (fun hu=>k45 p11 p12 hu)
   let p14:=fun hu=>k155 hu p13
   let p15:=nn (fun hu=>k6 hu p0 p14)
   let p16:=fun hu=>k294 hu
   let p17:=fun hu=>k299 hu
   let p18:=fun hu=>k296 hu
   let p19:=fun hu=>k97 p8 hu
   let p20:=nn (fun hu=>k73 p18 hu p19)
   let p21:=fun hu=>k103 hu p20
   let p22:=nn (fun hu=>k36 a1 p21 hu)
   let p23:=fun hu=>k258 hu p22
   let p24:=nn (fun hu=>k19 p17 hu p23)
   let p25:=fun hu=>k267 hu p24
   let p26:=nn (fun hu=>k14 p5 p25 hu)
   let p27:=fun hu=>k79 p26 hu
   let p28:=nn (fun hu=>k44 p16 hu p27)
   let p29:=fun hu=>k83 hu p28
   let p30:=fun hu=>k431 hu p15 p12 p29
   let p31:=fun hu=>k236 p8 hu
   let p32:=nn (fun hu=>k65 p30 hu p31)
   let p33:=fun hu=>k204 p32 hu
   let p34:=fun hu=>k400 hu
   let p35:=nn (fun hu=>k77 hu p33 p34)
   let p36:=fun hu=>k114 hu p35
   let p37:=fun hu=>k243 hu p4
   let p38:=fun hu=>k170 hu a0
   let p39:=fun hu=>k173 a2 hu
   let p40:=nn (fun hu=>k432 hu p32 p38 p22 p37 p39)
   let p41:=fun hu=>k198 hu p40
   let p42:=nn (fun hu=>k48 p37 hu p41)
   let p43:=fun hu=>k214 hu p32
   let p44:=fun hu=>k350 hu p37 p22
   let p45:=nn (fun hu=>k352 p42 hu p43 p44)
   let p46:=fun hu=>k110 hu p45
   let p47:=nn (fun hu=>k20 p46 p43 hu)
   let p48:=fun hu=>k187 p47 hu
   let p49:=nn (fun hu=>k62 p36 hu p48)
   let p50:=fun hu=>k289 hu p49
   let p51:=fun hu=>k150 hu p45
   let p52:=fun hu=>k353 p49 p44 p37 p51 hu
   let p53:=fun hu=>k278 hu p35
   let p54:=nn (fun hu=>k10 p53 p38 hu)
   let p55:=fun hu=>k229 p54 hu
   k427 p50 p52 p55
  have k434:c 35 = 1 → c 14 ≠ 0 → c 28 = 2 → c 31 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k323 a2 p0 hu)
   k353 a0 a3 a4 a1 p1
  have k435:c 14 ≠ 0 → c 36 = 1 → c 28 = 2 → c 31 ≠ 2 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k214 hu a1
   let p1:=fun hu=>k204 a1 hu
   let p2:=fun hu=>k400 hu
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k114 hu p3
   let p5:=fun hu=>k434 hu a0 a2 a3 a4
   let p6:=nn (fun hu=>k62 p4 p5 hu)
   let p7:=fun hu=>k187 hu p6
   let p8:=nn (fun hu=>k20 hu p0 p7)
   let p9:=fun hu=>k110 p8 hu
   let p10:=fun hu=>k90 hu a2
   let p11:=fun hu=>k428 hu p10 p4 a0
   let p12:=nn (fun hu=>k39 p9 p11 hu)
   let p13:=fun hu=>k352 hu p9 p0 a3
   let p14:=nn (fun hu=>k48 a4 p13 hu)
   k242 p12 p14
  have k436:c 36 = 1 → c 28 = 2 → c 31 ≠ 2 → c 26 ≠ 0 → c 43 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k435 hu a0 a1 a2 a3)
   let p1:=fun hu=>k150 p0 hu
   let p2:=fun hu=>k214 hu a0
   let p3:=fun hu=>k352 hu p1 p2 a2
   let p4:=nn (fun hu=>k48 a3 p3 hu)
   let p5:=fun hu=>k121 p0 hu
   let p6:=nn (fun hu=>k75 p5 a4 hu)
   k198 p4 p6
  have k437:c 19 ≠ 0 → c 38 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k433 hu a0 a1
   let p1:=fun hu=>k165 hu a1
   let p2:=fun hu=>k425 hu a0 a1
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k200 hu p3
   let p5:=fun hu=>k426 hu p4 a1
   let p6:=fun hu=>k293 hu
   let p7:=nn (fun hu=>k49 p5 p6 hu)
   let p8:=fun hu=>k160 hu p7
   let p9:=nn (fun hu=>k28 hu p0 p8)
   let p10:=fun hu=>k98 p9 hu
   let p11:=fun hu=>k291 hu
   let p12:=nn (fun hu=>k50 p10 p11 hu)
   let p13:=fun hu=>k243 hu p3
   let p14:=fun hu=>k296 hu
   let p15:=fun hu=>k97 p7 hu
   let p16:=nn (fun hu=>k73 p14 hu p15)
   let p17:=fun hu=>k103 hu p16
   let p18:=nn (fun hu=>k36 a0 p17 hu)
   let p19:=fun hu=>k350 hu p13 p18
   let p20:=fun hu=>k173 a1 hu
   let p21:=fun hu=>k436 hu p12 p19 p13 p20
   let p22:=fun hu=>k236 p7 hu
   let p23:=nn (fun hu=>k65 hu p21 p22)
   let p24:=fun hu=>k203 p23 hu
   let p25:=fun hu=>k400 hu
   let p26:=nn (fun hu=>k77 p24 hu p25)
   let p27:=fun hu=>k247 hu p26
   let p28:=fun hu=>k264 p23 hu
   let p29:=fun hu=>k297 hu
   let p30:=fun hu=>k192 hu p12
   let p31:=nn (fun hu=>k2 p29 hu p30)
   let p32:=fun hu=>k142 p31 hu
   let p33:=nn (fun hu=>k70 p28 p32 hu)
   let p34:=fun hu=>k218 hu p33
   let p35:=nn (fun hu=>k32 hu p27 p34)
   let p36:=fun hu=>k178 p35 hu
   let p37:=fun hu=>k169 hu p9
   let p38:=fun hu=>k279 hu p26
   let p39:=nn (fun hu=>k10 p37 p38 hu)
   let p40:=fun hu=>k262 p39 hu
   let p41:=nn (fun hu=>k53 p36 hu p40)
   let p42:=fun hu=>k252 hu p41
   let p43:=fun hu=>k338 hu p32 p34
   let p44:=fun hu=>k344 hu p42 p36 p43 p34
   let p45:=fun hu=>k162 hu a1
   let p46:=nn (fun hu=>k6 p44 p45 hu)
   let p47:=fun hu=>k194 hu a1
   let p48:=fun hu=>k256 hu p7
   let p49:=nn (fun hu=>k15 hu p47 p48)
   let p50:=fun hu=>k175 p49 hu
   let p51:=nn (fun hu=>k45 p50 p42 hu)
   k155 p46 p51
  have k438:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k293 hu
   let p1:=nn (fun hu=>k437 hu a0)
   let p2:=fun hu=>k230 hu p1
   let p3:=fun hu=>k194 hu a0
   let p4:=nn (fun hu=>k15 p2 p3 hu)
   let p5:=fun hu=>k256 p4 hu
   let p6:=nn (fun hu=>k49 hu p0 p5)
   let p7:=fun hu=>k235 p6 hu
   let p8:=fun hu=>k177 p4 hu
   let p9:=fun hu=>k159 hu p6
   let p10:=fun hu=>k105 p1 hu
   let p11:=fun hu=>k165 hu a0
   let p12:=nn (fun hu=>k67 p10 p11 hu)
   let p13:=fun hu=>k245 hu p12
   let p14:=nn (fun hu=>k423 hu p8 p7 p9 p13 a0)
   let p15:=fun hu=>k215 p14 hu
   let p16:=nn (fun hu=>k65 p7 hu p15)
   let p17:=fun hu=>k204 p16 hu
   let p18:=fun hu=>k400 hu
   let p19:=nn (fun hu=>k77 hu p17 p18)
   let p20:=fun hu=>k278 hu p19
   let p21:=nn (fun hu=>k426 p6 hu a0)
   let p22:=fun hu=>k93 p21 hu
   let p23:=fun hu=>k274 p14 hu
   let p24:=nn (fun hu=>k55 p22 hu p23)
   let p25:=fun hu=>k21 hu p14
   let p26:=nn (fun hu=>k315 p24 hu p25 p13)
   let p27:=fun hu=>k151 hu p26
   let p28:=fun hu=>k419 hu p8 p7 p9 p13 a0
   let p29:=fun hu=>k37 p1 hu
   let p30:=nn (fun hu=>k383 a0 p28 p23 p29 hu)
   let p31:=fun hu=>k123 hu p30
   let p32:=nn (fun hu=>k25 hu p27 p31)
   let p33:=fun hu=>k80 hu p32
   let p34:=fun hu=>k246 hu p19
   let p35:=fun hu=>k148 p26 hu
   let p36:=fun hu=>k162 hu a0
   let p37:=nn (fun hu=>k424 hu p33 p20 p34 p35 p31 p8 p9 p36)
   let p38:=fun hu=>k138 hu p30
   let p39:=nn (fun hu=>k414 p37 hu p34 p38 p36)
   let p40:=fun hu=>k261 hu p39
   let p41:=nn (fun hu=>k10 p20 p40 hu)
   let p42:=fun hu=>k114 hu p19
   let p43:=fun hu=>k187 p14 hu
   let p44:=nn (fun hu=>k62 p42 hu p43)
   let p45:=fun hu=>k289 hu p44
   let p46:=nn (fun hu=>k307 p37 hu p31)
   let p47:=fun hu=>k5 p46 hu
   let p48:=fun hu=>k356 hu p47 p35
   let p49:=nn (fun hu=>k427 p45 p48 hu)
   k229 p41 p49
  have k439:c 8 ≠ 1 → c 17 ≠ 2 → c 3 = 1 → c 43 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k210 a2 hu
   let p1:=fun hu=>k138 hu a3
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k156 hu p2
   let p4:=fun hu=>k7 hu a2
   let p5:=fun hu=>k310 hu p4 a0 p1
   let p6:=nn (fun hu=>k31 hu p5 a1)
   let p7:=fun hu=>k100 hu p6
   let p8:=fun hu=>k118 a2 hu
   let p9:=nn (fun hu=>k13 p7 p8 hu)
   let p10:=fun hu=>k221 p9 hu
   let p11:=nn (fun hu=>k42 p3 hu p10)
   let p12:=fun hu=>k300 hu
   let p13:=fun hu=>k269 hu p2
   let p14:=nn (fun hu=>k17 p13 a0 hu)
   let p15:=fun hu=>k140 p14 hu
   let p16:=nn (fun hu=>k61 p12 hu p15)
   k225 p11 p16
  have k440:c 3 = 1 → c 30 ≠ 2 → c 8 ≠ 1 → c 43 = 2 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k118 a0 hu
   let p1:=nn (fun hu=>k439 a2 hu a0 a3)
   let p2:=fun hu=>k102 hu p1
   let p3:=nn (fun hu=>k13 hu p0 p2)
   let p4:=fun hu=>k281 p3 hu
   let p5:=fun hu=>k286 p1 hu
   let p6:=nn (fun hu=>k32 a4 hu p5)
   let p7:=fun hu=>k179 p6 hu
   k53 p4 p7 a1
  have k441:c 3 ≠ 1 → c 11 ≠ 2 → c 43 = 2 → c 18 ≠ 0 → c 36 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k123 hu a2
   let p1:=fun hu=>k138 hu a2
   let p2:=fun hu=>k438 hu
   let p3:=fun hu=>k174 hu a2
   let p4:=nn (fun hu=>k68 hu p2 p3)
   let p5:=fun hu=>k161 hu p4
   let p6:=nn (fun hu=>k6 p5 a0 hu)
   let p7:=fun hu=>k155 p6 hu
   let p8:=nn (fun hu=>k420 p0 a3 p1 a1 p7 a4 hu a0)
   let p9:=fun hu=>k182 p8 hu
   let p10:=nn (fun hu=>k45 p9 hu p7)
   let p11:=fun hu=>k176 hu p10
   let p12:=fun hu=>k159 p8 hu
   let p13:=fun hu=>k293 hu
   let p14:=nn (fun hu=>k49 p12 p13 hu)
   let p15:=fun hu=>k256 hu p14
   k15 a5 p11 p15
  have k442:c 3 = 1 → c 8 ≠ 1 → c 43 = 2 → c 44 = 0 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k246 hu a3
   let p1:=nn (fun hu=>k440 a0 hu a1 a2 p0)
   let p2:=fun hu=>k262 hu p1
   let p3:=fun hu=>k278 hu a3
   let p4:=nn (fun hu=>k409 p2 a4 p3 hu)
   let p5:=fun hu=>k154 a0 hu
   let p6:=fun hu=>k253 hu p1
   let p7:=nn (fun hu=>k45 hu p5 p6)
   k182 p4 p7
  have k443:c 43 = 2 → c 2 ≠ 1 → c 44 = 0 → c 36 ≠ 0 → c 12 ≠ 2 → c 31 = 1 → c 7 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k123 hu a0
   let p1:=fun hu=>k307 hu a1 p0
   let p2:=fun hu=>k442 hu p1 a0 a2 a4
   let p3:=fun hu=>k246 hu a2
   let p4:=nn (fun hu=>k441 p2 hu a0 p3 a3 a6)
   let p5:=fun hu=>k21 hu p4
   let p6:=nn (fun hu=>k315 a5 hu p5 a7)
   let p7:=fun hu=>k114 hu a2
   let p8:=nn (fun hu=>k428 p6 a4 p7 hu)
   let p9:=fun hu=>k80 hu p8
   let p10:=fun hu=>k278 hu a2
   let p11:=fun hu=>k187 p4 hu
   let p12:=nn (fun hu=>k62 p7 hu p11)
   let p13:=fun hu=>k125 hu p12
   let p14:=fun hu=>k438 hu
   let p15:=fun hu=>k174 hu a0
   let p16:=nn (fun hu=>k68 hu p14 p15)
   let p17:=fun hu=>k161 hu p16
   let p18:=nn (fun hu=>k6 p17 p2 hu)
   let p19:=fun hu=>k155 p18 hu
   let p20:=nn (fun hu=>k424 p1 p9 p10 p3 p13 p0 p19 hu p2)
   let p21:=fun hu=>k182 p20 hu
   let p22:=nn (fun hu=>k45 p21 hu p19)
   let p23:=fun hu=>k176 hu p22
   let p24:=fun hu=>k159 p20 hu
   let p25:=fun hu=>k293 hu
   let p26:=nn (fun hu=>k49 p24 p25 hu)
   let p27:=fun hu=>k256 hu p26
   k15 a6 p23 p27
  have k444:c 25 = 1 → c 15 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k183 hu a0
   let p1:=nn (fun hu=>k28 hu p0 a1)
   let p2:=fun hu=>k159 p1 hu
   let p3:=fun hu=>k293 hu
   let p4:=fun hu=>k176 hu a0
   let p5:=nn (fun hu=>k15 a2 p4 hu)
   let p6:=fun hu=>k256 p5 hu
   k49 p2 p3 p6
  have k445:c 3 ≠ 1 → c 3 ≠ 0 → c 8 ≠ 1 → c 44 = 0 → c 25 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k246 hu a3
   let p1:=nn (fun hu=>k6 a1 a0 hu)
   let p2:=fun hu=>k155 p1 hu
   let p3:=nn (fun hu=>k45 hu a4 p2)
   let p4:=fun hu=>k182 hu p3
   let p5:=fun hu=>k408 hu a2 p0 p2 p4 a0
   let p6:=fun hu=>k278 hu a3
   k409 p5 a5 p6 p4
  have k446:c 14 ≠ 2 → c 33 ≠ 1 → c 14 ≠ 1 → c 2 ≠ 1 → c 44 = 0 → c 25 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k25 hu a2 a0)
   let p1:=fun hu=>k129 hu p0
   let p2:=fun hu=>k307 hu a3 a0
   let p3:=nn (fun hu=>k17 p1 p2 hu)
   let p4:=fun hu=>k271 p3 hu
   let p5:=nn (fun hu=>k58 hu a1 p4)
   let p6:=fun hu=>k209 hu p5
   let p7:=nn (fun hu=>k445 hu p6 p2 a4 a5 a6)
   let p8:=fun hu=>k118 p7 hu
   let p9:=fun hu=>k156 hu p5
   let p10:=fun hu=>k300 hu
   let p11:=fun hu=>k140 p3 hu
   let p12:=nn (fun hu=>k61 p10 hu p11)
   let p13:=fun hu=>k225 hu p12
   let p14:=nn (fun hu=>k42 p9 p13 hu)
   let p15:=fun hu=>k221 hu p14
   let p16:=nn (fun hu=>k13 hu p8 p15)
   let p17:=fun hu=>k281 p16 hu
   let p18:=fun hu=>k246 hu a4
   let p19:=fun hu=>k100 p16 hu
   let p20:=fun hu=>k310 hu p6 p2 p4
   let p21:=nn (fun hu=>k31 p19 p20 hu)
   let p22:=fun hu=>k286 p21 hu
   let p23:=nn (fun hu=>k32 p18 hu p22)
   let p24:=fun hu=>k179 p23 hu
   let p25:=nn (fun hu=>k53 p17 p24 hu)
   let p26:=fun hu=>k262 hu p25
   let p27:=fun hu=>k278 hu a4
   let p28:=fun hu=>k320 hu p6 p24 p2 p4
   let p29:=nn (fun hu=>k45 hu a5 p28)
   let p30:=fun hu=>k182 hu p29
   k409 p26 a6 p27 p30
  have k447:c 14 = 2 → c 35 ≠ 0 → c 12 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k26 hu a0
   let p1:=fun hu=>k428 hu a2 a1 p0
   let p2:=fun hu=>k152 a0 hu
   k39 a3 p1 p2
  have k448:c 33 = 2 → c 5 ≠ 2 → c 17 ≠ 1 → c 3 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k211 hu a0
   let p1:=nn (fun hu=>k6 a3 hu p0)
   let p2:=fun hu=>k158 hu a0
   let p3:=fun hu=>k378 hu p2 a2
   let p4:=nn (fun hu=>k13 p3 hu a1)
   k118 p1 p4
  have k449:c 14 ≠ 2 → c 8 ≠ 1 → c 2 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k25 hu a3 a0)
   let p1:=fun hu=>k80 hu p0
   let p2:=fun hu=>k329 hu a1 a0
   k3 p1 p2 a2
  have k450:c 14 = 2 → c 33 ≠ 2 → c 8 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k131 hu a0
   let p1:=nn (fun hu=>k17 hu a2 p0)
   let p2:=fun hu=>k269 p1 hu
   let p3:=fun hu=>k123 a0 hu
   let p4:=nn (fun hu=>k75 a3 hu p3)
   let p5:=fun hu=>k137 hu p4
   k58 p2 p5 a1
  have k451:c 20 = 1 → c 29 ≠ 0 → c 14 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k151 hu a0
   let p1:=nn (fun hu=>k449 a2 a3 hu p0)
   let p2:=fun hu=>k148 a0 hu
   let p3:=nn (fun hu=>k51 a1 p2 hu)
   k134 p1 p3
  have k452:c 44 = 1 → c 36 ≠ 0 → c 5 ≠ 2 → c 3 ≠ 0 → c 14 ≠ 2 → c 33 ≠ 2 → c 8 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k65 a1 p0 hu)
   let p2:=fun hu=>k266 p1 hu
   let p3:=fun hu=>k310 hu a3 a6 a5
   let p4:=fun hu=>k247 hu a0
   let p5:=nn (fun hu=>k402 hu p3 p4 p2)
   let p6:=fun hu=>k286 hu p5
   let p7:=nn (fun hu=>k31 hu p3 p6)
   let p8:=fun hu=>k100 hu p7
   let p9:=nn (fun hu=>k13 p8 hu a2)
   let p10:=fun hu=>k282 p9 hu
   let p11:=fun hu=>k320 hu a3 p10 a6 a5
   let p12:=fun hu=>k118 hu p9
   k404 a0 a6 p2 p11 a7 p12
  have k453:c 25 = 1 → c 7 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a2)
   let p2:=fun hu=>k161 p1 hu
   let p3:=fun hu=>k438 hu
   let p4:=fun hu=>k176 hu a0
   let p5:=nn (fun hu=>k15 a1 p4 hu)
   let p6:=fun hu=>k195 p5 hu
   k68 p2 p3 p6
  have k454:c 44 = 0 → c 4 ≠ 2 → c 18 ≠ 1 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 hu a0
   let p1:=nn (fun hu=>k10 p0 hu a1)
   let p2:=fun hu=>k261 p1 hu
   let p3:=fun hu=>k246 hu a0
   let p4:=nn (fun hu=>k32 p3 a2 hu)
   let p5:=fun hu=>k180 p4 hu
   k53 a3 p2 p5
  have k455:c 36 = 0 → c 31 ≠ 2 → c 39 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k299 hu
   let p1:=fun hu=>k206 hu a0
   let p2:=fun hu=>k297 hu
   let p3:=fun hu=>k264 a0 hu
   let p4:=nn (fun hu=>k70 p3 hu a2)
   let p5:=fun hu=>k142 hu p4
   let p6:=nn (fun hu=>k2 p2 p5 hu)
   let p7:=fun hu=>k88 p6 hu
   let p8:=nn (fun hu=>k30 p1 hu p7)
   let p9:=fun hu=>k276 p8 hu
   let p10:=nn (fun hu=>k55 hu p9 a1)
   let p11:=fun hu=>k93 hu p10
   let p12:=fun hu=>k294 hu
   let p13:=fun hu=>k83 p8 hu
   let p14:=nn (fun hu=>k44 p12 p13 hu)
   let p15:=fun hu=>k79 hu p14
   let p16:=nn (fun hu=>k14 p11 hu p15)
   let p17:=fun hu=>k267 p16 hu
   let p18:=nn (fun hu=>k19 p0 p17 hu)
   let p19:=fun hu=>k438 hu
   let p20:=nn (fun hu=>k365 p10 p19 hu p15 a3)
   let p21:=fun hu=>k105 hu p20
   let p22:=fun hu=>k296 hu
   let p23:=fun hu=>k235 hu a0
   let p24:=fun hu=>k293 hu
   let p25:=nn (fun hu=>k49 p23 p24 hu)
   let p26:=fun hu=>k97 p25 hu
   let p27:=nn (fun hu=>k73 p22 hu p26)
   let p28:=fun hu=>k103 hu p27
   let p29:=nn (fun hu=>k36 p21 p28 hu)
   k258 p18 p29
  have k456:c 18 = 1 → c 25 = 0 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 hu a0
   let p1:=fun hu=>k153 hu a1
   let p2:=nn (fun hu=>k448 a2 hu p0 p1)
   let p3:=fun hu=>k251 a1 hu
   let p4:=fun hu=>k179 a0 hu
   let p5:=nn (fun hu=>k53 p3 p4 hu)
   k283 p2 p5
  have k457:c 25 = 0 → c 35 = 1 → c 44 = 0 → c 31 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k289 hu a1
   let p1:=fun hu=>k456 hu a0 a4
   let p2:=fun hu=>k251 a0 hu
   let p3:=nn (fun hu=>k454 a2 hu p1 p2)
   let p4:=fun hu=>k229 p3 hu
   let p5:=nn (fun hu=>k427 p0 hu p4)
   let p6:=fun hu=>k125 hu a1
   let p7:=nn (fun hu=>k356 p5 hu p6)
   let p8:=fun hu=>k82 p7 hu
   let p9:=fun hu=>k60 hu a4
   let p10:=fun hu=>k376 hu a1 p5 a3
   let p11:=fun hu=>k138 a4 hu
   let p12:=nn (fun hu=>k75 p10 hu p11)
   let p13:=fun hu=>k122 hu p12
   let p14:=fun hu=>k5 hu p7
   let p15:=fun hu=>k46 a0 hu
   k446 p8 p9 p13 p14 a2 p15 p4
  have k458:c 42 = 2 → c 35 = 1 → c 31 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 hu a1
   let p1:=nn (fun hu=>k356 a0 hu p0)
   let p2:=fun hu=>k5 hu p1
   let p3:=fun hu=>k82 p1 hu
   let p4:=fun hu=>k307 hu p2 p3
   let p5:=fun hu=>k271 hu a3
   let p6:=nn (fun hu=>k17 hu p4 p5)
   let p7:=fun hu=>k376 hu a1 a0 a2
   let p8:=fun hu=>k138 a3 hu
   let p9:=nn (fun hu=>k75 p7 hu p8)
   let p10:=fun hu=>k122 hu p9
   let p11:=nn (fun hu=>k25 hu p10 p3)
   k129 p6 p11
  have k459:c 44 = 0 → c 35 ≠ 2 → c 31 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k114 hu a0
   let p1:=nn (fun hu=>k62 p0 hu a1)
   let p2:=fun hu=>k457 hu p1 a0 a2 a3
   let p3:=fun hu=>k278 hu a0
   let p4:=fun hu=>k289 hu p1
   let p5:=fun hu=>k458 hu p1 a2 a3
   let p6:=nn (fun hu=>k427 p4 p5 hu)
   let p7:=fun hu=>k229 hu p6
   let p8:=nn (fun hu=>k10 p3 hu p7)
   let p9:=nn (fun hu=>k330 p8 hu p5)
   let p10:=fun hu=>k184 p9 hu
   let p11:=nn (fun hu=>k45 p2 hu p10)
   let p12:=fun hu=>k293 hu
   let p13:=fun hu=>k160 p9 hu
   let p14:=nn (fun hu=>k49 hu p12 p13)
   let p15:=fun hu=>k255 hu p14
   let p16:=fun hu=>k211 hu a3
   k453 p11 p15 p16
  have k460:c 11 = 2 → c 31 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k187 a0 hu
   let p1:=fun hu=>k459 hu p0 a1 a2
   let p2:=fun hu=>k400 hu
   let p3:=nn (fun hu=>k77 p1 hu p2)
   let p4:=fun hu=>k247 hu p3
   let p5:=fun hu=>k204 hu p3
   let p6:=fun hu=>k215 a0 hu
   let p7:=nn (fun hu=>k65 hu p5 p6)
   let p8:=fun hu=>k138 a2 hu
   let p9:=nn (fun hu=>k455 p7 a1 hu p8)
   let p10:=fun hu=>k218 hu p9
   let p11:=nn (fun hu=>k32 hu p4 p10)
   let p12:=fun hu=>k284 hu p11
   let p13:=fun hu=>k71 hu p9
   let p14:=fun hu=>k338 hu p13 p10
   let p15:=nn (fun hu=>k31 p12 p14 hu)
   let p16:=fun hu=>k102 hu p15
   let p17:=nn (fun hu=>k448 a2 p16 p14 hu)
   let p18:=fun hu=>k235 hu p7
   let p19:=fun hu=>k293 hu
   let p20:=nn (fun hu=>k49 p18 p19 hu)
   let p21:=fun hu=>k256 hu p20
   let p22:=fun hu=>k351 hu p17 p14 p21 p10
   let p23:=fun hu=>k279 hu p3
   let p24:=nn (fun hu=>k10 p22 p23 hu)
   let p25:=fun hu=>k178 p11 hu
   let p26:=fun hu=>k158 hu a2
   let p27:=fun hu=>k378 hu p26 p14
   let p28:=nn (fun hu=>k13 p27 hu p16)
   let p29:=fun hu=>k282 p28 hu
   let p30:=nn (fun hu=>k53 p25 p29 hu)
   k262 p24 p30
  have k461:c 39 = 2 → c 30 ≠ 2 → c 18 ≠ 1 → c 22 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k71 hu a0
   let p1:=fun hu=>k218 hu a0
   let p2:=fun hu=>k338 hu p0 p1
   let p3:=fun hu=>k378 hu a3 p2
   let p4:=nn (fun hu=>k32 hu a2 p1)
   let p5:=fun hu=>k178 p4 hu
   let p6:=nn (fun hu=>k53 p5 hu a1)
   let p7:=fun hu=>k282 hu p6
   let p8:=fun hu=>k284 hu p4
   let p9:=nn (fun hu=>k31 p8 p2 hu)
   let p10:=fun hu=>k102 hu p9
   k13 p3 p7 p10
  have k462:c 36 = 2 → c 31 = 0 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k236 hu a0
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k255 hu p2
   let p4:=fun hu=>k438 hu
   let p5:=fun hu=>k294 hu
   let p6:=fun hu=>k275 hu a1
   let p7:=fun hu=>k208 hu a0
   let p8:=nn (fun hu=>k30 p6 hu p7)
   let p9:=fun hu=>k83 p8 hu
   let p10:=nn (fun hu=>k44 p5 p9 hu)
   let p11:=fun hu=>k79 hu p10
   let p12:=nn (fun hu=>k365 a1 p4 hu p11 a2)
   let p13:=fun hu=>k164 p12 hu
   let p14:=nn (fun hu=>k68 p13 p4 hu)
   let p15:=fun hu=>k195 hu p14
   let p16:=nn (fun hu=>k15 p3 hu p15)
   let p17:=fun hu=>k105 hu p12
   let p18:=fun hu=>k299 hu
   let p19:=fun hu=>k93 hu a1
   let p20:=nn (fun hu=>k14 p19 hu p11)
   let p21:=fun hu=>k267 p20 hu
   let p22:=nn (fun hu=>k19 p18 p21 hu)
   let p23:=fun hu=>k258 p22 hu
   let p24:=nn (fun hu=>k36 p17 hu p23)
   k231 p16 p24
  have k463:c 35 ≠ 2 → c 31 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k459 hu a0 a1 a2
   let p1:=fun hu=>k400 hu
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k279 hu p2
   let p4:=fun hu=>k204 hu p2
   let p5:=fun hu=>k115 hu p2
   let p6:=nn (fun hu=>k62 hu p5 a0)
   let p7:=fun hu=>k185 hu p6
   let p8:=fun hu=>k460 hu a1 a2
   let p9:=nn (fun hu=>k20 p7 hu p8)
   let p10:=fun hu=>k273 p9 hu
   let p11:=nn (fun hu=>k55 hu p10 a1)
   let p12:=fun hu=>k138 a2 hu
   let p13:=fun hu=>k462 hu p11 p12
   let p14:=nn (fun hu=>k65 hu p4 p13)
   let p15:=nn (fun hu=>k455 p14 a1 hu p12)
   let p16:=fun hu=>k247 hu p2
   let p17:=fun hu=>k158 hu a2
   let p18:=nn (fun hu=>k461 p15 hu p16 p17)
   let p19:=fun hu=>k262 hu p18
   let p20:=nn (fun hu=>k10 hu p3 p19)
   let p21:=fun hu=>k283 hu p18
   let p22:=fun hu=>k71 hu p15
   let p23:=fun hu=>k180 hu p18
   let p24:=fun hu=>k338 hu p22 p23
   let p25:=nn (fun hu=>k448 a2 p21 p24 hu)
   let p26:=fun hu=>k235 hu p14
   let p27:=fun hu=>k293 hu
   let p28:=nn (fun hu=>k49 p26 p27 hu)
   let p29:=fun hu=>k256 hu p28
   k351 p20 p25 p24 p29 p23
  have k464:c 36 = 0 → c 31 ≠ 2 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=fun hu=>k400 hu
   let p2:=nn (fun hu=>k77 p0 hu p1)
   let p3:=fun hu=>k279 hu p2
   let p4:=fun hu=>k138 a2 hu
   let p5:=nn (fun hu=>k455 a0 a1 hu p4)
   let p6:=fun hu=>k247 hu p2
   let p7:=fun hu=>k158 hu a2
   let p8:=nn (fun hu=>k461 p5 hu p6 p7)
   let p9:=fun hu=>k262 hu p8
   let p10:=nn (fun hu=>k10 hu p3 p9)
   let p11:=fun hu=>k283 hu p8
   let p12:=fun hu=>k71 hu p5
   let p13:=fun hu=>k218 hu p5
   let p14:=fun hu=>k338 hu p12 p13
   let p15:=nn (fun hu=>k448 a2 p11 p14 hu)
   let p16:=fun hu=>k235 hu a0
   let p17:=fun hu=>k293 hu
   let p18:=nn (fun hu=>k49 p16 p17 hu)
   let p19:=fun hu=>k256 hu p18
   k351 p10 p15 p14 p19 p13
  have k465:c 2 = 1 → c 35 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k5 a0 hu
   let p1:=fun hu=>k133 a0 hu
   let p2:=fun hu=>k356 hu p0 p1
   let p3:=fun hu=>k64 hu a1
   let p4:=fun hu=>k412 hu p2 p3
   let p5:=fun hu=>k126 hu a1
   k51 p4 p1 p5
  have k466:c 31 = 1 → c 26 ≠ 0 → c 20 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 hu a0
   let p1:=nn (fun hu=>k20 hu p0 a3)
   let p2:=fun hu=>k110 p1 hu
   let p3:=fun hu=>k238 hu a0
   let p4:=nn (fun hu=>k48 a1 p3 hu)
   let p5:=fun hu=>k242 hu p4
   k39 p2 a2 p5
  have k467:c 31 = 0 → c 36 ≠ 0 → c 11 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k272 hu a0
   let p1:=nn (fun hu=>k20 p0 hu a2)
   let p2:=fun hu=>k462 hu a0 a3
   let p3:=nn (fun hu=>k65 a1 hu p2)
   k214 p1 p3
  have k468:c 31 ≠ 2 → c 33 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k464 hu a0 a1
   let p1:=fun hu=>k460 hu a0 a1
   let p2:=fun hu=>k138 a1 hu
   let p3:=fun hu=>k467 hu p0 p1 p2
   let p4:=nn (fun hu=>k55 p3 hu a0)
   let p5:=nn (fun hu=>k463 hu a0 a1)
   let p6:=fun hu=>k290 hu p5
   let p7:=fun hu=>k63 hu p5
   let p8:=fun hu=>k465 hu p5
   let p9:=fun hu=>k273 hu p4
   let p10:=nn (fun hu=>k20 hu p9 p1)
   let p11:=fun hu=>k110 p10 hu
   let p12:=fun hu=>k447 hu p7 p6 p11
   let p13:=fun hu=>k307 hu p8 p12
   let p14:=fun hu=>k271 hu a1
   let p15:=nn (fun hu=>k17 hu p13 p14)
   let p16:=fun hu=>k129 p15 hu
   let p17:=fun hu=>k428 hu p6 p7 p16
   let p18:=nn (fun hu=>k466 p4 hu p17 p1)
   let p19:=fun hu=>k196 p18 hu
   let p20:=nn (fun hu=>k25 p16 hu p12)
   let p21:=fun hu=>k122 p20 hu
   k75 p19 p21 p2
  have k469:c 2 = 1 → c 12 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k5 a0 hu
   let p1:=fun hu=>k133 a0 hu
   let p2:=fun hu=>k356 hu p0 p1
   let p3:=nn (fun hu=>k427 hu p2 a1)
   let p4:=fun hu=>k465 a0 hu
   let p5:=nn (fun hu=>k62 a2 hu p4)
   k289 p3 p5
  have k470:c 43 = 0 → c 31 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k239 hu a1
   let p1:=fun hu=>k438 hu
   let p2:=nn (fun hu=>k367 a0 p0 p1 hu)
   let p3:=fun hu=>k105 hu p2
   let p4:=fun hu=>k196 hu a0
   let p5:=fun hu=>k350 a1 p4 hu
   let p6:=nn (fun hu=>k36 p3 hu p5)
   let p7:=fun hu=>k231 hu p6
   let p8:=fun hu=>k172 hu a0
   let p9:=nn (fun hu=>k68 p8 p1 hu)
   let p10:=fun hu=>k195 hu p9
   let p11:=nn (fun hu=>k15 hu p7 p10)
   let p12:=fun hu=>k255 p11 hu
   let p13:=fun hu=>k293 hu
   let p14:=fun hu=>k296 hu
   let p15:=fun hu=>k103 p6 hu
   let p16:=nn (fun hu=>k73 p14 p15 hu)
   let p17:=fun hu=>k97 hu p16
   k49 p12 p13 p17
  have k471:c 12 ≠ 2 → c 11 = 0 → c 33 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k185 a1 hu
   let p1:=fun hu=>k469 hu a0 p0
   let p2:=fun hu=>k110 a1 hu
   let p3:=fun hu=>k447 hu p0 a0 p2
   let p4:=fun hu=>k307 hu p1 p3
   let p5:=fun hu=>k271 hu a2
   let p6:=nn (fun hu=>k17 hu p4 p5)
   let p7:=nn (fun hu=>k468 hu a2)
   let p8:=fun hu=>k470 hu p7
   let p9:=fun hu=>k138 a2 hu
   let p10:=nn (fun hu=>k75 p8 hu p9)
   let p11:=fun hu=>k122 hu p10
   let p12:=nn (fun hu=>k25 hu p11 p3)
   k129 p6 p12
  have k472:c 27 = 2 → c 4 ≠ 2 → c 42 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k160 hu a0
   let p1:=fun hu=>k330 hu p0 a2
   let p2:=nn (fun hu=>k10 hu p1 a1)
   let p3:=fun hu=>k278 p2 hu
   let p4:=fun hu=>k236 a0 hu
   let p5:=nn (fun hu=>k65 a3 hu p4)
   let p6:=fun hu=>k204 p5 hu
   let p7:=fun hu=>k400 hu
   k77 p3 p6 p7
  have k473:c 11 = 0 → c 33 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k471 hu a0 a1)
   let p2:=fun hu=>k290 p1 hu
   let p3:=nn (fun hu=>k62 p0 hu p2)
   let p4:=fun hu=>k115 p3 hu
   let p5:=fun hu=>k400 hu
   let p6:=nn (fun hu=>k77 hu p4 p5)
   let p7:=fun hu=>k229 hu p1
   let p8:=fun hu=>k293 hu
   let p9:=fun hu=>k146 p1 hu
   let p10:=fun hu=>k213 a0 hu
   let p11:=fun hu=>k472 hu p7 p9 p10
   let p12:=nn (fun hu=>k49 hu p8 p11)
   let p13:=fun hu=>k255 hu p12
   let p14:=fun hu=>k211 hu a1
   let p15:=fun hu=>k453 hu p13 p14
   let p16:=fun hu=>k278 hu p6
   let p17:=nn (fun hu=>k10 p16 hu p7)
   let p18:=nn (fun hu=>k330 p17 hu p9)
   let p19:=fun hu=>k184 p18 hu
   let p20:=nn (fun hu=>k45 hu p15 p19)
   let p21:=fun hu=>k251 p20 hu
   let p22:=nn (fun hu=>k454 p6 p7 hu p21)
   k456 p22 p20 a1
  have k474:c 33 = 2 → False :=fun a0=>
   let p0:=fun hu=>k473 hu a0
   let p1:=nn (fun hu=>k468 hu a0)
   let p2:=fun hu=>k274 hu p1
   let p3:=nn (fun hu=>k20 p0 hu p2)
   let p4:=fun hu=>k470 hu p1
   let p5:=fun hu=>k138 a0 hu
   let p6:=nn (fun hu=>k75 p4 hu p5)
   let p7:=fun hu=>k197 hu p6
   let p8:=fun hu=>k239 hu p1
   let p9:=nn (fun hu=>k48 hu p7 p8)
   let p10:=fun hu=>k240 hu p9
   let p11:=fun hu=>k111 p3 hu
   let p12:=nn (fun hu=>k366 p6 hu p11 p8)
   let p13:=fun hu=>k129 hu p12
   let p14:=fun hu=>k271 hu a0
   let p15:=nn (fun hu=>k17 p13 hu p14)
   let p16:=fun hu=>k26 p12 hu
   let p17:=nn (fun hu=>k307 p15 hu p16)
   let p18:=fun hu=>k133 p17 hu
   let p19:=fun hu=>k465 p17 hu
   k336 p3 p10 p18 p19
  have k475:c 3 = 1 → c 17 ≠ 1 → c 5 ≠ 2 → c 16 ≠ 1 → c 31 ≠ 2 → c 36 ≠ 2 → c 20 ≠ 2 → c 29 ≠ 1 → c 42 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=fun hu=>k210 a0 hu
   let p2:=fun hu=>k7 hu a0
   let p3:=fun hu=>k448 hu a2 a1 p2
   let p4:=nn (fun hu=>k58 hu p1 p3)
   let p5:=fun hu=>k136 p4 hu
   let p6:=fun hu=>k118 a0 hu
   let p7:=nn (fun hu=>k13 hu p6 a2)
   let p8:=nn (fun hu=>k378 p7 hu a1)
   let p9:=fun hu=>k43 hu p8
   let p10:=fun hu=>k341 hu p9 p3
   let p11:=fun hu=>k450 hu p3 p10 p5
   let p12:=fun hu=>k329 hu p10 p11
   let p13:=fun hu=>k324 hu p12 a8
   let p14:=nn (fun hu=>k51 p13 a7 hu)
   let p15:=fun hu=>k134 hu p14
   let p16:=nn (fun hu=>k449 p11 p10 p15 hu)
   let p17:=fun hu=>k122 p16 hu
   let p18:=nn (fun hu=>k75 p5 p17 hu)
   let p19:=fun hu=>k174 hu p18
   let p20:=nn (fun hu=>k68 hu p0 p19)
   let p21:=fun hu=>k164 hu p20
   let p22:=fun hu=>k451 hu p13 p11 p10
   let p23:=nn (fun hu=>k39 hu p22 a6)
   let p24:=fun hu=>k240 p23 hu
   let p25:=fun hu=>k198 hu p18
   let p26:=nn (fun hu=>k48 p24 hu p25)
   let p27:=fun hu=>k244 p26 hu
   let p28:=nn (fun hu=>k327 p22 a4 a9 hu a3 p25 a5)
   let p29:=fun hu=>k202 p28 hu
   k67 p21 p27 p29
  have k476:c 25 = 0 → c 16 ≠ 1 → c 25 ≠ 2 → c 44 = 0 → c 30 ≠ 1 → c 4 ≠ 0 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k153 hu a0
   let p2:=fun hu=>k229 hu a6
   let p3:=fun hu=>k251 a0 hu
   let p4:=nn (fun hu=>k454 a3 p2 hu p3)
   let p5:=fun hu=>k285 hu p4
   let p6:=nn (fun hu=>k53 p3 a4 hu)
   let p7:=fun hu=>k283 hu p6
   let p8:=fun hu=>k114 hu a3
   let p9:=fun hu=>k290 a6 hu
   let p10:=nn (fun hu=>k62 p8 hu p9)
   let p11:=fun hu=>k186 hu p10
   let p12:=nn (fun hu=>k20 a7 p11 hu)
   let p13:=fun hu=>k274 p12 hu
   let p14:=fun hu=>k215 p12 hu
   let p15:=fun hu=>k112 p12 hu
   let p16:=fun hu=>k125 hu p10
   let p17:=fun hu=>k146 a6 hu
   let p18:=fun hu=>k475 hu p5 p7 a1 p13 p14 p15 p16 p17 a7
   let p19:=nn (fun hu=>k6 p1 p18 hu)
   let p20:=fun hu=>k163 p19 hu
   let p21:=nn (fun hu=>k68 hu p0 p20)
   let p22:=fun hu=>k164 hu p21
   let p23:=fun hu=>k246 hu a3
   let p24:=fun hu=>k456 p4 a0 hu
   let p25:=fun hu=>k414 hu a4 p23 p24 p18
   let p26:=fun hu=>k172 p21 hu
   let p27:=fun hu=>k450 hu p24 p25 p26
   let p28:=fun hu=>k182 hu a0
   let p29:=nn (fun hu=>k424 p25 hu a5 p23 p16 p27 a2 p28 p18)
   let p30:=fun hu=>k132 p29 hu
   let p31:=fun hu=>k451 hu p30 p27 p25
   let p32:=nn (fun hu=>k39 hu p31 p15)
   let p33:=fun hu=>k240 p32 hu
   let p34:=fun hu=>k4 p29 hu
   let p35:=nn (fun hu=>k449 p27 p25 p34 hu)
   let p36:=fun hu=>k122 p35 hu
   let p37:=nn (fun hu=>k75 p26 p36 hu)
   let p38:=fun hu=>k198 hu p37
   let p39:=nn (fun hu=>k48 p33 hu p38)
   let p40:=fun hu=>k244 p39 hu
   let p41:=nn (fun hu=>k327 p31 p13 a7 hu a1 p38 p14)
   let p42:=fun hu=>k202 p41 hu
   k67 p22 p40 p42
  have k477:c 4 = 1 → c 27 = 0 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=fun hu=>k279 a0 hu
   let p2:=fun hu=>k400 hu
   let p3:=nn (fun hu=>k77 hu p1 p2)
   let p4:=fun hu=>k246 hu p3
   let p5:=fun hu=>k474 hu
   let p6:=fun hu=>k235 a1 hu
   let p7:=fun hu=>k114 hu p3
   let p8:=fun hu=>k290 a2 hu
   let p9:=nn (fun hu=>k62 p7 hu p8)
   let p10:=fun hu=>k186 hu p9
   let p11:=nn (fun hu=>k20 a3 p10 hu)
   let p12:=fun hu=>k215 p11 hu
   let p13:=nn (fun hu=>k65 p6 hu p12)
   let p14:=fun hu=>k207 hu p13
   let p15:=fun hu=>k146 a2 hu
   let p16:=nn (fun hu=>k330 a0 hu p15)
   let p17:=fun hu=>k184 p16 hu
   let p18:=fun hu=>k11 hu a0
   let p19:=fun hu=>k476 hu p14 p17 p3 p0 p18 a2 a3
   let p20:=nn (fun hu=>k45 p19 hu p17)
   let p21:=fun hu=>k154 hu p20
   let p22:=fun hu=>k414 hu p0 p4 p5 p21
   let p23:=fun hu=>k125 hu p9
   let p24:=fun hu=>k438 hu
   let p25:=fun hu=>k255 hu a1
   let p26:=nn (fun hu=>k453 p20 p25 hu)
   let p27:=fun hu=>k163 p26 hu
   let p28:=nn (fun hu=>k68 hu p24 p27)
   let p29:=fun hu=>k172 p28 hu
   let p30:=fun hu=>k450 hu p5 p22 p29
   let p31:=fun hu=>k159 hu a1
   let p32:=nn (fun hu=>k424 p22 hu p18 p4 p23 p30 p17 p31 p21)
   let p33:=fun hu=>k132 p32 hu
   let p34:=fun hu=>k451 hu p33 p30 p22
   let p35:=fun hu=>k274 p11 hu
   let p36:=fun hu=>k4 p32 hu
   let p37:=nn (fun hu=>k449 p30 p22 p36 hu)
   let p38:=fun hu=>k122 p37 hu
   let p39:=nn (fun hu=>k75 p29 p38 hu)
   let p40:=fun hu=>k198 hu p39
   let p41:=nn (fun hu=>k327 p34 p35 a3 hu p14 p40 p12)
   let p42:=fun hu=>k176 hu p20
   let p43:=nn (fun hu=>k15 p25 p42 hu)
   let p44:=fun hu=>k232 p43 hu
   let p45:=fun hu=>k112 p11 hu
   let p46:=nn (fun hu=>k39 hu p34 p45)
   let p47:=fun hu=>k240 p46 hu
   let p48:=nn (fun hu=>k48 p47 hu p40)
   let p49:=fun hu=>k244 p48 hu
   k325 p41 p44 p49
  have k478:c 3 = 2 → c 31 ≠ 1 → c 20 ≠ 1 → c 44 = 1 → c 36 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k163 a0 hu
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k172 p2 hu
   let p4:=fun hu=>k155 a0 hu
   let p5:=fun hu=>k9 hu a0
   let p6:=nn (fun hu=>k413 a3 hu p4 a4 a5 p5)
   let p7:=fun hu=>k123 p6 hu
   let p8:=nn (fun hu=>k75 p3 hu p7)
   let p9:=fun hu=>k26 hu p6
   let p10:=fun hu=>k204 hu a3
   let p11:=nn (fun hu=>k65 a4 p10 hu)
   let p12:=fun hu=>k462 p11 hu p7
   let p13:=nn (fun hu=>k55 p12 a1 hu)
   let p14:=fun hu=>k239 hu p13
   k366 p8 p9 a2 p14
  have k479:c 14 = 2 → c 31 ≠ 1 → c 20 ≠ 1 → c 36 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=fun hu=>k462 a3 hu p0
   let p2:=nn (fun hu=>k55 p1 a1 hu)
   let p3:=fun hu=>k470 hu p2
   let p4:=fun hu=>k26 hu a0
   let p5:=fun hu=>k239 hu p2
   let p6:=fun hu=>k366 hu p4 a2 p5
   k75 p3 p6 p0
  have k480:c 43 = 1 → c 26 ≠ 2 → c 11 = 1 → c 44 = 1 → c 36 ≠ 0 → c 12 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k137 hu a0
   let p1:=fun hu=>k474 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k156 hu p2
   let p4:=fun hu=>k209 hu p2
   let p5:=fun hu=>k111 a2 hu
   let p6:=nn (fun hu=>k366 a0 hu p5 a1)
   let p7:=fun hu=>k26 p6 hu
   let p8:=fun hu=>k150 p6 hu
   let p9:=fun hu=>k290 a5 hu
   let p10:=nn (fun hu=>k336 a2 p8 hu p9)
   let p11:=fun hu=>k133 hu p10
   let p12:=fun hu=>k307 hu p11 p7
   let p13:=fun hu=>k291 hu
   let p14:=fun hu=>k90 a5 hu
   let p15:=nn (fun hu=>k50 hu p13 p14)
   let p16:=fun hu=>k98 hu p15
   let p17:=nn (fun hu=>k452 a3 a4 hu p4 p7 p1 p12 p16)
   let p18:=fun hu=>k221 p17 hu
   let p19:=nn (fun hu=>k42 p3 hu p18)
   let p20:=fun hu=>k300 hu
   let p21:=fun hu=>k129 hu p6
   let p22:=nn (fun hu=>k17 p21 p12 hu)
   let p23:=fun hu=>k140 p22 hu
   let p24:=nn (fun hu=>k61 p20 hu p23)
   k225 p19 p24
  have k481:c 8 ≠ 1 → c 3 = 1 → c 43 = 2 → c 14 ≠ 2 → c 44 = 1 → c 36 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k7 hu a1
   let p1:=fun hu=>k138 hu a2
   let p2:=nn (fun hu=>k452 a4 a5 hu p0 a3 p1 a0 a6)
   let p3:=nn (fun hu=>k439 a0 hu a1 a2)
   k102 p2 p3
  have k482:c 8 = 1 → c 14 ≠ 2 → c 11 = 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k25 hu p0 a1)
   let p2:=fun hu=>k150 p1 hu
   let p3:=nn (fun hu=>k307 a0 hu a1)
   let p4:=fun hu=>k133 p3 hu
   k336 a2 p2 p4 a3
  have k483:c 43 = 2 → c 8 ≠ 1 → c 14 ≠ 2 → c 3 ≠ 2 → c 44 = 1 → c 36 ≠ 0 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k481 a1 hu a0 a2 a4 a5 a6
   let p1:=nn (fun hu=>k6 hu p0 a3)
   let p2:=fun hu=>k438 hu
   let p3:=fun hu=>k174 hu a0
   let p4:=nn (fun hu=>k68 hu p2 p3)
   k161 p1 p4
  have k484:c 27 = 0 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=fun hu=>k477 hu a0 a1 a2
   let p2:=fun hu=>k229 hu a1
   let p3:=nn (fun hu=>k10 hu p1 p2)
   let p4:=fun hu=>k278 p3 hu
   let p5:=fun hu=>k400 hu
   let p6:=nn (fun hu=>k77 p4 hu p5)
   let p7:=fun hu=>k204 hu p6
   let p8:=nn (fun hu=>k65 p0 p7 hu)
   let p9:=fun hu=>k215 hu p8
   let p10:=nn (fun hu=>k20 a2 hu p9)
   let p11:=fun hu=>k273 p10 hu
   let p12:=fun hu=>k111 p10 hu
   let p13:=fun hu=>k479 hu p11 p12 p8
   let p14:=fun hu=>k290 a1 hu
   let p15:=fun hu=>k482 hu p13 p10 p14
   let p16:=fun hu=>k159 hu a0
   let p17:=fun hu=>k478 hu p11 p12 p6 p0 p16
   let p18:=fun hu=>k483 hu p15 p13 p17 p6 p0 p16
   let p19:=fun hu=>k462 p8 hu p18
   let p20:=nn (fun hu=>k55 p19 p11 hu)
   let p21:=fun hu=>k470 hu p20
   let p22:=fun hu=>k239 hu p20
   let p23:=fun hu=>k480 hu p22 p10 p6 p0 a1
   k75 p21 p23 p18
  have k485:c 43 = 1 → c 3 ≠ 2 → c 31 ≠ 1 → c 8 ≠ 1 → c 20 ≠ 1 → c 14 ≠ 2 → c 36 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k137 hu a0
   let p1:=fun hu=>k474 hu
   let p2:=nn (fun hu=>k58 hu p0 p1)
   let p3:=fun hu=>k209 hu p2
   let p4:=nn (fun hu=>k6 p3 hu a1)
   let p5:=fun hu=>k118 p4 hu
   let p6:=fun hu=>k156 hu p2
   let p7:=fun hu=>k300 hu
   let p8:=fun hu=>k122 hu a0
   let p9:=nn (fun hu=>k25 hu p8 a5)
   let p10:=fun hu=>k129 hu p9
   let p11:=nn (fun hu=>k17 p10 a3 hu)
   let p12:=fun hu=>k140 p11 hu
   let p13:=nn (fun hu=>k61 p7 hu p12)
   let p14:=fun hu=>k225 hu p13
   let p15:=nn (fun hu=>k42 p6 p14 hu)
   let p16:=fun hu=>k221 hu p15
   let p17:=nn (fun hu=>k13 hu p5 p16)
   let p18:=fun hu=>k100 p17 hu
   let p19:=fun hu=>k310 hu p3 a3 p1
   let p20:=fun hu=>k197 hu a0
   let p21:=fun hu=>k150 p9 hu
   let p22:=nn (fun hu=>k39 p21 a4 hu)
   let p23:=fun hu=>k242 p22 hu
   let p24:=nn (fun hu=>k48 hu p20 p23)
   let p25:=fun hu=>k237 p24 hu
   let p26:=nn (fun hu=>k55 p25 a2 hu)
   let p27:=nn (fun hu=>k312 p26 hu a7 a6)
   let p28:=nn (fun hu=>k316 p27 p19 hu)
   let p29:=fun hu=>k286 hu p28
   k31 p18 p19 p29
  have k486:c 3 ≠ 2 → c 31 ≠ 1 → c 8 ≠ 1 → c 20 ≠ 1 → c 43 ≠ 2 → c 14 ≠ 2 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k484 hu a6 a7
   let p1:=fun hu=>k293 hu
   let p2:=nn (fun hu=>k49 p0 p1 hu)
   let p3:=fun hu=>k236 p2 hu
   let p4:=fun hu=>k485 hu a0 a1 a2 a3 a5 p3 a7
   let p5:=nn (fun hu=>k75 hu p4 a4)
   let p6:=fun hu=>k136 hu p5
   let p7:=fun hu=>k474 hu
   let p8:=nn (fun hu=>k58 p6 hu p7)
   let p9:=fun hu=>k210 hu p8
   let p10:=nn (fun hu=>k6 hu p9 a0)
   let p11:=fun hu=>k291 hu
   let p12:=fun hu=>k90 a6 hu
   let p13:=nn (fun hu=>k50 hu p11 p12)
   let p14:=fun hu=>k98 hu p13
   let p15:=fun hu=>k160 hu p2
   let p16:=nn (fun hu=>k28 p14 hu p15)
   let p17:=fun hu=>k183 p16 hu
   let p18:=fun hu=>k146 a6 hu
   let p19:=fun hu=>k330 hu p15 p18
   let p20:=fun hu=>k229 hu a6
   let p21:=nn (fun hu=>k10 hu p19 p20)
   let p22:=fun hu=>k260 p21 hu
   let p23:=nn (fun hu=>k472 p2 p20 p18 hu)
   let p24:=fun hu=>k470 p5 hu
   let p25:=nn (fun hu=>k455 p23 p24 hu a4)
   let p26:=fun hu=>k71 hu p25
   let p27:=fun hu=>k218 hu p25
   let p28:=fun hu=>k338 hu p26 p27
   k344 p10 p17 p22 p28 p27
  have k487:c 31 ≠ 1 → c 8 ≠ 1 → c 20 ≠ 1 → c 43 ≠ 2 → c 14 ≠ 2 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k484 hu a5 a6
   let p1:=fun hu=>k293 hu
   let p2:=nn (fun hu=>k49 p0 p1 hu)
   let p3:=fun hu=>k229 hu a5
   let p4:=fun hu=>k146 a5 hu
   let p5:=nn (fun hu=>k472 p2 p3 p4 hu)
   let p6:=fun hu=>k203 p5 hu
   let p7:=fun hu=>k386 a1 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=nn (fun hu=>k486 hu a0 a1 a2 a3 a4 a5 a6)
   let p10:=fun hu=>k155 p9 hu
   let p11:=fun hu=>k291 hu
   let p12:=fun hu=>k90 a5 hu
   let p13:=nn (fun hu=>k50 hu p11 p12)
   let p14:=fun hu=>k98 hu p13
   let p15:=fun hu=>k9 hu p9
   let p16:=nn (fun hu=>k404 p8 a1 hu p10 p14 p15)
   let p17:=fun hu=>k71 hu p16
   let p18:=fun hu=>k236 p2 hu
   let p19:=fun hu=>k312 hu p17 a6 p18
   let p20:=nn (fun hu=>k55 hu a0 p19)
   let p21:=fun hu=>k237 hu p20
   let p22:=fun hu=>k438 hu
   let p23:=fun hu=>k163 p9 hu
   let p24:=nn (fun hu=>k68 hu p22 p23)
   let p25:=fun hu=>k172 p24 hu
   let p26:=nn (fun hu=>k75 p25 hu a3)
   let p27:=fun hu=>k197 hu p26
   let p28:=fun hu=>k122 hu p26
   let p29:=nn (fun hu=>k25 hu p28 a4)
   let p30:=fun hu=>k150 p29 hu
   let p31:=nn (fun hu=>k39 p30 a2 hu)
   let p32:=fun hu=>k242 p31 hu
   k48 p21 p27 p32
  have k488:c 8 ≠ 1 → c 20 ≠ 1 → c 43 ≠ 2 → c 14 ≠ 2 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k484 hu a4 a5
   let p1:=fun hu=>k293 hu
   let p2:=nn (fun hu=>k49 p0 p1 hu)
   let p3:=fun hu=>k229 hu a4
   let p4:=fun hu=>k146 a4 hu
   let p5:=nn (fun hu=>k472 p2 p3 p4 hu)
   let p6:=fun hu=>k291 hu
   let p7:=fun hu=>k90 a4 hu
   let p8:=nn (fun hu=>k50 hu p6 p7)
   let p9:=fun hu=>k98 hu p8
   let p10:=fun hu=>k160 hu p2
   let p11:=nn (fun hu=>k28 p9 hu p10)
   let p12:=fun hu=>k183 p11 hu
   let p13:=nn (fun hu=>k487 hu a0 a1 a2 a3 a4 a5)
   let p14:=fun hu=>k276 hu p13
   let p15:=fun hu=>k431 p5 hu p12 p14
   let p16:=fun hu=>k273 hu p13
   let p17:=nn (fun hu=>k20 a5 p16 hu)
   let p18:=fun hu=>k112 p17 hu
   let p19:=nn (fun hu=>k39 hu a1 p18)
   let p20:=fun hu=>k150 hu p19
   let p21:=nn (fun hu=>k25 p20 hu a3)
   let p22:=fun hu=>k122 p21 hu
   let p23:=nn (fun hu=>k75 hu p22 a2)
   let p24:=fun hu=>k136 hu p23
   let p25:=fun hu=>k474 hu
   let p26:=nn (fun hu=>k58 p24 hu p25)
   let p27:=fun hu=>k210 hu p26
   let p28:=fun hu=>k172 hu p23
   let p29:=fun hu=>k438 hu
   let p30:=nn (fun hu=>k68 p28 p29 hu)
   let p31:=fun hu=>k163 hu p30
   k6 p15 p27 p31
  have k489:c 20 ≠ 1 → c 43 ≠ 2 → c 14 ≠ 2 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k488 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k130 p0 hu
   let p2:=nn (fun hu=>k25 hu p1 a2)
   let p3:=fun hu=>k150 p2 hu
   let p4:=fun hu=>k290 a3 hu
   let p5:=fun hu=>k482 p0 a2 hu p4
   let p6:=nn (fun hu=>k20 a4 p5 hu)
   let p7:=fun hu=>k112 p6 hu
   k39 p3 a0 p7
  have k490:c 43 ≠ 2 → c 14 ≠ 2 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k474 hu
   let p1:=nn (fun hu=>k489 hu a0 a1 a2 a3)
   let p2:=fun hu=>k146 a2 hu
   let p3:=fun hu=>k484 hu a2 a3
   let p4:=fun hu=>k293 hu
   let p5:=nn (fun hu=>k49 p3 p4 hu)
   let p6:=fun hu=>k229 hu a2
   let p7:=nn (fun hu=>k472 p5 p6 p2 hu)
   let p8:=fun hu=>k203 p7 hu
   let p9:=fun hu=>k400 hu
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k115 hu p10
   let p12:=fun hu=>k412 hu p2 p11
   let p13:=nn (fun hu=>k451 p1 p12 a1 hu)
   let p14:=nn (fun hu=>k341 p13 hu p0)
   let p15:=fun hu=>k43 p14 hu
   let p16:=fun hu=>k111 hu p1
   let p17:=nn (fun hu=>k20 a3 p16 hu)
   let p18:=fun hu=>k274 p17 hu
   let p19:=nn (fun hu=>k455 p7 p18 hu a0)
   let p20:=fun hu=>k71 hu p19
   let p21:=fun hu=>k218 hu p19
   let p22:=fun hu=>k338 hu p20 p21
   let p23:=fun hu=>k378 hu p15 p22
   let p24:=nn (fun hu=>k387 p0 hu p23 p13)
   let p25:=fun hu=>k247 hu p10
   let p26:=nn (fun hu=>k32 hu p25 p21)
   let p27:=fun hu=>k284 hu p26
   let p28:=nn (fun hu=>k31 p27 p22 hu)
   let p29:=fun hu=>k102 hu p28
   let p30:=fun hu=>k236 p5 hu
   let p31:=fun hu=>k313 hu p20 p30
   let p32:=fun hu=>k40 p1 hu
   let p33:=fun hu=>k148 p1 hu
   k475 p24 p22 p29 p31 p18 p30 p32 p33 p2 a3
  have k491:c 20 = 1 → c 14 ≠ 2 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k146 a2 hu
   let p1:=fun hu=>k484 hu a2 a3
   let p2:=fun hu=>k293 hu
   let p3:=nn (fun hu=>k49 p1 p2 hu)
   let p4:=fun hu=>k229 hu a2
   let p5:=nn (fun hu=>k472 p3 p4 p0 hu)
   let p6:=fun hu=>k203 p5 hu
   let p7:=fun hu=>k400 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k115 hu p8
   let p10:=fun hu=>k412 hu p0 p9
   let p11:=nn (fun hu=>k451 a0 p10 a1 hu)
   let p12:=fun hu=>k474 hu
   let p13:=nn (fun hu=>k341 p11 hu p12)
   let p14:=fun hu=>k220 hu p13
   let p15:=fun hu=>k160 hu p3
   let p16:=fun hu=>k330 hu p15 p0
   let p17:=nn (fun hu=>k10 hu p16 p4)
   let p18:=fun hu=>k260 p17 hu
   let p19:=fun hu=>k264 p5 hu
   let p20:=fun hu=>k297 hu
   let p21:=fun hu=>k206 hu p5
   let p22:=fun hu=>k241 a0 hu
   let p23:=nn (fun hu=>k490 hu a1 a2 a3)
   let p24:=fun hu=>k198 hu p23
   let p25:=nn (fun hu=>k48 hu p22 p24)
   let p26:=fun hu=>k237 p25 hu
   let p27:=fun hu=>k111 hu a0
   let p28:=nn (fun hu=>k20 a3 p27 hu)
   let p29:=fun hu=>k274 p28 hu
   let p30:=nn (fun hu=>k55 p26 hu p29)
   let p31:=fun hu=>k276 hu p30
   let p32:=nn (fun hu=>k30 p21 p31 hu)
   let p33:=fun hu=>k88 hu p32
   let p34:=nn (fun hu=>k2 p20 hu p33)
   let p35:=fun hu=>k142 p34 hu
   let p36:=nn (fun hu=>k70 p19 p35 hu)
   let p37:=fun hu=>k218 hu p36
   let p38:=fun hu=>k311 hu p14 p18 p37
   let p39:=fun hu=>k338 hu p35 p37
   let p40:=fun hu=>k295 hu
   let p41:=fun hu=>k167 p13 hu
   let p42:=nn (fun hu=>k72 p40 p41 hu)
   let p43:=fun hu=>k189 hu p42
   k31 p38 p39 p43
  have k492:c 8 = 1 → c 20 ≠ 1 → c 14 ≠ 2 → c 35 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k25 hu p0 a2)
   let p2:=fun hu=>k150 p1 hu
   let p3:=fun hu=>k482 a0 a2 hu a3
   let p4:=nn (fun hu=>k20 a4 p3 hu)
   let p5:=fun hu=>k112 p4 hu
   k39 p2 a1 p5
  have k493:c 39 = 1 → c 8 ≠ 1 → c 43 = 2 → c 35 ≠ 1 → c 15 ≠ 0 → c 12 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k71 a0 hu
   let p1:=fun hu=>k438 hu
   let p2:=fun hu=>k174 hu a2
   let p3:=nn (fun hu=>k68 hu p1 p2)
   let p4:=fun hu=>k161 hu p3
   let p5:=fun hu=>k298 hu
   let p6:=fun hu=>k249 hu a0
   let p7:=nn (fun hu=>k57 p5 p6 hu)
   let p8:=fun hu=>k128 hu p7
   let p9:=fun hu=>k439 a1 p8 hu a2
   let p10:=nn (fun hu=>k6 p4 p9 hu)
   let p11:=fun hu=>k155 p10 hu
   k405 a1 a3 a5 p0 p11 a4 p9
  have k494:c 14 ≠ 2 → c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k491 hu a0 a1 a2
   let p1:=nn (fun hu=>k490 hu a0 a1 a2)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k315 hu p0 a2 p2
   let p4:=fun hu=>k290 a1 hu
   let p5:=fun hu=>k492 hu p0 a0 p4 a2
   let p6:=fun hu=>k484 hu a1 a2
   let p7:=fun hu=>k293 hu
   let p8:=nn (fun hu=>k49 p6 p7 hu)
   let p9:=fun hu=>k229 hu a1
   let p10:=fun hu=>k146 a1 hu
   let p11:=nn (fun hu=>k472 p8 p9 p10 hu)
   let p12:=fun hu=>k203 p11 hu
   let p13:=fun hu=>k400 hu
   let p14:=nn (fun hu=>k77 p12 hu p13)
   let p15:=fun hu=>k115 hu p14
   let p16:=fun hu=>k291 hu
   let p17:=fun hu=>k90 a1 hu
   let p18:=nn (fun hu=>k50 hu p16 p17)
   let p19:=fun hu=>k98 hu p18
   let p20:=fun hu=>k23 hu a1
   let p21:=fun hu=>k493 hu p5 p1 p15 p19 p20
   let p22:=fun hu=>k236 p8 hu
   let p23:=fun hu=>k312 hu p21 a2 p22
   let p24:=nn (fun hu=>k55 hu p3 p23)
   let p25:=fun hu=>k237 hu p24
   let p26:=nn (fun hu=>k48 p25 hu p2)
   let p27:=fun hu=>k438 hu
   let p28:=fun hu=>k174 hu p1
   let p29:=nn (fun hu=>k68 hu p27 p28)
   let p30:=fun hu=>k164 hu p29
   let p31:=fun hu=>k313 hu p21 p22
   let p32:=nn (fun hu=>k327 p0 p23 a2 hu p31 p2 p22)
   let p33:=fun hu=>k202 p32 hu
   let p34:=nn (fun hu=>k67 p30 hu p33)
   k244 p26 p34
  have k495:c 43 = 0 → c 43 ≠ 2 → c 30 ≠ 0 → c 25 ≠ 1 → c 36 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k136 hu a0
   let p1:=fun hu=>k474 hu
   let p2:=nn (fun hu=>k58 p0 hu p1)
   let p3:=fun hu=>k210 hu p2
   let p4:=fun hu=>k172 hu a0
   let p5:=fun hu=>k438 hu
   let p6:=nn (fun hu=>k68 p4 p5 hu)
   let p7:=fun hu=>k163 hu p6
   let p8:=nn (fun hu=>k6 hu p3 p7)
   let p9:=fun hu=>k470 a0 hu
   let p10:=nn (fun hu=>k455 a4 p9 hu a1)
   let p11:=fun hu=>k71 hu p10
   let p12:=fun hu=>k218 hu p10
   let p13:=fun hu=>k338 hu p11 p12
   k344 p8 a3 a2 p13 p12
  have k496:c 39 = 2 → c 17 ≠ 2 → c 5 ≠ 1 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k218 hu a0
   let p1:=fun hu=>k311 hu a2 a3 p0
   let p2:=fun hu=>k71 hu a0
   let p3:=fun hu=>k338 hu p2 p0
   k31 p1 p3 a1
  have k497:c 12 = 2 → c 11 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k484 hu a0 a1
   let p1:=fun hu=>k293 hu
   let p2:=nn (fun hu=>k49 p0 p1 hu)
   let p3:=fun hu=>k229 hu a0
   let p4:=fun hu=>k146 a0 hu
   let p5:=nn (fun hu=>k472 p2 p3 p4 hu)
   let p6:=fun hu=>k295 hu
   let p7:=nn (fun hu=>k494 hu a0 a1)
   let p8:=fun hu=>k474 hu
   let p9:=fun hu=>k123 p7 hu
   let p10:=fun hu=>k160 hu p2
   let p11:=fun hu=>k330 hu p10 p4
   let p12:=nn (fun hu=>k10 hu p11 p3)
   let p13:=fun hu=>k260 p12 hu
   let p14:=fun hu=>k291 hu
   let p15:=fun hu=>k90 a0 hu
   let p16:=nn (fun hu=>k50 hu p14 p15)
   let p17:=fun hu=>k98 hu p16
   let p18:=nn (fun hu=>k28 p17 hu p10)
   let p19:=fun hu=>k183 p18 hu
   let p20:=fun hu=>k495 hu p9 p13 p19 p5
   let p21:=nn (fun hu=>k450 p7 p8 hu p20)
   let p22:=nn (fun hu=>k341 p21 hu p8)
   let p23:=fun hu=>k167 p22 hu
   let p24:=nn (fun hu=>k72 p6 p23 hu)
   let p25:=fun hu=>k189 hu p24
   let p26:=fun hu=>k220 hu p22
   let p27:=fun hu=>k496 hu p25 p26 p13
   let p28:=nn (fun hu=>k455 p5 hu p27 p9)
   let p29:=fun hu=>k274 hu p28
   let p30:=nn (fun hu=>k20 a1 hu p29)
   let p31:=nn (fun hu=>k75 p20 hu p9)
   let p32:=fun hu=>k26 hu p7
   let p33:=fun hu=>k239 hu p28
   let p34:=nn (fun hu=>k366 p31 p32 hu p33)
   k111 p30 p34
  have k498:c 8 = 1 → c 14 ≠ 2 → c 11 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k307 a0 hu a1)
   let p1:=fun hu=>k465 p0 hu
   k482 a0 a1 a2 p1
  have k499:c 36 ≠ 2 → c 39 ≠ 2 → c 43 = 1 → c 31 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 hu a3
   let p1:=nn (fun hu=>k20 a4 hu p0)
   let p2:=fun hu=>k214 p1 hu
   let p3:=nn (fun hu=>k65 hu p2 a0)
   let p4:=fun hu=>k203 p3 hu
   let p5:=fun hu=>k400 hu
   let p6:=nn (fun hu=>k77 p4 hu p5)
   let p7:=fun hu=>k111 p1 hu
   let p8:=fun hu=>k239 hu a3
   let p9:=nn (fun hu=>k366 a2 hu p7 p8)
   let p10:=fun hu=>k26 p9 hu
   let p11:=fun hu=>k498 hu p10 p1
   let p12:=fun hu=>k56 hu a3
   let p13:=nn (fun hu=>k485 a2 hu p12 p11 p7 p10 a0 a4)
   let p14:=fun hu=>k155 p13 hu
   let p15:=fun hu=>k291 hu
   let p16:=fun hu=>k297 hu
   let p17:=nn (fun hu=>k312 a3 hu a4 a0)
   let p18:=fun hu=>k142 hu p17
   let p19:=nn (fun hu=>k2 p16 p18 hu)
   let p20:=fun hu=>k192 p19 hu
   let p21:=nn (fun hu=>k50 hu p15 p20)
   let p22:=fun hu=>k98 hu p21
   let p23:=fun hu=>k9 hu p13
   k404 p6 p11 a1 p14 p22 p23
  have k500:c 36 = 2 → c 5 ≠ 2 → c 8 ≠ 1 → c 14 ≠ 2 → c 33 ≠ 1 → c 14 ≠ 1 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k66 hu a0
   let p1:=fun hu=>k474 hu
   let p2:=nn (fun hu=>k58 hu a4 p1)
   let p3:=fun hu=>k209 hu p2
   let p4:=fun hu=>k293 hu
   let p5:=fun hu=>k236 hu a0
   let p6:=nn (fun hu=>k49 hu p4 p5)
   let p7:=fun hu=>k159 hu p6
   let p8:=fun hu=>k452 hu p0 a1 p3 a3 p1 a2 p7
   let p9:=fun hu=>k205 a0 hu
   let p10:=nn (fun hu=>k77 hu p8 p9)
   let p11:=fun hu=>k278 hu p10
   let p12:=nn (fun hu=>k409 hu a6 p11 p7)
   let p13:=fun hu=>k246 hu p10
   let p14:=fun hu=>k329 hu a2 a3
   let p15:=nn (fun hu=>k446 a3 a4 a5 p14 p10 hu a6)
   let p16:=fun hu=>k47 p15 hu
   let p17:=fun hu=>k255 hu p6
   let p18:=nn (fun hu=>k453 p15 p17 hu)
   let p19:=fun hu=>k9 hu p18
   k408 p12 a2 p13 p16 p7 p19
  have k501:c 31 = 2 → c 43 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k470 hu a0
   let p1:=nn (fun hu=>k75 p0 hu a1)
   let p2:=fun hu=>k137 hu p1
   let p3:=fun hu=>k474 hu
   let p4:=nn (fun hu=>k58 hu p2 p3)
   let p5:=fun hu=>k156 hu p4
   let p6:=fun hu=>k300 hu
   let p7:=fun hu=>k274 hu a0
   let p8:=nn (fun hu=>k20 a2 hu p7)
   let p9:=fun hu=>k111 p8 hu
   let p10:=fun hu=>k239 hu a0
   let p11:=nn (fun hu=>k366 p1 hu p9 p10)
   let p12:=fun hu=>k129 hu p11
   let p13:=fun hu=>k26 p11 hu
   let p14:=fun hu=>k498 hu p13 p8
   let p15:=nn (fun hu=>k17 p12 p14 hu)
   let p16:=fun hu=>k140 p15 hu
   let p17:=nn (fun hu=>k61 p6 hu p16)
   let p18:=fun hu=>k225 hu p17
   let p19:=nn (fun hu=>k42 p5 p18 hu)
   let p20:=fun hu=>k221 hu p19
   let p21:=fun hu=>k122 hu p1
   let p22:=fun hu=>k497 hu a2
   let p23:=fun hu=>k500 hu p20 p14 p13 p2 p21 p22
   let p24:=nn (fun hu=>k312 a0 hu a2 p23)
   let p25:=nn (fun hu=>k499 p23 hu p1 a0 a2)
   k71 p24 p25
  have k502:c 11 = 1 → c 20 ≠ 0 → c 26 ≠ 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k273 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k237 hu p1
   let p3:=fun hu=>k111 a0 hu
   let p4:=nn (fun hu=>k39 a1 p3 hu)
   let p5:=fun hu=>k242 p4 hu
   k48 p2 a2 p5
  have k503:c 43 = 1 → c 8 ≠ 1 → c 14 ≠ 2 → c 31 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k137 hu a0
   let p1:=fun hu=>k122 hu a0
   let p2:=fun hu=>k329 hu a1 a2
   let p3:=nn (fun hu=>k25 hu p1 a2)
   let p4:=fun hu=>k150 p3 hu
   let p5:=fun hu=>k197 hu a0
   let p6:=fun hu=>k502 hu p4 p5 a3
   let p7:=nn (fun hu=>k20 a4 p6 hu)
   let p8:=fun hu=>k112 p7 hu
   let p9:=nn (fun hu=>k39 p4 hu p8)
   let p10:=nn (fun hu=>k451 p9 hu a2 a1)
   let p11:=fun hu=>k124 p10 hu
   let p12:=fun hu=>k187 p7 hu
   let p13:=nn (fun hu=>k62 p11 hu p12)
   let p14:=fun hu=>k115 p13 hu
   let p15:=fun hu=>k386 a1 hu
   let p16:=nn (fun hu=>k77 hu p14 p15)
   let p17:=fun hu=>k497 hu a4
   let p18:=nn (fun hu=>k446 a2 p0 p1 p2 p16 hu p17)
   let p19:=fun hu=>k289 hu p13
   let p20:=nn (fun hu=>k22 hu p19 p17)
   let p21:=fun hu=>k89 p20 hu
   let p22:=fun hu=>k291 hu
   let p23:=nn (fun hu=>k50 p21 p22 hu)
   let p24:=fun hu=>k99 hu p23
   let p25:=nn (fun hu=>k444 p18 p24 hu)
   let p26:=fun hu=>k193 p25 hu
   let p27:=fun hu=>k173 hu a0
   let p28:=fun hu=>k468 a3 hu
   let p29:=nn (fun hu=>k58 hu p0 p28)
   let p30:=fun hu=>k209 hu p29
   let p31:=fun hu=>k154 hu p18
   let p32:=nn (fun hu=>k6 p30 p31 hu)
   let p33:=fun hu=>k163 p32 hu
   k68 p26 p27 p33
  have k504:c 25 = 1 → c 35 ≠ 2 → c 39 = 2 → c 43 = 0 → c 43 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k121 hu a3
   let p1:=fun hu=>k172 hu a3
   let p2:=fun hu=>k438 hu
   let p3:=nn (fun hu=>k68 p1 p2 hu)
   let p4:=fun hu=>k163 hu p3
   let p5:=nn (fun hu=>k453 a0 hu p4)
   let p6:=fun hu=>k230 p5 hu
   let p7:=fun hu=>k296 hu
   let p8:=fun hu=>k255 p5 hu
   let p9:=fun hu=>k293 hu
   let p10:=nn (fun hu=>k49 p8 p9 hu)
   let p11:=fun hu=>k97 p10 hu
   let p12:=nn (fun hu=>k73 p7 hu p11)
   let p13:=fun hu=>k103 hu p12
   let p14:=nn (fun hu=>k36 p6 p13 hu)
   let p15:=fun hu=>k429 hu a5 p0 a4 p14
   let p16:=nn (fun hu=>k62 hu p15 a1)
   let p17:=fun hu=>k114 p16 hu
   let p18:=fun hu=>k71 hu a2
   let p19:=fun hu=>k218 hu a2
   let p20:=fun hu=>k338 hu p18 p19
   let p21:=fun hu=>k392 p20 hu
   let p22:=nn (fun hu=>k77 p17 hu p21)
   let p23:=fun hu=>k247 hu p22
   let p24:=nn (fun hu=>k32 hu p23 p19)
   let p25:=fun hu=>k178 p24 hu
   let p26:=fun hu=>k252 a0 hu
   let p27:=fun hu=>k154 hu a0
   let p28:=nn (fun hu=>k6 hu p27 p4)
   let p29:=fun hu=>k195 hu p3
   let p30:=fun hu=>k351 hu p28 p20 p29 p19
   let p31:=fun hu=>k288 hu p16
   let p32:=nn (fun hu=>k22 p31 hu a5)
   let p33:=fun hu=>k228 hu p32
   let p34:=nn (fun hu=>k10 p30 p33 hu)
   let p35:=fun hu=>k262 p34 hu
   k53 p25 p26 p35
  have k505:c 35 ≠ 2 → c 39 = 2 → c 43 ≠ 1 → c 31 ≠ 2 → c 43 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k291 hu
   let p1:=nn (fun hu=>k75 hu a2 a4)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k136 hu p1
   let p4:=fun hu=>k468 a3 hu
   let p5:=nn (fun hu=>k58 p3 hu p4)
   let p6:=fun hu=>k210 hu p5
   let p7:=fun hu=>k172 hu p1
   let p8:=fun hu=>k438 hu
   let p9:=nn (fun hu=>k68 p7 p8 hu)
   let p10:=fun hu=>k163 hu p9
   let p11:=nn (fun hu=>k6 hu p6 p10)
   let p12:=fun hu=>k504 hu a0 a1 p1 a4 a5
   let p13:=fun hu=>k71 hu a1
   let p14:=fun hu=>k266 hu a1
   let p15:=fun hu=>k313 hu p13 p14
   let p16:=fun hu=>k431 hu p11 p12 p15
   let p17:=nn (fun hu=>k65 p16 hu p14)
   let p18:=fun hu=>k196 hu p1
   let p19:=fun hu=>k435 p2 p17 hu a3 p18
   let p20:=nn (fun hu=>k50 hu p0 p19)
   let p21:=fun hu=>k89 hu p20
   let p22:=nn (fun hu=>k22 p21 hu a5)
   let p23:=fun hu=>k204 p17 hu
   let p24:=fun hu=>k218 hu a1
   let p25:=fun hu=>k338 hu p13 p24
   let p26:=fun hu=>k392 p25 hu
   let p27:=nn (fun hu=>k77 hu p23 p26)
   let p28:=fun hu=>k114 hu p27
   let p29:=nn (fun hu=>k62 p28 hu a0)
   k289 p22 p29
  have k506:c 39 = 2 → c 43 ≠ 1 → c 43 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k75 hu a1 a2)
   let p1:=fun hu=>k196 hu p0
   let p2:=fun hu=>k497 hu a3
   let p3:=fun hu=>k71 hu a0
   let p4:=fun hu=>k266 hu a0
   let p5:=fun hu=>k312 hu p3 a3 p4
   let p6:=nn (fun hu=>k505 hu a0 a1 p5 a2 p2)
   let p7:=fun hu=>k63 hu p6
   let p8:=fun hu=>k121 hu p0
   let p9:=fun hu=>k428 hu p2 p7 p8
   let p10:=fun hu=>k187 hu p6
   let p11:=fun hu=>k466 hu p1 p9 p10
   let p12:=nn (fun hu=>k55 hu p11 p5)
   let p13:=nn (fun hu=>k467 p12 hu p10 a2)
   let p14:=fun hu=>k203 p13 hu
   let p15:=fun hu=>k218 hu a0
   let p16:=fun hu=>k338 hu p3 p15
   let p17:=fun hu=>k392 p16 hu
   let p18:=nn (fun hu=>k77 p14 hu p17)
   let p19:=fun hu=>k247 hu p18
   let p20:=nn (fun hu=>k32 hu p19 p15)
   let p21:=fun hu=>k178 p20 hu
   let p22:=fun hu=>k136 hu p0
   let p23:=fun hu=>k468 p5 hu
   let p24:=nn (fun hu=>k58 p22 hu p23)
   let p25:=fun hu=>k210 hu p24
   let p26:=fun hu=>k172 hu p0
   let p27:=fun hu=>k438 hu
   let p28:=nn (fun hu=>k68 p26 p27 hu)
   let p29:=fun hu=>k163 hu p28
   let p30:=nn (fun hu=>k6 hu p25 p29)
   let p31:=fun hu=>k313 hu p3 p4
   let p32:=nn (fun hu=>k431 p13 p30 hu p31)
   let p33:=fun hu=>k252 p32 hu
   let p34:=fun hu=>k195 hu p28
   let p35:=fun hu=>k351 hu p30 p16 p34 p15
   let p36:=fun hu=>k279 hu p18
   let p37:=nn (fun hu=>k10 p35 p36 hu)
   let p38:=fun hu=>k262 p37 hu
   k53 p21 p33 p38
  have k507:c 11 ≠ 2 → c 36 ≠ 0 → c 20 ≠ 1 → c 26 ≠ 0 → c 31 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k467 hu a1 a0 a5
   let p1:=fun hu=>k466 hu a3 a2 a0
   k55 p0 p1 a4
  have k508:c 43 ≠ 1 → c 14 ≠ 2 → c 43 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu
   let p1:=nn (fun hu=>k75 hu a0 a2)
   let p2:=fun hu=>k121 hu p1
   let p3:=fun hu=>k470 p1 hu
   let p4:=fun hu=>k506 hu a0 a2 a3
   let p5:=fun hu=>k455 hu p3 p4 a2
   let p6:=nn (fun hu=>k25 p2 hu a1)
   let p7:=fun hu=>k151 p6 hu
   let p8:=fun hu=>k196 hu p1
   let p9:=nn (fun hu=>k507 hu p5 p7 p8 p3 a2)
   let p10:=fun hu=>k215 p9 hu
   let p11:=nn (fun hu=>k65 p5 hu p10)
   let p12:=fun hu=>k435 p2 p11 hu p3 p8
   let p13:=nn (fun hu=>k50 hu p0 p12)
   let p14:=fun hu=>k89 hu p13
   let p15:=fun hu=>k497 hu a3
   let p16:=nn (fun hu=>k22 p14 hu p15)
   let p17:=fun hu=>k204 p11 hu
   let p18:=fun hu=>k400 hu
   let p19:=nn (fun hu=>k77 hu p17 p18)
   let p20:=fun hu=>k114 hu p19
   let p21:=fun hu=>k187 p9 hu
   let p22:=nn (fun hu=>k62 p20 hu p21)
   k289 p16 p22
  have k509:c 14 ≠ 2 → c 43 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k508 hu a0 a1 a2)
   let p1:=fun hu=>k501 hu a1 a2
   let p2:=nn (fun hu=>k503 p0 hu a0 p1 a2)
   let p3:=nn (fun hu=>k307 p2 hu a0)
   let p4:=fun hu=>k497 hu a2
   let p5:=nn (fun hu=>k469 p3 p4 hu)
   let p6:=fun hu=>k114 p5 hu
   let p7:=fun hu=>k400 hu
   let p8:=nn (fun hu=>k77 p6 hu p7)
   let p9:=fun hu=>k204 hu p8
   let p10:=fun hu=>k498 p2 a0 hu
   let p11:=nn (fun hu=>k20 a2 p10 hu)
   let p12:=fun hu=>k215 p11 hu
   let p13:=nn (fun hu=>k65 hu p9 p12)
   let p14:=nn (fun hu=>k455 p13 p1 hu a1)
   let p15:=fun hu=>k295 hu
   let p16:=fun hu=>k474 hu
   let p17:=nn (fun hu=>k341 p2 hu p16)
   let p18:=fun hu=>k167 p17 hu
   let p19:=nn (fun hu=>k72 p15 p18 hu)
   let p20:=fun hu=>k189 hu p19
   let p21:=fun hu=>k220 hu p17
   let p22:=nn (fun hu=>k496 p14 p20 p21 hu)
   let p23:=fun hu=>k247 hu p8
   let p24:=fun hu=>k43 p17 hu
   let p25:=nn (fun hu=>k461 p14 hu p23 p24)
   k54 p22 p25
  have k510:c 35 = 1 → c 2 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k289 hu a0
   let p1:=fun hu=>k125 hu a0
   let p2:=fun hu=>k356 hu a1 p1
   k427 p0 p2 a2
  have k511:c 11 = 2 → c 14 = 2 → c 31 ≠ 2 → c 43 ≠ 2 → c 12 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k468 a2 hu
   let p1:=fun hu=>k187 a0 hu
   let p2:=fun hu=>k82 hu a1
   let p3:=fun hu=>k510 hu p2 a4
   let p4:=nn (fun hu=>k62 hu p3 p1)
   let p5:=fun hu=>k114 p4 hu
   let p6:=fun hu=>k400 hu
   let p7:=nn (fun hu=>k77 p5 hu p6)
   let p8:=fun hu=>k204 hu p7
   let p9:=fun hu=>k215 a0 hu
   let p10:=nn (fun hu=>k65 hu p8 p9)
   let p11:=nn (fun hu=>k455 p10 a2 hu a3)
   let p12:=nn (fun hu=>k505 p1 p11 hu a2 a3 a4)
   let p13:=fun hu=>k76 hu p12
   let p14:=nn (fun hu=>k450 a1 p0 hu p13)
   let p15:=nn (fun hu=>k341 p14 hu p0)
   let p16:=fun hu=>k43 p15 hu
   let p17:=fun hu=>k71 hu p11
   let p18:=fun hu=>k218 hu p11
   let p19:=fun hu=>k338 hu p17 p18
   let p20:=fun hu=>k378 hu p16 p19
   let p21:=fun hu=>k220 hu p15
   let p22:=fun hu=>k247 hu p7
   let p23:=nn (fun hu=>k32 hu p22 p18)
   let p24:=fun hu=>k284 hu p23
   let p25:=nn (fun hu=>k31 p24 p19 hu)
   let p26:=fun hu=>k102 hu p25
   k13 p20 p21 p26
  have k512:c 43 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k509 hu a0 a1)
   let p1:=fun hu=>k474 hu
   let p2:=fun hu=>k501 hu a0 a1
   let p3:=fun hu=>k497 hu a1
   let p4:=fun hu=>k511 hu p0 p2 a0 p3
   let p5:=nn (fun hu=>k20 a1 hu p4)
   let p6:=fun hu=>k214 p5 hu
   let p7:=fun hu=>k273 p5 hu
   let p8:=fun hu=>k111 p5 hu
   let p9:=fun hu=>k479 p0 p7 p8 hu
   let p10:=nn (fun hu=>k65 hu p6 p9)
   let p11:=nn (fun hu=>k455 p10 p2 hu a0)
   let p12:=nn (fun hu=>k506 p11 hu a0 a1)
   let p13:=fun hu=>k76 hu p12
   let p14:=nn (fun hu=>k450 p0 p1 hu p13)
   let p15:=nn (fun hu=>k341 p14 hu p1)
   let p16:=fun hu=>k43 p15 hu
   let p17:=fun hu=>k71 hu p11
   let p18:=fun hu=>k218 hu p11
   let p19:=fun hu=>k338 hu p17 p18
   let p20:=fun hu=>k378 hu p16 p19
   let p21:=fun hu=>k220 hu p15
   let p22:=fun hu=>k203 p10 hu
   let p23:=fun hu=>k400 hu
   let p24:=nn (fun hu=>k77 p22 hu p23)
   let p25:=fun hu=>k247 hu p24
   let p26:=nn (fun hu=>k32 hu p25 p18)
   let p27:=fun hu=>k284 hu p26
   let p28:=nn (fun hu=>k31 p27 p19 hu)
   let p29:=fun hu=>k102 hu p28
   k13 p20 p21 p29
  have k513:c 39 = 2 → c 11 = 1 → c 11 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k438 hu
   let p1:=nn (fun hu=>k512 hu a2)
   let p2:=fun hu=>k174 hu p1
   let p3:=nn (fun hu=>k68 hu p0 p2)
   let p4:=fun hu=>k164 hu p3
   let p5:=fun hu=>k273 a1 hu
   let p6:=fun hu=>k71 hu a0
   let p7:=fun hu=>k266 hu a0
   let p8:=fun hu=>k312 hu p6 a2 p7
   let p9:=nn (fun hu=>k55 hu p5 p8)
   let p10:=fun hu=>k237 hu p9
   let p11:=fun hu=>k198 hu p1
   let p12:=nn (fun hu=>k48 p10 hu p11)
   let p13:=fun hu=>k244 p12 hu
   let p14:=fun hu=>k111 a1 hu
   let p15:=fun hu=>k313 hu p6 p7
   let p16:=nn (fun hu=>k327 p14 p8 a2 hu p15 p11 p7)
   let p17:=fun hu=>k202 p16 hu
   k67 p4 p13 p17
  have k514:c 16 = 1 → c 11 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k512 hu a2)
   let p1:=fun hu=>k123 hu p0
   let p2:=nn (fun hu=>k20 a2 hu a1)
   let p3:=fun hu=>k498 hu p1 p2
   let p4:=fun hu=>k186 p2 hu
   let p5:=fun hu=>k291 hu
   let p6:=fun hu=>k297 hu
   let p7:=fun hu=>k87 hu a0
   let p8:=nn (fun hu=>k2 p6 p7 hu)
   let p9:=fun hu=>k192 p8 hu
   let p10:=nn (fun hu=>k50 hu p5 p9)
   let p11:=fun hu=>k98 hu p10
   let p12:=fun hu=>k89 hu p10
   let p13:=fun hu=>k493 hu p3 p0 p4 p11 p12
   let p14:=fun hu=>k513 hu p2 a2
   let p15:=nn (fun hu=>k70 hu p13 p14)
   let p16:=fun hu=>k216 hu p15
   let p17:=fun hu=>k264 hu p15
   let p18:=fun hu=>k438 hu
   let p19:=fun hu=>k174 hu p0
   let p20:=nn (fun hu=>k68 hu p18 p19)
   let p21:=fun hu=>k193 hu p20
   let p22:=nn (fun hu=>k441 hu a1 p0 p16 p17 p21)
   let p23:=fun hu=>k497 hu a2
   let p24:=fun hu=>k442 p22 p3 p0 hu p23
   let p25:=fun hu=>k481 p3 p22 p0 p1 hu p17 p11
   let p26:=fun hu=>k400 hu
   k77 p24 p25 p26
  have k515:c 31 ≠ 2 → c 16 ≠ 1 → c 31 ≠ 1 → c 43 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k438 hu
   let p1:=fun hu=>k174 hu a3
   let p2:=nn (fun hu=>k68 hu p0 p1)
   let p3:=fun hu=>k164 hu p2
   let p4:=nn (fun hu=>k55 hu a2 a0)
   let p5:=fun hu=>k237 hu p4
   let p6:=fun hu=>k198 hu a3
   let p7:=nn (fun hu=>k48 p5 hu p6)
   let p8:=fun hu=>k244 p7 hu
   let p9:=fun hu=>k93 hu p4
   let p10:=fun hu=>k380 hu a0 a1
   let p11:=nn (fun hu=>k14 p9 p10 hu)
   let p12:=fun hu=>k202 p11 hu
   k67 p3 p8 p12
  have k516:c 3 = 1 → c 11 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k512 hu a2)
   let p1:=fun hu=>k123 hu p0
   let p2:=nn (fun hu=>k20 a2 hu a1)
   let p3:=fun hu=>k498 hu p1 p2
   let p4:=nn (fun hu=>k439 p3 hu a0 p0)
   let p5:=fun hu=>k286 p4 hu
   let p6:=fun hu=>k7 hu a0
   let p7:=fun hu=>k474 hu
   let p8:=fun hu=>k310 hu p6 p3 p7
   let p9:=fun hu=>k497 hu a2
   let p10:=fun hu=>k442 a0 p3 p0 hu p9
   let p11:=fun hu=>k400 hu
   let p12:=nn (fun hu=>k77 p10 hu p11)
   let p13:=fun hu=>k247 hu p12
   let p14:=fun hu=>k513 hu p2 a2
   k402 p5 p8 p13 p14
  have k517:c 11 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k516 hu a0 a1
   let p1:=nn (fun hu=>k512 hu a1)
   let p2:=fun hu=>k514 hu a0 a1
   let p3:=nn (fun hu=>k20 a1 hu a0)
   let p4:=fun hu=>k273 p3 hu
   let p5:=nn (fun hu=>k515 hu p2 p4 p1)
   let p6:=fun hu=>k277 hu p5
   let p7:=nn (fun hu=>k30 hu p2 p6)
   let p8:=fun hu=>k206 p7 hu
   let p9:=fun hu=>k438 hu
   let p10:=fun hu=>k174 hu p1
   let p11:=nn (fun hu=>k68 hu p9 p10)
   let p12:=fun hu=>k193 hu p11
   let p13:=nn (fun hu=>k441 p0 a0 p1 hu p8 p12)
   let p14:=fun hu=>k34 p13 hu
   let p15:=fun hu=>k161 hu p11
   let p16:=fun hu=>k123 hu p1
   let p17:=fun hu=>k498 hu p16 p3
   let p18:=fun hu=>k474 hu
   let p19:=fun hu=>k310 hu p15 p17 p18
   let p20:=fun hu=>k33 p13 hu
   let p21:=fun hu=>k513 hu p3 a1
   k402 p14 p19 p20 p21
  have k518:c 36 ≠ 0 → c 11 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k512 hu a1)
   let p1:=nn (fun hu=>k517 hu a1)
   let p2:=fun hu=>k215 p1 hu
   let p3:=nn (fun hu=>k65 a0 hu p2)
   let p4:=fun hu=>k204 p3 hu
   let p5:=fun hu=>k400 hu
   let p6:=nn (fun hu=>k77 hu p4 p5)
   let p7:=fun hu=>k497 hu a1
   let p8:=fun hu=>k274 p1 hu
   let p9:=fun hu=>k207 hu p3
   let p10:=nn (fun hu=>k515 p8 p9 hu p0)
   let p11:=fun hu=>k438 hu
   let p12:=fun hu=>k174 hu p0
   let p13:=nn (fun hu=>k68 hu p11 p12)
   let p14:=fun hu=>k193 hu p13
   let p15:=fun hu=>k198 hu p0
   let p16:=nn (fun hu=>k443 p0 hu p6 a0 p7 p10 p14 p15)
   let p17:=fun hu=>k114 hu p6
   k469 p16 p7 p17
  have k519:c 16 ≠ 1 → c 11 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k474 hu
   let p1:=nn (fun hu=>k517 hu a1)
   let p2:=fun hu=>k274 p1 hu
   let p3:=nn (fun hu=>k512 hu a1)
   let p4:=nn (fun hu=>k515 p2 a0 hu p3)
   let p5:=fun hu=>k198 hu p3
   let p6:=nn (fun hu=>k315 p4 hu a1 p5)
   let p7:=nn (fun hu=>k518 hu a1)
   let p8:=fun hu=>k203 p7 hu
   let p9:=fun hu=>k400 hu
   let p10:=nn (fun hu=>k77 p8 hu p9)
   let p11:=fun hu=>k115 hu p10
   let p12:=fun hu=>k187 p1 hu
   let p13:=nn (fun hu=>k62 hu p11 p12)
   let p14:=fun hu=>k124 hu p13
   let p15:=fun hu=>k123 hu p3
   let p16:=nn (fun hu=>k451 p6 p14 p15 hu)
   let p17:=nn (fun hu=>k341 p16 hu p0)
   let p18:=fun hu=>k43 p17 hu
   let p19:=fun hu=>k297 hu
   let p20:=fun hu=>k206 hu p7
   let p21:=nn (fun hu=>k30 p20 a0 hu)
   let p22:=fun hu=>k88 hu p21
   let p23:=nn (fun hu=>k2 p19 hu p22)
   let p24:=fun hu=>k142 p23 hu
   let p25:=fun hu=>k264 p7 hu
   let p26:=nn (fun hu=>k70 p25 p24 hu)
   let p27:=fun hu=>k218 hu p26
   let p28:=fun hu=>k338 hu p24 p27
   let p29:=fun hu=>k378 hu p18 p28
   let p30:=nn (fun hu=>k387 p0 hu p29 p16)
   let p31:=fun hu=>k66 p7 hu
   let p32:=fun hu=>k112 p1 hu
   let p33:=fun hu=>k148 p6 hu
   let p34:=nn (fun hu=>k51 p14 p33 hu)
   let p35:=fun hu=>k109 p34 hu
   let p36:=nn (fun hu=>k475 p30 p28 hu a0 p2 p31 p32 p33 p35 a1)
   let p37:=fun hu=>k220 hu p17
   let p38:=fun hu=>k247 hu p10
   let p39:=nn (fun hu=>k32 hu p38 p27)
   let p40:=fun hu=>k178 p39 hu
   let p41:=nn (fun hu=>k496 p26 hu p37 p40)
   k102 p36 p41
  have k520:c 11 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k519 hu a0)
   let p1:=nn (fun hu=>k518 hu a0)
   let p2:=fun hu=>k66 p1 hu
   let p3:=nn (fun hu=>k313 p0 hu p2)
   let p4:=fun hu=>k276 p0 hu
   let p5:=nn (fun hu=>k517 hu a0)
   let p6:=fun hu=>k274 p5 hu
   let p7:=nn (fun hu=>k55 hu p4 p6)
   let p8:=fun hu=>k237 hu p7
   let p9:=nn (fun hu=>k512 hu a0)
   let p10:=fun hu=>k198 hu p9
   let p11:=nn (fun hu=>k48 p8 hu p10)
   let p12:=fun hu=>k241 hu p11
   let p13:=fun hu=>k123 hu p9
   let p14:=fun hu=>k187 p5 hu
   let p15:=fun hu=>k492 hu p12 p13 p14 a0
   let p16:=fun hu=>k203 p1 hu
   let p17:=fun hu=>k400 hu
   let p18:=nn (fun hu=>k77 p16 hu p17)
   let p19:=fun hu=>k115 hu p18
   let p20:=fun hu=>k291 hu
   let p21:=fun hu=>k297 hu
   let p22:=fun hu=>k87 hu p0
   let p23:=nn (fun hu=>k2 p21 p22 hu)
   let p24:=fun hu=>k192 p23 hu
   let p25:=nn (fun hu=>k50 hu p20 p24)
   let p26:=fun hu=>k98 hu p25
   let p27:=fun hu=>k89 hu p25
   k493 p3 p15 p9 p19 p26 p27
  have k521:c 11 = 2 → False :=fun a0=>
   let p0:=fun hu=>k21 hu a0
   k520 p0
  have k522:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k110 hu a0
   k520 p0
  have k523:c 35 = 0 → False :=fun a0=>
   let p0:=fun hu=>k185 hu a0
   k520 p0
  have k524:c 36 = 0 → False :=fun a0=>
   let p0:=fun hu=>k213 hu a0
   k520 p0
  have k525:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k272 hu a0
   k520 p0
  have k526:c 8 = 1 → c 43 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k138 hu a1
   let p1:=nn (fun hu=>k341 a0 hu p0)
   let p2:=fun hu=>k43 p1 hu
   let p3:=fun hu=>k523 hu
   let p4:=fun hu=>k123 hu a1
   let p5:=nn (fun hu=>k307 a0 hu p4)
   let p6:=fun hu=>k465 p5 hu
   let p7:=nn (fun hu=>k62 p3 hu p6)
   let p8:=fun hu=>k115 p7 hu
   let p9:=fun hu=>k342 a1 hu
   let p10:=nn (fun hu=>k77 hu p8 p9)
   let p11:=fun hu=>k289 hu p7
   let p12:=fun hu=>k5 p5 hu
   let p13:=fun hu=>k125 hu p7
   let p14:=fun hu=>k356 hu p12 p13
   let p15:=nn (fun hu=>k427 p11 p14 hu)
   let p16:=fun hu=>k229 hu p15
   let p17:=nn (fun hu=>k520 hu)
   let p18:=fun hu=>k278 hu p10
   let p19:=fun hu=>k246 hu p10
   let p20:=nn (fun hu=>k416 p14 p17 p11 p6 p18 p19 p0 p4 hu)
   let p21:=fun hu=>k154 p20 hu
   let p22:=nn (fun hu=>k10 p18 hu p16)
   let p23:=nn (fun hu=>k330 p22 hu p14)
   let p24:=fun hu=>k184 p23 hu
   let p25:=nn (fun hu=>k45 hu p21 p24)
   let p26:=fun hu=>k251 p25 hu
   let p27:=nn (fun hu=>k454 p10 p16 hu p26)
   let p28:=fun hu=>k285 hu p27
   let p29:=fun hu=>k378 hu p2 p28
   let p30:=fun hu=>k220 hu p1
   let p31:=fun hu=>k261 p22 hu
   let p32:=nn (fun hu=>k53 p26 p31 hu)
   let p33:=fun hu=>k283 hu p32
   k13 p29 p30 p33
  have k527:c 12 = 2 → c 43 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k497 a0 hu)
   let p1:=fun hu=>k526 hu a1
   let p2:=fun hu=>k123 hu a1
   let p3:=fun hu=>k329 hu p1 p2
   let p4:=fun hu=>k146 a0 hu
   let p5:=fun hu=>k324 hu p3 p4
   let p6:=fun hu=>k290 a0 hu
   k326 p0 p5 p3 p2 p6
  have k528:c 44 = 0 → c 43 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k521 hu
   let p1:=fun hu=>k246 hu a0
   let p2:=fun hu=>k203 hu a0
   let p3:=fun hu=>k438 hu
   let p4:=fun hu=>k174 hu a1
   let p5:=nn (fun hu=>k68 hu p3 p4)
   let p6:=fun hu=>k193 hu p5
   let p7:=nn (fun hu=>k441 hu p0 a1 p1 p2 p6)
   let p8:=fun hu=>k526 hu a1
   let p9:=fun hu=>k527 hu a1
   k442 p7 p8 a1 a0 p9
  have k529:c 43 = 2 → False :=fun a0=>
   let p0:=fun hu=>k526 hu a0
   let p1:=fun hu=>k438 hu
   let p2:=fun hu=>k174 hu a0
   let p3:=nn (fun hu=>k68 hu p1 p2)
   let p4:=fun hu=>k161 hu p3
   let p5:=fun hu=>k138 hu a0
   let p6:=fun hu=>k310 hu p4 p0 p5
   let p7:=fun hu=>k528 hu a0
   let p8:=fun hu=>k342 a0 hu
   let p9:=nn (fun hu=>k77 p7 hu p8)
   let p10:=fun hu=>k247 hu p9
   let p11:=fun hu=>k524 hu
   let p12:=fun hu=>k204 hu p9
   let p13:=nn (fun hu=>k65 p11 p12 hu)
   let p14:=fun hu=>k266 p13 hu
   let p15:=nn (fun hu=>k402 hu p6 p10 p14)
   let p16:=fun hu=>k286 hu p15
   let p17:=fun hu=>k439 p0 p16 hu a0
   let p18:=fun hu=>k521 hu
   let p19:=fun hu=>k34 hu p15
   let p20:=fun hu=>k193 hu p3
   k441 p17 p18 a0 p19 p11 p20
  have k530:c 43 = 0 → c 12 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k525 hu
   let p1:=fun hu=>k470 a0 hu
   let p2:=nn (fun hu=>k55 p0 hu p1)
   let p3:=fun hu=>k196 hu a0
   let p4:=fun hu=>k523 hu
   let p5:=fun hu=>k121 hu a0
   let p6:=fun hu=>k428 hu a1 p4 p5
   let p7:=fun hu=>k521 hu
   k466 p2 p3 p6 p7
  have k531:c 12 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k523 hu
   let p1:=fun hu=>k522 hu
   let p2:=fun hu=>k447 hu p0 a0 p1
   let p3:=fun hu=>k530 hu a0
   let p4:=fun hu=>k529 hu
   let p5:=nn (fun hu=>k75 p3 hu p4)
   let p6:=fun hu=>k137 hu p5
   let p7:=fun hu=>k122 hu p5
   let p8:=fun hu=>k469 hu a0 p0
   let p9:=fun hu=>k524 hu
   let p10:=fun hu=>k474 hu
   let p11:=nn (fun hu=>k58 hu p6 p10)
   let p12:=fun hu=>k156 hu p11
   let p13:=fun hu=>k300 hu
   let p14:=nn (fun hu=>k25 hu p7 p2)
   let p15:=fun hu=>k129 hu p14
   let p16:=nn (fun hu=>k17 p15 a1 hu)
   let p17:=fun hu=>k140 p16 hu
   let p18:=nn (fun hu=>k61 p13 hu p17)
   let p19:=fun hu=>k225 hu p18
   let p20:=nn (fun hu=>k42 p12 p19 hu)
   let p21:=fun hu=>k221 hu p20
   let p22:=fun hu=>k500 hu p21 a1 p2 p6 p7 a0
   let p23:=nn (fun hu=>k65 p9 hu p22)
   let p24:=fun hu=>k204 p23 hu
   let p25:=fun hu=>k386 a1 hu
   let p26:=nn (fun hu=>k77 hu p24 p25)
   let p27:=nn (fun hu=>k446 p2 p6 p7 p8 p26 hu a0)
   let p28:=fun hu=>k521 hu
   let p29:=fun hu=>k278 hu p26
   let p30:=fun hu=>k154 hu p27
   let p31:=fun hu=>k246 hu p26
   let p32:=fun hu=>k47 p27 hu
   let p33:=nn (fun hu=>k418 p28 p29 p30 p31 p0 p10 p2 p32 hu)
   let p34:=fun hu=>k29 p33 hu
   let p35:=nn (fun hu=>k444 p27 p34 hu)
   let p36:=fun hu=>k438 hu
   let p37:=fun hu=>k209 hu p11
   let p38:=nn (fun hu=>k6 p37 p30 hu)
   let p39:=fun hu=>k163 p38 hu
   let p40:=nn (fun hu=>k68 hu p36 p39)
   k193 p35 p40
  have k532:c 14 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k520 hu)
   let p1:=fun hu=>k329 hu a1 a0
   let p2:=nn (fun hu=>k531 hu a1)
   let p3:=fun hu=>k146 p2 hu
   let p4:=fun hu=>k324 hu p1 p3
   let p5:=fun hu=>k290 p2 hu
   k326 p0 p4 p1 a0 p5
  have k533:c 8 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k523 hu
   let p1:=nn (fun hu=>k531 hu a0)
   let p2:=fun hu=>k290 p1 hu
   let p3:=nn (fun hu=>k62 p0 hu p2)
   let p4:=fun hu=>k115 p3 hu
   let p5:=fun hu=>k386 a0 hu
   let p6:=nn (fun hu=>k77 hu p4 p5)
   let p7:=fun hu=>k278 hu p6
   let p8:=fun hu=>k229 hu p1
   let p9:=nn (fun hu=>k10 p7 hu p8)
   let p10:=fun hu=>k146 p1 hu
   let p11:=nn (fun hu=>k330 p9 hu p10)
   let p12:=nn (fun hu=>k532 hu a0)
   let p13:=fun hu=>k474 hu
   let p14:=nn (fun hu=>k450 p12 p13 a0 hu)
   let p15:=fun hu=>k136 hu p14
   let p16:=nn (fun hu=>k58 p15 hu p13)
   let p17:=fun hu=>k210 hu p16
   let p18:=fun hu=>k172 hu p14
   let p19:=fun hu=>k438 hu
   let p20:=nn (fun hu=>k68 p18 p19 hu)
   let p21:=fun hu=>k163 hu p20
   let p22:=nn (fun hu=>k6 hu p17 p21)
   let p23:=fun hu=>k153 p22 hu
   let p24:=fun hu=>k293 hu
   let p25:=fun hu=>k524 hu
   let p26:=fun hu=>k472 hu p8 p10 p25
   let p27:=nn (fun hu=>k49 hu p24 p26)
   let p28:=fun hu=>k255 hu p27
   let p29:=fun hu=>k453 hu p28 p21
   let p30:=nn (fun hu=>k45 p23 p29 hu)
   k184 p11 p30
  have k534:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k27 a0 hu
   let p1:=fun hu=>k130 hu a0
   k532 p0 p1
  have k535:c 22 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k533 hu)
   let p1:=fun hu=>k474 hu
   k341 p0 a0 p1
  have k536:c 40 = 1 → False :=fun a0=>
   let p0:=fun hu=>k167 hu a0
   k535 p0
  have k537:c 5 = 1 → False :=fun a0=>
   let p0:=fun hu=>k220 a0 hu
   k535 p0
  have k538:c 2 = 2 → False :=fun a0=>
   let p0:=fun hu=>k82 a0 hu
   let p1:=fun hu=>k5 hu a0
   let p2:=fun hu=>k307 hu p1 p0
   k532 p0 p2
  have k539:c 40 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k295 hu
   let p1:=fun hu=>k536 hu
   k72 p0 p1 a0
  have k540:c 17 = 2 → False :=fun a0=>
   let p0:=fun hu=>k189 a0 hu
   k539 p0
  have k541:c 30 ≠ 0 → c 4 ≠ 2 → c 44 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k537 hu
   let p1:=nn (fun hu=>k454 a2 a1 hu a0)
   let p2:=fun hu=>k35 p1 hu
   let p3:=fun hu=>k311 hu p0 a0 p2
   let p4:=fun hu=>k285 hu p1
   let p5:=fun hu=>k540 hu
   k31 p3 p4 p5
  have k542:c 12 = 2 → False :=fun a0=>
   let p0:=fun hu=>k523 hu
   let p1:=fun hu=>k290 a0 hu
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=fun hu=>k400 hu
   let p5:=nn (fun hu=>k77 hu p3 p4)
   let p6:=fun hu=>k278 hu p5
   let p7:=fun hu=>k229 hu a0
   let p8:=nn (fun hu=>k10 p6 hu p7)
   let p9:=fun hu=>k146 a0 hu
   let p10:=nn (fun hu=>k330 p8 hu p9)
   let p11:=nn (fun hu=>k541 hu p7 p5)
   let p12:=fun hu=>k251 hu p11
   let p13:=fun hu=>k293 hu
   let p14:=fun hu=>k524 hu
   let p15:=fun hu=>k472 hu p7 p9 p14
   let p16:=nn (fun hu=>k49 hu p13 p15)
   let p17:=fun hu=>k255 hu p16
   let p18:=fun hu=>k281 hu p11
   let p19:=nn (fun hu=>k533 hu)
   let p20:=fun hu=>k391 hu p18 p19
   let p21:=fun hu=>k453 hu p17 p20
   let p22:=nn (fun hu=>k45 p12 p21 hu)
   k184 p10 p22
  have k543:c 2 = 1 → False :=fun a0=>
   let p0:=fun hu=>k523 hu
   let p1:=fun hu=>k465 a0 hu
   let p2:=nn (fun hu=>k62 p0 hu p1)
   let p3:=fun hu=>k289 hu p2
   let p4:=fun hu=>k5 a0 hu
   let p5:=fun hu=>k133 a0 hu
   let p6:=fun hu=>k356 hu p4 p5
   let p7:=fun hu=>k542 hu
   k427 p3 p6 p7
  have k544:c 14 = 2 → False :=fun a0=>
   let p0:=fun hu=>k522 hu
   let p1:=fun hu=>k152 a0 hu
   let p2:=nn (fun hu=>k39 p0 hu p1)
   let p3:=fun hu=>k542 hu
   let p4:=fun hu=>k523 hu
   let p5:=fun hu=>k26 hu a0
   k428 p2 p3 p4 p5
  have k545:False :=
   let p0:=fun hu=>k543 hu
   let p1:=fun hu=>k538 hu
   let p2:=nn (fun hu=>k3 hu p0 p1)
   let p3:=fun hu=>k534 hu
   let p4:=fun hu=>k544 hu
   let p5:=nn (fun hu=>k25 hu p3 p4)
   k80 p2 p5
  exact k545
