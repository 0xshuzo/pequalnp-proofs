import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27562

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

end PEqualNP.Outside.L_lib_27562

open PEqualNP.Outside.L_lib_27562 in
theorem PEqualNP.Outside.L_lib_27562 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 25), (0, 28), (0, 37), (0, 39), (1, 3), (1, 13), (1, 15), (1, 29), (2, 21), (2, 32), (3, 8), (3, 14), (3, 40), (4, 16), (4, 18), (4, 22), (5, 17), (5, 23), (5, 34), (5, 43), (6, 23), (6, 24), (6, 34), (6, 45), (7, 10), (7, 24), (7, 35), (7, 45), (8, 9), (8, 19), (8, 39), (9, 16), (9, 40), (10, 28), (10, 37), (10, 46), (11, 20), (11, 30), (11, 31), (11, 42), (12, 21), (12, 36), (12, 43), (12, 44), (13, 21), (13, 23), (13, 43), (14, 15), (14, 28), (14, 39), (15, 23), (15, 45), (16, 17), (16, 19), (16, 20), (16, 24), (16, 31), (16, 34), (16, 35), (16, 38), (16, 41), (17, 18), (18, 36), (18, 43), (19, 26), (20, 46), (21, 29), (21, 32), (21, 42), (22, 25), (22, 36), (22, 41), (25, 26), (25, 33), (26, 39), (26, 41), (27, 29), (27, 31), (27, 38), (27, 42), (28, 45), (29, 40), (30, 37), (30, 44), (30, 46), (33, 36), (33, 37), (33, 44), (35, 46), (38, 40), (42, 44)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 4) (col0 16) (col0 n)
  have h : ∀ e ∈ [(0, 25), (0, 28), (0, 37), (0, 39), (1, 3), (1, 13), (1, 15), (1, 29), (2, 21), (2, 32), (3, 8), (3, 14), (3, 40), (4, 16), (4, 18), (4, 22), (5, 17), (5, 23), (5, 34), (5, 43), (6, 23), (6, 24), (6, 34), (6, 45), (7, 10), (7, 24), (7, 35), (7, 45), (8, 9), (8, 19), (8, 39), (9, 16), (9, 40), (10, 28), (10, 37), (10, 46), (11, 20), (11, 30), (11, 31), (11, 42), (12, 21), (12, 36), (12, 43), (12, 44), (13, 21), (13, 23), (13, 43), (14, 15), (14, 28), (14, 39), (15, 23), (15, 45), (16, 17), (16, 19), (16, 20), (16, 24), (16, 31), (16, 34), (16, 35), (16, 38), (16, 41), (17, 18), (18, 36), (18, 43), (19, 26), (20, 46), (21, 29), (21, 32), (21, 42), (22, 25), (22, 36), (22, 41), (25, 26), (25, 33), (26, 39), (26, 41), (27, 29), (27, 31), (27, 38), (27, 42), (28, 45), (29, 40), (30, 37), (30, 44), (30, 46), (33, 36), (33, 37), (33, 44), (35, 46), (38, 40), (42, 44)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 4) (col0 16) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 4 = 0 := perm_left (col0 4) (col0 16)
  have cv0 : c 16 = 1 := perm_right (col0 4) (col0 16) h_uv
  have ⟨e0, h⟩ := peel h
  have ⟨e1, h⟩ := peel h
  have ⟨e2, h⟩ := peel h
  have ⟨e3, h⟩ := peel h
  have ⟨e4, h⟩ := peel h
  have ⟨e5, h⟩ := peel h
  have ⟨e6, h⟩ := peel h
  have ⟨e7, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨_, h⟩ := peel h
  have ⟨e10, h⟩ := peel h
  have ⟨e11, h⟩ := peel h
  have ⟨e12, h⟩ := peel h
  have ⟨_, h⟩ := peel h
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
  have ⟨_, h⟩ := peel h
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
  have e90 := (peel h).1
  have k0 : c 4 ≠ 0 → False := fun h => h cu0
  have k1 : c 16 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 0 = 0 → c 0 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k5 : c 0 = 1 → c 0 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k6 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k7 : c 1 = 0 → c 1 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k9 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k12 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k13 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k14 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k15 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k16 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k17 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k18 : c 12 = 1 → c 12 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k19 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k20 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k21 : c 13 = 0 → c 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k22 : c 13 = 1 → c 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k23 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k24 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k25 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k26 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k27 : c 15 = 1 → c 15 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k28 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k29 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k30 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k31 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k32 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k33 : c 21 = 0 → c 21 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k34 : c 21 = 1 → c 21 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k35 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k36 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k37 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k38 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k39 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k40 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k41 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k42 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k43 : c 27 = 0 → c 27 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k45 : c 28 = 0 → c 28 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k47 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k48 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k49 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k50 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k51 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k52 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k53 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k54 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k56 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k57 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k58 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k59 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k60 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k61 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k62 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k63 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k64 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k65 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k66 : c 27 = 0 → c 29 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k67 : c 27 = 1 → c 29 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k68 : c 27 = 2 → c 29 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k69 : c 5 = 0 → c 43 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k70 : c 5 = 1 → c 43 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k71 : c 5 = 2 → c 43 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k72 : c 1 = 0 → c 13 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k73 : c 1 = 1 → c 13 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k74 : c 1 = 2 → c 13 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k75 : c 18 = 1 → c 43 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k76 : c 18 = 2 → c 43 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k77 : c 33 = 0 → c 36 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k78 : c 33 = 1 → c 36 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k79 : c 33 = 2 → c 36 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k80 : c 3 = 0 → c 14 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k81 : c 3 = 1 → c 14 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k82 : c 3 = 2 → c 14 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k83 : c 5 = 0 → c 34 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k84 : c 5 = 2 → c 34 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k85 : c 11 = 0 → c 31 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k86 : c 11 = 2 → c 31 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k87 : c 26 = 1 → c 39 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k88 : c 26 = 2 → c 39 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k89 : c 29 = 0 → c 40 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k90 : c 29 = 1 → c 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k91 : c 29 = 2 → c 40 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k92 : c 26 = 0 → c 41 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k93 : c 26 = 2 → c 41 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k94 : c 16 = 1 → c 19 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k95 : c 14 = 0 → c 28 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k96 : c 14 = 1 → c 28 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k97 : c 14 = 2 → c 28 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k98 : c 20 = 0 → c 46 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k99 : c 20 = 2 → c 46 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k100 : c 33 = 0 → c 44 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k101 : c 33 = 1 → c 44 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k102 : c 33 = 2 → c 44 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k103 : c 13 = 0 → c 21 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k104 : c 13 = 1 → c 21 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k105 : c 13 = 2 → c 21 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k106 : c 1 = 0 → c 29 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k107 : c 1 = 1 → c 29 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k108 : c 1 = 2 → c 29 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k109 : c 15 = 0 → c 23 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k110 : c 15 = 1 → c 23 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k111 : c 15 = 2 → c 23 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k112 : c 3 = 0 → c 8 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k113 : c 3 = 1 → c 8 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k114 : c 3 = 2 → c 8 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k115 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k116 : c 12 = 1 → c 36 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k117 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k118 : c 18 = 1 → c 36 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k119 : c 18 = 2 → c 36 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k120 : c 25 = 0 → c 26 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k121 : c 25 = 1 → c 26 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k122 : c 25 = 2 → c 26 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k123 : c 7 = 0 → c 10 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k124 : c 7 = 1 → c 10 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k125 : c 7 = 2 → c 10 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k126 : c 6 = 0 → c 23 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k127 : c 6 = 1 → c 23 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k128 : c 6 = 2 → c 23 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k129 : c 16 = 1 → c 17 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k130 : c 0 = 0 → c 28 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k131 : c 0 = 1 → c 28 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k132 : c 0 = 2 → c 28 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k133 : c 6 = 0 → c 45 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k134 : c 6 = 1 → c 45 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k135 : c 6 = 2 → c 45 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k136 : c 13 = 0 → c 43 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k137 : c 13 = 1 → c 43 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k138 : c 13 = 2 → c 43 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k139 : c 16 = 1 → c 24 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k140 : c 16 = 1 → c 35 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k141 : c 30 = 0 → c 37 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k142 : c 30 = 1 → c 37 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k143 : c 30 = 2 → c 37 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k144 : c 6 = 0 → c 34 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k145 : c 6 = 2 → c 34 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k146 : c 27 = 0 → c 38 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k147 : c 27 = 2 → c 38 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k148 : c 10 = 0 → c 46 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k149 : c 10 = 1 → c 46 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k150 : c 10 = 2 → c 46 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k151 : c 1 = 0 → c 15 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k152 : c 1 = 1 → c 15 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k153 : c 1 = 2 → c 15 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k154 : c 3 = 0 → c 40 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k155 : c 3 = 1 → c 40 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k156 : c 3 = 2 → c 40 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k157 : c 7 = 0 → c 35 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k158 : c 7 = 2 → c 35 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k159 : c 33 = 0 → c 37 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k160 : c 33 = 1 → c 37 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k161 : c 33 = 2 → c 37 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k162 : c 14 = 0 → c 39 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k163 : c 14 = 1 → c 39 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k164 : c 14 = 2 → c 39 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k165 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k166 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k167 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k168 : c 25 = 0 → c 33 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k169 : c 25 = 1 → c 33 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k170 : c 25 = 2 → c 33 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k171 : c 11 = 0 → c 20 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k172 : c 11 = 2 → c 20 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k173 : c 22 = 2 → c 41 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k174 : c 10 = 0 → c 37 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k175 : c 10 = 1 → c 37 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k176 : c 10 = 2 → c 37 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k177 : c 38 = 0 → c 40 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k178 : c 38 = 2 → c 40 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k179 : c 12 = 0 → c 43 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k180 : c 12 = 1 → c 43 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k181 : c 12 = 2 → c 43 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k182 : c 5 = 1 → c 23 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k183 : c 5 = 2 → c 23 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k184 : c 28 = 0 → c 45 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k185 : c 28 = 1 → c 45 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k186 : c 28 = 2 → c 45 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k187 : c 9 = 0 → c 40 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k188 : c 9 = 2 → c 40 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k189 : c 27 = 0 → c 42 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k190 : c 27 = 1 → c 42 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k191 : c 27 = 2 → c 42 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k192 : c 30 = 0 → c 44 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k193 : c 30 = 1 → c 44 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k194 : c 30 = 2 → c 44 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k195 : c 19 = 0 → c 26 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k196 : c 19 = 2 → c 26 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k197 : c 16 = 1 → c 38 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k198 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k199 : c 0 = 0 → c 39 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k200 : c 0 = 1 → c 39 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k201 : c 0 = 2 → c 39 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k202 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k203 : c 12 = 1 → c 21 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k204 : c 12 = 2 → c 21 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k205 : c 13 = 0 → c 23 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k206 : c 13 = 1 → c 23 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k207 : c 13 = 2 → c 23 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k208 : c 1 = 0 → c 3 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k209 : c 1 = 1 → c 3 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k210 : c 1 = 2 → c 3 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k211 : c 0 = 0 → c 25 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k212 : c 0 = 1 → c 25 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k213 : c 0 = 2 → c 25 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k214 : c 4 = 0 → c 18 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k215 : c 11 = 0 → c 30 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k216 : c 11 = 1 → c 30 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k217 : c 11 = 2 → c 30 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k218 : c 8 = 0 → c 19 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k219 : c 8 = 2 → c 19 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k220 : c 0 = 0 → c 37 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k221 : c 0 = 1 → c 37 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k222 : c 0 = 2 → c 37 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k223 : c 12 = 0 → c 44 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k224 : c 12 = 1 → c 44 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k225 : c 12 = 2 → c 44 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k226 : c 42 = 0 → c 44 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k227 : c 42 = 1 → c 44 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k228 : c 42 = 2 → c 44 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k229 : c 8 = 0 → c 9 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k230 : c 8 = 2 → c 9 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k231 : c 9 = 1 → c 16 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k232 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k233 : c 16 = 1 → c 34 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k234 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k235 : c 21 = 1 → c 29 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k236 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k237 : c 16 = 1 → c 31 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k238 : c 14 = 0 → c 15 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k239 : c 14 = 1 → c 15 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k240 : c 14 = 2 → c 15 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k241 : c 15 = 0 → c 45 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k242 : c 15 = 1 → c 45 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k243 : c 15 = 2 → c 45 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k244 : c 11 = 0 → c 42 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k245 : c 11 = 1 → c 42 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k246 : c 11 = 2 → c 42 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k247 : c 7 = 0 → c 24 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k248 : c 7 = 2 → c 24 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k249 : c 22 = 1 → c 25 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k250 : c 22 = 2 → c 25 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k251 : c 7 = 0 → c 45 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k252 : c 7 = 1 → c 45 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k253 : c 7 = 2 → c 45 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k254 : c 16 = 1 → c 20 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k255 : c 27 = 0 → c 31 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k256 : c 27 = 2 → c 31 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k257 : c 10 = 0 → c 28 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k258 : c 10 = 1 → c 28 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k259 : c 10 = 2 → c 28 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k260 : c 6 = 0 → c 24 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k261 : c 6 = 2 → c 24 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k262 : c 22 = 1 → c 36 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k263 : c 22 = 2 → c 36 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k264 : c 16 = 1 → c 41 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k265 : c 30 = 0 → c 46 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k266 : c 30 = 1 → c 46 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k267 : c 30 = 2 → c 46 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k268 : c 35 = 0 → c 46 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k269 : c 35 = 2 → c 46 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k270 : c 5 = 0 → c 17 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k271 : c 21 = 0 → c 42 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k272 : c 21 = 1 → c 42 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k273 : c 21 = 2 → c 42 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k274:c 19 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k94 p0 a0
  have k275:c 17 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k129 p0 a0
  have k276:c 24 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k139 p0 a0
  have k277:c 35 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k140 p0 a0
  have k278:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k197 p0 a0
  have k279:c 18 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k214 p0 a0
  have k280:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k231 a0 p0
  have k281:c 22 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k232 p0 a0
  have k282:c 34 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k233 p0 a0
  have k283:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k237 p0 a0
  have k284:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k254 p0 a0
  have k285:c 41 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k264 p0 a0
  have k286:c 39 = 2 → c 40 = 2 → c 14 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k164 hu a0
   let p1:=nn (fun hu=>k23 hu a2 p0)
   let p2:=fun hu=>k80 hu p1
   let p3:=fun hu=>k156 hu a1
   let p4:=nn (fun hu=>k8 p2 hu p3)
   let p5:=fun hu=>k280 hu
   let p6:=fun hu=>k188 hu a1
   let p7:=nn (fun hu=>k13 hu p5 p6)
   let p8:=fun hu=>k229 hu p7
   let p9:=fun hu=>k167 hu a0
   let p10:=nn (fun hu=>k12 p8 hu p9)
   k113 p4 p10
  have k287:c 14 = 0 → c 39 ≠ 2 → c 8 ≠ 0 → c 3 ≠ 2 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=nn (fun hu=>k57 p0 hu a1)
   let p2:=fun hu=>k87 hu p1
   let p3:=nn (fun hu=>k41 hu p2 a4)
   let p4:=fun hu=>k195 hu p3
   let p5:=fun hu=>k274 hu
   let p6:=fun hu=>k80 hu a0
   let p7:=nn (fun hu=>k8 p6 hu a3)
   let p8:=fun hu=>k113 p7 hu
   let p9:=nn (fun hu=>k12 a2 p8 hu)
   let p10:=fun hu=>k219 p9 hu
   k30 p4 p5 p10
  have k288:c 0 = 2 → c 25 ≠ 1 → c 33 ≠ 2 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=nn (fun hu=>k39 hu a1 p0)
   let p2:=fun hu=>k168 p1 hu
   let p3:=fun hu=>k222 a0 hu
   let p4:=nn (fun hu=>k55 a3 hu p3)
   let p5:=fun hu=>k160 hu p4
   k50 p2 p5 a2
  have k289:c 40 = 2 → c 39 ≠ 0 → c 26 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k286 hu a0 a3
   let p1:=nn (fun hu=>k57 a1 hu p0)
   let p2:=fun hu=>k87 hu p1
   let p3:=nn (fun hu=>k41 hu p2 a2)
   let p4:=fun hu=>k195 hu p3
   let p5:=fun hu=>k274 hu
   let p6:=fun hu=>k280 hu
   let p7:=fun hu=>k188 hu a0
   let p8:=nn (fun hu=>k13 hu p6 p7)
   let p9:=fun hu=>k229 hu p8
   let p10:=fun hu=>k166 hu p1
   let p11:=nn (fun hu=>k12 p9 p10 hu)
   let p12:=fun hu=>k219 p11 hu
   k30 p4 p5 p12
  have k290:c 3 = 2 → c 1 ≠ 0 → c 14 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k82 a0 hu
   let p1:=nn (fun hu=>k23 hu a2 p0)
   let p2:=fun hu=>k238 p1 hu
   let p3:=fun hu=>k210 hu a0
   let p4:=nn (fun hu=>k6 a1 hu p3)
   let p5:=fun hu=>k152 p4 hu
   k26 p2 p5 a3
  have k291:c 41 = 2 → c 27 = 2 → c 33 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k173 hu a0
   let p2:=nn (fun hu=>k35 p0 hu p1)
   let p3:=fun hu=>k249 p2 hu
   let p4:=fun hu=>k288 hu p3 a2 a5
   let p5:=nn (fun hu=>k2 hu a3 p4)
   let p6:=fun hu=>k199 p5 hu
   let p7:=fun hu=>k278 hu
   let p8:=fun hu=>k147 a1 hu
   let p9:=nn (fun hu=>k56 hu p7 p8)
   let p10:=fun hu=>k177 p9 hu
   let p11:=fun hu=>k93 hu a0
   let p12:=fun hu=>k289 hu p6 p11 a4
   let p13:=nn (fun hu=>k58 p10 hu p12)
   let p14:=fun hu=>k155 hu p13
   let p15:=fun hu=>k90 hu p13
   let p16:=fun hu=>k68 a1 hu
   let p17:=nn (fun hu=>k46 hu p15 p16)
   let p18:=fun hu=>k106 hu p17
   let p19:=fun hu=>k290 hu p18 a4 a6
   let p20:=nn (fun hu=>k8 hu p14 p19)
   let p21:=fun hu=>k80 p20 hu
   let p22:=nn (fun hu=>k23 p21 a4 hu)
   let p23:=fun hu=>k164 p22 hu
   let p24:=nn (fun hu=>k57 p6 hu p23)
   let p25:=fun hu=>k87 hu p24
   let p26:=nn (fun hu=>k41 hu p25 p11)
   let p27:=fun hu=>k195 hu p26
   let p28:=fun hu=>k274 hu
   let p29:=fun hu=>k112 p20 hu
   let p30:=fun hu=>k166 hu p24
   let p31:=nn (fun hu=>k12 p29 p30 hu)
   let p32:=fun hu=>k219 p31 hu
   k30 p27 p28 p32
  have k292:c 25 = 1 → c 36 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=nn (fun hu=>k50 hu p0 a2)
   let p2:=fun hu=>k77 p1 hu
   let p3:=fun hu=>k281 hu
   let p4:=fun hu=>k249 hu a0
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k263 p5 hu
   k53 p2 a1 p6
  have k293:c 27 = 2 → c 25 ≠ 1 → c 33 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k147 a0 hu
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k177 p2 hu
   let p4:=fun hu=>k288 hu a1 a2 a5
   let p5:=nn (fun hu=>k2 hu a3 p4)
   let p6:=fun hu=>k199 p5 hu
   let p7:=fun hu=>k211 p5 hu
   let p8:=nn (fun hu=>k39 p7 a1 hu)
   let p9:=fun hu=>k122 p8 hu
   let p10:=fun hu=>k289 hu p6 p9 a4
   let p11:=nn (fun hu=>k58 p3 hu p10)
   let p12:=fun hu=>k155 hu p11
   let p13:=fun hu=>k90 hu p11
   let p14:=fun hu=>k68 a0 hu
   let p15:=nn (fun hu=>k46 hu p13 p14)
   let p16:=fun hu=>k106 hu p15
   let p17:=fun hu=>k290 hu p16 a4 a6
   let p18:=nn (fun hu=>k8 hu p12 p17)
   let p19:=fun hu=>k285 hu
   let p20:=fun hu=>k291 hu a0 a2 a3 a4 a5 a6
   let p21:=nn (fun hu=>k60 hu p19 p20)
   let p22:=fun hu=>k92 hu p21
   let p23:=nn (fun hu=>k41 p22 hu p9)
   let p24:=fun hu=>k87 p23 hu
   let p25:=nn (fun hu=>k57 p6 p24 hu)
   let p26:=fun hu=>k164 hu p25
   let p27:=nn (fun hu=>k23 hu a4 p26)
   k80 p18 p27
  have k294:c 27 = 0 → c 42 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k189 a0 hu
   let p1:=nn (fun hu=>k61 p0 hu a1)
   let p2:=fun hu=>k245 hu p1
   let p3:=fun hu=>k255 a0 hu
   let p4:=fun hu=>k283 hu
   let p5:=nn (fun hu=>k49 p3 p4 hu)
   let p6:=fun hu=>k86 hu p5
   k15 a2 p2 p6
  have k295:c 29 = 2 → c 1 ≠ 1 → c 21 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 hu a0
   let p1:=nn (fun hu=>k6 hu a1 p0)
   let p2:=fun hu=>k72 p1 hu
   let p3:=fun hu=>k236 hu a0
   let p4:=nn (fun hu=>k32 a2 hu p3)
   let p5:=fun hu=>k104 hu p4
   k19 p2 p5 a3
  have k296:c 14 = 0 → c 21 ≠ 0 → c 29 ≠ 1 → c 40 ≠ 2 → c 13 ≠ 2 → c 14 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k80 hu a0
   let p1:=fun hu=>k238 a0 hu
   let p2:=nn (fun hu=>k26 p1 hu a6)
   let p3:=fun hu=>k152 hu p2
   let p4:=fun hu=>k295 hu p3 a1 a4
   let p5:=nn (fun hu=>k46 hu a2 p4)
   let p6:=fun hu=>k106 hu p5
   let p7:=fun hu=>k290 hu p6 a5 a6
   let p8:=nn (fun hu=>k8 p0 hu p7)
   let p9:=fun hu=>k89 p5 hu
   let p10:=nn (fun hu=>k58 p9 hu a3)
   k155 p8 p10
  have k297:c 43 = 2 → c 27 ≠ 0 → c 42 ≠ 2 → c 33 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k76 hu a0
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k118 p2 hu
   let p4:=fun hu=>k292 hu p3 a3
   let p5:=fun hu=>k293 hu p4 a3 a4 a5 a6 a7
   let p6:=nn (fun hu=>k42 a1 hu p5)
   let p7:=fun hu=>k67 p6 hu
   let p8:=fun hu=>k288 hu p4 a3 a6
   let p9:=nn (fun hu=>k2 hu a4 p8)
   let p10:=fun hu=>k199 p9 hu
   let p11:=fun hu=>k190 p6 hu
   let p12:=nn (fun hu=>k61 hu p11 a2)
   let p13:=fun hu=>k271 hu p12
   let p14:=fun hu=>k211 p9 hu
   let p15:=nn (fun hu=>k39 p14 p4 hu)
   let p16:=fun hu=>k122 p15 hu
   let p17:=fun hu=>k289 hu p10 p16 a5
   let p18:=fun hu=>k138 hu a0
   let p19:=fun hu=>k296 hu p13 p7 p17 p18 a5 a7
   let p20:=nn (fun hu=>k23 p19 a5 hu)
   let p21:=fun hu=>k164 p20 hu
   let p22:=nn (fun hu=>k57 p10 hu p21)
   let p23:=fun hu=>k166 hu p22
   let p24:=fun hu=>k87 hu p22
   let p25:=nn (fun hu=>k41 hu p24 p16)
   let p26:=fun hu=>k195 hu p25
   let p27:=fun hu=>k274 hu
   let p28:=nn (fun hu=>k30 p26 p27 hu)
   let p29:=fun hu=>k219 hu p28
   let p30:=nn (fun hu=>k12 hu p23 p29)
   let p31:=fun hu=>k112 hu p30
   let p32:=fun hu=>k82 hu p20
   let p33:=nn (fun hu=>k8 p31 hu p32)
   let p34:=fun hu=>k209 hu p33
   let p35:=fun hu=>k295 hu p34 p13 p18
   let p36:=nn (fun hu=>k46 hu p7 p35)
   let p37:=fun hu=>k155 p33 hu
   let p38:=nn (fun hu=>k58 hu p37 p17)
   k89 p36 p38
  have k298:c 29 = 1 → c 21 ≠ 0 → c 43 ≠ 2 → c 27 ≠ 0 → c 12 ≠ 2 → c 33 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 15 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k275 hu
   let p2:=fun hu=>k279 hu
   let p3:=fun hu=>k67 hu a0
   let p4:=nn (fun hu=>k42 a3 p3 hu)
   let p5:=nn (fun hu=>k293 p4 hu a5 a6 a7 a8 a9)
   let p6:=nn (fun hu=>k292 p5 hu a5)
   let p7:=fun hu=>k118 hu p6
   let p8:=nn (fun hu=>k29 p2 p7 hu)
   let p9:=fun hu=>k198 hu p8
   let p10:=nn (fun hu=>k28 hu p1 p9)
   let p11:=fun hu=>k270 hu p10
   let p12:=fun hu=>k116 hu p6
   let p13:=nn (fun hu=>k16 hu p12 a4)
   let p14:=fun hu=>k179 p13 hu
   let p15:=nn (fun hu=>k62 p14 hu a2)
   let p16:=fun hu=>k70 hu p15
   let p17:=nn (fun hu=>k9 p11 p16 hu)
   let p18:=fun hu=>k84 p17 hu
   let p19:=nn (fun hu=>k51 hu p0 p18)
   let p20:=fun hu=>k144 hu p19
   let p21:=fun hu=>k137 hu p15
   let p22:=fun hu=>k235 hu a0
   let p23:=nn (fun hu=>k32 a1 p22 hu)
   let p24:=fun hu=>k105 hu p23
   let p25:=nn (fun hu=>k19 hu p21 p24)
   let p26:=fun hu=>k205 p25 hu
   let p27:=fun hu=>k183 p17 hu
   let p28:=nn (fun hu=>k36 p26 hu p27)
   let p29:=fun hu=>k127 hu p28
   k10 p20 p29 a10
  have k299:c 3 = 1 → c 8 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k155 a0 hu
   let p1:=nn (fun hu=>k58 hu p0 a2)
   let p2:=fun hu=>k187 hu p1
   let p3:=fun hu=>k280 hu
   let p4:=fun hu=>k113 a0 hu
   let p5:=nn (fun hu=>k12 a1 p4 hu)
   let p6:=fun hu=>k230 p5 hu
   k13 p2 p3 p6
  have k300:c 29 = 2 → c 21 ≠ 0 → c 43 ≠ 2 → c 12 ≠ 2 → c 33 ≠ 2 → c 14 ≠ 1 → c 15 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k275 hu
   let p2:=fun hu=>k279 hu
   let p3:=fun hu=>k236 hu a0
   let p4:=nn (fun hu=>k32 a1 hu p3)
   let p5:=fun hu=>k203 hu p4
   let p6:=nn (fun hu=>k16 hu p5 a3)
   let p7:=fun hu=>k179 p6 hu
   let p8:=nn (fun hu=>k62 p7 hu a2)
   let p9:=fun hu=>k75 hu p8
   let p10:=nn (fun hu=>k29 p2 p9 hu)
   let p11:=fun hu=>k198 hu p10
   let p12:=nn (fun hu=>k28 hu p1 p11)
   let p13:=fun hu=>k270 hu p12
   let p14:=fun hu=>k70 hu p8
   let p15:=nn (fun hu=>k9 p13 p14 hu)
   let p16:=fun hu=>k84 p15 hu
   let p17:=nn (fun hu=>k51 hu p0 p16)
   let p18:=fun hu=>k144 hu p17
   let p19:=nn (fun hu=>k10 p18 hu a7)
   let p20:=fun hu=>k127 p19 hu
   let p21:=fun hu=>k183 p15 hu
   let p22:=nn (fun hu=>k36 hu p20 p21)
   let p23:=fun hu=>k109 hu p22
   let p24:=nn (fun hu=>k26 p23 hu a6)
   let p25:=fun hu=>k152 hu p24
   let p26:=fun hu=>k108 hu a0
   let p27:=nn (fun hu=>k6 hu p25 p26)
   let p28:=fun hu=>k208 p27 hu
   let p29:=fun hu=>k274 hu
   let p30:=fun hu=>k285 hu
   let p31:=fun hu=>k281 hu
   let p32:=fun hu=>k115 p6 hu
   let p33:=fun hu=>k119 p10 hu
   let p34:=nn (fun hu=>k53 p32 hu p33)
   let p35:=fun hu=>k262 hu p34
   let p36:=nn (fun hu=>k35 p31 p35 hu)
   let p37:=fun hu=>k173 p36 hu
   let p38:=nn (fun hu=>k60 hu p30 p37)
   let p39:=fun hu=>k92 hu p38
   let p40:=fun hu=>k78 hu p34
   let p41:=nn (fun hu=>k50 hu p40 a4)
   let p42:=fun hu=>k168 hu p41
   let p43:=fun hu=>k250 p36 hu
   let p44:=nn (fun hu=>k39 p42 hu p43)
   let p45:=fun hu=>k121 p44 hu
   let p46:=nn (fun hu=>k41 p39 p45 hu)
   let p47:=fun hu=>k196 hu p46
   let p48:=nn (fun hu=>k30 hu p29 p47)
   let p49:=fun hu=>k218 hu p48
   let p50:=fun hu=>k91 a0 hu
   let p51:=fun hu=>k299 hu p49 p50
   let p52:=nn (fun hu=>k8 p28 p51 hu)
   let p53:=fun hu=>k82 p52 hu
   let p54:=nn (fun hu=>k23 hu a5 p53)
   let p55:=fun hu=>k162 p54 hu
   let p56:=fun hu=>k114 p52 hu
   let p57:=nn (fun hu=>k12 p49 hu p56)
   let p58:=fun hu=>k166 p57 hu
   let p59:=fun hu=>k88 p46 hu
   k57 p55 p58 p59
  have k301:c 36 = 1 → c 1 ≠ 0 → c 43 ≠ 2 → c 12 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k275 hu
   let p2:=fun hu=>k279 hu
   let p3:=fun hu=>k118 hu a0
   let p4:=nn (fun hu=>k29 p2 p3 hu)
   let p5:=fun hu=>k198 hu p4
   let p6:=nn (fun hu=>k28 hu p1 p5)
   let p7:=fun hu=>k270 hu p6
   let p8:=fun hu=>k116 hu a0
   let p9:=nn (fun hu=>k16 hu p8 a3)
   let p10:=fun hu=>k179 p9 hu
   let p11:=nn (fun hu=>k62 p10 hu a2)
   let p12:=fun hu=>k70 hu p11
   let p13:=nn (fun hu=>k9 p7 p12 hu)
   let p14:=fun hu=>k84 p13 hu
   let p15:=nn (fun hu=>k51 hu p0 p14)
   let p16:=fun hu=>k144 hu p15
   let p17:=fun hu=>k135 hu a4
   let p18:=nn (fun hu=>k10 p16 hu p17)
   let p19:=fun hu=>k127 p18 hu
   let p20:=fun hu=>k183 p13 hu
   let p21:=nn (fun hu=>k36 hu p19 p20)
   let p22:=fun hu=>k109 hu p21
   let p23:=fun hu=>k243 hu a4
   let p24:=nn (fun hu=>k26 p22 hu p23)
   let p25:=fun hu=>k152 hu p24
   let p26:=fun hu=>k205 hu p21
   let p27:=fun hu=>k137 hu p11
   let p28:=nn (fun hu=>k19 p26 p27 hu)
   let p29:=fun hu=>k74 hu p28
   k6 a1 p25 p29
  have k302:c 3 = 0 → c 26 ≠ 2 → c 39 ≠ 0 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k80 a0 hu
   let p1:=nn (fun hu=>k23 p0 a3 hu)
   let p2:=fun hu=>k164 p1 hu
   let p3:=nn (fun hu=>k57 a2 hu p2)
   let p4:=fun hu=>k87 hu p3
   let p5:=nn (fun hu=>k41 hu p4 a1)
   let p6:=fun hu=>k195 hu p5
   let p7:=fun hu=>k274 hu
   let p8:=fun hu=>k112 a0 hu
   let p9:=fun hu=>k166 hu p3
   let p10:=nn (fun hu=>k12 p8 p9 hu)
   let p11:=fun hu=>k219 p10 hu
   k30 p6 p7 p11
  have k303:c 29 = 0 → c 43 ≠ 2 → c 12 ≠ 2 → c 33 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k106 hu a0
   let p1:=fun hu=>k301 hu p0 a1 a2 a7
   let p2:=fun hu=>k292 hu p1 a3
   let p3:=fun hu=>k288 hu p2 a3 a6
   let p4:=nn (fun hu=>k2 hu a4 p3)
   let p5:=fun hu=>k211 p4 hu
   let p6:=nn (fun hu=>k39 p5 p2 hu)
   let p7:=fun hu=>k122 p6 hu
   let p8:=fun hu=>k199 p4 hu
   let p9:=fun hu=>k302 hu p7 p8 a5
   let p10:=fun hu=>k243 hu a7
   let p11:=fun hu=>k290 hu p0 a5 p10
   let p12:=nn (fun hu=>k8 p9 hu p11)
   let p13:=fun hu=>k89 a0 hu
   let p14:=fun hu=>k289 hu p8 p7 a5
   let p15:=nn (fun hu=>k58 p13 hu p14)
   k155 p12 p15
  have k304:c 27 = 1 → c 29 ≠ 0 → c 43 ≠ 2 → c 42 ≠ 2 → c 12 ≠ 2 → c 33 ≠ 2 → c 14 ≠ 1 → c 15 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k67 a0 hu
   let p1:=nn (fun hu=>k46 a1 p0 hu)
   let p2:=fun hu=>k190 a0 hu
   let p3:=nn (fun hu=>k61 hu p2 a3)
   let p4:=fun hu=>k271 hu p3
   k300 p1 p4 a2 a4 a5 a6 a7 a8
  have k305:c 44 = 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 45 = 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k228 hu a0
   let p1:=fun hu=>k294 hu p0 a5
   let p2:=fun hu=>k102 hu a0
   let p3:=fun hu=>k243 hu a4
   let p4:=fun hu=>k297 hu p1 p0 p2 a1 a2 a3 p3
   let p5:=fun hu=>k225 hu a0
   let p6:=fun hu=>k303 hu p4 p5 p2 a1 a2 a3 a4
   let p7:=fun hu=>k135 hu a4
   let p8:=fun hu=>k304 hu p6 p4 p0 p5 p2 a2 p3 p7
   let p9:=nn (fun hu=>k42 p1 p8 hu)
   let p10:=fun hu=>k68 p9 hu
   let p11:=nn (fun hu=>k46 p6 hu p10)
   let p12:=nn (fun hu=>k298 p11 hu p4 p1 p5 p2 a1 a2 a3 p3 p7)
   let p13:=fun hu=>k202 hu p12
   let p14:=nn (fun hu=>k293 p9 hu p2 a1 a2 a3 p3)
   let p15:=nn (fun hu=>k292 p14 hu p2)
   let p16:=fun hu=>k116 hu p15
   k16 p13 p16 p5
  have k306:c 12 ≠ 2 → c 33 ≠ 2 → c 42 ≠ 2 → c 27 ≠ 0 → c 43 ≠ 2 → c 29 ≠ 0 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 15 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k304 hu a5 a4 a2 a0 a1 a7 a9 a10
   let p1:=nn (fun hu=>k42 a3 p0 hu)
   let p2:=fun hu=>k68 p1 hu
   let p3:=nn (fun hu=>k46 a5 hu p2)
   let p4:=nn (fun hu=>k298 p3 hu a4 a3 a0 a1 a6 a7 a8 a9 a10)
   let p5:=fun hu=>k202 hu p4
   let p6:=nn (fun hu=>k293 p1 hu a1 a6 a7 a8 a9)
   let p7:=nn (fun hu=>k292 p6 hu a1)
   let p8:=fun hu=>k116 hu p7
   k16 p5 p8 a0
  have k307:c 29 = 1 → c 21 ≠ 2 → c 33 ≠ 2 → c 42 ≠ 2 → c 27 ≠ 0 → c 44 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k67 hu a0
   let p1:=nn (fun hu=>k42 a4 p0 hu)
   let p2:=nn (fun hu=>k293 p1 hu a2 a6 a7 a8 a9)
   let p3:=fun hu=>k169 p2 hu
   let p4:=nn (fun hu=>k50 hu p3 a2)
   let p5:=fun hu=>k235 hu a0
   let p6:=nn (fun hu=>k32 hu p5 a1)
   let p7:=fun hu=>k271 p6 hu
   let p8:=nn (fun hu=>k61 p7 hu a3)
   let p9:=fun hu=>k227 p8 hu
   let p10:=nn (fun hu=>k63 hu p9 a5)
   k100 p4 p10
  have k308:c 5 = 2 → c 23 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k282 hu
   let p1:=fun hu=>k84 a0 hu
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k144 hu p2
   let p4:=fun hu=>k183 a0 hu
   let p5:=nn (fun hu=>k36 a1 hu p4)
   let p6:=fun hu=>k127 hu p5
   k10 p3 p6 a2
  have k309:c 23 ≠ 0 → c 5 ≠ 0 → c 13 ≠ 1 → c 43 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k308 hu a0 a4
   let p1:=nn (fun hu=>k9 a1 hu p0)
   let p2:=fun hu=>k70 p1 hu
   let p3:=nn (fun hu=>k62 hu p2 a3)
   let p4:=fun hu=>k136 hu p3
   let p5:=fun hu=>k182 p1 hu
   let p6:=nn (fun hu=>k36 a0 p5 hu)
   let p7:=fun hu=>k207 hu p6
   k19 p4 a2 p7
  have k310:c 33 ≠ 2 → c 42 ≠ 2 → c 27 ≠ 0 → c 43 ≠ 2 → c 29 ≠ 0 → c 44 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 15 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k275 hu
   let p1:=fun hu=>k279 hu
   let p2:=nn (fun hu=>k306 hu a0 a1 a2 a3 a4 a6 a7 a8 a9 a10)
   let p3:=fun hu=>k204 p2 hu
   let p4:=fun hu=>k307 hu p3 a0 a1 a2 a5 a6 a7 a8 a9
   let p5:=nn (fun hu=>k46 a4 p4 hu)
   let p6:=fun hu=>k68 hu p5
   let p7:=nn (fun hu=>k42 a2 hu p6)
   let p8:=fun hu=>k190 p7 hu
   let p9:=nn (fun hu=>k61 hu p8 a1)
   let p10:=fun hu=>k226 p9 hu
   let p11:=nn (fun hu=>k63 p10 hu a5)
   let p12:=fun hu=>k101 hu p11
   let p13:=nn (fun hu=>k50 hu p12 a0)
   let p14:=fun hu=>k77 p13 hu
   let p15:=fun hu=>k117 p2 hu
   let p16:=nn (fun hu=>k53 p14 hu p15)
   let p17:=fun hu=>k118 hu p16
   let p18:=nn (fun hu=>k29 p1 p17 hu)
   let p19:=fun hu=>k198 hu p18
   let p20:=nn (fun hu=>k28 hu p0 p19)
   let p21:=fun hu=>k270 hu p20
   let p22:=fun hu=>k271 hu p9
   let p23:=nn (fun hu=>k32 p22 hu p3)
   let p24:=fun hu=>k104 hu p23
   let p25:=nn (fun hu=>k309 hu p21 p24 a3 a10)
   let p26:=fun hu=>k109 hu p25
   let p27:=nn (fun hu=>k26 p26 hu a9)
   let p28:=fun hu=>k152 hu p27
   let p29:=fun hu=>k108 hu p5
   let p30:=nn (fun hu=>k6 hu p28 p29)
   let p31:=fun hu=>k208 p30 hu
   let p32:=fun hu=>k274 hu
   let p33:=fun hu=>k285 hu
   let p34:=fun hu=>k281 hu
   let p35:=fun hu=>k262 hu p16
   let p36:=nn (fun hu=>k35 p34 p35 hu)
   let p37:=fun hu=>k173 p36 hu
   let p38:=nn (fun hu=>k60 hu p33 p37)
   let p39:=fun hu=>k92 hu p38
   let p40:=fun hu=>k168 hu p13
   let p41:=fun hu=>k250 p36 hu
   let p42:=nn (fun hu=>k39 p40 hu p41)
   let p43:=fun hu=>k121 p42 hu
   let p44:=nn (fun hu=>k41 p39 p43 hu)
   let p45:=fun hu=>k196 hu p44
   let p46:=nn (fun hu=>k30 hu p32 p45)
   let p47:=fun hu=>k218 hu p46
   let p48:=fun hu=>k91 p5 hu
   let p49:=fun hu=>k299 hu p47 p48
   let p50:=nn (fun hu=>k8 p31 p49 hu)
   let p51:=fun hu=>k82 p50 hu
   let p52:=nn (fun hu=>k23 hu a7 p51)
   let p53:=fun hu=>k162 p52 hu
   let p54:=fun hu=>k114 p50 hu
   let p55:=nn (fun hu=>k12 p47 hu p54)
   let p56:=fun hu=>k166 p55 hu
   let p57:=fun hu=>k88 p44 hu
   k57 p53 p56 p57
  have k311:c 26 = 2 → c 3 ≠ 0 → c 40 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k274 hu
   let p1:=fun hu=>k196 hu a0
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k218 hu p2
   let p4:=fun hu=>k299 hu p3 a2
   let p5:=nn (fun hu=>k8 a1 p4 hu)
   let p6:=fun hu=>k82 p5 hu
   let p7:=nn (fun hu=>k23 hu a3 p6)
   let p8:=fun hu=>k162 p7 hu
   let p9:=fun hu=>k114 p5 hu
   let p10:=nn (fun hu=>k12 p3 hu p9)
   let p11:=fun hu=>k166 p10 hu
   let p12:=fun hu=>k88 a0 hu
   k57 p8 p11 p12
  have k312:c 25 = 1 → c 26 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=nn (fun hu=>k41 hu p0 a1)
   let p2:=fun hu=>k92 p1 hu
   let p3:=fun hu=>k285 hu
   let p4:=fun hu=>k281 hu
   let p5:=fun hu=>k249 hu a0
   let p6:=nn (fun hu=>k35 p4 p5 hu)
   let p7:=fun hu=>k173 p6 hu
   k60 p2 p3 p7
  have k313:c 21 = 1 → c 1 ≠ 1 → c 13 ≠ 0 → c 25 ≠ 2 → c 29 ≠ 0 → c 28 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k104 hu a0
   let p1:=nn (fun hu=>k19 a2 p0 hu)
   let p2:=fun hu=>k74 hu p1
   let p3:=nn (fun hu=>k6 hu a1 p2)
   let p4:=fun hu=>k208 p3 hu
   let p5:=fun hu=>k235 a0 hu
   let p6:=nn (fun hu=>k46 a4 p5 hu)
   let p7:=fun hu=>k91 p6 hu
   let p8:=fun hu=>k96 hu a5
   let p9:=fun hu=>k311 hu p4 p7 p8
   let p10:=fun hu=>k312 hu p9
   let p11:=nn (fun hu=>k39 hu p10 a3)
   let p12:=fun hu=>k120 p11 hu
   let p13:=nn (fun hu=>k41 p12 hu p9)
   let p14:=fun hu=>k87 p13 hu
   let p15:=fun hu=>k211 hu p11
   let p16:=fun hu=>k131 hu a5
   let p17:=nn (fun hu=>k2 p15 p16 hu)
   let p18:=fun hu=>k201 p17 hu
   let p19:=nn (fun hu=>k57 hu p14 p18)
   let p20:=fun hu=>k165 hu p19
   let p21:=fun hu=>k299 hu p20 p7
   let p22:=nn (fun hu=>k8 p4 p21 hu)
   let p23:=fun hu=>k162 hu p19
   let p24:=nn (fun hu=>k23 p23 p8 hu)
   k82 p22 p24
  have k314:c 23 = 0 → c 21 ≠ 0 → c 12 ≠ 1 → c 25 ≠ 2 → c 43 ≠ 2 → c 29 ≠ 0 → c 28 = 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k109 hu a0
   let p1:=nn (fun hu=>k26 p0 hu a7)
   let p2:=fun hu=>k152 hu p1
   let p3:=fun hu=>k205 hu a0
   let p4:=fun hu=>k313 hu p2 p3 a3 a5 a6
   let p5:=nn (fun hu=>k32 a1 p4 hu)
   let p6:=fun hu=>k204 hu p5
   let p7:=nn (fun hu=>k16 hu a2 p6)
   let p8:=fun hu=>k179 p7 hu
   let p9:=fun hu=>k105 hu p5
   let p10:=nn (fun hu=>k19 p3 hu p9)
   let p11:=fun hu=>k137 p10 hu
   k62 p8 p11 a4
  have k315:c 21 = 2 → c 12 ≠ 1 → c 36 ≠ 2 → c 43 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k16 hu a1 p0)
   let p2:=fun hu=>k115 p1 hu
   let p3:=nn (fun hu=>k53 p2 hu a2)
   let p4:=nn (fun hu=>k301 p3 hu a3 p0 a4)
   let p5:=fun hu=>k179 p1 hu
   let p6:=nn (fun hu=>k62 p5 hu a3)
   let p7:=fun hu=>k137 hu p6
   let p8:=fun hu=>k105 hu a0
   let p9:=nn (fun hu=>k19 hu p7 p8)
   k72 p4 p9
  have k316:c 5 = 0 → c 43 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k69 a0 hu
   let p2:=nn (fun hu=>k62 p1 hu a1)
   let p3:=fun hu=>k75 hu p2
   let p4:=fun hu=>k270 a0 hu
   let p5:=fun hu=>k275 hu
   let p6:=nn (fun hu=>k28 p4 p5 hu)
   let p7:=fun hu=>k198 p6 hu
   k29 p0 p3 p7
  have k317:c 25 = 2 → c 36 ≠ 2 → c 27 ≠ 0 → c 43 ≠ 2 → c 29 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k99 hu a6
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k170 a0 hu
   let p5:=fun hu=>k277 hu
   let p6:=fun hu=>k269 hu a6
   let p7:=nn (fun hu=>k52 hu p5 p6)
   let p8:=fun hu=>k157 hu p7
   let p9:=fun hu=>k253 hu a5
   let p10:=nn (fun hu=>k11 p8 hu p9)
   let p11:=fun hu=>k124 p10 hu
   let p12:=fun hu=>k150 hu a6
   let p13:=nn (fun hu=>k14 hu p11 p12)
   let p14:=fun hu=>k257 p13 hu
   let p15:=fun hu=>k186 hu a5
   let p16:=nn (fun hu=>k44 p14 hu p15)
   let p17:=fun hu=>k131 hu p16
   let p18:=fun hu=>k96 hu p16
   let p19:=fun hu=>k174 p13 hu
   let p20:=fun hu=>k305 hu p17 p18 p19 a5 p3
   let p21:=fun hu=>k243 hu a5
   let p22:=fun hu=>k135 hu a5
   let p23:=nn (fun hu=>k310 p4 hu a2 a3 a4 p20 p17 p18 p19 p21 p22)
   let p24:=fun hu=>k246 hu p23
   let p25:=nn (fun hu=>k15 p3 hu p24)
   let p26:=fun hu=>k281 hu
   let p27:=fun hu=>k250 hu a0
   let p28:=nn (fun hu=>k35 p26 hu p27)
   let p29:=fun hu=>k262 p28 hu
   let p30:=nn (fun hu=>k53 hu p29 a1)
   let p31:=fun hu=>k77 hu p30
   let p32:=nn (fun hu=>k50 p31 hu p4)
   let p33:=fun hu=>k101 p32 hu
   let p34:=nn (fun hu=>k63 hu p33 p20)
   let p35:=fun hu=>k192 hu p34
   let p36:=fun hu=>k267 hu a6
   let p37:=nn (fun hu=>k48 p35 hu p36)
   k216 p25 p37
  have k318:c 33 ≠ 2 → c 25 ≠ 2 → c 3 ≠ 0 → c 27 ≠ 0 → c 43 ≠ 2 → c 29 ≠ 0 → c 44 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 15 ≠ 2 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k310 a0 hu a3 a4 a5 a6 a7 a8 a9 a10 a11)
   let p1:=fun hu=>k191 hu p0
   let p2:=nn (fun hu=>k42 a3 hu p1)
   let p3:=fun hu=>k67 p2 hu
   let p4:=nn (fun hu=>k46 a5 p3 hu)
   let p5:=fun hu=>k91 p4 hu
   let p6:=fun hu=>k311 hu a2 p5 a8
   let p7:=fun hu=>k312 hu p6
   let p8:=nn (fun hu=>k39 hu p7 a1)
   let p9:=fun hu=>k211 hu p8
   let p10:=fun hu=>k288 hu p7 a0 a9
   k2 p9 a7 p10
  have k319:c 43 = 1 → c 13 ≠ 1 → c 27 ≠ 0 → c 43 ≠ 2 → c 29 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k316 hu a3
   let p1:=fun hu=>k70 hu a0
   let p2:=nn (fun hu=>k9 p0 p1 hu)
   let p3:=fun hu=>k135 hu a5
   let p4:=nn (fun hu=>k308 p2 hu p3)
   let p5:=fun hu=>k109 hu p4
   let p6:=fun hu=>k243 hu a5
   let p7:=nn (fun hu=>k26 p5 hu p6)
   let p8:=fun hu=>k152 hu p7
   let p9:=fun hu=>k205 hu p4
   let p10:=nn (fun hu=>k19 p9 a1 hu)
   let p11:=fun hu=>k74 hu p10
   let p12:=nn (fun hu=>k6 hu p8 p11)
   let p13:=fun hu=>k208 p12 hu
   let p14:=fun hu=>k180 hu a0
   let p15:=fun hu=>k279 hu
   let p16:=fun hu=>k75 hu a0
   let p17:=nn (fun hu=>k29 p15 p16 hu)
   let p18:=fun hu=>k119 p17 hu
   let p19:=fun hu=>k317 hu p18 a2 a3 a4 a5 a6
   let p20:=fun hu=>k277 hu
   let p21:=fun hu=>k269 hu a6
   let p22:=nn (fun hu=>k52 hu p20 p21)
   let p23:=fun hu=>k157 hu p22
   let p24:=fun hu=>k253 hu a5
   let p25:=nn (fun hu=>k11 p23 hu p24)
   let p26:=fun hu=>k124 p25 hu
   let p27:=fun hu=>k150 hu a6
   let p28:=nn (fun hu=>k14 hu p26 p27)
   let p29:=fun hu=>k257 p28 hu
   let p30:=fun hu=>k186 hu a5
   let p31:=nn (fun hu=>k44 p29 hu p30)
   let p32:=nn (fun hu=>k314 p4 hu p14 p19 a3 a4 p31 p6)
   let p33:=fun hu=>k271 p32 hu
   let p34:=fun hu=>k174 p28 hu
   let p35:=fun hu=>k131 hu p31
   let p36:=fun hu=>k239 hu p7
   let p37:=fun hu=>k284 hu
   let p38:=fun hu=>k99 hu a6
   let p39:=nn (fun hu=>k31 hu p37 p38)
   let p40:=fun hu=>k171 hu p39
   let p41:=fun hu=>k305 hu p35 p36 p34 a5 p40
   let p42:=nn (fun hu=>k318 hu p19 p13 a2 a3 a4 p41 p35 p36 p34 p6 p3)
   let p43:=fun hu=>k161 p42 hu
   let p44:=nn (fun hu=>k55 p34 hu p43)
   let p45:=fun hu=>k142 hu p44
   let p46:=fun hu=>k267 hu a6
   let p47:=nn (fun hu=>k48 hu p45 p46)
   let p48:=fun hu=>k192 p47 hu
   let p49:=nn (fun hu=>k63 p48 hu p41)
   let p50:=fun hu=>k227 hu p49
   let p51:=nn (fun hu=>k61 p33 p50 hu)
   let p52:=fun hu=>k191 hu p51
   let p53:=nn (fun hu=>k42 a2 hu p52)
   let p54:=fun hu=>k67 p53 hu
   let p55:=nn (fun hu=>k46 a4 p54 hu)
   let p56:=fun hu=>k91 p55 hu
   let p57:=fun hu=>k311 hu p13 p56 p36
   let p58:=fun hu=>k312 hu p57
   let p59:=nn (fun hu=>k39 hu p58 p19)
   let p60:=fun hu=>k120 p59 hu
   let p61:=nn (fun hu=>k41 p60 hu p57)
   let p62:=fun hu=>k87 p61 hu
   let p63:=fun hu=>k211 hu p59
   let p64:=nn (fun hu=>k2 p63 p35 hu)
   let p65:=fun hu=>k201 p64 hu
   let p66:=nn (fun hu=>k57 hu p62 p65)
   let p67:=fun hu=>k165 hu p66
   let p68:=fun hu=>k299 hu p67 p56
   let p69:=nn (fun hu=>k8 p13 p68 hu)
   let p70:=fun hu=>k162 hu p66
   let p71:=nn (fun hu=>k23 p70 p36 hu)
   k82 p69 p71
  have k320:c 33 = 2 → c 3 ≠ 0 → c 21 ≠ 2 → c 1 ≠ 1 → c 13 ≠ 0 → c 27 ≠ 0 → c 29 ≠ 0 → c 44 ≠ 2 → c 28 = 1 → c 37 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k170 hu a0
   let p1:=fun hu=>k313 hu a3 a4 p0 a6 a8
   let p2:=nn (fun hu=>k32 hu p1 a2)
   let p3:=fun hu=>k271 p2 hu
   let p4:=fun hu=>k161 a0 hu
   let p5:=nn (fun hu=>k55 a9 hu p4)
   let p6:=fun hu=>k142 hu p5
   let p7:=nn (fun hu=>k48 hu p6 a10)
   let p8:=fun hu=>k192 p7 hu
   let p9:=nn (fun hu=>k63 p8 hu a7)
   let p10:=fun hu=>k227 hu p9
   let p11:=nn (fun hu=>k61 p3 p10 hu)
   let p12:=fun hu=>k191 hu p11
   let p13:=nn (fun hu=>k42 a5 hu p12)
   let p14:=fun hu=>k67 p13 hu
   let p15:=nn (fun hu=>k46 a6 p14 hu)
   let p16:=fun hu=>k91 p15 hu
   let p17:=fun hu=>k96 hu a8
   let p18:=fun hu=>k311 hu a1 p16 p17
   let p19:=fun hu=>k312 hu p18
   let p20:=nn (fun hu=>k39 hu p19 p0)
   let p21:=fun hu=>k120 p20 hu
   let p22:=nn (fun hu=>k41 p21 hu p18)
   let p23:=fun hu=>k87 p22 hu
   let p24:=fun hu=>k211 hu p20
   let p25:=fun hu=>k131 hu a8
   let p26:=nn (fun hu=>k2 p24 p25 hu)
   let p27:=fun hu=>k201 p26 hu
   let p28:=nn (fun hu=>k57 hu p23 p27)
   let p29:=fun hu=>k165 hu p28
   let p30:=fun hu=>k299 hu p29 p16
   let p31:=nn (fun hu=>k8 a1 p30 hu)
   let p32:=fun hu=>k162 hu p28
   let p33:=nn (fun hu=>k23 p32 p17 hu)
   k82 p31 p33
  have k321:c 13 ≠ 1 → c 27 ≠ 0 → c 43 ≠ 2 → c 29 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k99 hu a5
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k316 hu a2
   let p5:=fun hu=>k135 hu a4
   let p6:=nn (fun hu=>k309 hu p4 a0 a2 p5)
   let p7:=fun hu=>k109 hu p6
   let p8:=fun hu=>k243 hu a4
   let p9:=nn (fun hu=>k26 p7 hu p8)
   let p10:=fun hu=>k152 hu p9
   let p11:=fun hu=>k319 hu a0 a1 a2 a3 a4 a5
   let p12:=nn (fun hu=>k62 hu p11 a2)
   let p13:=fun hu=>k136 hu p12
   let p14:=nn (fun hu=>k19 p13 a0 hu)
   let p15:=fun hu=>k74 hu p14
   let p16:=nn (fun hu=>k6 hu p10 p15)
   let p17:=fun hu=>k208 p16 hu
   let p18:=fun hu=>k105 p14 hu
   let p19:=fun hu=>k277 hu
   let p20:=fun hu=>k269 hu a5
   let p21:=nn (fun hu=>k52 hu p19 p20)
   let p22:=fun hu=>k157 hu p21
   let p23:=fun hu=>k253 hu a4
   let p24:=nn (fun hu=>k11 p22 hu p23)
   let p25:=fun hu=>k124 p24 hu
   let p26:=fun hu=>k150 hu a5
   let p27:=nn (fun hu=>k14 hu p25 p26)
   let p28:=fun hu=>k257 p27 hu
   let p29:=fun hu=>k186 hu a4
   let p30:=nn (fun hu=>k44 p28 hu p29)
   let p31:=fun hu=>k131 hu p30
   let p32:=fun hu=>k239 hu p9
   let p33:=fun hu=>k174 p27 hu
   let p34:=fun hu=>k305 hu p31 p32 p33 a4 p3
   let p35:=fun hu=>k267 hu a5
   let p36:=fun hu=>k320 hu p17 p18 p10 p13 a1 a3 p34 p30 p33 p35
   let p37:=nn (fun hu=>k310 p36 hu a1 a2 a3 p34 p31 p32 p33 p8 p5)
   let p38:=fun hu=>k246 hu p37
   let p39:=nn (fun hu=>k15 p3 hu p38)
   let p40:=fun hu=>k216 p39 hu
   let p41:=nn (fun hu=>k48 hu p40 p35)
   let p42:=fun hu=>k192 p41 hu
   let p43:=fun hu=>k179 hu p12
   let p44:=nn (fun hu=>k318 p36 hu p17 a1 a2 a3 p34 p31 p32 p33 p8 p5)
   let p45:=nn (fun hu=>k317 p44 hu a1 a2 a3 a4 a5)
   let p46:=fun hu=>k117 hu p45
   let p47:=nn (fun hu=>k16 p43 hu p46)
   let p48:=fun hu=>k224 p47 hu
   k63 p42 p48 p34
  have k322:c 33 ≠ 2 → c 27 ≠ 0 → c 43 ≠ 2 → c 29 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k321 hu a1 a2 a3 a4 a5)
   let p1:=fun hu=>k73 hu p0
   let p2:=fun hu=>k277 hu
   let p3:=fun hu=>k269 hu a5
   let p4:=nn (fun hu=>k52 hu p2 p3)
   let p5:=fun hu=>k157 hu p4
   let p6:=fun hu=>k253 hu a4
   let p7:=nn (fun hu=>k11 p5 hu p6)
   let p8:=fun hu=>k124 p7 hu
   let p9:=fun hu=>k150 hu a5
   let p10:=nn (fun hu=>k14 hu p8 p9)
   let p11:=fun hu=>k257 p10 hu
   let p12:=fun hu=>k186 hu a4
   let p13:=nn (fun hu=>k44 p11 hu p12)
   let p14:=fun hu=>k131 hu p13
   let p15:=fun hu=>k96 hu p13
   let p16:=fun hu=>k174 p10 hu
   let p17:=fun hu=>k284 hu
   let p18:=fun hu=>k99 hu a5
   let p19:=nn (fun hu=>k31 hu p17 p18)
   let p20:=fun hu=>k171 hu p19
   let p21:=fun hu=>k305 hu p14 p15 p16 a4 p20
   let p22:=fun hu=>k243 hu a4
   let p23:=fun hu=>k135 hu a4
   let p24:=nn (fun hu=>k310 a0 hu a1 a2 a3 p21 p14 p15 p16 p22 p23)
   let p25:=fun hu=>k191 hu p24
   let p26:=nn (fun hu=>k42 a1 hu p25)
   let p27:=fun hu=>k67 p26 hu
   let p28:=nn (fun hu=>k46 a3 p27 hu)
   let p29:=fun hu=>k108 hu p28
   let p30:=nn (fun hu=>k6 hu p1 p29)
   let p31:=fun hu=>k208 p30 hu
   let p32:=nn (fun hu=>k318 a0 hu p31 a1 a2 a3 p21 p14 p15 p16 p22 p23)
   let p33:=fun hu=>k137 p0 hu
   let p34:=nn (fun hu=>k62 hu p33 a2)
   let p35:=fun hu=>k179 hu p34
   let p36:=fun hu=>k246 hu p24
   let p37:=nn (fun hu=>k15 p20 hu p36)
   let p38:=fun hu=>k216 p37 hu
   let p39:=fun hu=>k267 hu a5
   let p40:=nn (fun hu=>k48 hu p38 p39)
   let p41:=fun hu=>k192 p40 hu
   let p42:=nn (fun hu=>k63 p41 hu p21)
   let p43:=fun hu=>k224 hu p42
   let p44:=nn (fun hu=>k16 p35 p43 hu)
   let p45:=fun hu=>k117 p44 hu
   k317 p32 p45 a1 a2 a3 a4 a5
  have k323:c 27 ≠ 0 → c 43 ≠ 2 → c 29 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k321 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k104 p0 hu
   let p2:=fun hu=>k277 hu
   let p3:=fun hu=>k269 hu a4
   let p4:=nn (fun hu=>k52 hu p2 p3)
   let p5:=fun hu=>k157 hu p4
   let p6:=fun hu=>k253 hu a3
   let p7:=nn (fun hu=>k11 p5 hu p6)
   let p8:=fun hu=>k124 p7 hu
   let p9:=fun hu=>k150 hu a4
   let p10:=nn (fun hu=>k14 hu p8 p9)
   let p11:=fun hu=>k174 p10 hu
   let p12:=nn (fun hu=>k322 hu a0 a1 a2 a3 a4)
   let p13:=fun hu=>k161 p12 hu
   let p14:=nn (fun hu=>k55 p11 hu p13)
   let p15:=fun hu=>k142 hu p14
   let p16:=fun hu=>k267 hu a4
   let p17:=nn (fun hu=>k48 hu p15 p16)
   let p18:=fun hu=>k192 p17 hu
   let p19:=fun hu=>k102 p12 hu
   let p20:=nn (fun hu=>k63 p18 hu p19)
   let p21:=fun hu=>k224 hu p20
   let p22:=fun hu=>k79 p12 hu
   let p23:=fun hu=>k315 hu p21 p22 a1 a3
   let p24:=nn (fun hu=>k32 hu p1 p23)
   let p25:=fun hu=>k271 p24 hu
   let p26:=fun hu=>k227 hu p20
   let p27:=nn (fun hu=>k61 p25 p26 hu)
   let p28:=fun hu=>k191 hu p27
   let p29:=nn (fun hu=>k42 a0 hu p28)
   let p30:=fun hu=>k73 hu p0
   let p31:=fun hu=>k20 hu p0
   let p32:=fun hu=>k257 p10 hu
   let p33:=fun hu=>k186 hu a3
   let p34:=nn (fun hu=>k44 p32 hu p33)
   let p35:=nn (fun hu=>k320 p12 hu p23 p30 p31 a0 a2 p19 p34 p11 p16)
   let p36:=fun hu=>k208 hu p35
   let p37:=nn (fun hu=>k6 p36 p30 hu)
   let p38:=fun hu=>k108 p37 hu
   let p39:=nn (fun hu=>k46 a2 hu p38)
   k67 p29 p39
  have k324:c 1 = 1 → c 43 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=fun hu=>k243 hu a2
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k109 p2 hu
   let p4:=fun hu=>k316 hu a1
   let p5:=fun hu=>k73 a0 hu
   let p6:=fun hu=>k135 hu a2
   k309 p3 p4 p5 a1 p6
  have k325:c 1 ≠ 0 → c 25 ≠ 2 → c 1 ≠ 1 → c 40 ≠ 2 → c 29 ≠ 0 → c 0 ≠ 1 → c 14 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k6 a0 a2 hu)
   let p1:=fun hu=>k108 p0 hu
   let p2:=nn (fun hu=>k46 a4 hu p1)
   let p3:=fun hu=>k90 p2 hu
   let p4:=nn (fun hu=>k58 hu p3 a3)
   let p5:=fun hu=>k154 hu p4
   let p6:=fun hu=>k210 p0 hu
   let p7:=nn (fun hu=>k8 p5 hu p6)
   let p8:=nn (fun hu=>k299 p7 hu a3)
   let p9:=fun hu=>k165 p8 hu
   let p10:=fun hu=>k311 hu p5 a3 a6
   let p11:=fun hu=>k312 hu p10
   let p12:=nn (fun hu=>k39 hu p11 a1)
   let p13:=fun hu=>k120 p12 hu
   let p14:=nn (fun hu=>k41 p13 hu p10)
   let p15:=fun hu=>k87 p14 hu
   let p16:=fun hu=>k211 hu p12
   let p17:=nn (fun hu=>k2 p16 a5 hu)
   let p18:=fun hu=>k201 p17 hu
   k57 p9 p15 p18
  have k326:c 25 ≠ 2 → c 1 ≠ 1 → c 15 ≠ 2 → c 40 ≠ 2 → c 29 ≠ 0 → c 0 ≠ 1 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k325 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k208 p0 hu
   let p2:=fun hu=>k311 hu p1 a3 a6
   let p3:=fun hu=>k312 hu p2
   let p4:=nn (fun hu=>k39 hu p3 a0)
   let p5:=fun hu=>k120 p4 hu
   let p6:=nn (fun hu=>k41 p5 hu p2)
   let p7:=fun hu=>k87 p6 hu
   let p8:=fun hu=>k211 hu p4
   let p9:=nn (fun hu=>k2 p8 a5 hu)
   let p10:=fun hu=>k201 p9 hu
   let p11:=nn (fun hu=>k57 hu p7 p10)
   let p12:=fun hu=>k165 hu p11
   let p13:=fun hu=>k299 hu p12 a3
   let p14:=nn (fun hu=>k8 p1 p13 hu)
   let p15:=fun hu=>k162 hu p11
   let p16:=nn (fun hu=>k23 p15 a6 hu)
   k82 p14 p16
  have k327:c 43 ≠ 2 → c 29 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k99 hu a3
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=nn (fun hu=>k323 hu a0 a1 a2 a3)
   let p5:=fun hu=>k255 p4 hu
   let p6:=fun hu=>k283 hu
   let p7:=nn (fun hu=>k49 p5 p6 hu)
   let p8:=fun hu=>k86 hu p7
   let p9:=nn (fun hu=>k15 p3 hu p8)
   let p10:=fun hu=>k216 p9 hu
   let p11:=fun hu=>k267 hu a3
   let p12:=nn (fun hu=>k48 hu p10 p11)
   let p13:=fun hu=>k192 p12 hu
   let p14:=nn (fun hu=>k294 p4 hu p3)
   let p15:=fun hu=>k228 p14 hu
   let p16:=nn (fun hu=>k63 p13 hu p15)
   let p17:=fun hu=>k224 hu p16
   let p18:=fun hu=>k101 hu p16
   let p19:=fun hu=>k324 hu a0 a2
   let p20:=fun hu=>k243 hu a2
   let p21:=fun hu=>k146 p4 hu
   let p22:=fun hu=>k278 hu
   let p23:=nn (fun hu=>k56 p21 p22 hu)
   let p24:=fun hu=>k178 p23 hu
   let p25:=fun hu=>k277 hu
   let p26:=fun hu=>k269 hu a3
   let p27:=nn (fun hu=>k52 hu p25 p26)
   let p28:=fun hu=>k157 hu p27
   let p29:=fun hu=>k253 hu a2
   let p30:=nn (fun hu=>k11 p28 hu p29)
   let p31:=fun hu=>k124 p30 hu
   let p32:=fun hu=>k150 hu a3
   let p33:=nn (fun hu=>k14 hu p31 p32)
   let p34:=fun hu=>k257 p33 hu
   let p35:=fun hu=>k186 hu a2
   let p36:=nn (fun hu=>k44 p34 hu p35)
   let p37:=fun hu=>k131 hu p36
   let p38:=fun hu=>k96 hu p36
   let p39:=nn (fun hu=>k326 hu p19 p20 p24 a1 p37 p38)
   let p40:=fun hu=>k170 p39 hu
   let p41:=nn (fun hu=>k50 hu p18 p40)
   let p42:=fun hu=>k77 p41 hu
   let p43:=fun hu=>k281 hu
   let p44:=fun hu=>k250 hu p39
   let p45:=nn (fun hu=>k35 p43 hu p44)
   let p46:=fun hu=>k262 p45 hu
   let p47:=nn (fun hu=>k53 p42 p46 hu)
   let p48:=fun hu=>k117 hu p47
   let p49:=nn (fun hu=>k16 hu p17 p48)
   let p50:=fun hu=>k179 p49 hu
   let p51:=fun hu=>k279 hu
   let p52:=fun hu=>k119 hu p47
   let p53:=nn (fun hu=>k29 p51 hu p52)
   let p54:=fun hu=>k75 p53 hu
   k62 p50 p54 a0
  have k328:c 42 = 2 → c 1 ≠ 1 → c 12 ≠ 2 → c 13 ≠ 2 → c 29 ≠ 0 → c 44 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k99 hu a6
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k246 hu a0
   let p5:=nn (fun hu=>k15 p3 hu p4)
   let p6:=fun hu=>k216 p5 hu
   let p7:=fun hu=>k267 hu a6
   let p8:=nn (fun hu=>k48 hu p6 p7)
   let p9:=fun hu=>k192 p8 hu
   let p10:=nn (fun hu=>k63 p9 hu a5)
   let p11:=fun hu=>k224 hu p10
   let p12:=nn (fun hu=>k16 hu p11 a2)
   let p13:=fun hu=>k202 p12 hu
   let p14:=fun hu=>k273 hu a0
   let p15:=nn (fun hu=>k32 p13 hu p14)
   let p16:=fun hu=>k295 hu a1 p13 a3
   let p17:=nn (fun hu=>k46 a4 hu p16)
   k235 p15 p17
  have k329:c 33 = 2 → c 43 = 2 → c 44 ≠ 2 → c 37 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k76 hu a1
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k118 p2 hu
   let p4:=fun hu=>k79 a0 hu
   let p5:=nn (fun hu=>k53 hu p3 p4)
   let p6:=fun hu=>k115 hu p5
   let p7:=fun hu=>k181 hu a1
   let p8:=nn (fun hu=>k16 p6 hu p7)
   let p9:=fun hu=>k161 a0 hu
   let p10:=nn (fun hu=>k55 a3 hu p9)
   let p11:=fun hu=>k142 hu p10
   let p12:=nn (fun hu=>k48 hu p11 a4)
   let p13:=fun hu=>k192 p12 hu
   let p14:=nn (fun hu=>k63 p13 hu a2)
   k224 p8 p14
  have k330:c 1 = 1 → c 3 ≠ 0 → c 14 ≠ 1 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k209 a0 hu
   let p1:=fun hu=>k7 hu a0
   let p2:=fun hu=>k290 hu p1 a2 a3
   k8 a1 p0 p2
  have k331:c 29 ≠ 0 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k327 hu a0 a1 a2)
   let p1:=fun hu=>k277 hu
   let p2:=fun hu=>k269 hu a2
   let p3:=nn (fun hu=>k52 hu p1 p2)
   let p4:=fun hu=>k157 hu p3
   let p5:=fun hu=>k253 hu a1
   let p6:=nn (fun hu=>k11 p4 hu p5)
   let p7:=fun hu=>k124 p6 hu
   let p8:=fun hu=>k150 hu a2
   let p9:=nn (fun hu=>k14 hu p7 p8)
   let p10:=fun hu=>k257 p9 hu
   let p11:=fun hu=>k186 hu a1
   let p12:=nn (fun hu=>k44 p10 hu p11)
   let p13:=fun hu=>k131 hu p12
   let p14:=fun hu=>k279 hu
   let p15:=fun hu=>k76 hu p0
   let p16:=nn (fun hu=>k29 p14 hu p15)
   let p17:=fun hu=>k118 p16 hu
   let p18:=fun hu=>k96 hu p12
   let p19:=fun hu=>k174 p9 hu
   let p20:=fun hu=>k284 hu
   let p21:=fun hu=>k99 hu a2
   let p22:=nn (fun hu=>k31 hu p20 p21)
   let p23:=fun hu=>k171 hu p22
   let p24:=fun hu=>k305 hu p13 p18 p19 a1 p23
   let p25:=fun hu=>k267 hu a2
   let p26:=fun hu=>k329 hu p0 p24 p19 p25
   let p27:=fun hu=>k292 hu p17 p26
   let p28:=fun hu=>k288 hu p27 p26 p19
   let p29:=nn (fun hu=>k2 hu p13 p28)
   let p30:=fun hu=>k211 p29 hu
   let p31:=nn (fun hu=>k39 p30 p27 hu)
   let p32:=fun hu=>k122 p31 hu
   let p33:=fun hu=>k199 p29 hu
   let p34:=fun hu=>k302 hu p32 p33 p18
   let p35:=fun hu=>k243 hu a1
   let p36:=fun hu=>k330 hu p34 p18 p35
   let p37:=fun hu=>k181 hu p0
   let p38:=fun hu=>k138 hu p0
   let p39:=fun hu=>k328 hu p36 p37 p38 a0 p24 a2
   let p40:=fun hu=>k294 hu p39 p23
   k297 p0 p40 p39 p26 p13 p18 p19 p35
  have k332:c 43 ≠ 2 → c 36 ≠ 0 → c 12 ≠ 2 → c 29 = 0 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k303 a3 a0 a2 hu a4 a5 a6 a7)
   let p1:=fun hu=>k106 hu a3
   let p2:=fun hu=>k301 hu p1 a0 a2 a7
   let p3:=nn (fun hu=>k53 a1 p2 hu)
   k79 p0 p3
  have k333:c 12 ≠ 2 → c 43 ≠ 2 → c 29 = 0 → c 44 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 45 = 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k303 a2 a1 a0 hu a4 a5 a6 a7)
   let p1:=fun hu=>k161 p0 hu
   let p2:=nn (fun hu=>k55 a6 hu p1)
   let p3:=fun hu=>k142 hu p2
   let p4:=nn (fun hu=>k48 hu p3 a8)
   let p5:=nn (fun hu=>k332 a1 hu a0 a2 a4 a5 a6 a7)
   let p6:=fun hu=>k115 hu p5
   let p7:=nn (fun hu=>k16 p6 hu a0)
   let p8:=fun hu=>k224 p7 hu
   let p9:=nn (fun hu=>k63 hu p8 a3)
   k192 p4 p9
  have k334:c 43 ≠ 2 → c 29 = 0 → c 44 ≠ 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 45 = 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k234 hu a1
   let p1:=nn (fun hu=>k333 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p2:=fun hu=>k204 p1 hu
   let p3:=nn (fun hu=>k32 p0 hu p2)
   let p4:=fun hu=>k104 hu p3
   let p5:=fun hu=>k106 hu a1
   let p6:=fun hu=>k324 hu a0 a6
   let p7:=nn (fun hu=>k6 p5 p6 hu)
   let p8:=fun hu=>k74 p7 hu
   let p9:=nn (fun hu=>k19 hu p4 p8)
   let p10:=fun hu=>k316 hu a0
   let p11:=fun hu=>k135 hu a6
   let p12:=nn (fun hu=>k309 hu p10 p4 a0 p11)
   k205 p9 p12
  have k335:c 45 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k277 hu
   let p1:=fun hu=>k269 hu a1
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k253 hu a0
   let p5:=nn (fun hu=>k11 p3 hu p4)
   let p6:=fun hu=>k124 p5 hu
   let p7:=fun hu=>k150 hu a1
   let p8:=nn (fun hu=>k14 hu p6 p7)
   let p9:=fun hu=>k257 p8 hu
   let p10:=fun hu=>k186 hu a0
   let p11:=nn (fun hu=>k44 p9 hu p10)
   let p12:=fun hu=>k131 hu p11
   let p13:=fun hu=>k279 hu
   let p14:=nn (fun hu=>k331 hu a0 a1)
   let p15:=fun hu=>k96 hu p11
   let p16:=fun hu=>k174 p8 hu
   let p17:=fun hu=>k284 hu
   let p18:=fun hu=>k99 hu a1
   let p19:=nn (fun hu=>k31 hu p17 p18)
   let p20:=fun hu=>k171 hu p19
   let p21:=fun hu=>k305 hu p12 p15 p16 a0 p20
   let p22:=fun hu=>k267 hu a1
   let p23:=nn (fun hu=>k334 hu p14 p21 p12 p15 p16 a0 p22)
   let p24:=fun hu=>k76 hu p23
   let p25:=nn (fun hu=>k29 p13 hu p24)
   let p26:=fun hu=>k118 p25 hu
   let p27:=fun hu=>k329 hu p23 p21 p16 p22
   let p28:=fun hu=>k292 hu p26 p27
   let p29:=fun hu=>k288 hu p28 p27 p16
   let p30:=nn (fun hu=>k2 hu p12 p29)
   let p31:=fun hu=>k211 p30 hu
   let p32:=nn (fun hu=>k39 p31 p28 hu)
   let p33:=fun hu=>k122 p32 hu
   let p34:=fun hu=>k199 p30 hu
   let p35:=fun hu=>k302 hu p33 p34 p15
   let p36:=fun hu=>k106 hu p14
   let p37:=fun hu=>k243 hu a0
   let p38:=fun hu=>k290 hu p36 p15 p37
   let p39:=nn (fun hu=>k8 p35 hu p38)
   let p40:=fun hu=>k89 p14 hu
   let p41:=fun hu=>k289 hu p34 p33 p15
   let p42:=nn (fun hu=>k58 p40 hu p41)
   k155 p39 p42
  have k336:c 23 = 1 → c 6 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 hu a0
   let p1:=nn (fun hu=>k9 hu p0 a2)
   let p2:=fun hu=>k83 p1 hu
   let p3:=fun hu=>k282 hu
   let p4:=fun hu=>k127 hu a0
   let p5:=nn (fun hu=>k10 a1 p4 hu)
   let p6:=fun hu=>k145 p5 hu
   k51 p2 p3 p6
  have k337:c 42 ≠ 2 → c 15 ≠ 2 → c 27 ≠ 0 → c 43 = 2 → c 0 ≠ 1 → c 14 ≠ 1 → c 37 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k297 a3 a2 a0 hu a4 a5 a6 a1)
   let p1:=nn (fun hu=>k329 p0 a3 hu a6 a7)
   k102 p0 p1
  have k338:c 15 ≠ 2 → c 37 ≠ 0 → c 0 ≠ 1 → c 43 = 2 → c 14 ≠ 1 → c 29 = 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k76 hu a3
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k118 p2 hu
   let p4:=fun hu=>k66 hu a5
   let p5:=nn (fun hu=>k337 hu a0 p4 a3 a2 a4 a1 a6)
   let p6:=fun hu=>k228 p5 hu
   let p7:=fun hu=>k329 hu a3 p6 a1 a6
   let p8:=fun hu=>k292 hu p3 p7
   let p9:=fun hu=>k288 hu p8 p7 a1
   let p10:=nn (fun hu=>k2 hu a2 p9)
   let p11:=fun hu=>k211 p10 hu
   let p12:=nn (fun hu=>k39 p11 p8 hu)
   let p13:=fun hu=>k122 p12 hu
   let p14:=fun hu=>k199 p10 hu
   let p15:=fun hu=>k302 hu p13 p14 a4
   let p16:=fun hu=>k106 hu a5
   let p17:=fun hu=>k290 hu p16 a4 a0
   let p18:=nn (fun hu=>k8 p15 hu p17)
   let p19:=fun hu=>k89 a5 hu
   let p20:=fun hu=>k289 hu p14 p13 a4
   let p21:=nn (fun hu=>k58 p19 hu p20)
   k155 p18 p21
  have k339:c 6 = 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k277 hu
   let p1:=fun hu=>k269 hu a1
   let p2:=nn (fun hu=>k52 hu p0 p1)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k133 a0 hu
   let p5:=fun hu=>k335 hu a1
   let p6:=nn (fun hu=>k64 p4 hu p5)
   let p7:=fun hu=>k252 hu p6
   let p8:=fun hu=>k260 a0 hu
   let p9:=fun hu=>k276 hu
   let p10:=nn (fun hu=>k38 p8 p9 hu)
   let p11:=fun hu=>k248 hu p10
   k11 p3 p7 p11
  have k340:c 45 = 1 → c 43 = 2 → c 1 ≠ 0 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k71 hu a1
   let p1:=fun hu=>k336 hu a3 p0
   let p2:=fun hu=>k134 hu a0
   let p3:=nn (fun hu=>k10 a3 p2 hu)
   let p4:=fun hu=>k128 p3 hu
   let p5:=nn (fun hu=>k36 hu p1 p4)
   let p6:=fun hu=>k205 hu p5
   let p7:=fun hu=>k138 hu a1
   let p8:=nn (fun hu=>k19 p6 hu p7)
   let p9:=fun hu=>k73 hu p8
   let p10:=fun hu=>k109 hu p5
   let p11:=fun hu=>k242 hu a0
   let p12:=nn (fun hu=>k26 p10 p11 hu)
   let p13:=fun hu=>k153 hu p12
   k6 a2 p9 p13
  have k341:c 15 = 2 → c 23 ≠ 1 → c 13 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=nn (fun hu=>k36 hu a1 p0)
   let p2:=fun hu=>k205 hu p1
   let p3:=fun hu=>k153 hu a0
   let p4:=nn (fun hu=>k6 a3 hu p3)
   let p5:=fun hu=>k73 p4 hu
   k19 p2 p5 a2
  have k342:c 0 ≠ 1 → c 43 = 2 → c 14 ≠ 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k106 hu a3
   let p1:=fun hu=>k339 hu a4
   let p2:=fun hu=>k340 hu a1 p0 p1
   let p3:=fun hu=>k335 hu a4
   let p4:=nn (fun hu=>k64 hu p2 p3)
   let p5:=fun hu=>k184 hu p4
   let p6:=fun hu=>k71 hu a1
   let p7:=fun hu=>k336 hu p1 p6
   let p8:=fun hu=>k138 hu a1
   let p9:=fun hu=>k341 hu p7 p8 p0
   let p10:=fun hu=>k267 hu a4
   let p11:=nn (fun hu=>k338 p9 hu a0 a1 a2 a3 p10)
   let p12:=fun hu=>k174 hu p11
   let p13:=fun hu=>k150 hu a4
   let p14:=nn (fun hu=>k14 p12 hu p13)
   let p15:=fun hu=>k258 p14 hu
   let p16:=fun hu=>k220 hu p11
   let p17:=nn (fun hu=>k2 p16 a0 hu)
   let p18:=fun hu=>k132 p17 hu
   k44 p5 p15 p18
  have k343:c 43 = 2 → c 14 ≠ 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k106 hu a2
   let p1:=fun hu=>k339 hu a3
   let p2:=fun hu=>k340 hu a0 p0 p1
   let p3:=fun hu=>k335 hu a3
   let p4:=nn (fun hu=>k64 hu p2 p3)
   let p5:=fun hu=>k184 hu p4
   let p6:=nn (fun hu=>k342 hu a0 a1 a2 a3)
   let p7:=fun hu=>k131 p6 hu
   let p8:=nn (fun hu=>k44 p5 p7 hu)
   let p9:=fun hu=>k97 hu p8
   let p10:=nn (fun hu=>k23 hu a1 p9)
   let p11:=fun hu=>k162 p10 hu
   let p12:=fun hu=>k200 p6 hu
   let p13:=nn (fun hu=>k57 p11 p12 hu)
   let p14:=fun hu=>k234 hu a2
   let p15:=fun hu=>k47 a2 hu
   let p16:=fun hu=>k138 hu a0
   let p17:=fun hu=>k71 hu a0
   let p18:=fun hu=>k336 hu p1 p17
   let p19:=fun hu=>k341 hu p18 p16 p0
   let p20:=nn (fun hu=>k296 p10 p14 p15 hu p16 a1 p19)
   k286 p13 p20 a1
  have k344:c 14 = 0 → c 39 ≠ 1 → c 3 ≠ 2 → c 14 ≠ 1 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k80 hu a0
   let p1:=nn (fun hu=>k8 p0 hu a2)
   let p2:=fun hu=>k155 p1 hu
   let p3:=fun hu=>k162 a0 hu
   let p4:=nn (fun hu=>k57 p3 a1 hu)
   let p5:=fun hu=>k286 p4 hu a3
   k58 a4 p2 p5
  have k345:c 44 = 0 → c 42 ≠ 2 → c 12 ≠ 1 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k226 hu a0
   let p1:=nn (fun hu=>k61 p0 hu a1)
   let p2:=fun hu=>k272 hu p1
   let p3:=fun hu=>k223 hu a0
   let p4:=nn (fun hu=>k16 p3 a2 hu)
   let p5:=fun hu=>k204 p4 hu
   k32 a3 p2 p5
  have k346:c 37 = 0 → c 43 = 1 → c 21 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k180 hu a1
   let p1:=fun hu=>k284 hu
   let p2:=fun hu=>k99 hu a3
   let p3:=nn (fun hu=>k31 hu p1 p2)
   let p4:=fun hu=>k171 hu p3
   let p5:=fun hu=>k141 hu a0
   let p6:=fun hu=>k267 hu a3
   let p7:=nn (fun hu=>k48 p5 hu p6)
   let p8:=fun hu=>k216 hu p7
   let p9:=nn (fun hu=>k15 p4 p8 hu)
   let p10:=fun hu=>k246 p9 hu
   let p11:=fun hu=>k345 hu p10 p0 a2
   let p12:=fun hu=>k193 p7 hu
   let p13:=nn (fun hu=>k63 p11 p12 hu)
   let p14:=fun hu=>k225 hu p13
   let p15:=nn (fun hu=>k16 hu p0 p14)
   let p16:=fun hu=>k115 p15 hu
   let p17:=fun hu=>k159 hu a0
   let p18:=fun hu=>k102 hu p13
   let p19:=nn (fun hu=>k50 p17 hu p18)
   let p20:=fun hu=>k78 p19 hu
   let p21:=fun hu=>k279 hu
   let p22:=fun hu=>k75 hu a1
   let p23:=nn (fun hu=>k29 p21 p22 hu)
   let p24:=fun hu=>k119 p23 hu
   k53 p16 p20 p24
  have k347:c 36 = 1 → c 33 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k78 hu a0
   let p1:=nn (fun hu=>k50 hu p0 a1)
   let p2:=fun hu=>k168 hu p1
   let p3:=fun hu=>k281 hu
   let p4:=fun hu=>k262 hu a0
   let p5:=nn (fun hu=>k35 p3 p4 hu)
   let p6:=fun hu=>k250 p5 hu
   k39 p2 a2 p6
  have k348:c 43 = 1 → c 0 = 1 → c 21 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k99 hu a3
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k346 hu a0 a2 a3
   let p5:=fun hu=>k221 a1 hu
   let p6:=nn (fun hu=>k55 p4 p5 hu)
   let p7:=fun hu=>k161 hu p6
   let p8:=fun hu=>k212 a1 hu
   let p9:=fun hu=>k347 hu p7 p8
   let p10:=fun hu=>k279 hu
   let p11:=fun hu=>k75 hu a0
   let p12:=nn (fun hu=>k29 p10 p11 hu)
   let p13:=fun hu=>k119 p12 hu
   let p14:=nn (fun hu=>k53 hu p9 p13)
   let p15:=fun hu=>k77 hu p14
   let p16:=nn (fun hu=>k50 p15 hu p7)
   let p17:=fun hu=>k101 p16 hu
   let p18:=fun hu=>k115 hu p14
   let p19:=fun hu=>k180 hu a0
   let p20:=nn (fun hu=>k16 p18 p19 hu)
   let p21:=fun hu=>k225 p20 hu
   let p22:=nn (fun hu=>k63 hu p17 p21)
   let p23:=fun hu=>k192 hu p22
   let p24:=fun hu=>k267 hu a3
   let p25:=nn (fun hu=>k48 p23 hu p24)
   let p26:=fun hu=>k216 hu p25
   let p27:=nn (fun hu=>k345 p22 hu p19 a2)
   let p28:=fun hu=>k246 hu p27
   k15 p3 p26 p28
  have k349:c 44 = 0 → c 12 ≠ 1 → c 21 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k99 hu a3
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k192 hu a0
   let p5:=fun hu=>k267 hu a3
   let p6:=nn (fun hu=>k48 p4 hu p5)
   let p7:=fun hu=>k216 hu p6
   let p8:=nn (fun hu=>k345 a0 hu a1 a2)
   let p9:=fun hu=>k246 hu p8
   k15 p3 p7 p9
  have k350:c 0 = 1 → c 15 ≠ 2 → c 14 ≠ 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k234 hu a3
   let p1:=fun hu=>k348 hu a0 p0 a4
   let p2:=fun hu=>k343 hu a2 a3 a4
   let p3:=nn (fun hu=>k62 hu p1 p2)
   let p4:=fun hu=>k136 hu p3
   let p5:=fun hu=>k131 a0 hu
   let p6:=fun hu=>k200 a0 hu
   let p7:=fun hu=>k106 hu a3
   let p8:=fun hu=>k290 hu p7 a2 a1
   let p9:=fun hu=>k89 a3 hu
   let p10:=fun hu=>k344 hu p6 p8 a2 p9
   let p11:=nn (fun hu=>k23 p10 a2 hu)
   let p12:=fun hu=>k97 p11 hu
   let p13:=nn (fun hu=>k44 hu p5 p12)
   let p14:=fun hu=>k184 p13 hu
   let p15:=fun hu=>k335 hu a4
   let p16:=nn (fun hu=>k64 p14 hu p15)
   let p17:=fun hu=>k242 hu p16
   let p18:=nn (fun hu=>k26 hu p17 a1)
   let p19:=fun hu=>k109 p18 hu
   let p20:=fun hu=>k339 hu a4
   let p21:=fun hu=>k134 hu p16
   let p22:=nn (fun hu=>k10 p20 p21 hu)
   let p23:=fun hu=>k128 p22 hu
   let p24:=nn (fun hu=>k36 p19 hu p23)
   let p25:=fun hu=>k206 hu p24
   let p26:=nn (fun hu=>k19 p4 p25 hu)
   let p27:=fun hu=>k105 p26 hu
   let p28:=nn (fun hu=>k32 p0 hu p27)
   let p29:=fun hu=>k203 hu p28
   let p30:=fun hu=>k349 hu p29 p0 a4
   let p31:=fun hu=>k179 hu p3
   let p32:=nn (fun hu=>k16 p31 p29 hu)
   let p33:=fun hu=>k225 p32 hu
   let p34:=nn (fun hu=>k63 p30 hu p33)
   let p35:=fun hu=>k101 hu p34
   let p36:=fun hu=>k193 hu p34
   let p37:=fun hu=>k267 hu a4
   let p38:=nn (fun hu=>k48 hu p36 p37)
   let p39:=fun hu=>k141 p38 hu
   let p40:=fun hu=>k221 a0 hu
   let p41:=nn (fun hu=>k55 p39 p40 hu)
   let p42:=fun hu=>k161 hu p41
   let p43:=nn (fun hu=>k50 hu p35 p42)
   let p44:=fun hu=>k212 a0 hu
   let p45:=fun hu=>k347 hu p42 p44
   let p46:=fun hu=>k117 p32 hu
   let p47:=nn (fun hu=>k53 hu p45 p46)
   k77 p43 p47
  have k351:c 36 = 2 → c 12 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k117 hu a0
   let p1:=nn (fun hu=>k16 hu a1 p0)
   let p2:=fun hu=>k179 p1 hu
   let p3:=fun hu=>k279 hu
   let p4:=fun hu=>k119 hu a0
   let p5:=nn (fun hu=>k29 p3 hu p4)
   let p6:=fun hu=>k75 p5 hu
   k62 p2 p6 a2
  have k352:c 15 = 1 → c 23 ≠ 2 → c 13 ≠ 1 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 a0 hu
   let p1:=nn (fun hu=>k36 hu p0 a1)
   let p2:=fun hu=>k205 hu p1
   let p3:=fun hu=>k152 hu a0
   let p4:=nn (fun hu=>k6 a3 p3 hu)
   let p5:=fun hu=>k74 p4 hu
   k19 p2 a2 p5
  have k353:c 28 = 0 → c 37 ≠ 0 → c 0 ≠ 1 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a3)
   let p2:=fun hu=>k175 p1 hu
   let p3:=fun hu=>k130 hu a0
   let p4:=nn (fun hu=>k2 p3 a2 hu)
   let p5:=fun hu=>k222 p4 hu
   k55 a1 p2 p5
  have k354:c 23 = 2 → c 13 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k37 hu a0
   let p1:=fun hu=>k128 hu a0
   let p2:=nn (fun hu=>k309 p0 hu a1 a2 p1)
   k316 p2 a2
  have k355:c 15 = 0 → c 28 ≠ 0 → c 14 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=nn (fun hu=>k64 p0 hu a3)
   let p2:=fun hu=>k185 hu p1
   let p3:=fun hu=>k238 hu a0
   let p4:=nn (fun hu=>k23 p3 a2 hu)
   let p5:=fun hu=>k97 p4 hu
   k44 a1 p2 p5
  have k356:c 13 ≠ 1 → c 15 = 1 → c 43 ≠ 2 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k352 a1 hu a0 a3)
   k354 p0 a0 a2
  have k357:c 44 = 1 → c 15 ≠ 2 → c 14 ≠ 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k193 hu a0
   let p1:=fun hu=>k267 hu a4
   let p2:=nn (fun hu=>k48 hu p0 p1)
   let p3:=fun hu=>k141 p2 hu
   let p4:=fun hu=>k350 hu a1 a2 a3 a4
   let p5:=fun hu=>k150 hu a4
   let p6:=fun hu=>k353 hu p3 p4 p5
   let p7:=fun hu=>k335 hu a4
   let p8:=fun hu=>k355 hu p6 a2 p7
   let p9:=nn (fun hu=>k26 p8 hu a1)
   let p10:=fun hu=>k343 hu a2 a3 a4
   let p11:=fun hu=>k106 hu a3
   let p12:=nn (fun hu=>k356 hu p9 p10 p11)
   let p13:=fun hu=>k137 p12 hu
   let p14:=nn (fun hu=>k62 hu p13 p10)
   let p15:=fun hu=>k179 hu p14
   let p16:=fun hu=>k224 hu a0
   let p17:=fun hu=>k234 hu a3
   let p18:=fun hu=>k104 p12 hu
   let p19:=nn (fun hu=>k32 p17 p18 hu)
   let p20:=fun hu=>k204 hu p19
   k16 p15 p16 p20
  have k358:c 37 ≠ 0 → c 27 = 2 → c 37 ≠ 1 → c 36 ≠ 1 → c 0 ≠ 1 → c 15 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k55 a0 a2 hu)
   let p1:=fun hu=>k161 hu p0
   let p2:=fun hu=>k292 hu a3 p1
   k293 a1 p2 p1 a4 a6 a0 a5
  have k359:c 44 = 0 → c 15 ≠ 2 → c 14 ≠ 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k66 hu a3
   let p1:=fun hu=>k226 hu a0
   let p2:=fun hu=>k284 hu
   let p3:=fun hu=>k99 hu a4
   let p4:=nn (fun hu=>k31 hu p2 p3)
   let p5:=fun hu=>k171 hu p4
   let p6:=fun hu=>k192 hu a0
   let p7:=fun hu=>k267 hu a4
   let p8:=nn (fun hu=>k48 p6 hu p7)
   let p9:=fun hu=>k216 hu p8
   let p10:=nn (fun hu=>k15 p5 p9 hu)
   let p11:=fun hu=>k246 p10 hu
   let p12:=nn (fun hu=>k61 p1 hu p11)
   let p13:=fun hu=>k190 hu p12
   let p14:=nn (fun hu=>k42 p0 p13 hu)
   let p15:=fun hu=>k142 p8 hu
   let p16:=fun hu=>k234 hu a3
   let p17:=nn (fun hu=>k349 a0 hu p16 a4)
   let p18:=fun hu=>k116 p17 hu
   let p19:=fun hu=>k350 hu a1 a2 a3 a4
   let p20:=nn (fun hu=>k358 hu p14 p15 p18 p19 a1 a2)
   let p21:=fun hu=>k174 hu p20
   let p22:=fun hu=>k150 hu a4
   let p23:=nn (fun hu=>k14 p21 hu p22)
   let p24:=fun hu=>k258 p23 hu
   let p25:=fun hu=>k220 hu p20
   let p26:=nn (fun hu=>k2 p25 p19 hu)
   let p27:=fun hu=>k132 p26 hu
   let p28:=nn (fun hu=>k44 hu p24 p27)
   let p29:=fun hu=>k184 p28 hu
   let p30:=fun hu=>k335 hu a4
   let p31:=nn (fun hu=>k64 p29 hu p30)
   let p32:=fun hu=>k242 hu p31
   let p33:=nn (fun hu=>k26 hu p32 a1)
   let p34:=fun hu=>k109 p33 hu
   let p35:=fun hu=>k180 p17 hu
   let p36:=fun hu=>k343 hu a2 a3 a4
   let p37:=nn (fun hu=>k62 hu p35 p36)
   let p38:=fun hu=>k136 hu p37
   let p39:=fun hu=>k203 p17 hu
   let p40:=nn (fun hu=>k32 p16 p39 hu)
   let p41:=fun hu=>k105 hu p40
   let p42:=nn (fun hu=>k19 p38 hu p41)
   let p43:=fun hu=>k206 p42 hu
   let p44:=fun hu=>k339 hu a4
   let p45:=fun hu=>k134 hu p31
   let p46:=nn (fun hu=>k10 p44 p45 hu)
   let p47:=fun hu=>k128 p46 hu
   k36 p34 p43 p47
  have k360:c 37 = 0 → c 12 ≠ 2 → c 0 ≠ 1 → c 15 ≠ 2 → c 43 ≠ 2 → c 21 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k174 hu a0
   let p1:=fun hu=>k150 hu a6
   let p2:=nn (fun hu=>k14 p0 hu p1)
   let p3:=fun hu=>k258 p2 hu
   let p4:=fun hu=>k220 hu a0
   let p5:=nn (fun hu=>k2 p4 a2 hu)
   let p6:=fun hu=>k132 p5 hu
   let p7:=nn (fun hu=>k44 hu p3 p6)
   let p8:=fun hu=>k184 p7 hu
   let p9:=fun hu=>k335 hu a6
   let p10:=nn (fun hu=>k64 p8 hu p9)
   let p11:=fun hu=>k242 hu p10
   let p12:=nn (fun hu=>k26 hu p11 a3)
   let p13:=fun hu=>k109 p12 hu
   let p14:=fun hu=>k346 a0 hu a5 a6
   let p15:=nn (fun hu=>k62 hu p14 a4)
   let p16:=fun hu=>k136 hu p15
   let p17:=fun hu=>k179 hu p15
   let p18:=nn (fun hu=>k16 p17 hu a1)
   let p19:=fun hu=>k203 p18 hu
   let p20:=nn (fun hu=>k32 a5 p19 hu)
   let p21:=fun hu=>k105 hu p20
   let p22:=nn (fun hu=>k19 p16 hu p21)
   let p23:=fun hu=>k206 p22 hu
   let p24:=fun hu=>k339 hu a6
   let p25:=fun hu=>k134 hu p10
   let p26:=nn (fun hu=>k10 p24 p25 hu)
   let p27:=fun hu=>k128 p26 hu
   k36 p13 p23 p27
  have k361:c 15 ≠ 2 → c 14 ≠ 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k350 hu a0 a1 a2 a3
   let p1:=fun hu=>k359 hu a0 a1 a2 a3
   let p2:=fun hu=>k357 hu a0 a1 a2 a3
   let p3:=nn (fun hu=>k63 p1 p2 hu)
   let p4:=fun hu=>k225 hu p3
   let p5:=fun hu=>k343 hu a1 a2 a3
   let p6:=fun hu=>k234 hu a2
   let p7:=fun hu=>k360 hu p4 p0 a0 p5 p6 a3
   let p8:=fun hu=>k150 hu a3
   let p9:=fun hu=>k353 hu p7 p0 p8
   let p10:=fun hu=>k335 hu a3
   let p11:=fun hu=>k355 hu p9 a1 p10
   let p12:=nn (fun hu=>k26 p11 hu a0)
   let p13:=fun hu=>k106 hu a2
   let p14:=nn (fun hu=>k356 hu p12 p5 p13)
   let p15:=fun hu=>k137 p14 hu
   let p16:=nn (fun hu=>k62 hu p15 p5)
   let p17:=fun hu=>k179 hu p16
   let p18:=nn (fun hu=>k16 p17 hu p4)
   let p19:=fun hu=>k116 p18 hu
   let p20:=fun hu=>k102 hu p3
   let p21:=fun hu=>k292 hu p19 p20
   let p22:=fun hu=>k288 hu p21 p20 p7
   let p23:=nn (fun hu=>k2 hu p0 p22)
   let p24:=fun hu=>k211 p23 hu
   let p25:=nn (fun hu=>k39 p24 p21 hu)
   let p26:=fun hu=>k122 p25 hu
   let p27:=fun hu=>k199 p23 hu
   let p28:=fun hu=>k302 hu p26 p27 a1
   let p29:=fun hu=>k290 hu p13 a1 a0
   let p30:=nn (fun hu=>k8 p28 hu p29)
   let p31:=fun hu=>k89 a2 hu
   let p32:=fun hu=>k289 hu p27 p26 a1
   let p33:=nn (fun hu=>k58 p31 hu p32)
   k155 p30 p33
  have k362:c 12 = 1 → c 13 ≠ 1 → c 43 ≠ 2 → c 21 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a2)
   let p2:=fun hu=>k136 hu p1
   let p3:=fun hu=>k203 a0 hu
   let p4:=nn (fun hu=>k32 a3 p3 hu)
   let p5:=fun hu=>k105 hu p4
   k19 p2 a1 p5
  have k363:c 33 ≠ 2 → c 33 ≠ 1 → c 36 ≠ 2 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k50 hu a1 a0)
   let p1:=fun hu=>k77 p0 hu
   let p2:=fun hu=>k347 hu a0 a3
   k53 p1 p2 a2
  have k364:c 25 = 0 → c 0 ≠ 1 → c 26 ≠ 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=nn (fun hu=>k41 p0 hu a2)
   let p2:=fun hu=>k87 p1 hu
   let p3:=fun hu=>k211 hu a0
   let p4:=nn (fun hu=>k2 p3 a1 hu)
   let p5:=fun hu=>k201 p4 hu
   k57 a3 p2 p5
  have k365:c 33 ≠ 2 → c 36 ≠ 2 → c 44 ≠ 0 → c 12 ≠ 1 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k347 hu a0 a4
   let p1:=nn (fun hu=>k53 hu p0 a1)
   let p2:=fun hu=>k115 hu p1
   let p3:=nn (fun hu=>k16 p2 a3 hu)
   let p4:=nn (fun hu=>k363 a0 hu a1 a4)
   let p5:=fun hu=>k101 p4 hu
   let p6:=nn (fun hu=>k63 a2 p5 hu)
   k225 p3 p6
  have k366:c 14 ≠ 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 hu a1
   let p1:=nn (fun hu=>k361 hu a0 a1 a2)
   let p2:=fun hu=>k153 hu p1
   let p3:=nn (fun hu=>k6 p0 hu p2)
   let p4:=fun hu=>k73 p3 hu
   let p5:=fun hu=>k343 hu a0 a1 a2
   let p6:=fun hu=>k234 hu a1
   let p7:=fun hu=>k362 hu p4 p5 p6
   let p8:=fun hu=>k349 hu p7 p6 a2
   let p9:=fun hu=>k351 hu p7 p5
   let p10:=fun hu=>k240 hu p1
   let p11:=nn (fun hu=>k23 hu a0 p10)
   let p12:=fun hu=>k80 hu p11
   let p13:=fun hu=>k209 p3 hu
   let p14:=nn (fun hu=>k8 p12 p13 hu)
   let p15:=fun hu=>k156 p14 hu
   let p16:=fun hu=>k311 hu p12 p15 a0
   let p17:=fun hu=>k312 hu p16
   let p18:=nn (fun hu=>k365 hu p9 p8 p7 p17)
   let p19:=fun hu=>k102 p18 hu
   let p20:=nn (fun hu=>k63 p8 hu p19)
   let p21:=fun hu=>k193 hu p20
   let p22:=fun hu=>k267 hu a2
   let p23:=nn (fun hu=>k48 hu p21 p22)
   let p24:=fun hu=>k141 p23 hu
   let p25:=fun hu=>k170 hu p18
   let p26:=nn (fun hu=>k39 hu p17 p25)
   let p27:=fun hu=>k162 p11 hu
   let p28:=nn (fun hu=>k364 p26 hu p16 p27)
   let p29:=fun hu=>k221 p28 hu
   let p30:=fun hu=>k161 p18 hu
   k55 p24 p29 p30
  have k367:c 33 = 2 → c 44 ≠ 0 → c 0 ≠ 0 → c 28 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k102 a0 hu
   let p1:=nn (fun hu=>k63 a1 hu p0)
   let p2:=fun hu=>k193 hu p1
   let p3:=fun hu=>k267 hu a4
   let p4:=nn (fun hu=>k48 hu p2 p3)
   let p5:=fun hu=>k141 p4 hu
   let p6:=fun hu=>k161 a0 hu
   let p7:=nn (fun hu=>k55 p5 hu p6)
   let p8:=fun hu=>k221 hu p7
   let p9:=nn (fun hu=>k2 a2 p8 hu)
   let p10:=fun hu=>k150 hu a4
   let p11:=fun hu=>k353 hu p5 p8 p10
   let p12:=nn (fun hu=>k44 p11 a3 hu)
   k132 p9 p12
  have k368:c 43 = 2 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 hu a1
   let p1:=fun hu=>k339 hu a2
   let p2:=fun hu=>k340 hu a0 p0 p1
   let p3:=fun hu=>k335 hu a2
   let p4:=nn (fun hu=>k64 hu p2 p3)
   let p5:=fun hu=>k241 hu p4
   let p6:=nn (fun hu=>k343 a0 hu a1 a2)
   let p7:=fun hu=>k239 p6 hu
   let p8:=fun hu=>k71 hu a0
   let p9:=fun hu=>k336 hu p1 p8
   let p10:=fun hu=>k138 hu a0
   let p11:=fun hu=>k341 hu p9 p10 p0
   k26 p5 p7 p11
  have k369:c 12 ≠ 1 → c 0 ≠ 0 → c 25 ≠ 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k368 hu a3 a4
   let p1:=fun hu=>k351 hu a0 p0
   let p2:=fun hu=>k234 hu a3
   let p3:=fun hu=>k349 hu a0 p2 a4
   let p4:=nn (fun hu=>k365 hu p1 p3 a0 a2)
   let p5:=nn (fun hu=>k366 hu a3 a4)
   let p6:=fun hu=>k96 p5 hu
   k367 p4 p3 a1 p6 a4
  have k370:c 13 = 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k339 hu a2
   let p1:=nn (fun hu=>k366 hu a1 a2)
   let p2:=fun hu=>k239 p1 hu
   let p3:=fun hu=>k206 a0 hu
   let p4:=fun hu=>k22 a0 hu
   let p5:=fun hu=>k106 hu a1
   let p6:=fun hu=>k341 hu p3 p4 p5
   let p7:=nn (fun hu=>k26 hu p2 p6)
   let p8:=fun hu=>k241 p7 hu
   let p9:=fun hu=>k335 hu a2
   let p10:=nn (fun hu=>k64 p8 hu p9)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k109 p7 hu
   let p13:=nn (fun hu=>k36 p12 p3 hu)
   let p14:=fun hu=>k128 hu p13
   k10 p0 p11 p14
  have k371:c 25 ≠ 1 → c 29 = 0 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k370 hu a1 a2
   let p1:=fun hu=>k368 hu a1 a2
   let p2:=fun hu=>k234 hu a1
   let p3:=fun hu=>k362 hu p0 p1 p2
   let p4:=nn (fun hu=>k369 p3 hu a0 a1 a2)
   let p5:=fun hu=>k211 p4 hu
   let p6:=nn (fun hu=>k39 p5 a0 hu)
   let p7:=fun hu=>k351 hu p3 p1
   let p8:=fun hu=>k349 hu p3 p2 a2
   let p9:=nn (fun hu=>k365 hu p7 p8 p3 a0)
   k170 p6 p9
  have k372:c 29 = 0 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k371 hu a0 a1)
   let p1:=fun hu=>k169 p0 hu
   let p2:=fun hu=>k370 hu a0 a1
   let p3:=fun hu=>k368 hu a0 a1
   let p4:=fun hu=>k234 hu a0
   let p5:=fun hu=>k362 hu p2 p3 p4
   let p6:=fun hu=>k349 hu p5 p4 a1
   let p7:=nn (fun hu=>k366 hu a0 a1)
   let p8:=fun hu=>k163 p7 hu
   let p9:=nn (fun hu=>k312 p0 hu)
   let p10:=fun hu=>k88 p9 hu
   let p11:=nn (fun hu=>k57 hu p8 p10)
   let p12:=fun hu=>k199 hu p11
   let p13:=fun hu=>k96 p7 hu
   let p14:=fun hu=>k367 hu p6 p12 p13 a1
   let p15:=nn (fun hu=>k50 hu p1 p14)
   let p16:=fun hu=>k159 p15 hu
   let p17:=fun hu=>k212 hu p0
   let p18:=fun hu=>k150 hu a1
   let p19:=fun hu=>k353 hu p16 p17 p18
   let p20:=nn (fun hu=>k2 p12 p17 hu)
   let p21:=fun hu=>k132 p20 hu
   k44 p19 p13 p21
  have k373:c 15 ≠ 2 → c 23 ≠ 2 → c 21 ≠ 0 → c 15 ≠ 0 → c 28 = 1 → c 43 ≠ 2 → c 25 ≠ 2 → c 12 ≠ 1 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k314 hu a2 a7 a6 a5 a8 a4 a0
   let p1:=nn (fun hu=>k26 a3 hu a0)
   let p2:=fun hu=>k110 p1 hu
   k36 p0 p2 a1
  have k374:c 13 ≠ 1 → c 21 ≠ 0 → c 15 ≠ 0 → c 28 = 1 → c 43 ≠ 2 → c 25 = 1 → c 12 ≠ 1 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k312 a5 hu)
   let p1:=fun hu=>k96 hu a3
   let p2:=fun hu=>k354 hu a0 a4
   let p3:=fun hu=>k40 a5 hu
   let p4:=nn (fun hu=>k373 hu p2 a1 a2 a3 a4 p3 a6 a7)
   let p5:=fun hu=>k240 hu p4
   let p6:=nn (fun hu=>k23 hu p1 p5)
   let p7:=fun hu=>k80 hu p6
   let p8:=nn (fun hu=>k311 p0 p7 hu p1)
   let p9:=fun hu=>k91 hu p8
   let p10:=nn (fun hu=>k46 a7 hu p9)
   let p11:=fun hu=>k107 hu p10
   let p12:=fun hu=>k153 hu p4
   let p13:=nn (fun hu=>k6 hu p11 p12)
   let p14:=fun hu=>k72 p13 hu
   let p15:=fun hu=>k235 hu p10
   let p16:=nn (fun hu=>k32 a1 p15 hu)
   let p17:=fun hu=>k105 hu p16
   k19 p14 a0 p17
  have k375:c 21 ≠ 0 → c 15 ≠ 0 → c 29 ≠ 0 → c 28 = 1 → c 43 ≠ 2 → c 25 = 1 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k374 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k137 p0 hu
   let p2:=nn (fun hu=>k62 hu p1 a4)
   let p3:=fun hu=>k179 hu p2
   let p4:=fun hu=>k104 p0 hu
   let p5:=nn (fun hu=>k32 a0 p4 hu)
   let p6:=fun hu=>k204 hu p5
   k16 p3 a6 p6
  have k376:c 40 = 2 → c 27 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k178 hu a0
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k146 hu p2
   let p4:=fun hu=>k91 hu a0
   let p5:=nn (fun hu=>k46 a2 hu p4)
   let p6:=fun hu=>k67 hu p5
   k42 p3 p6 a1
  have k377:c 28 = 1 → c 33 ≠ 2 → c 25 = 1 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k40 a2 hu
   let p1:=nn (fun hu=>k312 a2 hu)
   let p2:=fun hu=>k45 hu a0
   let p3:=fun hu=>k96 hu a0
   let p4:=fun hu=>k335 hu a4
   let p5:=fun hu=>k355 hu p2 p3 p4
   let p6:=fun hu=>k372 hu a4
   let p7:=fun hu=>k279 hu
   let p8:=nn (fun hu=>k292 a2 hu a1)
   let p9:=fun hu=>k118 hu p8
   let p10:=nn (fun hu=>k29 p7 p9 hu)
   let p11:=fun hu=>k76 p10 hu
   let p12:=nn (fun hu=>k375 hu p5 p6 a0 p11 a2 a3)
   let p13:=fun hu=>k271 p12 hu
   let p14:=fun hu=>k169 a2 hu
   let p15:=nn (fun hu=>k50 hu p14 a1)
   let p16:=fun hu=>k100 p15 hu
   let p17:=fun hu=>k202 hu p12
   let p18:=nn (fun hu=>k16 p17 a3 hu)
   let p19:=fun hu=>k225 p18 hu
   let p20:=nn (fun hu=>k63 p16 hu p19)
   let p21:=fun hu=>k227 hu p20
   let p22:=nn (fun hu=>k61 p13 p21 hu)
   let p23:=fun hu=>k191 hu p22
   let p24:=fun hu=>k376 hu p23 p6
   let p25:=nn (fun hu=>k311 p1 hu p24 p3)
   let p26:=fun hu=>k80 p25 hu
   let p27:=nn (fun hu=>k23 p26 p3 hu)
   let p28:=fun hu=>k240 p27 hu
   let p29:=fun hu=>k131 hu a0
   let p30:=nn (fun hu=>k326 p0 hu p28 p24 p6 p29 p3)
   let p31:=nn (fun hu=>k26 p5 hu p28)
   k152 p30 p31
  have k378:c 21 = 0 → c 42 ≠ 2 → c 44 ≠ 0 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=nn (fun hu=>k61 p0 hu a1)
   let p2:=fun hu=>k227 p1 hu
   let p3:=fun hu=>k202 hu a0
   let p4:=nn (fun hu=>k16 p3 a3 hu)
   let p5:=fun hu=>k225 p4 hu
   k63 a2 p2 p5
  have k379:c 33 ≠ 2 → c 25 = 1 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k312 a1 hu)
   let p1:=fun hu=>k212 hu a1
   let p2:=fun hu=>k169 a1 hu
   let p3:=nn (fun hu=>k50 hu p2 a0)
   let p4:=fun hu=>k159 p3 hu
   let p5:=fun hu=>k150 hu a3
   let p6:=fun hu=>k353 hu p4 p1 p5
   let p7:=fun hu=>k377 hu a0 a1 a2 a3
   let p8:=nn (fun hu=>k44 p6 p7 hu)
   let p9:=fun hu=>k132 hu p8
   let p10:=nn (fun hu=>k2 hu p1 p9)
   let p11:=fun hu=>k199 p10 hu
   let p12:=fun hu=>k88 p0 hu
   let p13:=nn (fun hu=>k57 p11 hu p12)
   let p14:=fun hu=>k163 hu p13
   let p15:=fun hu=>k97 hu p8
   let p16:=nn (fun hu=>k23 hu p14 p15)
   let p17:=fun hu=>k80 hu p16
   let p18:=nn (fun hu=>k311 p0 p17 hu p14)
   let p19:=fun hu=>k372 hu a3
   let p20:=nn (fun hu=>k376 p18 hu p19)
   let p21:=fun hu=>k191 p20 hu
   let p22:=fun hu=>k100 p3 hu
   let p23:=fun hu=>k378 hu p21 p22 a2
   let p24:=fun hu=>k68 p20 hu
   let p25:=nn (fun hu=>k46 p19 hu p24)
   let p26:=fun hu=>k235 hu p25
   let p27:=nn (fun hu=>k32 p23 p26 hu)
   let p28:=fun hu=>k204 hu p27
   let p29:=nn (fun hu=>k16 hu a2 p28)
   let p30:=fun hu=>k179 p29 hu
   let p31:=fun hu=>k279 hu
   let p32:=nn (fun hu=>k292 a1 hu a0)
   let p33:=fun hu=>k118 hu p32
   let p34:=nn (fun hu=>k29 p31 p33 hu)
   let p35:=fun hu=>k76 p34 hu
   let p36:=nn (fun hu=>k62 p30 hu p35)
   let p37:=fun hu=>k137 hu p36
   let p38:=fun hu=>k105 hu p27
   let p39:=nn (fun hu=>k19 hu p37 p38)
   let p40:=fun hu=>k72 hu p39
   let p41:=fun hu=>k274 hu
   let p42:=fun hu=>k196 hu p0
   let p43:=nn (fun hu=>k30 hu p41 p42)
   let p44:=fun hu=>k218 hu p43
   let p45:=fun hu=>k166 hu p13
   let p46:=nn (fun hu=>k12 p44 p45 hu)
   let p47:=fun hu=>k114 hu p46
   let p48:=nn (fun hu=>k8 p17 hu p47)
   let p49:=fun hu=>k209 hu p48
   let p50:=nn (fun hu=>k6 p40 p49 hu)
   let p51:=fun hu=>k335 hu a3
   let p52:=fun hu=>k355 hu p6 p14 p51
   let p53:=fun hu=>k354 hu p37 p35
   let p54:=fun hu=>k352 hu p53 p37 p40
   let p55:=nn (fun hu=>k26 p52 p54 hu)
   k153 p50 p55
  have k380:c 21 ≠ 0 → c 29 = 1 → c 25 = 1 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k379 hu a2 a3 a4)
   let p1:=fun hu=>k349 hu a3 a0 a4
   let p2:=fun hu=>k235 hu a1
   let p3:=nn (fun hu=>k32 a0 p2 hu)
   let p4:=fun hu=>k204 hu p3
   let p5:=nn (fun hu=>k16 hu a3 p4)
   let p6:=fun hu=>k179 p5 hu
   let p7:=fun hu=>k102 p0 hu
   let p8:=nn (fun hu=>k63 p1 hu p7)
   let p9:=fun hu=>k193 hu p8
   let p10:=fun hu=>k267 hu a4
   let p11:=nn (fun hu=>k48 hu p9 p10)
   let p12:=fun hu=>k141 p11 hu
   let p13:=fun hu=>k329 p0 hu p7 p12 p10
   let p14:=nn (fun hu=>k62 p6 hu p13)
   let p15:=fun hu=>k137 hu p14
   let p16:=fun hu=>k354 hu p15 p13
   let p17:=fun hu=>k105 hu p3
   let p18:=nn (fun hu=>k19 hu p15 p17)
   let p19:=fun hu=>k72 hu p18
   let p20:=fun hu=>k352 hu p16 p15 p19
   let p21:=fun hu=>k107 hu a1
   let p22:=nn (fun hu=>k6 p19 p21 hu)
   let p23:=fun hu=>k153 p22 hu
   let p24:=nn (fun hu=>k26 hu p20 p23)
   let p25:=fun hu=>k212 hu a2
   let p26:=fun hu=>k150 hu a4
   let p27:=fun hu=>k353 hu p12 p25 p26
   let p28:=fun hu=>k335 hu a4
   let p29:=nn (fun hu=>k355 p24 p27 hu p28)
   let p30:=fun hu=>k96 p29 hu
   let p31:=nn (fun hu=>k367 p0 p1 hu p30 a4)
   let p32:=fun hu=>k163 p29 hu
   let p33:=nn (fun hu=>k312 a2 hu)
   let p34:=fun hu=>k88 p33 hu
   let p35:=nn (fun hu=>k57 hu p32 p34)
   k199 p31 p35
  have k381:c 1 = 2 → c 23 ≠ 2 → c 15 ≠ 1 → c 13 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k26 hu a2 p0)
   let p2:=fun hu=>k109 p1 hu
   let p3:=fun hu=>k74 a0 hu
   let p4:=nn (fun hu=>k19 a3 hu p3)
   let p5:=fun hu=>k206 p4 hu
   k36 p2 p5 a1
  have k382:c 27 = 2 → c 25 = 1 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k372 hu a3
   let p1:=fun hu=>k68 a0 hu
   let p2:=nn (fun hu=>k46 p0 hu p1)
   let p3:=nn (fun hu=>k380 hu p2 a1 a2 a3)
   let p4:=fun hu=>k191 a0 hu
   let p5:=nn (fun hu=>k378 p3 p4 hu a2)
   let p6:=fun hu=>k192 hu p5
   let p7:=fun hu=>k267 hu a3
   let p8:=nn (fun hu=>k48 p6 hu p7)
   let p9:=fun hu=>k142 p8 hu
   let p10:=nn (fun hu=>k379 hu a1 a2 a3)
   let p11:=fun hu=>k161 p10 hu
   let p12:=nn (fun hu=>k55 hu p9 p11)
   let p13:=fun hu=>k174 hu p12
   let p14:=fun hu=>k150 hu a3
   let p15:=nn (fun hu=>k14 p13 hu p14)
   let p16:=fun hu=>k258 p15 hu
   let p17:=fun hu=>k220 hu p12
   let p18:=fun hu=>k212 hu a1
   let p19:=nn (fun hu=>k2 p17 p18 hu)
   let p20:=fun hu=>k132 p19 hu
   let p21:=nn (fun hu=>k44 hu p16 p20)
   let p22:=fun hu=>k95 hu p21
   let p23:=fun hu=>k107 hu p2
   let p24:=fun hu=>k339 hu a3
   let p25:=fun hu=>k184 p21 hu
   let p26:=fun hu=>k335 hu a3
   let p27:=nn (fun hu=>k64 p25 hu p26)
   let p28:=fun hu=>k134 hu p27
   let p29:=nn (fun hu=>k10 p24 p28 hu)
   let p30:=fun hu=>k128 p29 hu
   let p31:=fun hu=>k242 hu p27
   let p32:=fun hu=>k103 hu p3
   let p33:=fun hu=>k381 hu p30 p31 p32
   let p34:=nn (fun hu=>k6 hu p23 p33)
   let p35:=fun hu=>k208 p34 hu
   let p36:=fun hu=>k278 hu
   let p37:=fun hu=>k147 a0 hu
   let p38:=nn (fun hu=>k56 hu p36 p37)
   let p39:=fun hu=>k177 p38 hu
   let p40:=fun hu=>k90 p2 hu
   let p41:=nn (fun hu=>k58 p39 p40 hu)
   let p42:=fun hu=>k156 hu p41
   let p43:=nn (fun hu=>k8 p35 hu p42)
   let p44:=fun hu=>k81 p43 hu
   let p45:=fun hu=>k151 p34 hu
   let p46:=nn (fun hu=>k26 p45 p31 hu)
   let p47:=fun hu=>k240 hu p46
   k23 p22 p44 p47
  have k383:c 42 ≠ 2 → c 42 ≠ 0 → c 27 ≠ 2 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k294 hu a0 a3
   let p1:=nn (fun hu=>k61 a1 hu a0)
   let p2:=fun hu=>k190 hu p1
   k42 p0 p2 a2
  have k384:c 14 = 1 → c 44 ≠ 0 → c 33 = 2 → c 39 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k96 a0 hu
   let p1:=nn (fun hu=>k367 a2 a1 hu p0 a4)
   let p2:=fun hu=>k163 a0 hu
   let p3:=nn (fun hu=>k57 hu p2 a3)
   k199 p1 p3
  have k385:c 30 = 0 → c 40 ≠ 2 → c 33 = 2 → c 26 = 2 → c 0 ≠ 1 → c 25 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k192 a0 hu
   let p1:=fun hu=>k88 a3 hu
   let p2:=fun hu=>k384 hu p0 a2 p1 a6
   let p3:=nn (fun hu=>k311 a3 hu a1 p2)
   let p4:=fun hu=>k80 p3 hu
   let p5:=nn (fun hu=>k23 p4 p2 hu)
   let p6:=fun hu=>k240 p5 hu
   let p7:=fun hu=>k372 hu a6
   let p8:=nn (fun hu=>k326 a5 hu p6 a1 p7 a4 p2)
   let p9:=fun hu=>k141 a0 hu
   let p10:=fun hu=>k150 hu a6
   let p11:=fun hu=>k353 hu p9 a4 p10
   let p12:=fun hu=>k335 hu a6
   let p13:=fun hu=>k355 hu p11 p2 p12
   let p14:=nn (fun hu=>k26 p13 hu p6)
   k152 p8 p14
  have k386:c 25 = 1 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k99 hu a2
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k382 hu a0 a1 a2
   let p5:=fun hu=>k372 hu a2
   let p6:=fun hu=>k376 hu p4 p5
   let p7:=nn (fun hu=>k379 hu a0 a1 a2)
   let p8:=nn (fun hu=>k312 a0 hu)
   let p9:=fun hu=>k212 hu a0
   let p10:=fun hu=>k40 a0 hu
   let p11:=fun hu=>k385 hu p6 p7 p8 p9 p10 a2
   let p12:=fun hu=>k267 hu a2
   let p13:=nn (fun hu=>k48 p11 hu p12)
   let p14:=fun hu=>k216 hu p13
   let p15:=nn (fun hu=>k15 p3 p14 hu)
   let p16:=fun hu=>k246 p15 hu
   let p17:=fun hu=>k193 p13 hu
   let p18:=fun hu=>k102 p7 hu
   let p19:=nn (fun hu=>k63 hu p17 p18)
   let p20:=fun hu=>k226 hu p19
   k383 p16 p20 p4 p3
  have k387:c 28 = 0 → c 3 ≠ 2 → c 1 ≠ 1 → c 13 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k95 hu a0
   let p1:=fun hu=>k339 hu a4
   let p2:=fun hu=>k184 a0 hu
   let p3:=fun hu=>k335 hu a4
   let p4:=nn (fun hu=>k64 p2 hu p3)
   let p5:=fun hu=>k134 hu p4
   let p6:=nn (fun hu=>k10 p1 p5 hu)
   let p7:=fun hu=>k128 p6 hu
   let p8:=fun hu=>k242 hu p4
   let p9:=fun hu=>k381 hu p7 p8 a3
   let p10:=nn (fun hu=>k6 hu a2 p9)
   let p11:=fun hu=>k208 p10 hu
   let p12:=nn (fun hu=>k8 p11 hu a1)
   let p13:=fun hu=>k81 p12 hu
   let p14:=fun hu=>k151 p10 hu
   let p15:=nn (fun hu=>k26 p14 p8 hu)
   let p16:=fun hu=>k240 hu p15
   k23 p0 p13 p16
  have k388:c 14 = 1 → c 3 ≠ 2 → c 1 ≠ 1 → c 13 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k339 hu a4
   let p1:=fun hu=>k81 hu a0
   let p2:=nn (fun hu=>k8 hu p1 a1)
   let p3:=fun hu=>k208 hu p2
   let p4:=nn (fun hu=>k6 p3 a2 hu)
   let p5:=fun hu=>k239 a0 hu
   let p6:=nn (fun hu=>k381 p4 hu p5 a3)
   let p7:=fun hu=>k128 hu p6
   let p8:=nn (fun hu=>k10 p0 hu p7)
   let p9:=fun hu=>k153 p4 hu
   let p10:=nn (fun hu=>k26 hu p5 p9)
   let p11:=fun hu=>k241 p10 hu
   let p12:=fun hu=>k335 hu a4
   let p13:=nn (fun hu=>k64 p11 hu p12)
   k134 p8 p13
  have k389:c 37 = 0 → c 14 ≠ 1 → c 28 ≠ 0 → c 3 ≠ 2 → c 40 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k174 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a5)
   let p2:=fun hu=>k258 p1 hu
   let p3:=nn (fun hu=>k44 a2 p2 hu)
   let p4:=fun hu=>k97 hu p3
   let p5:=nn (fun hu=>k23 hu a1 p4)
   let p6:=fun hu=>k220 hu a0
   let p7:=fun hu=>k132 hu p3
   let p8:=nn (fun hu=>k2 p6 hu p7)
   let p9:=fun hu=>k200 p8 hu
   k344 p5 p9 a3 a1 a4
  have k390:c 14 = 0 → c 0 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 1 → c 8 ≠ 0 → c 3 ≠ 2 → c 40 ≠ 0 → c 25 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k344 a0 hu a5 a3 a6)
   let p1:=fun hu=>k200 hu p0
   let p2:=nn (fun hu=>k2 hu p1 a1)
   let p3:=nn (fun hu=>k287 a0 a2 a4 a5 hu)
   let p4:=fun hu=>k122 hu p3
   let p5:=nn (fun hu=>k39 hu a7 p4)
   k211 p2 p5
  have k391:c 44 = 0 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k99 hu a2
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k171 hu p2
   let p4:=fun hu=>k192 hu a0
   let p5:=fun hu=>k267 hu a2
   let p6:=nn (fun hu=>k48 p4 hu p5)
   let p7:=fun hu=>k216 hu p6
   let p8:=nn (fun hu=>k15 p3 p7 hu)
   let p9:=fun hu=>k246 p8 hu
   let p10:=fun hu=>k226 hu a0
   let p11:=nn (fun hu=>k383 p9 p10 hu p3)
   let p12:=fun hu=>k386 hu a1 a2
   let p13:=fun hu=>k278 hu
   let p14:=fun hu=>k147 p11 hu
   let p15:=nn (fun hu=>k56 hu p13 p14)
   let p16:=fun hu=>k177 p15 hu
   let p17:=fun hu=>k372 hu a2
   let p18:=fun hu=>k68 p11 hu
   let p19:=nn (fun hu=>k46 p17 hu p18)
   let p20:=fun hu=>k90 p19 hu
   let p21:=nn (fun hu=>k58 p16 p20 hu)
   let p22:=fun hu=>k156 hu p21
   let p23:=fun hu=>k107 hu p19
   let p24:=nn (fun hu=>k349 a0 a1 hu a2)
   let p25:=fun hu=>k103 hu p24
   let p26:=fun hu=>k388 hu p22 p23 p25 a2
   let p27:=fun hu=>k387 hu p22 p23 p25 a2
   let p28:=fun hu=>k150 hu a2
   let p29:=fun hu=>k389 hu p26 p27 p22 p16 p28
   let p30:=fun hu=>k142 p6 hu
   let p31:=nn (fun hu=>k55 p29 p30 hu)
   let p32:=fun hu=>k161 hu p31
   let p33:=fun hu=>k222 hu p31
   let p34:=fun hu=>k286 hu p21 p26
   let p35:=fun hu=>k280 hu
   let p36:=fun hu=>k188 hu p21
   let p37:=nn (fun hu=>k13 hu p35 p36)
   let p38:=fun hu=>k229 hu p37
   let p39:=fun hu=>k390 hu p33 p34 p26 p38 p22 p16 p12
   let p40:=nn (fun hu=>k23 p39 p26 hu)
   let p41:=fun hu=>k240 p40 hu
   let p42:=nn (fun hu=>k293 p11 p12 p32 hu p26 p29 p41)
   let p43:=fun hu=>k97 p40 hu
   let p44:=nn (fun hu=>k44 p27 hu p43)
   k131 p42 p44
  have k392:c 13 ≠ 0 → c 14 = 2 → c 14 ≠ 1 → c 43 ≠ 0 → c 13 ≠ 2 → c 1 ≠ 1 → c 42 ≠ 2 → c 27 ≠ 0 → c 3 ≠ 2 → c 40 ≠ 0 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k240 a1 hu
   let p1:=nn (fun hu=>k19 a0 hu a4)
   let p2:=fun hu=>k137 p1 hu
   let p3:=nn (fun hu=>k62 a3 p2 hu)
   let p4:=fun hu=>k387 hu a8 a5 a0 a10
   let p5:=fun hu=>k97 a1 hu
   let p6:=nn (fun hu=>k44 p4 hu p5)
   let p7:=fun hu=>k131 hu p6
   let p8:=fun hu=>k150 hu a10
   let p9:=fun hu=>k389 hu a2 p4 a8 a9 p8
   let p10:=fun hu=>k267 hu a10
   k337 a6 p0 a7 p3 p7 a2 p9 p10
  have k393:c 28 ≠ 0 → c 0 ≠ 1 → c 1 ≠ 0 → c 13 ≠ 1 → c 15 ≠ 2 → c 14 ≠ 1 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k335 hu a7
   let p1:=fun hu=>k355 hu a0 a5 p0
   let p2:=nn (fun hu=>k26 p1 hu a4)
   let p3:=nn (fun hu=>k352 p2 hu a3 a2)
   let p4:=fun hu=>k372 hu a7
   let p5:=nn (fun hu=>k376 a6 hu p4)
   let p6:=fun hu=>k191 p5 hu
   let p7:=fun hu=>k43 hu p5
   let p8:=fun hu=>k156 hu a6
   let p9:=fun hu=>k59 hu a6
   let p10:=fun hu=>k150 hu a7
   let p11:=fun hu=>k389 hu a5 a0 p8 p9 p10
   let p12:=fun hu=>k267 hu a7
   let p13:=fun hu=>k337 p6 a4 p7 hu a1 a5 p11 p12
   k354 p3 a3 p13
  have k394:c 0 ≠ 1 → c 1 ≠ 0 → c 13 ≠ 1 → c 15 ≠ 2 → c 14 ≠ 1 → c 21 ≠ 0 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k393 hu a0 a1 a2 a3 a4 a6 a7)
   let p1:=fun hu=>k150 hu a7
   let p2:=nn (fun hu=>k353 p0 hu a0 p1)
   let p3:=fun hu=>k372 hu a7
   let p4:=fun hu=>k91 hu a6
   let p5:=nn (fun hu=>k46 p3 hu p4)
   let p6:=fun hu=>k235 hu p5
   let p7:=nn (fun hu=>k32 a5 p6 hu)
   let p8:=fun hu=>k204 hu p7
   let p9:=fun hu=>k184 p0 hu
   let p10:=fun hu=>k335 hu a7
   let p11:=nn (fun hu=>k64 p9 hu p10)
   let p12:=fun hu=>k339 hu a7
   let p13:=fun hu=>k340 p11 hu a1 p12
   k360 p2 p8 a0 a3 p13 a5 a7
  have k395:c 14 = 2 → c 14 ≠ 1 → c 43 ≠ 0 → c 21 ≠ 0 → c 40 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k372 hu a5
   let p1:=fun hu=>k91 hu a4
   let p2:=nn (fun hu=>k46 p0 hu p1)
   let p3:=fun hu=>k235 hu p2
   let p4:=nn (fun hu=>k32 a3 p3 hu)
   let p5:=fun hu=>k105 hu p4
   let p6:=fun hu=>k107 hu p2
   let p7:=nn (fun hu=>k376 a4 hu p0)
   let p8:=fun hu=>k191 p7 hu
   let p9:=fun hu=>k43 hu p7
   let p10:=fun hu=>k82 hu a0
   let p11:=fun hu=>k59 hu a4
   let p12:=nn (fun hu=>k392 hu a0 a1 a2 p5 p6 p8 p9 p10 p11 a5)
   let p13:=fun hu=>k72 hu p12
   let p14:=fun hu=>k20 p12 hu
   let p15:=fun hu=>k240 a0 hu
   let p16:=nn (fun hu=>k394 hu p13 p14 p15 a1 a3 a4 a5)
   let p17:=fun hu=>k131 p16 hu
   let p18:=fun hu=>k97 a0 hu
   let p19:=nn (fun hu=>k44 hu p17 p18)
   let p20:=fun hu=>k184 p19 hu
   let p21:=fun hu=>k348 hu p16 a3 a5
   let p22:=nn (fun hu=>k62 a2 p21 hu)
   let p23:=fun hu=>k339 hu a5
   let p24:=fun hu=>k340 hu p22 p13 p23
   let p25:=fun hu=>k335 hu a5
   k64 p20 p24 p25
  have k396:c 14 ≠ 1 → c 40 = 2 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k372 hu a3
   let p1:=nn (fun hu=>k376 a1 hu p0)
   let p2:=fun hu=>k191 p1 hu
   let p3:=fun hu=>k391 hu a2 a3
   let p4:=fun hu=>k378 hu p2 p3 a2
   let p5:=fun hu=>k91 hu a1
   let p6:=nn (fun hu=>k46 p0 hu p5)
   let p7:=fun hu=>k235 hu p6
   let p8:=nn (fun hu=>k32 p4 p7 hu)
   let p9:=fun hu=>k204 hu p8
   let p10:=nn (fun hu=>k16 hu a2 p9)
   let p11:=fun hu=>k179 p10 hu
   let p12:=fun hu=>k395 hu a0 p11 p4 a1 a3
   let p13:=nn (fun hu=>k23 hu a0 p12)
   let p14:=fun hu=>k286 hu a1 a0
   let p15:=fun hu=>k280 hu
   let p16:=fun hu=>k188 hu a1
   let p17:=nn (fun hu=>k13 hu p15 p16)
   let p18:=fun hu=>k229 hu p17
   let p19:=fun hu=>k156 hu a1
   let p20:=fun hu=>k59 hu a1
   let p21:=fun hu=>k386 hu a2 a3
   let p22:=nn (fun hu=>k390 p13 hu p14 a0 p18 p19 p20 p21)
   let p23:=fun hu=>k95 p13 hu
   let p24:=fun hu=>k150 hu a3
   let p25:=fun hu=>k389 hu a0 p23 p19 p20 p24
   let p26:=nn (fun hu=>k288 p22 p21 hu p25)
   let p27:=fun hu=>k102 p26 hu
   let p28:=fun hu=>k267 hu a3
   let p29:=fun hu=>k329 p26 hu p27 p25 p28
   let p30:=nn (fun hu=>k62 p11 hu p29)
   let p31:=fun hu=>k137 hu p30
   let p32:=fun hu=>k105 hu p8
   let p33:=nn (fun hu=>k19 hu p31 p32)
   let p34:=fun hu=>k72 hu p33
   let p35:=fun hu=>k107 hu p6
   let p36:=fun hu=>k354 hu p31 p29
   let p37:=fun hu=>k238 p13 hu
   let p38:=fun hu=>k4 hu p22
   let p39:=nn (fun hu=>k367 p26 p3 p38 hu a3)
   let p40:=nn (fun hu=>k287 p13 p14 p18 p19 hu)
   let p41:=fun hu=>k122 hu p40
   let p42:=nn (fun hu=>k373 hu p36 p4 p37 p39 p29 p41 a2 p0)
   let p43:=fun hu=>k153 hu p42
   k6 p34 p35 p43
  have k397:c 40 = 2 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k396 hu a0 a1 a2)
   let p1:=fun hu=>k239 p0 hu
   let p2:=fun hu=>k156 hu a0
   let p3:=fun hu=>k372 hu a2
   let p4:=fun hu=>k91 hu a0
   let p5:=nn (fun hu=>k46 p3 hu p4)
   let p6:=fun hu=>k107 hu p5
   let p7:=nn (fun hu=>k388 p0 p2 p6 hu a2)
   let p8:=fun hu=>k72 hu p7
   let p9:=nn (fun hu=>k6 p8 p6 hu)
   let p10:=fun hu=>k153 p9 hu
   let p11:=nn (fun hu=>k26 hu p1 p10)
   let p12:=fun hu=>k241 p11 hu
   let p13:=fun hu=>k335 hu a2
   let p14:=nn (fun hu=>k64 p12 hu p13)
   let p15:=fun hu=>k339 hu a2
   let p16:=fun hu=>k340 p14 hu p8 p15
   let p17:=fun hu=>k351 hu a1 p16
   let p18:=fun hu=>k391 hu a1 a2
   let p19:=fun hu=>k386 hu a1 a2
   let p20:=nn (fun hu=>k365 hu p17 p18 a1 p19)
   let p21:=fun hu=>k96 p0 hu
   let p22:=nn (fun hu=>k367 p20 p18 hu p21 a2)
   let p23:=fun hu=>k211 p22 hu
   let p24:=fun hu=>k170 hu p20
   k39 p23 p19 p24
  have k398:c 33 = 2 → c 28 ≠ 1 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k391 hu a2 a3
   let p1:=fun hu=>k386 hu a2 a3
   let p2:=fun hu=>k170 hu a0
   let p3:=nn (fun hu=>k39 hu p1 p2)
   let p4:=fun hu=>k211 hu p3
   k367 a0 p0 p4 a1 a3
  have k399:c 13 = 0 → c 43 = 2 → c 15 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k72 hu a0
   let p1:=fun hu=>k339 hu a3
   let p2:=fun hu=>k340 hu a1 p0 p1
   let p3:=fun hu=>k335 hu a3
   let p4:=nn (fun hu=>k64 hu p2 p3)
   let p5:=fun hu=>k241 hu p4
   let p6:=fun hu=>k71 hu a1
   let p7:=fun hu=>k336 hu p1 p6
   let p8:=fun hu=>k21 a0 hu
   let p9:=fun hu=>k341 hu p7 p8 p0
   k26 p5 a2 p9
  have k400:c 14 = 1 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k372 hu a2
   let p1:=fun hu=>k96 a0 hu
   let p2:=fun hu=>k398 hu p1 a1 a2
   let p3:=fun hu=>k391 hu a1 a2
   let p4:=fun hu=>k386 hu a1 a2
   let p5:=nn (fun hu=>k365 p2 hu p3 a1 p4)
   let p6:=nn (fun hu=>k351 p5 a1 hu)
   let p7:=fun hu=>k239 a0 hu
   let p8:=fun hu=>k399 hu p6 p7 a2
   let p9:=fun hu=>k138 hu p6
   let p10:=nn (fun hu=>k19 p8 hu p9)
   let p11:=fun hu=>k73 hu p10
   let p12:=fun hu=>k117 hu p5
   let p13:=nn (fun hu=>k16 hu a1 p12)
   let p14:=fun hu=>k202 p13 hu
   let p15:=fun hu=>k295 hu p11 p14 p9
   let p16:=nn (fun hu=>k46 p0 hu p15)
   let p17:=fun hu=>k90 p16 hu
   let p18:=fun hu=>k397 hu a1 a2
   let p19:=nn (fun hu=>k58 hu p17 p18)
   let p20:=fun hu=>k177 hu p19
   let p21:=fun hu=>k278 hu
   let p22:=fun hu=>k104 p10 hu
   let p23:=nn (fun hu=>k32 p14 p22 hu)
   let p24:=fun hu=>k273 p23 hu
   let p25:=fun hu=>k284 hu
   let p26:=fun hu=>k99 hu a2
   let p27:=nn (fun hu=>k31 hu p25 p26)
   let p28:=fun hu=>k171 hu p27
   let p29:=fun hu=>k294 hu p24 p28
   let p30:=fun hu=>k67 hu p16
   let p31:=nn (fun hu=>k42 p29 p30 hu)
   let p32:=fun hu=>k147 p31 hu
   k56 p20 p21 p32
  have k401:c 13 = 1 → c 21 ≠ 0 → c 13 ≠ 2 → c 40 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k372 hu a4
   let p1:=fun hu=>k73 hu a0
   let p2:=fun hu=>k295 hu p1 a1 a2
   let p3:=nn (fun hu=>k46 p0 hu p2)
   let p4:=fun hu=>k90 p3 hu
   let p5:=nn (fun hu=>k58 hu p4 a3)
   let p6:=fun hu=>k177 hu p5
   let p7:=fun hu=>k278 hu
   let p8:=fun hu=>k104 a0 hu
   let p9:=nn (fun hu=>k32 a1 p8 hu)
   let p10:=fun hu=>k273 p9 hu
   let p11:=fun hu=>k284 hu
   let p12:=fun hu=>k99 hu a4
   let p13:=nn (fun hu=>k31 hu p11 p12)
   let p14:=fun hu=>k171 hu p13
   let p15:=fun hu=>k294 hu p10 p14
   let p16:=fun hu=>k67 hu p3
   let p17:=nn (fun hu=>k42 p15 p16 hu)
   let p18:=fun hu=>k147 p17 hu
   k56 p6 p7 p18
  have k402:c 36 = 2 → c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k117 hu a0
   let p1:=nn (fun hu=>k16 hu a1 p0)
   let p2:=fun hu=>k202 p1 hu
   let p3:=fun hu=>k372 hu a2
   let p4:=nn (fun hu=>k351 a0 a1 hu)
   let p5:=fun hu=>k138 hu p4
   let p6:=fun hu=>k397 hu a1 a2
   let p7:=fun hu=>k401 hu p2 p5 p6 a2
   let p8:=nn (fun hu=>k19 hu p7 p5)
   let p9:=nn (fun hu=>k399 p8 p4 hu a2)
   let p10:=fun hu=>k152 hu p9
   let p11:=fun hu=>k295 hu p10 p2 p5
   let p12:=nn (fun hu=>k46 p3 hu p11)
   let p13:=fun hu=>k235 hu p12
   let p14:=nn (fun hu=>k32 p2 p13 hu)
   let p15:=fun hu=>k273 p14 hu
   let p16:=fun hu=>k284 hu
   let p17:=fun hu=>k99 hu a2
   let p18:=nn (fun hu=>k31 hu p16 p17)
   let p19:=fun hu=>k171 hu p18
   let p20:=fun hu=>k294 hu p15 p19
   let p21:=fun hu=>k67 hu p12
   let p22:=nn (fun hu=>k42 p20 p21 hu)
   let p23:=fun hu=>k90 p12 hu
   let p24:=nn (fun hu=>k58 hu p23 p6)
   let p25:=fun hu=>k177 hu p24
   let p26:=fun hu=>k278 hu
   let p27:=nn (fun hu=>k56 p25 p26 hu)
   k147 p22 p27
  have k403:c 12 ≠ 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k402 hu a0 a1
   let p1:=fun hu=>k391 hu a0 a1
   let p2:=fun hu=>k386 hu a0 a1
   let p3:=nn (fun hu=>k365 hu p0 p1 a0 p2)
   let p4:=fun hu=>k170 hu p3
   let p5:=nn (fun hu=>k39 hu p2 p4)
   let p6:=nn (fun hu=>k398 p3 hu a0 a1)
   let p7:=fun hu=>k131 hu p6
   let p8:=fun hu=>k102 p3 hu
   let p9:=nn (fun hu=>k63 p1 hu p8)
   let p10:=fun hu=>k193 hu p9
   let p11:=fun hu=>k267 hu a1
   let p12:=nn (fun hu=>k48 hu p10 p11)
   let p13:=fun hu=>k397 hu a0 a1
   let p14:=fun hu=>k385 p12 p13 p3 hu p7 p4 a1
   let p15:=nn (fun hu=>k364 p5 p7 p14 hu)
   let p16:=fun hu=>k162 hu p15
   let p17:=fun hu=>k400 hu a0 a1
   let p18:=nn (fun hu=>k23 p16 p17 hu)
   let p19:=fun hu=>k240 p18 hu
   let p20:=fun hu=>k372 hu a1
   let p21:=nn (fun hu=>k326 p4 hu p19 p13 p20 p7 p17)
   let p22:=fun hu=>k45 hu p6
   let p23:=fun hu=>k335 hu a1
   let p24:=fun hu=>k355 hu p22 p17 p23
   let p25:=nn (fun hu=>k26 p24 hu p19)
   k152 p21 p25
  have k404:c 42 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k403 hu a1)
   let p1:=fun hu=>k224 p0 hu
   let p2:=fun hu=>k228 a0 hu
   let p3:=nn (fun hu=>k63 hu p1 p2)
   let p4:=fun hu=>k192 hu p3
   let p5:=fun hu=>k284 hu
   let p6:=fun hu=>k99 hu a1
   let p7:=nn (fun hu=>k31 hu p5 p6)
   let p8:=fun hu=>k171 hu p7
   let p9:=fun hu=>k246 hu a0
   let p10:=nn (fun hu=>k15 p8 hu p9)
   let p11:=fun hu=>k216 p10 hu
   let p12:=fun hu=>k267 hu a1
   k48 p4 p11 p12
  have k405:c 27 = 2 → c 40 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k147 a0 hu
   let p2:=nn (fun hu=>k56 hu p0 p1)
   let p3:=fun hu=>k177 p2 hu
   let p4:=fun hu=>k68 a0 hu
   let p5:=nn (fun hu=>k46 a2 hu p4)
   let p6:=fun hu=>k90 p5 hu
   k58 p3 p6 a1
  have k406:c 27 ≠ 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k404 hu a1
   let p1:=fun hu=>k284 hu
   let p2:=fun hu=>k99 hu a1
   let p3:=nn (fun hu=>k31 hu p1 p2)
   let p4:=fun hu=>k171 hu p3
   let p5:=nn (fun hu=>k383 p0 hu a0 p4)
   let p6:=fun hu=>k271 hu p5
   let p7:=nn (fun hu=>k403 hu a1)
   let p8:=fun hu=>k203 p7 hu
   let p9:=nn (fun hu=>k32 p6 p8 hu)
   let p10:=fun hu=>k372 hu a1
   let p11:=fun hu=>k294 hu p0 p4
   let p12:=nn (fun hu=>k42 p11 hu a0)
   let p13:=fun hu=>k67 p12 hu
   let p14:=nn (fun hu=>k46 p10 p13 hu)
   k236 p9 p14
  have k407:c 28 ≠ 0 → c 14 ≠ 1 → c 15 ≠ 1 → c 33 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k335 hu a4
   let p1:=fun hu=>k355 hu a0 a1 p0
   let p2:=nn (fun hu=>k26 p1 a2 hu)
   let p3:=fun hu=>k240 hu p2
   let p4:=nn (fun hu=>k23 hu a1 p3)
   let p5:=nn (fun hu=>k403 hu a4)
   let p6:=fun hu=>k116 p5 hu
   let p7:=fun hu=>k292 hu p6 a3
   let p8:=nn (fun hu=>k406 hu a4)
   let p9:=fun hu=>k372 hu a4
   let p10:=nn (fun hu=>k405 p8 hu p9)
   let p11:=fun hu=>k156 hu p10
   let p12:=fun hu=>k59 hu p10
   let p13:=fun hu=>k150 hu a4
   let p14:=fun hu=>k389 hu a1 a0 p11 p12 p13
   let p15:=fun hu=>k288 hu p7 a3 p14
   let p16:=fun hu=>k286 hu p10 a1
   let p17:=fun hu=>k280 hu
   let p18:=fun hu=>k188 hu p10
   let p19:=nn (fun hu=>k13 hu p17 p18)
   let p20:=fun hu=>k229 hu p19
   k390 p4 p15 p16 a1 p20 p11 p12 p7
  have k408:c 33 ≠ 2 → c 15 = 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k242 a1 hu
   let p1:=fun hu=>k335 hu a2
   let p2:=nn (fun hu=>k64 hu p0 p1)
   let p3:=fun hu=>k184 hu p2
   let p4:=nn (fun hu=>k406 hu a2)
   let p5:=nn (fun hu=>k403 hu a2)
   let p6:=fun hu=>k116 p5 hu
   let p7:=fun hu=>k292 hu p6 a0
   let p8:=fun hu=>k239 hu a1
   let p9:=fun hu=>k372 hu a2
   let p10:=nn (fun hu=>k405 p4 hu p9)
   let p11:=fun hu=>k156 hu p10
   let p12:=fun hu=>k59 hu p10
   let p13:=fun hu=>k150 hu a2
   let p14:=fun hu=>k389 hu p8 p3 p11 p12 p13
   let p15:=fun hu=>k27 a1 hu
   let p16:=nn (fun hu=>k293 p4 p7 a0 hu p8 p14 p15)
   let p17:=fun hu=>k131 p16 hu
   let p18:=fun hu=>k288 hu p7 a0 p14
   let p19:=fun hu=>k286 hu p10 p8
   let p20:=fun hu=>k280 hu
   let p21:=fun hu=>k188 hu p10
   let p22:=nn (fun hu=>k13 hu p20 p21)
   let p23:=fun hu=>k229 hu p22
   let p24:=fun hu=>k390 hu p18 p19 p8 p23 p11 p12 p7
   let p25:=nn (fun hu=>k23 p24 p8 hu)
   let p26:=fun hu=>k97 p25 hu
   k44 p3 p17 p26
  have k409:c 15 = 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k403 hu a1)
   let p1:=fun hu=>k224 p0 hu
   let p2:=nn (fun hu=>k408 hu a0 a1)
   let p3:=fun hu=>k102 p2 hu
   let p4:=nn (fun hu=>k63 hu p1 p3)
   let p5:=fun hu=>k192 hu p4
   let p6:=fun hu=>k267 hu a1
   let p7:=nn (fun hu=>k48 p5 hu p6)
   let p8:=fun hu=>k239 hu a0
   let p9:=fun hu=>k242 a0 hu
   let p10:=fun hu=>k335 hu a1
   let p11:=nn (fun hu=>k64 hu p9 p10)
   let p12:=fun hu=>k184 hu p11
   let p13:=nn (fun hu=>k406 hu a1)
   let p14:=fun hu=>k372 hu a1
   let p15:=nn (fun hu=>k405 p13 hu p14)
   let p16:=fun hu=>k156 hu p15
   let p17:=fun hu=>k59 hu p15
   let p18:=fun hu=>k150 hu a1
   let p19:=fun hu=>k389 hu p8 p12 p16 p17 p18
   let p20:=fun hu=>k161 p2 hu
   let p21:=nn (fun hu=>k55 p19 hu p20)
   k142 p7 p21
  have k410:c 28 = 0 → c 14 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k95 hu a0
   let p1:=nn (fun hu=>k23 p0 a1 hu)
   let p2:=fun hu=>k82 hu p1
   let p3:=fun hu=>k372 hu a2
   let p4:=nn (fun hu=>k406 hu a2)
   let p5:=fun hu=>k68 p4 hu
   let p6:=nn (fun hu=>k46 p3 hu p5)
   let p7:=fun hu=>k107 hu p6
   let p8:=nn (fun hu=>k387 a0 p2 p7 hu a2)
   let p9:=nn (fun hu=>k403 hu a2)
   let p10:=fun hu=>k180 p9 hu
   let p11:=fun hu=>k184 a0 hu
   let p12:=fun hu=>k335 hu a2
   let p13:=nn (fun hu=>k64 p11 hu p12)
   let p14:=fun hu=>k409 hu a2
   let p15:=fun hu=>k240 p1 hu
   let p16:=nn (fun hu=>k26 hu p14 p15)
   let p17:=fun hu=>k151 hu p16
   let p18:=fun hu=>k339 hu a2
   let p19:=fun hu=>k340 p13 hu p17 p18
   let p20:=nn (fun hu=>k62 hu p10 p19)
   k136 p8 p20
  have k411:c 14 ≠ 1 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k403 hu a1)
   let p1:=fun hu=>k224 p0 hu
   let p2:=fun hu=>k410 hu a0 a1
   let p3:=fun hu=>k409 hu a1
   let p4:=nn (fun hu=>k407 p2 a0 p3 hu a1)
   let p5:=fun hu=>k102 p4 hu
   let p6:=nn (fun hu=>k63 hu p1 p5)
   let p7:=fun hu=>k192 hu p6
   let p8:=nn (fun hu=>k406 hu a1)
   let p9:=fun hu=>k372 hu a1
   let p10:=nn (fun hu=>k405 p8 hu p9)
   let p11:=fun hu=>k156 hu p10
   let p12:=fun hu=>k59 hu p10
   let p13:=fun hu=>k150 hu a1
   let p14:=fun hu=>k389 hu a0 p2 p11 p12 p13
   let p15:=fun hu=>k161 p4 hu
   let p16:=nn (fun hu=>k55 p14 hu p15)
   let p17:=fun hu=>k142 hu p16
   let p18:=fun hu=>k267 hu a1
   k48 p7 p17 p18
  have k412:c 46 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k411 hu a0)
   let p1:=nn (fun hu=>k406 hu a0)
   let p2:=fun hu=>k372 hu a0
   let p3:=nn (fun hu=>k405 p1 hu p2)
   let p4:=fun hu=>k156 hu p3
   let p5:=fun hu=>k68 p1 hu
   let p6:=nn (fun hu=>k46 p2 hu p5)
   let p7:=fun hu=>k107 hu p6
   let p8:=nn (fun hu=>k388 p0 p4 p7 hu a0)
   let p9:=nn (fun hu=>k403 hu a0)
   let p10:=fun hu=>k180 p9 hu
   let p11:=fun hu=>k409 hu a0
   let p12:=fun hu=>k399 p8 hu p11 a0
   let p13:=nn (fun hu=>k62 hu p10 p12)
   k136 p8 p13
  have k413:c 33 = 2 → c 37 ≠ 0 → c 0 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=nn (fun hu=>k55 a1 hu p0)
   let p2:=fun hu=>k221 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a2)
   let p4:=fun hu=>k211 p3 hu
   let p5:=fun hu=>k170 hu a0
   let p6:=nn (fun hu=>k39 p4 hu p5)
   let p7:=fun hu=>k199 p3 hu
   let p8:=nn (fun hu=>k57 p7 a3 hu)
   let p9:=fun hu=>k88 hu p8
   k312 p6 p9
  have k414:c 45 = 1 → c 43 = 2 → c 7 ≠ 0 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k340 a0 a1 a3 hu)
   let p1:=fun hu=>k260 p0 hu
   let p2:=fun hu=>k276 hu
   let p3:=fun hu=>k252 hu a0
   let p4:=nn (fun hu=>k11 a2 p3 hu)
   let p5:=fun hu=>k248 p4 hu
   k38 p1 p2 p5
  have k415:c 43 = 2 → c 7 ≠ 0 → c 45 ≠ 2 → c 1 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k414 hu a0 a1 a3
   let p1:=nn (fun hu=>k64 hu p0 a2)
   let p2:=fun hu=>k241 hu p1
   let p3:=fun hu=>k133 hu p1
   let p4:=fun hu=>k71 hu a0
   let p5:=fun hu=>k336 hu p3 p4
   let p6:=fun hu=>k138 hu a0
   let p7:=fun hu=>k341 hu p5 p6 a3
   k26 p2 a4 p7
  have k416:c 1 = 1 → c 11 ≠ 0 → c 42 ≠ 2 → c 12 = 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k73 a0 hu
   let p1:=nn (fun hu=>k362 a3 p0 a4 hu)
   let p2:=fun hu=>k271 p1 hu
   let p3:=nn (fun hu=>k383 a2 p2 hu a1)
   let p4:=fun hu=>k234 p1 hu
   let p5:=fun hu=>k107 a0 hu
   let p6:=nn (fun hu=>k46 p4 p5 hu)
   k68 p3 p6
  have k417:c 37 = 1 → c 33 ≠ 2 → c 28 = 2 → c 1 ≠ 0 → c 14 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k239 a4 hu
   let p1:=fun hu=>k142 hu a0
   let p2:=fun hu=>k160 hu a0
   let p3:=nn (fun hu=>k50 hu p2 a1)
   let p4:=fun hu=>k100 p3 hu
   let p5:=fun hu=>k221 hu a0
   let p6:=fun hu=>k132 hu a2
   let p7:=nn (fun hu=>k2 hu p5 p6)
   let p8:=fun hu=>k199 p7 hu
   let p9:=fun hu=>k163 a4 hu
   let p10:=nn (fun hu=>k57 p8 p9 hu)
   let p11:=fun hu=>k88 hu p10
   let p12:=fun hu=>k312 hu p11
   let p13:=nn (fun hu=>k363 a1 p2 hu p12)
   let p14:=fun hu=>k175 hu a0
   let p15:=fun hu=>k259 hu a2
   let p16:=nn (fun hu=>k14 hu p14 p15)
   let p17:=fun hu=>k123 hu p16
   let p18:=fun hu=>k186 a2 hu
   let p19:=fun hu=>k415 hu p17 p18 a3 p0
   let p20:=nn (fun hu=>k351 p13 hu p19)
   let p21:=fun hu=>k224 p20 hu
   let p22:=nn (fun hu=>k63 p4 p21 hu)
   let p23:=fun hu=>k194 hu p22
   let p24:=nn (fun hu=>k48 hu p1 p23)
   let p25:=fun hu=>k215 hu p24
   let p26:=fun hu=>k228 hu p22
   let p27:=fun hu=>k416 hu p25 p26 p20 p19
   let p28:=nn (fun hu=>k6 a3 p27 hu)
   let p29:=fun hu=>k153 p28 hu
   let p30:=nn (fun hu=>k26 hu p0 p29)
   let p31:=fun hu=>k241 p30 hu
   let p32:=nn (fun hu=>k64 p31 hu p18)
   let p33:=fun hu=>k134 hu p32
   let p34:=fun hu=>k279 hu
   let p35:=fun hu=>k119 hu p13
   let p36:=nn (fun hu=>k29 p34 hu p35)
   let p37:=fun hu=>k75 p36 hu
   let p38:=nn (fun hu=>k62 hu p37 p19)
   let p39:=fun hu=>k136 hu p38
   let p40:=nn (fun hu=>k381 p28 hu p0 p39)
   let p41:=fun hu=>k128 hu p40
   let p42:=nn (fun hu=>k10 hu p33 p41)
   let p43:=fun hu=>k260 p42 hu
   let p44:=fun hu=>k276 hu
   let p45:=fun hu=>k252 hu p32
   let p46:=nn (fun hu=>k11 p17 p45 hu)
   let p47:=fun hu=>k248 p46 hu
   k38 p43 p44 p47
  have k418:c 1 = 2 → c 7 ≠ 0 → c 13 ≠ 0 → c 45 ≠ 2 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k26 hu a4 p0)
   let p2:=fun hu=>k241 p1 hu
   let p3:=nn (fun hu=>k64 p2 hu a3)
   let p4:=fun hu=>k134 hu p3
   let p5:=nn (fun hu=>k381 a0 hu a4 a2)
   let p6:=fun hu=>k128 hu p5
   let p7:=nn (fun hu=>k10 hu p4 p6)
   let p8:=fun hu=>k260 p7 hu
   let p9:=fun hu=>k276 hu
   let p10:=fun hu=>k252 hu p3
   let p11:=nn (fun hu=>k11 a1 p10 hu)
   let p12:=fun hu=>k248 p11 hu
   k38 p8 p9 p12
  have k419:c 46 = 0 → c 7 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k148 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a2)
   let p2:=fun hu=>k124 hu p1
   let p3:=fun hu=>k268 hu a0
   let p4:=fun hu=>k277 hu
   let p5:=nn (fun hu=>k52 p3 p4 hu)
   let p6:=fun hu=>k158 hu p5
   k11 a1 p2 p6
  have k420:c 7 ≠ 0 → c 43 ≠ 2 → c 12 = 1 → c 30 ≠ 2 → c 28 = 2 → c 1 ≠ 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k180 a2 hu
   let p1:=nn (fun hu=>k62 hu p0 a1)
   let p2:=fun hu=>k136 hu p1
   let p3:=fun hu=>k186 a4 hu
   let p4:=fun hu=>k418 hu a0 p2 p3 a6
   let p5:=nn (fun hu=>k6 a5 hu p4)
   let p6:=fun hu=>k259 hu a4
   let p7:=fun hu=>k419 hu a0 p6
   let p8:=fun hu=>k412 hu
   let p9:=nn (fun hu=>k65 p7 hu p8)
   let p10:=fun hu=>k266 hu p9
   let p11:=nn (fun hu=>k48 hu p10 a3)
   let p12:=fun hu=>k215 hu p11
   let p13:=nn (fun hu=>k416 p5 p12 hu a2 a1)
   let p14:=fun hu=>k192 p11 hu
   let p15:=fun hu=>k224 a2 hu
   let p16:=nn (fun hu=>k63 p14 p15 hu)
   k228 p13 p16
  have k421:c 29 ≠ 0 → c 27 ≠ 2 → c 29 ≠ 2 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k46 a0 hu a2)
   let p1:=fun hu=>k90 p0 hu
   let p2:=fun hu=>k376 hu a1 a0
   k58 a3 p1 p2
  have k422:c 43 ≠ 2 → c 12 = 1 → c 30 ≠ 2 → c 28 = 2 → c 3 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k208 hu a4
   let p1:=nn (fun hu=>k420 hu a0 a1 a2 a3 p0 a5)
   let p2:=fun hu=>k123 p1 hu
   let p3:=fun hu=>k259 hu a3
   let p4:=nn (fun hu=>k14 p2 hu p3)
   let p5:=fun hu=>k149 p4 hu
   let p6:=fun hu=>k412 hu
   let p7:=nn (fun hu=>k65 hu p5 p6)
   let p8:=fun hu=>k265 hu p7
   let p9:=nn (fun hu=>k48 p8 hu a2)
   let p10:=fun hu=>k216 hu p9
   let p11:=fun hu=>k98 hu p7
   let p12:=fun hu=>k284 hu
   let p13:=nn (fun hu=>k31 p11 p12 hu)
   let p14:=fun hu=>k172 hu p13
   let p15:=nn (fun hu=>k15 hu p10 p14)
   let p16:=fun hu=>k244 p15 hu
   let p17:=fun hu=>k85 p15 hu
   let p18:=fun hu=>k283 hu
   let p19:=nn (fun hu=>k49 p17 p18 hu)
   let p20:=fun hu=>k256 hu p19
   let p21:=fun hu=>k251 p1 hu
   let p22:=fun hu=>k186 a3 hu
   let p23:=nn (fun hu=>k64 p21 hu p22)
   let p24:=fun hu=>k134 hu p23
   let p25:=fun hu=>k247 p1 hu
   let p26:=fun hu=>k276 hu
   let p27:=nn (fun hu=>k38 p25 p26 hu)
   let p28:=fun hu=>k261 hu p27
   let p29:=nn (fun hu=>k10 hu p24 p28)
   let p30:=fun hu=>k126 p29 hu
   let p31:=fun hu=>k316 hu a0
   let p32:=nn (fun hu=>k309 p30 p31 hu a0 p28)
   let p33:=fun hu=>k73 hu p32
   let p34:=nn (fun hu=>k6 p0 p33 hu)
   let p35:=fun hu=>k108 p34 hu
   let p36:=fun hu=>k154 a4 hu
   let p37:=nn (fun hu=>k421 hu p20 p35 p36)
   let p38:=fun hu=>k66 hu p37
   let p39:=nn (fun hu=>k42 p38 hu p20)
   let p40:=fun hu=>k190 p39 hu
   let p41:=fun hu=>k234 hu p37
   let p42:=fun hu=>k203 a1 hu
   let p43:=nn (fun hu=>k32 p41 p42 hu)
   let p44:=fun hu=>k273 p43 hu
   k61 p16 p40 p44
  have k423:c 29 = 0 → c 27 ≠ 2 → c 42 ≠ 0 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k66 hu a0
   let p1:=nn (fun hu=>k42 p0 hu a1)
   let p2:=fun hu=>k190 p1 hu
   let p3:=fun hu=>k234 hu a0
   let p4:=nn (fun hu=>k32 p3 a3 hu)
   let p5:=fun hu=>k273 p4 hu
   k61 a2 p2 p5
  have k424:c 12 = 1 → c 30 ≠ 2 → c 28 = 2 → c 3 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k203 a0 hu
   let p1:=nn (fun hu=>k422 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k186 a2 hu
   let p3:=fun hu=>k208 hu a3
   let p4:=nn (fun hu=>k415 p1 hu p2 p3 a4)
   let p5:=fun hu=>k123 p4 hu
   let p6:=fun hu=>k259 hu a2
   let p7:=nn (fun hu=>k14 p5 hu p6)
   let p8:=fun hu=>k149 p7 hu
   let p9:=fun hu=>k412 hu
   let p10:=nn (fun hu=>k65 hu p8 p9)
   let p11:=fun hu=>k265 hu p10
   let p12:=nn (fun hu=>k48 p11 hu a1)
   let p13:=fun hu=>k216 hu p12
   let p14:=fun hu=>k98 hu p10
   let p15:=fun hu=>k284 hu
   let p16:=nn (fun hu=>k31 p14 p15 hu)
   let p17:=fun hu=>k172 hu p16
   let p18:=nn (fun hu=>k15 hu p13 p17)
   let p19:=fun hu=>k85 p18 hu
   let p20:=fun hu=>k283 hu
   let p21:=nn (fun hu=>k49 p19 p20 hu)
   let p22:=fun hu=>k256 hu p21
   let p23:=fun hu=>k244 p18 hu
   let p24:=fun hu=>k423 hu p22 p23 p0
   let p25:=fun hu=>k154 a3 hu
   let p26:=nn (fun hu=>k421 p24 p22 hu p25)
   let p27:=fun hu=>k236 hu p26
   let p28:=nn (fun hu=>k32 hu p0 p27)
   let p29:=fun hu=>k103 hu p28
   let p30:=fun hu=>k108 hu p26
   let p31:=nn (fun hu=>k6 p3 hu p30)
   let p32:=fun hu=>k73 p31 hu
   let p33:=fun hu=>k138 hu p1
   k19 p29 p32 p33
  have k425:c 43 ≠ 2 → c 23 ≠ 0 → c 6 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k309 a1 hu a3 a0 a2)
   k316 p0 a0
  have k426:c 11 = 0 → c 13 ≠ 1 → c 21 ≠ 2 → c 12 ≠ 1 → c 30 ≠ 2 → c 28 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=fun hu=>k215 a0 hu
   let p2:=nn (fun hu=>k48 p1 hu a4)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k403 a3 hu
   let p5:=nn (fun hu=>k65 hu p3 p4)
   let p6:=fun hu=>k259 hu a5
   let p7:=nn (fun hu=>k419 p5 hu p6)
   let p8:=fun hu=>k251 p7 hu
   let p9:=fun hu=>k186 a5 hu
   let p10:=nn (fun hu=>k64 p8 hu p9)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k247 p7 hu
   let p13:=fun hu=>k276 hu
   let p14:=nn (fun hu=>k38 p12 p13 hu)
   let p15:=fun hu=>k261 hu p14
   let p16:=nn (fun hu=>k10 hu p11 p15)
   let p17:=fun hu=>k126 p16 hu
   let p18:=nn (fun hu=>k425 hu p17 p15 a1)
   let p19:=fun hu=>k138 hu p18
   let p20:=nn (fun hu=>k19 hu a1 p19)
   let p21:=fun hu=>k103 p20 hu
   let p22:=nn (fun hu=>k32 p21 hu a2)
   let p23:=fun hu=>k272 p22 hu
   let p24:=fun hu=>k181 hu p18
   let p25:=nn (fun hu=>k16 hu a3 p24)
   let p26:=fun hu=>k223 p25 hu
   let p27:=fun hu=>k193 p2 hu
   let p28:=nn (fun hu=>k63 p26 p27 hu)
   let p29:=fun hu=>k228 hu p28
   k61 p0 p23 p29
  have k427:c 25 = 1 → c 0 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k212 hu a0
   let p1:=nn (fun hu=>k2 hu p0 a1)
   let p2:=fun hu=>k199 p1 hu
   let p3:=nn (fun hu=>k312 a0 hu)
   let p4:=fun hu=>k88 p3 hu
   k57 p2 a2 p4
  have k428:c 44 ≠ 0 → c 12 ≠ 1 → c 30 ≠ 2 → c 33 ≠ 2 → c 25 ≠ 1 → c 10 ≠ 2 → c 45 ≠ 2 → c 3 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k365 a3 hu a0 a1 a4)
   let p1:=nn (fun hu=>k351 p0 a1 hu)
   let p2:=fun hu=>k208 hu a7
   let p3:=nn (fun hu=>k415 p1 hu a6 p2 a8)
   let p4:=fun hu=>k123 p3 hu
   let p5:=nn (fun hu=>k14 p4 hu a5)
   let p6:=fun hu=>k149 p5 hu
   let p7:=fun hu=>k403 a1 hu
   let p8:=nn (fun hu=>k65 hu p6 p7)
   let p9:=fun hu=>k265 hu p8
   let p10:=nn (fun hu=>k48 p9 hu a2)
   let p11:=fun hu=>k216 hu p10
   let p12:=fun hu=>k98 hu p8
   let p13:=fun hu=>k284 hu
   let p14:=nn (fun hu=>k31 p12 p13 hu)
   let p15:=fun hu=>k172 hu p14
   let p16:=nn (fun hu=>k15 hu p11 p15)
   let p17:=fun hu=>k85 p16 hu
   let p18:=fun hu=>k283 hu
   let p19:=nn (fun hu=>k49 p17 p18 hu)
   let p20:=fun hu=>k256 hu p19
   let p21:=fun hu=>k244 p16 hu
   let p22:=fun hu=>k193 p10 hu
   let p23:=nn (fun hu=>k63 a0 p22 hu)
   let p24:=fun hu=>k228 hu p23
   let p25:=nn (fun hu=>k61 p21 hu p24)
   let p26:=fun hu=>k272 hu p25
   let p27:=fun hu=>k423 hu p20 p21 p26
   let p28:=fun hu=>k117 hu p0
   let p29:=nn (fun hu=>k16 hu a1 p28)
   let p30:=fun hu=>k202 p29 hu
   let p31:=nn (fun hu=>k32 p30 p26 hu)
   let p32:=fun hu=>k236 p31 hu
   let p33:=fun hu=>k154 a7 hu
   k421 p27 p20 p32 p33
  have k429:c 37 ≠ 0 → c 28 = 2 → c 3 = 0 → c 14 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 hu a1
   let p1:=fun hu=>k163 a3 hu
   let p2:=fun hu=>k413 hu a0 p0 p1
   let p3:=fun hu=>k208 hu a2
   let p4:=fun hu=>k417 hu p2 a1 p3 a3
   let p5:=nn (fun hu=>k55 a0 p4 hu)
   let p6:=fun hu=>k143 hu p5
   let p7:=fun hu=>k239 a3 hu
   let p8:=fun hu=>k424 hu p6 a1 a2 p7
   let p9:=fun hu=>k427 hu p0 p1
   let p10:=fun hu=>k259 hu a1
   let p11:=fun hu=>k186 a1 hu
   let p12:=nn (fun hu=>k428 hu p8 p6 p2 p9 p10 p11 a2 p7)
   let p13:=fun hu=>k192 hu p12
   let p14:=nn (fun hu=>k48 p13 hu p6)
   let p15:=fun hu=>k216 hu p14
   let p16:=fun hu=>k266 p14 hu
   let p17:=fun hu=>k412 hu
   let p18:=nn (fun hu=>k65 hu p16 p17)
   let p19:=fun hu=>k98 hu p18
   let p20:=fun hu=>k284 hu
   let p21:=nn (fun hu=>k31 p19 p20 hu)
   let p22:=fun hu=>k172 hu p21
   let p23:=nn (fun hu=>k15 hu p15 p22)
   let p24:=fun hu=>k85 p23 hu
   let p25:=fun hu=>k283 hu
   let p26:=nn (fun hu=>k49 p24 p25 hu)
   let p27:=fun hu=>k256 hu p26
   let p28:=fun hu=>k226 hu p12
   let p29:=fun hu=>k223 hu p12
   let p30:=nn (fun hu=>k16 p29 p8 hu)
   let p31:=fun hu=>k204 p30 hu
   let p32:=nn (fun hu=>k426 p23 hu p31 p8 p6 a1)
   let p33:=fun hu=>k104 p32 hu
   let p34:=fun hu=>k423 hu p27 p28 p33
   let p35:=fun hu=>k73 hu p32
   let p36:=nn (fun hu=>k6 p3 p35 hu)
   let p37:=fun hu=>k108 p36 hu
   let p38:=fun hu=>k154 a2 hu
   k421 p34 p27 p37 p38
  have k430:c 44 = 0 → c 12 ≠ 1 → c 23 ≠ 0 → c 6 ≠ 2 → c 11 ≠ 2 → c 3 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k223 hu a0
   let p2:=nn (fun hu=>k16 p1 a1 hu)
   let p3:=fun hu=>k181 p2 hu
   let p4:=nn (fun hu=>k425 p3 a2 a3 hu)
   let p5:=fun hu=>k104 p4 hu
   let p6:=fun hu=>k204 p2 hu
   let p7:=nn (fun hu=>k32 hu p5 p6)
   let p8:=fun hu=>k234 p7 hu
   let p9:=fun hu=>k208 hu a5
   let p10:=fun hu=>k73 hu p4
   let p11:=nn (fun hu=>k6 p9 p10 hu)
   let p12:=fun hu=>k108 p11 hu
   let p13:=fun hu=>k154 a5 hu
   let p14:=nn (fun hu=>k421 p8 hu p12 p13)
   let p15:=fun hu=>k256 p14 hu
   let p16:=nn (fun hu=>k49 hu p0 p15)
   let p17:=fun hu=>k85 hu p16
   let p18:=fun hu=>k226 hu a0
   let p19:=fun hu=>k191 p14 hu
   let p20:=nn (fun hu=>k61 p18 hu p19)
   let p21:=fun hu=>k245 hu p20
   k15 p17 p21 a4
  have k431:c 43 = 2 → c 36 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k181 hu a0
   let p1:=nn (fun hu=>k16 hu a2 p0)
   let p2:=fun hu=>k115 p1 hu
   let p3:=fun hu=>k279 hu
   let p4:=fun hu=>k76 hu a0
   let p5:=nn (fun hu=>k29 p3 hu p4)
   let p6:=fun hu=>k118 p5 hu
   k53 p2 p6 a1
  have k432:c 21 = 0 → c 29 ≠ 2 → c 44 ≠ 0 → c 12 ≠ 1 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k234 a0 hu
   let p1:=nn (fun hu=>k421 p0 hu a1 a4)
   let p2:=nn (fun hu=>k378 a0 hu a2 a3)
   k191 p1 p2
  have k433:c 33 ≠ 2 → c 44 ≠ 0 → c 12 ≠ 1 → c 33 ≠ 0 → c 25 ≠ 1 → c 10 ≠ 2 → c 45 ≠ 2 → c 3 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k428 a1 a2 hu a0 a4 a5 a6 a7 a8)
   let p1:=nn (fun hu=>k50 a3 hu a0)
   let p2:=fun hu=>k101 p1 hu
   let p3:=nn (fun hu=>k63 a1 p2 hu)
   k194 p0 p3
  have k434:c 12 ≠ 1 → c 23 ≠ 0 → c 6 ≠ 2 → c 11 ≠ 2 → c 33 ≠ 0 → c 25 ≠ 1 → c 10 ≠ 2 → c 45 ≠ 2 → c 3 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k430 hu a0 a1 a2 a3 a8
   let p1:=nn (fun hu=>k433 hu p0 a0 a4 a5 a6 a7 a8 a9)
   let p2:=fun hu=>k79 p1 hu
   let p3:=fun hu=>k431 hu p2 a0
   let p4:=fun hu=>k316 hu p3
   let p5:=fun hu=>k308 hu a1 a2
   let p6:=nn (fun hu=>k9 p4 hu p5)
   let p7:=fun hu=>k70 p6 hu
   let p8:=nn (fun hu=>k62 hu p7 p3)
   let p9:=fun hu=>k179 hu p8
   let p10:=nn (fun hu=>k16 p9 a0 hu)
   let p11:=fun hu=>k208 hu a8
   let p12:=nn (fun hu=>k425 p3 a1 a2 hu)
   let p13:=fun hu=>k73 hu p12
   let p14:=nn (fun hu=>k6 p11 p13 hu)
   let p15:=fun hu=>k108 p14 hu
   let p16:=fun hu=>k154 a8 hu
   let p17:=fun hu=>k432 hu p15 p0 a0 p16
   let p18:=fun hu=>k104 p12 hu
   let p19:=nn (fun hu=>k32 p17 p18 hu)
   k204 p10 p19
  have k435:c 27 = 2 → c 42 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k283 hu
   let p1:=fun hu=>k256 a0 hu
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k85 hu p2
   let p4:=fun hu=>k191 a0 hu
   let p5:=nn (fun hu=>k61 a1 hu p4)
   let p6:=fun hu=>k245 hu p5
   k15 p3 p6 a2
  have k436:c 28 = 2 → c 3 = 0 → c 14 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k429 hu a0 a1 a2)
   let p1:=fun hu=>k174 hu p0
   let p2:=fun hu=>k259 hu a0
   let p3:=nn (fun hu=>k14 p1 hu p2)
   let p4:=fun hu=>k149 p3 hu
   let p5:=fun hu=>k412 hu
   let p6:=nn (fun hu=>k65 hu p4 p5)
   let p7:=nn (fun hu=>k419 p6 hu p2)
   let p8:=fun hu=>k251 p7 hu
   let p9:=fun hu=>k186 a0 hu
   let p10:=nn (fun hu=>k64 p8 hu p9)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k247 p7 hu
   let p13:=fun hu=>k276 hu
   let p14:=nn (fun hu=>k38 p12 p13 hu)
   let p15:=fun hu=>k261 hu p14
   let p16:=nn (fun hu=>k10 hu p11 p15)
   let p17:=fun hu=>k126 p16 hu
   let p18:=fun hu=>k98 hu p6
   let p19:=fun hu=>k284 hu
   let p20:=nn (fun hu=>k31 p18 p19 hu)
   let p21:=fun hu=>k172 hu p20
   let p22:=fun hu=>k159 hu p0
   let p23:=fun hu=>k132 hu a0
   let p24:=fun hu=>k163 a2 hu
   let p25:=fun hu=>k427 hu p23 p24
   let p26:=fun hu=>k239 a2 hu
   let p27:=nn (fun hu=>k434 hu p17 p15 p21 p22 p25 p2 p9 a1 p26)
   let p28:=fun hu=>k203 p27 hu
   let p29:=fun hu=>k224 p27 hu
   let p30:=nn (fun hu=>k424 p27 hu a0 a1 p26)
   let p31:=fun hu=>k194 p30 hu
   let p32:=nn (fun hu=>k63 hu p29 p31)
   let p33:=fun hu=>k226 hu p32
   let p34:=fun hu=>k435 hu p33 p21
   let p35:=fun hu=>k423 hu p34 p33 p28
   let p36:=fun hu=>k154 a1 hu
   let p37:=nn (fun hu=>k421 p35 p34 hu p36)
   let p38:=fun hu=>k236 hu p37
   let p39:=nn (fun hu=>k32 hu p28 p38)
   let p40:=fun hu=>k103 hu p39
   let p41:=fun hu=>k208 hu a1
   let p42:=fun hu=>k108 hu p37
   let p43:=nn (fun hu=>k6 p41 hu p42)
   let p44:=fun hu=>k73 p43 hu
   let p45:=nn (fun hu=>k19 p40 p44 hu)
   let p46:=nn (fun hu=>k425 hu p17 p15 p44)
   k138 p45 p46
  have k437:c 6 ≠ 2 → c 6 ≠ 1 → c 43 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k10 hu a1 a0)
   let p1:=fun hu=>k126 p0 hu
   let p2:=nn (fun hu=>k309 p1 hu a3 a2 a0)
   k316 p2 a2
  have k438:c 43 ≠ 2 → c 1 = 1 → c 28 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k257 hu a2
   let p1:=fun hu=>k276 hu
   let p2:=fun hu=>k184 a2 hu
   let p3:=fun hu=>k324 a1 a0 hu
   let p4:=nn (fun hu=>k64 p2 hu p3)
   let p5:=fun hu=>k134 hu p4
   let p6:=fun hu=>k73 a1 hu
   let p7:=nn (fun hu=>k437 hu p5 a0 p6)
   let p8:=fun hu=>k261 p7 hu
   let p9:=nn (fun hu=>k38 hu p1 p8)
   let p10:=fun hu=>k247 hu p9
   let p11:=fun hu=>k252 hu p4
   let p12:=nn (fun hu=>k11 p10 p11 hu)
   let p13:=fun hu=>k125 p12 hu
   let p14:=nn (fun hu=>k14 p0 hu p13)
   let p15:=fun hu=>k419 hu p10 p13
   let p16:=fun hu=>k412 hu
   let p17:=nn (fun hu=>k65 p15 hu p16)
   k149 p14 p17
  have k439:c 29 = 2 → c 12 ≠ 0 → c 28 = 0 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k108 hu a0
   let p1:=nn (fun hu=>k6 a3 hu p0)
   let p2:=fun hu=>k73 p1 hu
   let p3:=nn (fun hu=>k438 hu p1 a2)
   let p4:=fun hu=>k138 hu p3
   let p5:=nn (fun hu=>k19 hu p2 p4)
   let p6:=fun hu=>k103 p5 hu
   let p7:=fun hu=>k181 hu p3
   let p8:=nn (fun hu=>k16 a1 hu p7)
   let p9:=fun hu=>k203 p8 hu
   let p10:=fun hu=>k236 hu a0
   k32 p6 p9 p10
  have k440:c 6 = 2 → c 28 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k257 hu a1
   let p1:=fun hu=>k276 hu
   let p2:=fun hu=>k261 a0 hu
   let p3:=nn (fun hu=>k38 hu p1 p2)
   let p4:=fun hu=>k247 hu p3
   let p5:=fun hu=>k184 a1 hu
   let p6:=fun hu=>k135 a0 hu
   let p7:=nn (fun hu=>k64 p5 hu p6)
   let p8:=fun hu=>k252 hu p7
   let p9:=nn (fun hu=>k11 p4 p8 hu)
   let p10:=fun hu=>k125 p9 hu
   let p11:=nn (fun hu=>k14 p0 hu p10)
   let p12:=fun hu=>k419 hu p4 p10
   let p13:=fun hu=>k412 hu
   let p14:=nn (fun hu=>k65 p12 hu p13)
   k149 p11 p14
  have k441:c 11 = 2 → c 30 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k284 hu
   let p1:=fun hu=>k172 a0 hu
   let p2:=nn (fun hu=>k31 hu p0 p1)
   let p3:=fun hu=>k98 p2 hu
   let p4:=fun hu=>k217 a0 hu
   let p5:=nn (fun hu=>k48 a1 hu p4)
   let p6:=fun hu=>k266 p5 hu
   let p7:=fun hu=>k412 hu
   k65 p3 p6 p7
  have k442:c 44 = 0 → c 28 = 0 → c 3 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 hu a2
   let p1:=fun hu=>k223 hu a0
   let p2:=fun hu=>k226 hu a0
   let p3:=fun hu=>k192 hu a0
   let p4:=fun hu=>k441 hu p3
   let p5:=fun hu=>k435 hu p2 p4
   let p6:=fun hu=>k439 hu p1 a1 p0
   let p7:=fun hu=>k154 a2 hu
   let p8:=nn (fun hu=>k421 hu p5 p6 p7)
   let p9:=nn (fun hu=>k423 p8 p5 p2 hu)
   let p10:=fun hu=>k203 hu p9
   let p11:=nn (fun hu=>k16 p1 p10 hu)
   let p12:=fun hu=>k181 p11 hu
   let p13:=fun hu=>k438 p12 hu a1
   let p14:=fun hu=>k440 hu a1
   let p15:=nn (fun hu=>k430 a0 p10 hu p14 p4 a2)
   let p16:=fun hu=>k37 p15 hu
   let p17:=fun hu=>k205 hu p15
   let p18:=fun hu=>k381 hu p16 a3 p17
   k6 p0 p13 p18
  have k443:c 23 = 0 → c 28 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k184 a1 hu
   let p1:=fun hu=>k126 hu a0
   let p2:=fun hu=>k440 hu a1
   let p3:=nn (fun hu=>k10 p1 hu p2)
   let p4:=fun hu=>k134 p3 hu
   let p5:=fun hu=>k109 hu a0
   let p6:=nn (fun hu=>k26 p5 a2 hu)
   let p7:=fun hu=>k243 p6 hu
   k64 p0 p4 p7
  have k444:c 30 = 2 → c 36 = 2 → c 44 ≠ 0 → c 0 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k54 hu a1
   let p1:=fun hu=>k79 hu a1
   let p2:=fun hu=>k292 hu p0 p1
   let p3:=fun hu=>k194 a0 hu
   let p4:=nn (fun hu=>k63 a2 hu p3)
   let p5:=fun hu=>k101 hu p4
   let p6:=nn (fun hu=>k50 hu p5 p1)
   let p7:=fun hu=>k159 p6 hu
   let p8:=fun hu=>k288 hu p2 p1 p7
   let p9:=nn (fun hu=>k2 a3 hu p8)
   let p10:=fun hu=>k143 a0 hu
   let p11:=nn (fun hu=>k55 p7 hu p10)
   k221 p9 p11
  have k445:c 30 = 1 → c 11 ≠ 2 → c 21 ≠ 0 → c 44 ≠ 0 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k216 hu a0
   let p1:=nn (fun hu=>k15 hu p0 a1)
   let p2:=fun hu=>k244 p1 hu
   let p3:=fun hu=>k435 hu p2 a1
   let p4:=fun hu=>k193 a0 hu
   let p5:=nn (fun hu=>k63 a3 p4 hu)
   let p6:=fun hu=>k228 hu p5
   let p7:=nn (fun hu=>k61 p2 hu p6)
   let p8:=fun hu=>k272 hu p7
   let p9:=fun hu=>k423 hu p3 p2 p8
   let p10:=nn (fun hu=>k32 a2 p8 hu)
   let p11:=fun hu=>k236 p10 hu
   k421 p9 p3 p11 a4
  have k446:c 30 = 0 → c 36 = 2 → c 28 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k141 a0 hu
   let p1:=fun hu=>k130 hu a2
   let p2:=fun hu=>k54 hu a1
   let p3:=fun hu=>k79 hu a1
   let p4:=fun hu=>k292 hu p2 p3
   let p5:=fun hu=>k288 hu p4 p3 p0
   let p6:=nn (fun hu=>k2 p1 hu p5)
   let p7:=fun hu=>k221 p6 hu
   let p8:=fun hu=>k257 hu a2
   let p9:=fun hu=>k265 a0 hu
   let p10:=fun hu=>k412 hu
   let p11:=nn (fun hu=>k65 p9 hu p10)
   let p12:=fun hu=>k149 hu p11
   let p13:=nn (fun hu=>k14 p8 p12 hu)
   let p14:=fun hu=>k176 p13 hu
   k55 p0 p7 p14
  have k447:c 43 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → c 28 = 0 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k431 a0 hu a1)
   let p1:=fun hu=>k446 hu p0 a3
   let p2:=fun hu=>k130 hu a3
   let p3:=fun hu=>k444 hu p0 a2 p2
   let p4:=nn (fun hu=>k48 p1 hu p3)
   let p5:=fun hu=>k441 hu p1
   let p6:=fun hu=>k181 hu a0
   let p7:=nn (fun hu=>k16 hu a1 p6)
   let p8:=fun hu=>k202 p7 hu
   k445 p4 p5 p8 a2 a4
  have k448:c 12 ≠ 1 → c 23 ≠ 0 → c 44 ≠ 0 → c 28 = 0 → c 1 ≠ 0 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k447 hu a0 a2 a3 a5
   let p1:=fun hu=>k316 hu p0
   let p2:=fun hu=>k440 hu a3
   let p3:=fun hu=>k308 hu a1 p2
   let p4:=nn (fun hu=>k9 p1 hu p3)
   let p5:=fun hu=>k70 p4 hu
   let p6:=nn (fun hu=>k62 hu p5 p0)
   let p7:=fun hu=>k179 hu p6
   let p8:=fun hu=>k438 p0 hu a3
   let p9:=nn (fun hu=>k6 a4 p8 hu)
   let p10:=fun hu=>k108 p9 hu
   let p11:=fun hu=>k432 hu p10 a2 a0 a5
   let p12:=nn (fun hu=>k425 p0 a1 p2 hu)
   let p13:=fun hu=>k104 p12 hu
   let p14:=nn (fun hu=>k32 p11 p13 hu)
   let p15:=fun hu=>k204 hu p14
   k16 p7 a0 p15
  have k449:c 30 ≠ 0 → c 21 ≠ 0 → c 30 ≠ 2 → c 44 ≠ 0 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k48 a0 hu a2)
   let p1:=fun hu=>k441 hu a0
   k445 p0 p1 a1 a3 a4
  have k450:c 30 = 0 → c 25 ≠ 1 → c 33 ≠ 2 → c 28 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k257 hu a3
   let p1:=fun hu=>k265 a0 hu
   let p2:=fun hu=>k412 hu
   let p3:=nn (fun hu=>k65 p1 hu p2)
   let p4:=fun hu=>k149 hu p3
   let p5:=nn (fun hu=>k14 p0 p4 hu)
   let p6:=fun hu=>k141 a0 hu
   let p7:=fun hu=>k130 hu a3
   let p8:=fun hu=>k288 hu a1 a2 p6
   let p9:=nn (fun hu=>k2 p7 hu p8)
   let p10:=fun hu=>k221 p9 hu
   let p11:=nn (fun hu=>k55 p6 p10 hu)
   k176 p5 p11
  have k451:c 23 ≠ 0 → c 40 ≠ 0 → c 44 ≠ 0 → c 28 = 0 → c 1 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k448 hu a0 a2 a3 a4 a1)
   let p1:=fun hu=>k116 p0 hu
   let p2:=fun hu=>k224 p0 hu
   let p3:=nn (fun hu=>k63 a2 p2 hu)
   let p4:=fun hu=>k102 hu p3
   let p5:=fun hu=>k292 hu p1 p4
   let p6:=fun hu=>k450 hu p5 p4 a3
   let p7:=fun hu=>k194 hu p3
   let p8:=nn (fun hu=>k48 p6 hu p7)
   let p9:=fun hu=>k441 hu p6
   let p10:=nn (fun hu=>k445 p8 p9 hu a2 a1)
   let p11:=fun hu=>k234 p10 hu
   let p12:=fun hu=>k17 hu p0
   let p13:=fun hu=>k439 hu p12 a3 a4
   let p14:=nn (fun hu=>k421 p11 hu p13 a1)
   let p15:=fun hu=>k216 hu p8
   let p16:=nn (fun hu=>k15 hu p15 p9)
   let p17:=fun hu=>k244 p16 hu
   k435 p14 p17 p9
  have k452:c 3 = 0 → c 14 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k96 a1 hu
   let p1:=fun hu=>k436 hu a0 a1
   let p2:=nn (fun hu=>k44 hu p0 p1)
   let p3:=fun hu=>k239 a1 hu
   let p4:=fun hu=>k443 hu p2 p3
   let p5:=fun hu=>k154 a0 hu
   let p6:=fun hu=>k442 hu p2 a0 p3
   let p7:=fun hu=>k208 hu a0
   k451 p4 p5 p6 p2 p7
  have k453:c 1 = 0 → c 28 = 0 → c 15 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k72 a0 hu
   let p1:=fun hu=>k443 hu a1 a2
   let p2:=fun hu=>k151 a0 hu
   let p3:=nn (fun hu=>k26 p2 a2 hu)
   let p4:=fun hu=>k111 p3 hu
   let p5:=nn (fun hu=>k36 p1 hu p4)
   let p6:=fun hu=>k206 hu p5
   let p7:=nn (fun hu=>k19 p0 p6 hu)
   let p8:=fun hu=>k440 hu a1
   let p9:=nn (fun hu=>k425 hu p1 p8 p6)
   k138 p7 p9
  have k454:c 44 ≠ 0 → c 43 = 2 → c 29 ≠ 1 → c 1 ≠ 0 → c 23 ≠ 0 → c 28 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k451 a4 hu a0 a5 a3)
   let p1:=fun hu=>k89 hu p0
   let p2:=nn (fun hu=>k46 p1 a2 hu)
   let p3:=nn (fun hu=>k439 p2 hu a5 a3)
   let p4:=fun hu=>k17 p3 hu
   let p5:=nn (fun hu=>k431 a1 hu p4)
   let p6:=fun hu=>k446 hu p5 a5
   let p7:=fun hu=>k130 hu a5
   let p8:=fun hu=>k444 hu p5 a0 p7
   let p9:=nn (fun hu=>k48 p6 hu p8)
   let p10:=fun hu=>k216 hu p9
   let p11:=fun hu=>k441 hu p6
   let p12:=nn (fun hu=>k15 hu p10 p11)
   let p13:=fun hu=>k244 p12 hu
   let p14:=fun hu=>k202 p3 hu
   let p15:=fun hu=>k236 hu p2
   let p16:=nn (fun hu=>k32 p14 hu p15)
   let p17:=fun hu=>k272 p16 hu
   let p18:=fun hu=>k193 p9 hu
   let p19:=nn (fun hu=>k63 a0 p18 hu)
   let p20:=fun hu=>k228 hu p19
   k61 p13 p17 p20
  have k455:c 28 = 0 → c 14 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k239 a1 hu
   let p1:=fun hu=>k453 hu a0 p0
   let p2:=fun hu=>k452 hu a1
   let p3:=fun hu=>k81 hu a1
   let p4:=nn (fun hu=>k8 p2 p3 hu)
   let p5:=fun hu=>k210 hu p4
   let p6:=nn (fun hu=>k6 p1 hu p5)
   let p7:=fun hu=>k107 p6 hu
   let p8:=fun hu=>k443 hu a0 p0
   let p9:=fun hu=>k440 hu a0
   let p10:=fun hu=>k73 p6 hu
   let p11:=nn (fun hu=>k425 hu p8 p9 p10)
   let p12:=nn (fun hu=>k454 hu p11 p7 p1 p8 a0)
   let p13:=fun hu=>k223 hu p12
   let p14:=fun hu=>k439 hu p13 a0 p1
   let p15:=nn (fun hu=>k46 hu p7 p14)
   let p16:=fun hu=>k226 hu p12
   let p17:=fun hu=>k181 hu p11
   let p18:=nn (fun hu=>k16 p13 hu p17)
   let p19:=fun hu=>k203 p18 hu
   let p20:=nn (fun hu=>k423 p15 hu p16 p19)
   let p21:=fun hu=>k192 hu p12
   let p22:=fun hu=>k441 hu p21
   k435 p20 p16 p22
  have k456:c 43 = 2 → c 1 = 1 → c 44 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k226 hu a2
   let p1:=fun hu=>k192 hu a2
   let p2:=fun hu=>k441 hu p1
   let p3:=fun hu=>k435 hu p0 p2
   let p4:=fun hu=>k223 hu a2
   let p5:=fun hu=>k181 hu a0
   let p6:=nn (fun hu=>k16 p4 hu p5)
   let p7:=fun hu=>k203 p6 hu
   let p8:=fun hu=>k423 hu p3 p0 p7
   let p9:=fun hu=>k107 a1 hu
   let p10:=fun hu=>k73 a1 hu
   let p11:=fun hu=>k138 hu a0
   let p12:=nn (fun hu=>k19 hu p10 p11)
   let p13:=fun hu=>k103 p12 hu
   let p14:=nn (fun hu=>k32 p13 p7 hu)
   let p15:=fun hu=>k236 p14 hu
   k46 p8 p9 p15
  have k457:c 46 = 1 → c 1 ≠ 0 → c 30 ≠ 0 → c 14 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k149 hu a0
   let p1:=fun hu=>k455 hu a3
   let p2:=fun hu=>k96 a3 hu
   let p3:=nn (fun hu=>k44 p1 p2 hu)
   let p4:=fun hu=>k259 hu p3
   let p5:=nn (fun hu=>k14 hu p0 p4)
   let p6:=fun hu=>k174 p5 hu
   let p7:=fun hu=>k132 hu p3
   let p8:=fun hu=>k163 a3 hu
   let p9:=fun hu=>k413 hu p6 p7 p8
   let p10:=fun hu=>k417 hu p9 p3 a1 a3
   let p11:=fun hu=>k266 hu a0
   let p12:=nn (fun hu=>k48 a2 p11 hu)
   let p13:=fun hu=>k143 p12 hu
   k55 p6 p10 p13
  have k458:c 1 ≠ 0 → c 44 = 0 → c 14 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k192 hu a1
   let p1:=fun hu=>k457 hu a0 p0 a2
   let p2:=fun hu=>k412 hu
   let p3:=nn (fun hu=>k65 hu p1 p2)
   let p4:=fun hu=>k455 hu a2
   let p5:=fun hu=>k96 a2 hu
   let p6:=nn (fun hu=>k44 p4 p5 hu)
   let p7:=fun hu=>k259 hu p6
   let p8:=nn (fun hu=>k419 p3 hu p7)
   let p9:=fun hu=>k247 p8 hu
   let p10:=fun hu=>k276 hu
   let p11:=nn (fun hu=>k38 p9 p10 hu)
   let p12:=fun hu=>k261 hu p11
   let p13:=fun hu=>k251 p8 hu
   let p14:=fun hu=>k186 p6 hu
   let p15:=nn (fun hu=>k64 p13 hu p14)
   let p16:=fun hu=>k134 hu p15
   let p17:=fun hu=>k452 hu a2
   let p18:=fun hu=>k81 hu a2
   let p19:=nn (fun hu=>k8 p17 p18 hu)
   let p20:=fun hu=>k210 hu p19
   let p21:=nn (fun hu=>k6 a0 hu p20)
   let p22:=fun hu=>k456 hu p21 a1
   let p23:=fun hu=>k73 p21 hu
   k437 p12 p16 p22 p23
  have k459:c 7 = 0 → c 23 ≠ 2 → c 13 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k64 p0 hu a3)
   let p2:=fun hu=>k134 hu p1
   let p3:=fun hu=>k247 a0 hu
   let p4:=fun hu=>k276 hu
   let p5:=nn (fun hu=>k38 p3 p4 hu)
   let p6:=fun hu=>k261 hu p5
   let p7:=nn (fun hu=>k10 hu p2 p6)
   let p8:=fun hu=>k126 p7 hu
   let p9:=nn (fun hu=>k36 p8 hu a1)
   let p10:=fun hu=>k206 hu p9
   let p11:=nn (fun hu=>k19 a2 p10 hu)
   let p12:=nn (fun hu=>k425 hu p8 p6 p10)
   k138 p11 p12
  have k460:c 44 = 0 → c 14 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k100 hu a0
   let p1:=nn (fun hu=>k458 hu a0 a1)
   let p2:=fun hu=>k151 p1 hu
   let p3:=fun hu=>k239 a1 hu
   let p4:=nn (fun hu=>k26 p2 p3 hu)
   let p5:=fun hu=>k111 p4 hu
   let p6:=fun hu=>k72 p1 hu
   let p7:=fun hu=>k455 hu a1
   let p8:=fun hu=>k96 a1 hu
   let p9:=nn (fun hu=>k44 p7 p8 hu)
   let p10:=fun hu=>k186 p9 hu
   let p11:=fun hu=>k459 hu p5 p6 p10
   let p12:=fun hu=>k259 hu p9
   let p13:=fun hu=>k419 hu p11 p12
   let p14:=fun hu=>k412 hu
   let p15:=nn (fun hu=>k65 p13 hu p14)
   let p16:=fun hu=>k149 hu p15
   let p17:=nn (fun hu=>k14 hu p16 p12)
   let p18:=fun hu=>k174 p17 hu
   let p19:=fun hu=>k132 hu p9
   let p20:=fun hu=>k163 a1 hu
   let p21:=fun hu=>k413 hu p18 p19 p20
   let p22:=nn (fun hu=>k50 p0 hu p21)
   let p23:=fun hu=>k192 hu a0
   let p24:=fun hu=>k266 hu p15
   let p25:=nn (fun hu=>k48 p23 p24 hu)
   let p26:=fun hu=>k143 p25 hu
   let p27:=nn (fun hu=>k55 p18 hu p26)
   k160 p22 p27
  have k461:c 30 = 2 → c 1 = 0 → c 14 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k106 a1 hu
   let p1:=fun hu=>k7 a1 hu
   let p2:=fun hu=>k460 hu a2
   let p3:=fun hu=>k194 a0 hu
   let p4:=nn (fun hu=>k63 p2 hu p3)
   let p5:=fun hu=>k224 hu p4
   let p6:=fun hu=>k151 a1 hu
   let p7:=fun hu=>k239 a2 hu
   let p8:=nn (fun hu=>k26 p6 p7 hu)
   let p9:=fun hu=>k111 p8 hu
   let p10:=fun hu=>k72 a1 hu
   let p11:=fun hu=>k453 a1 hu p7
   let p12:=fun hu=>k96 a2 hu
   let p13:=nn (fun hu=>k44 p11 p12 hu)
   let p14:=fun hu=>k186 p13 hu
   let p15:=fun hu=>k459 hu p9 p10 p14
   let p16:=fun hu=>k259 hu p13
   let p17:=fun hu=>k419 hu p15 p16
   let p18:=fun hu=>k267 a0 hu
   let p19:=nn (fun hu=>k65 p17 hu p18)
   let p20:=fun hu=>k149 hu p19
   let p21:=nn (fun hu=>k14 hu p20 p16)
   let p22:=fun hu=>k174 p21 hu
   let p23:=fun hu=>k132 hu p13
   let p24:=fun hu=>k163 a2 hu
   let p25:=fun hu=>k413 hu p22 p23 p24
   let p26:=fun hu=>k101 hu p4
   let p27:=fun hu=>k427 hu p23 p24
   let p28:=nn (fun hu=>k363 p25 p26 hu p27)
   let p29:=fun hu=>k117 hu p28
   let p30:=nn (fun hu=>k16 hu p5 p29)
   let p31:=fun hu=>k202 p30 hu
   let p32:=nn (fun hu=>k351 p28 p5 hu)
   let p33:=fun hu=>k138 hu p32
   let p34:=fun hu=>k295 hu p1 p31 p33
   let p35:=nn (fun hu=>k46 p0 hu p34)
   let p36:=fun hu=>k67 hu p35
   let p37:=fun hu=>k208 a1 hu
   let p38:=fun hu=>k81 hu a2
   let p39:=nn (fun hu=>k8 p37 p38 hu)
   let p40:=fun hu=>k156 p39 hu
   let p41:=fun hu=>k405 hu p40 p0
   let p42:=nn (fun hu=>k42 hu p36 p41)
   let p43:=fun hu=>k189 p42 hu
   let p44:=fun hu=>k227 hu p4
   let p45:=nn (fun hu=>k19 p10 hu p33)
   let p46:=fun hu=>k104 p45 hu
   let p47:=nn (fun hu=>k32 p31 p46 hu)
   let p48:=fun hu=>k273 p47 hu
   k61 p43 p44 p48
  have k462:c 21 ≠ 0 → c 21 ≠ 1 → c 13 ≠ 2 → c 11 ≠ 0 → c 27 ≠ 2 → c 29 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k32 a0 a1 hu)
   let p1:=fun hu=>k273 p0 hu
   let p2:=fun hu=>k294 hu p1 a3
   let p3:=nn (fun hu=>k42 p2 hu a4)
   let p4:=fun hu=>k236 p0 hu
   let p5:=nn (fun hu=>k46 a5 hu p4)
   k67 p3 p5
  have k463:c 21 = 0 → c 12 ≠ 2 → c 11 ≠ 0 → c 27 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k16 p0 hu a1)
   let p2:=fun hu=>k224 p1 hu
   let p3:=fun hu=>k271 a0 hu
   let p4:=nn (fun hu=>k383 hu p3 a3 a2)
   let p5:=fun hu=>k228 p4 hu
   k63 a4 p2 p5
  have k464:c 13 ≠ 2 → c 21 ≠ 0 → c 11 ≠ 0 → c 27 ≠ 2 → c 29 ≠ 0 → c 13 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k19 a5 hu a0)
   let p1:=fun hu=>k104 p0 hu
   k462 a1 p1 a0 a2 a3 a4 a6
  have k465:c 36 = 2 → c 11 ≠ 0 → c 27 ≠ 2 → c 29 ≠ 0 → c 13 ≠ 0 → c 1 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k117 hu a0
   let p1:=fun hu=>k463 hu p0 a1 a2 a6
   let p2:=nn (fun hu=>k464 hu p1 a1 a2 a3 a4 a5)
   let p3:=fun hu=>k138 p2 hu
   let p4:=nn (fun hu=>k351 a0 hu p3)
   let p5:=fun hu=>k22 hu p2
   k362 p4 p5 p3 p1
  have k466:c 21 ≠ 1 → c 1 ≠ 1 → c 21 ≠ 0 → c 11 ≠ 0 → c 27 ≠ 2 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k32 a2 a0 hu)
   let p1:=fun hu=>k105 hu p0
   k462 a2 a0 p1 a3 a4 a5 a1
  have k467:c 1 = 0 → c 14 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k151 a0 hu
   let p1:=fun hu=>k239 a1 hu
   let p2:=nn (fun hu=>k26 p0 p1 hu)
   let p3:=fun hu=>k111 p2 hu
   let p4:=fun hu=>k72 a0 hu
   let p5:=fun hu=>k453 a0 hu p1
   let p6:=fun hu=>k96 a1 hu
   let p7:=nn (fun hu=>k44 p5 p6 hu)
   let p8:=fun hu=>k186 p7 hu
   let p9:=fun hu=>k459 hu p3 p4 p8
   let p10:=fun hu=>k259 hu p7
   let p11:=fun hu=>k419 hu p9 p10
   let p12:=fun hu=>k412 hu
   let p13:=nn (fun hu=>k65 p11 hu p12)
   let p14:=fun hu=>k266 hu p13
   let p15:=fun hu=>k461 hu a0 a1
   let p16:=nn (fun hu=>k48 hu p14 p15)
   let p17:=fun hu=>k141 p16 hu
   let p18:=fun hu=>k132 hu p7
   let p19:=fun hu=>k163 a1 hu
   let p20:=fun hu=>k413 hu p17 p18 p19
   let p21:=fun hu=>k215 hu p16
   let p22:=fun hu=>k208 a0 hu
   let p23:=fun hu=>k81 hu a1
   let p24:=nn (fun hu=>k8 p22 p23 hu)
   let p25:=fun hu=>k156 p24 hu
   let p26:=fun hu=>k106 a0 hu
   let p27:=fun hu=>k405 hu p25 p26
   let p28:=fun hu=>k7 a0 hu
   let p29:=fun hu=>k460 hu a1
   let p30:=fun hu=>k465 hu p21 p27 p26 p4 p28 p29
   let p31:=fun hu=>k427 hu p18 p19
   let p32:=nn (fun hu=>k365 p20 p30 p29 hu p31)
   let p33:=fun hu=>k203 p32 hu
   let p34:=fun hu=>k18 p32 hu
   let p35:=fun hu=>k463 hu p34 p21 p27 p29
   k466 p33 p28 p35 p21 p27 p26
  have k468:c 30 = 0 → c 12 ≠ 1 → c 14 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k141 a0 hu
   let p1:=fun hu=>k455 hu a2
   let p2:=fun hu=>k96 a2 hu
   let p3:=nn (fun hu=>k44 p1 p2 hu)
   let p4:=fun hu=>k132 hu p3
   let p5:=fun hu=>k163 a2 hu
   let p6:=fun hu=>k413 hu p0 p4 p5
   let p7:=fun hu=>k192 a0 hu
   let p8:=fun hu=>k427 hu p4 p5
   let p9:=nn (fun hu=>k365 p6 hu p7 a1 p8)
   let p10:=fun hu=>k265 a0 hu
   let p11:=fun hu=>k403 a1 hu
   let p12:=nn (fun hu=>k65 p10 hu p11)
   let p13:=fun hu=>k149 hu p12
   let p14:=fun hu=>k259 hu p3
   let p15:=nn (fun hu=>k14 hu p13 p14)
   let p16:=fun hu=>k123 hu p15
   let p17:=fun hu=>k186 p3 hu
   let p18:=fun hu=>k467 hu a2
   let p19:=fun hu=>k239 a2 hu
   let p20:=fun hu=>k415 hu p16 p17 p18 p19
   k351 p9 a1 p20
  have k469:c 30 ≠ 2 → c 12 ≠ 1 → c 21 ≠ 2 → c 14 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k468 hu a1 a3
   let p1:=nn (fun hu=>k48 p0 hu a0)
   let p2:=fun hu=>k216 hu p1
   let p3:=fun hu=>k441 hu p0
   let p4:=nn (fun hu=>k15 hu p2 p3)
   let p5:=fun hu=>k467 hu a3
   let p6:=fun hu=>k452 hu a3
   let p7:=fun hu=>k81 hu a3
   let p8:=nn (fun hu=>k8 p6 p7 hu)
   let p9:=fun hu=>k210 hu p8
   let p10:=nn (fun hu=>k6 p5 hu p9)
   let p11:=fun hu=>k73 p10 hu
   let p12:=fun hu=>k455 hu a3
   let p13:=fun hu=>k96 a3 hu
   let p14:=nn (fun hu=>k44 p12 p13 hu)
   k426 p4 p11 a2 a1 a0 p14
  have k470:c 12 ≠ 1 → c 21 ≠ 2 → c 14 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k467 hu a2
   let p1:=fun hu=>k468 hu a0 a2
   let p2:=fun hu=>k457 hu p0 p1 a2
   let p3:=fun hu=>k403 a0 hu
   let p4:=nn (fun hu=>k65 hu p2 p3)
   let p5:=fun hu=>k455 hu a2
   let p6:=fun hu=>k96 a2 hu
   let p7:=nn (fun hu=>k44 p5 p6 hu)
   let p8:=fun hu=>k259 hu p7
   let p9:=nn (fun hu=>k419 p4 hu p8)
   let p10:=fun hu=>k247 p9 hu
   let p11:=fun hu=>k276 hu
   let p12:=nn (fun hu=>k38 p10 p11 hu)
   let p13:=fun hu=>k261 hu p12
   let p14:=fun hu=>k251 p9 hu
   let p15:=fun hu=>k186 p7 hu
   let p16:=nn (fun hu=>k64 p14 hu p15)
   let p17:=fun hu=>k134 hu p16
   let p18:=fun hu=>k452 hu a2
   let p19:=fun hu=>k81 hu a2
   let p20:=nn (fun hu=>k8 p18 p19 hu)
   let p21:=fun hu=>k210 hu p20
   let p22:=nn (fun hu=>k6 p0 hu p21)
   let p23:=fun hu=>k73 p22 hu
   let p24:=nn (fun hu=>k437 p13 p17 hu p23)
   let p25:=nn (fun hu=>k469 hu a0 a1 a2)
   let p26:=fun hu=>k460 hu a2
   let p27:=fun hu=>k148 hu p4
   let p28:=nn (fun hu=>k14 p27 hu p8)
   let p29:=fun hu=>k175 p28 hu
   let p30:=fun hu=>k143 p25 hu
   let p31:=nn (fun hu=>k55 hu p29 p30)
   let p32:=fun hu=>k220 hu p31
   let p33:=fun hu=>k444 p25 hu p26 p32
   k431 p24 p33 a0
  have k471:c 21 ≠ 2 → c 14 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k470 hu a0 a1)
   let p1:=fun hu=>k203 p0 hu
   let p2:=nn (fun hu=>k32 hu p1 a0)
   let p3:=fun hu=>k103 hu p2
   let p4:=fun hu=>k467 hu a1
   let p5:=fun hu=>k452 hu a1
   let p6:=fun hu=>k81 hu a1
   let p7:=nn (fun hu=>k8 p5 p6 hu)
   let p8:=fun hu=>k210 hu p7
   let p9:=nn (fun hu=>k6 p4 hu p8)
   let p10:=fun hu=>k73 p9 hu
   let p11:=nn (fun hu=>k19 p3 p10 hu)
   let p12:=fun hu=>k138 p11 hu
   let p13:=fun hu=>k460 hu a1
   let p14:=fun hu=>k224 p0 hu
   let p15:=nn (fun hu=>k63 p13 p14 hu)
   let p16:=fun hu=>k194 hu p15
   let p17:=fun hu=>k455 hu a1
   let p18:=fun hu=>k96 a1 hu
   let p19:=nn (fun hu=>k44 p17 p18 hu)
   let p20:=fun hu=>k239 a1 hu
   let p21:=nn (fun hu=>k420 hu p12 p0 p16 p19 p4 p20)
   let p22:=fun hu=>k207 p11 hu
   let p23:=fun hu=>k186 p19 hu
   k459 p21 p22 p3 p23
  have k472:c 12 = 1 → c 14 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k471 hu a1)
   let p1:=fun hu=>k33 hu p0
   let p2:=fun hu=>k460 hu a1
   let p3:=fun hu=>k224 a0 hu
   let p4:=nn (fun hu=>k63 p2 p3 hu)
   let p5:=fun hu=>k194 hu p4
   let p6:=fun hu=>k467 hu a1
   let p7:=fun hu=>k452 hu a1
   let p8:=fun hu=>k81 hu a1
   let p9:=nn (fun hu=>k8 p7 p8 hu)
   let p10:=fun hu=>k210 hu p9
   let p11:=nn (fun hu=>k6 p6 hu p10)
   let p12:=fun hu=>k107 p11 hu
   let p13:=fun hu=>k236 p0 hu
   let p14:=nn (fun hu=>k46 hu p12 p13)
   let p15:=fun hu=>k89 p14 hu
   let p16:=nn (fun hu=>k449 hu p1 p5 p2 p15)
   let p17:=fun hu=>k265 p16 hu
   let p18:=fun hu=>k73 p11 hu
   let p19:=nn (fun hu=>k362 a0 p18 hu p1)
   let p20:=fun hu=>k455 hu a1
   let p21:=fun hu=>k96 a1 hu
   let p22:=nn (fun hu=>k44 p20 p21 hu)
   let p23:=fun hu=>k186 p22 hu
   let p24:=fun hu=>k239 a1 hu
   let p25:=nn (fun hu=>k415 p19 hu p23 p6 p24)
   let p26:=fun hu=>k123 p25 hu
   let p27:=fun hu=>k259 hu p22
   let p28:=nn (fun hu=>k14 p26 hu p27)
   let p29:=fun hu=>k149 p28 hu
   let p30:=fun hu=>k412 hu
   k65 p17 p29 p30
  have k473:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k472 hu a0
   let p1:=fun hu=>k468 hu p0 a0
   let p2:=nn (fun hu=>k471 hu a0)
   let p3:=fun hu=>k33 hu p2
   let p4:=fun hu=>k460 hu a0
   let p5:=fun hu=>k467 hu a0
   let p6:=fun hu=>k452 hu a0
   let p7:=fun hu=>k81 hu a0
   let p8:=nn (fun hu=>k8 p6 p7 hu)
   let p9:=fun hu=>k210 hu p8
   let p10:=nn (fun hu=>k6 p5 hu p9)
   let p11:=fun hu=>k107 p10 hu
   let p12:=fun hu=>k236 p2 hu
   let p13:=nn (fun hu=>k46 hu p11 p12)
   let p14:=fun hu=>k89 p13 hu
   let p15:=nn (fun hu=>k449 p1 p3 hu p4 p14)
   let p16:=fun hu=>k73 p10 hu
   let p17:=fun hu=>k105 hu p2
   let p18:=nn (fun hu=>k19 hu p16 p17)
   let p19:=fun hu=>k205 p18 hu
   let p20:=fun hu=>k457 hu p5 p1 a0
   let p21:=fun hu=>k412 hu
   let p22:=nn (fun hu=>k65 hu p20 p21)
   let p23:=fun hu=>k455 hu a0
   let p24:=fun hu=>k96 a0 hu
   let p25:=nn (fun hu=>k44 p23 p24 hu)
   let p26:=fun hu=>k259 hu p25
   let p27:=nn (fun hu=>k419 p22 hu p26)
   let p28:=fun hu=>k247 p27 hu
   let p29:=fun hu=>k276 hu
   let p30:=nn (fun hu=>k38 p28 p29 hu)
   let p31:=fun hu=>k261 hu p30
   let p32:=nn (fun hu=>k425 hu p19 p31 p16)
   let p33:=nn (fun hu=>k431 p32 hu p0)
   let p34:=fun hu=>k148 hu p22
   let p35:=nn (fun hu=>k14 p34 hu p26)
   let p36:=fun hu=>k175 p35 hu
   let p37:=fun hu=>k143 p15 hu
   let p38:=nn (fun hu=>k55 hu p36 p37)
   let p39:=fun hu=>k220 hu p38
   k444 p15 p33 p4 p39
  have k474:c 7 = 0 → c 45 ≠ 2 → c 13 ≠ 1 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k123 a0 hu
   let p1:=fun hu=>k247 a0 hu
   let p2:=fun hu=>k276 hu
   let p3:=nn (fun hu=>k38 p1 p2 hu)
   let p4:=fun hu=>k261 hu p3
   let p5:=fun hu=>k251 a0 hu
   let p6:=nn (fun hu=>k64 p5 hu a1)
   let p7:=fun hu=>k134 hu p6
   let p8:=nn (fun hu=>k437 p4 p7 hu a2)
   let p9:=nn (fun hu=>k431 p8 hu a4)
   let p10:=nn (fun hu=>k444 a3 p9 a5 hu)
   let p11:=fun hu=>k220 p10 hu
   let p12:=fun hu=>k143 a3 hu
   let p13:=nn (fun hu=>k55 p11 hu p12)
   let p14:=fun hu=>k175 hu p13
   let p15:=fun hu=>k130 p10 hu
   let p16:=fun hu=>k185 hu p6
   let p17:=nn (fun hu=>k44 p15 p16 hu)
   let p18:=fun hu=>k259 hu p17
   k14 p0 p14 p18
  have k475:c 43 = 2 → c 45 ≠ 2 → c 1 ≠ 0 → c 13 ≠ 1 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k431 a0 hu a5)
   let p1:=nn (fun hu=>k444 a4 p0 a6 hu)
   let p2:=fun hu=>k211 p1 hu
   let p3:=fun hu=>k54 hu p0
   let p4:=fun hu=>k79 hu p0
   let p5:=fun hu=>k292 hu p3 p4
   let p6:=nn (fun hu=>k39 p2 p5 hu)
   let p7:=fun hu=>k122 p6 hu
   let p8:=fun hu=>k199 p1 hu
   let p9:=fun hu=>k473 hu
   let p10:=fun hu=>k302 hu p7 p8 p9
   let p11:=fun hu=>k474 hu a1 a3 a4 a5 a6
   let p12:=nn (fun hu=>k415 a0 p11 a1 a2 hu)
   let p13:=fun hu=>k27 p12 hu
   let p14:=fun hu=>k290 hu a2 p9 p13
   let p15:=nn (fun hu=>k8 p10 hu p14)
   let p16:=fun hu=>k155 p15 hu
   let p17:=fun hu=>k289 hu p8 p7 p9
   let p18:=nn (fun hu=>k58 hu p16 p17)
   let p19:=fun hu=>k89 hu p18
   let p20:=fun hu=>k152 hu p12
   let p21:=fun hu=>k138 hu a0
   let p22:=nn (fun hu=>k19 hu a3 p21)
   let p23:=fun hu=>k103 p22 hu
   let p24:=fun hu=>k295 hu p20 p23 p21
   let p25:=nn (fun hu=>k46 p19 hu p24)
   let p26:=fun hu=>k67 hu p25
   let p27:=fun hu=>k3 p1 hu
   let p28:=fun hu=>k220 p1 hu
   let p29:=fun hu=>k293 hu p5 p4 p27 p9 p28 p13
   let p30:=nn (fun hu=>k42 hu p26 p29)
   let p31:=fun hu=>k189 p30 hu
   let p32:=fun hu=>k194 a4 hu
   let p33:=nn (fun hu=>k63 a6 hu p32)
   let p34:=fun hu=>k227 hu p33
   let p35:=fun hu=>k235 hu p25
   let p36:=nn (fun hu=>k32 p23 p35 hu)
   let p37:=fun hu=>k273 p36 hu
   k61 p31 p34 p37
  have k476:c 1 = 1 → c 25 = 0 → c 33 = 2 → c 15 ≠ 1 → c 43 ≠ 2 → c 7 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k473 hu
   let p1:=fun hu=>k438 a4 a0 hu
   let p2:=fun hu=>k355 hu p1 p0 a6
   let p3:=nn (fun hu=>k26 p2 a3 hu)
   let p4:=fun hu=>k240 hu p3
   let p5:=nn (fun hu=>k23 hu p0 p4)
   let p6:=fun hu=>k80 hu p5
   let p7:=fun hu=>k209 a0 hu
   let p8:=nn (fun hu=>k8 p6 p7 hu)
   let p9:=fun hu=>k156 p8 hu
   let p10:=fun hu=>k311 hu p6 p9 p0
   let p11:=fun hu=>k162 p5 hu
   let p12:=nn (fun hu=>k364 a1 hu p10 p11)
   let p13:=fun hu=>k5 p12 hu
   let p14:=fun hu=>k120 a1 hu
   let p15:=nn (fun hu=>k41 p14 hu p10)
   let p16:=fun hu=>k87 p15 hu
   let p17:=nn (fun hu=>k413 a2 hu p13 p16)
   let p18:=fun hu=>k174 hu p17
   let p19:=fun hu=>k131 p12 hu
   let p20:=nn (fun hu=>k44 p1 p19 hu)
   let p21:=fun hu=>k259 hu p20
   let p22:=nn (fun hu=>k14 p18 hu p21)
   let p23:=fun hu=>k419 hu a5 p21
   let p24:=fun hu=>k412 hu
   let p25:=nn (fun hu=>k65 p23 hu p24)
   k149 p22 p25
  have k477:c 1 = 2 → c 15 ≠ 1 → c 43 ≠ 2 → c 7 ≠ 0 → c 45 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k26 hu a1 p0)
   let p2:=fun hu=>k109 p1 hu
   let p3:=fun hu=>k316 hu a2
   let p4:=nn (fun hu=>k309 p2 p3 a5 a2 hu)
   let p5:=fun hu=>k473 hu
   let p6:=nn (fun hu=>k355 p1 hu p5 a4)
   k440 p4 p6
  have k478:c 45 ≠ 2 → c 1 ≠ 0 → c 13 ≠ 1 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k475 hu a0 a1 a2 a3 a4 a5
   let p1:=fun hu=>k356 a2 hu p0 a1
   let p2:=fun hu=>k474 hu a0 a2 a3 a4 a5
   let p3:=fun hu=>k477 hu p1 p0 p2 a0 a2
   let p4:=nn (fun hu=>k6 a1 hu p3)
   let p5:=fun hu=>k194 a3 hu
   let p6:=nn (fun hu=>k63 a5 hu p5)
   let p7:=fun hu=>k101 hu p6
   let p8:=fun hu=>k351 hu a4 p0
   let p9:=fun hu=>k473 hu
   let p10:=fun hu=>k438 p0 p4 hu
   let p11:=fun hu=>k355 hu p10 p9 a0
   let p12:=nn (fun hu=>k26 p11 p1 hu)
   let p13:=fun hu=>k240 hu p12
   let p14:=nn (fun hu=>k23 hu p9 p13)
   let p15:=fun hu=>k80 hu p14
   let p16:=fun hu=>k209 p4 hu
   let p17:=nn (fun hu=>k8 p15 p16 hu)
   let p18:=fun hu=>k156 p17 hu
   let p19:=fun hu=>k311 hu p15 p18 p9
   let p20:=fun hu=>k312 hu p19
   let p21:=nn (fun hu=>k363 hu p7 p8 p20)
   let p22:=fun hu=>k476 p4 hu p21 p1 p0 p2 a0
   let p23:=nn (fun hu=>k39 p22 p20 hu)
   k170 p23 p21
  have k479:c 43 ≠ 2 → c 15 ≠ 2 → c 6 ≠ 2 → c 1 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k356 a4 hu a0 a3
   let p1:=nn (fun hu=>k26 hu p0 a1)
   let p2:=nn (fun hu=>k425 a0 hu a2 a4)
   k109 p1 p2
  have k480:c 1 ≠ 0 → c 13 ≠ 1 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k478 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k243 hu p0
   let p2:=fun hu=>k135 hu p0
   let p3:=nn (fun hu=>k479 hu p1 p2 a0 a1)
   let p4:=nn (fun hu=>k431 p3 hu a3)
   let p5:=nn (fun hu=>k444 a2 p4 a4 hu)
   let p6:=fun hu=>k211 p5 hu
   let p7:=fun hu=>k54 hu p4
   let p8:=fun hu=>k79 hu p4
   let p9:=fun hu=>k292 hu p7 p8
   let p10:=nn (fun hu=>k39 p6 p9 hu)
   let p11:=fun hu=>k122 p10 hu
   let p12:=fun hu=>k199 p5 hu
   let p13:=fun hu=>k473 hu
   let p14:=fun hu=>k302 hu p11 p12 p13
   let p15:=fun hu=>k290 hu a0 p13 p1
   let p16:=nn (fun hu=>k8 p14 hu p15)
   let p17:=fun hu=>k155 p16 hu
   let p18:=fun hu=>k289 hu p12 p11 p13
   let p19:=nn (fun hu=>k58 hu p17 p18)
   let p20:=fun hu=>k89 hu p19
   let p21:=fun hu=>k330 hu p14 p13 p1
   let p22:=nn (fun hu=>k6 a0 p21 hu)
   let p23:=fun hu=>k108 p22 hu
   let p24:=nn (fun hu=>k46 p20 hu p23)
   let p25:=fun hu=>k67 hu p24
   let p26:=fun hu=>k3 p5 hu
   let p27:=fun hu=>k220 p5 hu
   let p28:=fun hu=>k293 hu p9 p8 p26 p13 p27 p1
   let p29:=nn (fun hu=>k42 hu p25 p28)
   let p30:=fun hu=>k189 p29 hu
   let p31:=fun hu=>k194 a2 hu
   let p32:=nn (fun hu=>k63 a4 hu p31)
   let p33:=fun hu=>k227 hu p32
   let p34:=fun hu=>k138 hu p3
   let p35:=nn (fun hu=>k19 hu a1 p34)
   let p36:=fun hu=>k103 p35 hu
   let p37:=fun hu=>k235 hu p24
   let p38:=nn (fun hu=>k32 p36 p37 hu)
   let p39:=fun hu=>k273 p38 hu
   k61 p30 p33 p39
  have k481:c 33 ≠ 2 → c 45 = 2 → c 43 ≠ 2 → c 3 ≠ 0 → c 29 ≠ 0 → c 1 ≠ 1 → c 44 ≠ 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k63 a8 hu a6)
   let p1:=fun hu=>k101 hu p0
   let p2:=fun hu=>k351 hu a7 a2
   let p3:=nn (fun hu=>k363 a0 p1 p2 hu)
   let p4:=fun hu=>k40 p3 hu
   let p5:=fun hu=>k212 hu p3
   let p6:=fun hu=>k473 hu
   let p7:=nn (fun hu=>k50 hu p1 a0)
   let p8:=fun hu=>k159 p7 hu
   let p9:=fun hu=>k243 hu a1
   let p10:=fun hu=>k135 hu a1
   let p11:=nn (fun hu=>k318 a0 p4 a3 hu a2 a4 a6 p5 p6 p8 p9 p10)
   let p12:=nn (fun hu=>k326 p4 a5 p9 hu a4 p5 p6)
   let p13:=nn (fun hu=>k376 p12 hu a4)
   k43 p11 p13
  have k482:c 40 = 2 → c 21 ≠ 2 → c 29 ≠ 0 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k91 hu a0
   let p1:=fun hu=>k59 hu a0
   let p2:=fun hu=>k432 hu p0 a4 a3 p1
   let p3:=nn (fun hu=>k32 p2 hu a1)
   let p4:=nn (fun hu=>k46 a2 hu p0)
   k235 p3 p4
  have k483:c 45 = 2 → c 40 ≠ 2 → c 43 ≠ 2 → c 3 ≠ 0 → c 29 ≠ 0 → c 1 ≠ 1 → c 44 ≠ 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k481 hu a0 a2 a3 a4 a5 a6 a7 a8)
   let p1:=fun hu=>k170 hu p0
   let p2:=fun hu=>k243 hu a0
   let p3:=fun hu=>k473 hu
   let p4:=nn (fun hu=>k326 p1 a5 p2 a1 a4 hu p3)
   let p5:=fun hu=>k131 p4 hu
   let p6:=fun hu=>k186 hu a0
   let p7:=nn (fun hu=>k44 hu p5 p6)
   let p8:=fun hu=>k95 hu p7
   let p9:=nn (fun hu=>k23 p8 p3 hu)
   let p10:=fun hu=>k82 hu p9
   let p11:=nn (fun hu=>k8 a3 hu p10)
   let p12:=fun hu=>k200 p4 hu
   let p13:=fun hu=>k164 p9 hu
   let p14:=nn (fun hu=>k57 hu p12 p13)
   let p15:=fun hu=>k165 hu p14
   k299 p11 p15 a1
  have k484:c 15 ≠ 2 → c 39 ≠ 1 → c 7 ≠ 0 → c 33 = 2 → c 45 ≠ 2 → c 40 ≠ 2 → c 15 ≠ 0 → c 29 ≠ 0 → c 1 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k170 hu a3
   let p1:=nn (fun hu=>k26 a6 hu a0)
   let p2:=fun hu=>k239 hu p1
   let p3:=nn (fun hu=>k326 p0 a8 a0 a5 a7 hu p2)
   let p4:=fun hu=>k5 p3 hu
   let p5:=nn (fun hu=>k413 a3 hu p4 a1)
   let p6:=fun hu=>k174 hu p5
   let p7:=fun hu=>k242 p1 hu
   let p8:=nn (fun hu=>k64 hu p7 a4)
   let p9:=fun hu=>k184 hu p8
   let p10:=fun hu=>k131 p3 hu
   let p11:=nn (fun hu=>k44 p9 p10 hu)
   let p12:=fun hu=>k259 hu p11
   let p13:=nn (fun hu=>k14 p6 hu p12)
   let p14:=fun hu=>k419 hu a2 p12
   let p15:=fun hu=>k405 hu a5 a7
   let p16:=fun hu=>k406 p15 hu
   let p17:=nn (fun hu=>k65 p14 hu p16)
   k149 p13 p17
  have k485:c 13 ≠ 1 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 a1 hu
   let p1:=nn (fun hu=>k63 a3 hu p0)
   let p2:=fun hu=>k101 hu p1
   let p3:=nn (fun hu=>k480 hu a0 a1 a2 a3)
   let p4:=fun hu=>k72 p3 hu
   let p5:=nn (fun hu=>k19 p4 a0 hu)
   let p6:=fun hu=>k138 p5 hu
   let p7:=fun hu=>k351 hu a2 p6
   let p8:=fun hu=>k208 p3 hu
   let p9:=fun hu=>k105 p5 hu
   let p10:=fun hu=>k106 p3 hu
   let p11:=fun hu=>k482 hu p9 p10 a2 a3
   let p12:=fun hu=>k473 hu
   let p13:=fun hu=>k311 hu p8 p11 p12
   let p14:=fun hu=>k312 hu p13
   let p15:=nn (fun hu=>k363 hu p2 p7 p14)
   let p16:=fun hu=>k170 hu p15
   let p17:=nn (fun hu=>k39 hu p14 p16)
   let p18:=fun hu=>k120 p17 hu
   let p19:=nn (fun hu=>k41 p18 hu p13)
   let p20:=fun hu=>k87 p19 hu
   let p21:=fun hu=>k207 p5 hu
   let p22:=fun hu=>k7 p3 hu
   let p23:=fun hu=>k483 hu p11 p6 p8 p10 p22 p0 a2 a3
   let p24:=fun hu=>k459 hu p21 p4 p23
   let p25:=fun hu=>k151 p3 hu
   let p26:=nn (fun hu=>k484 hu p20 p24 p15 p23 p11 p25 p10 p22)
   let p27:=fun hu=>k240 hu p26
   let p28:=nn (fun hu=>k23 hu p12 p27)
   let p29:=fun hu=>k162 p28 hu
   let p30:=nn (fun hu=>k364 p17 hu p13 p29)
   let p31:=fun hu=>k5 p30 hu
   let p32:=nn (fun hu=>k413 p15 hu p31 p20)
   let p33:=fun hu=>k174 hu p32
   let p34:=fun hu=>k27 hu p26
   let p35:=fun hu=>k453 p3 hu p34
   let p36:=fun hu=>k131 p30 hu
   let p37:=nn (fun hu=>k44 p35 p36 hu)
   let p38:=fun hu=>k259 hu p37
   let p39:=nn (fun hu=>k14 p33 hu p38)
   let p40:=fun hu=>k419 hu p24 p38
   let p41:=fun hu=>k267 a1 hu
   let p42:=nn (fun hu=>k65 p40 hu p41)
   k149 p39 p42
  have k486:c 25 = 0 → c 26 ≠ 2 → c 39 ≠ 0 → c 7 ≠ 0 → c 28 ≠ 0 → c 33 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=nn (fun hu=>k50 p0 a5 hu)
   let p2:=nn (fun hu=>k364 a0 hu a1 a2)
   let p3:=fun hu=>k5 p2 hu
   let p4:=fun hu=>k120 a0 hu
   let p5:=nn (fun hu=>k41 p4 hu a1)
   let p6:=fun hu=>k87 p5 hu
   let p7:=nn (fun hu=>k413 p1 hu p3 p6)
   let p8:=fun hu=>k174 hu p7
   let p9:=fun hu=>k131 p2 hu
   let p10:=nn (fun hu=>k44 a4 p9 hu)
   let p11:=fun hu=>k259 hu p10
   let p12:=nn (fun hu=>k14 p8 hu p11)
   let p13:=fun hu=>k419 hu a3 p11
   let p14:=fun hu=>k412 hu
   let p15:=nn (fun hu=>k65 p13 hu p14)
   k149 p12 p15
  have k487:c 40 ≠ 2 → c 15 = 2 → c 1 = 0 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k208 a2 hu
   let p1:=fun hu=>k467 a2 hu
   let p2:=fun hu=>k311 hu p0 a0 p1
   let p3:=fun hu=>k240 hu a1
   let p4:=nn (fun hu=>k23 hu p1 p3)
   let p5:=fun hu=>k162 p4 hu
   let p6:=fun hu=>k111 a1 hu
   let p7:=fun hu=>k72 a2 hu
   let p8:=fun hu=>k243 a1 hu
   let p9:=fun hu=>k459 hu p6 p7 p8
   let p10:=fun hu=>k27 hu a1
   let p11:=fun hu=>k453 a2 hu p10
   let p12:=fun hu=>k194 a3 hu
   let p13:=nn (fun hu=>k63 a5 hu p12)
   let p14:=fun hu=>k101 hu p13
   let p15:=fun hu=>k486 hu p2 p5 p9 p11 p14
   let p16:=fun hu=>k312 hu p2
   let p17:=nn (fun hu=>k39 p15 p16 hu)
   let p18:=fun hu=>k170 p17 hu
   let p19:=nn (fun hu=>k363 p18 p14 hu p16)
   let p20:=fun hu=>k117 hu p19
   let p21:=nn (fun hu=>k16 hu a4 p20)
   let p22:=fun hu=>k202 p21 hu
   let p23:=nn (fun hu=>k485 hu a3 a4 a5)
   let p24:=fun hu=>k104 p23 hu
   let p25:=fun hu=>k106 a2 hu
   let p26:=fun hu=>k405 hu a0 p25
   let p27:=fun hu=>k7 a2 hu
   let p28:=nn (fun hu=>k465 p19 hu p26 p25 p7 p27 a5)
   let p29:=fun hu=>k244 p28 hu
   let p30:=fun hu=>k227 hu p13
   let p31:=nn (fun hu=>k61 p29 p30 hu)
   let p32:=fun hu=>k273 hu p31
   k32 p22 p24 p32
  have k488:c 15 = 2 → c 1 = 0 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k467 a1 hu
   let p1:=fun hu=>k240 hu a0
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=nn (fun hu=>k487 hu a0 a1 a2 a3 a4)
   let p4:=fun hu=>k106 a1 hu
   let p5:=nn (fun hu=>k482 p3 hu p4 a3 a4)
   let p6:=fun hu=>k204 hu p5
   let p7:=nn (fun hu=>k16 hu a3 p6)
   let p8:=fun hu=>k179 p7 hu
   let p9:=nn (fun hu=>k485 hu a2 a3 a4)
   let p10:=fun hu=>k137 p9 hu
   let p11:=nn (fun hu=>k62 p8 p10 hu)
   let p12:=nn (fun hu=>k431 p11 hu a3)
   let p13:=nn (fun hu=>k444 a2 p12 a4 hu)
   let p14:=fun hu=>k4 p13 hu
   let p15:=fun hu=>k286 hu p3 p0
   let p16:=fun hu=>k280 hu
   let p17:=fun hu=>k188 hu p3
   let p18:=nn (fun hu=>k13 hu p16 p17)
   let p19:=fun hu=>k229 hu p18
   let p20:=fun hu=>k156 hu p3
   let p21:=fun hu=>k59 hu p3
   let p22:=fun hu=>k54 hu p12
   let p23:=fun hu=>k79 hu p12
   let p24:=fun hu=>k292 hu p22 p23
   k390 p2 p14 p15 p0 p19 p20 p21 p24
  have k489:c 40 = 2 → c 1 = 0 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k106 a1 hu
   let p1:=nn (fun hu=>k376 a0 hu p0)
   let p2:=nn (fun hu=>k482 a0 hu p0 a3 a4)
   let p3:=fun hu=>k204 hu p2
   let p4:=nn (fun hu=>k16 hu a3 p3)
   let p5:=fun hu=>k179 p4 hu
   let p6:=nn (fun hu=>k485 hu a2 a3 a4)
   let p7:=fun hu=>k137 p6 hu
   let p8:=nn (fun hu=>k62 p5 p7 hu)
   let p9:=nn (fun hu=>k431 p8 hu a3)
   let p10:=fun hu=>k54 hu p9
   let p11:=fun hu=>k79 hu p9
   let p12:=fun hu=>k292 hu p10 p11
   let p13:=nn (fun hu=>k444 a2 p9 a4 hu)
   let p14:=fun hu=>k3 p13 hu
   let p15:=fun hu=>k467 a1 hu
   let p16:=fun hu=>k220 p13 hu
   let p17:=fun hu=>k488 hu a1 a2 a3 a4
   k293 p1 p12 p11 p14 p15 p16 p17
  have k490:c 36 = 2 → c 1 = 0 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k485 hu a2 a3 a4)
   let p1:=fun hu=>k22 p0 hu
   let p2:=fun hu=>k117 hu a0
   let p3:=nn (fun hu=>k16 hu a3 p2)
   let p4:=fun hu=>k202 p3 hu
   let p5:=fun hu=>k54 hu a0
   let p6:=fun hu=>k79 hu a0
   let p7:=fun hu=>k292 hu p5 p6
   let p8:=nn (fun hu=>k444 a2 a0 a4 hu)
   let p9:=fun hu=>k3 p8 hu
   let p10:=fun hu=>k467 a1 hu
   let p11:=fun hu=>k220 p8 hu
   let p12:=fun hu=>k488 hu a1 a2 a3 a4
   let p13:=fun hu=>k293 hu p7 p6 p9 p10 p11 p12
   let p14:=fun hu=>k106 a1 hu
   let p15:=fun hu=>k72 a1 hu
   let p16:=fun hu=>k7 a1 hu
   let p17:=nn (fun hu=>k464 p1 p4 hu p13 p14 p15 p16)
   let p18:=fun hu=>k244 p17 hu
   let p19:=fun hu=>k194 a2 hu
   let p20:=nn (fun hu=>k63 a4 hu p19)
   let p21:=fun hu=>k227 hu p20
   let p22:=fun hu=>k104 p0 hu
   let p23:=nn (fun hu=>k32 p4 p22 hu)
   let p24:=fun hu=>k273 p23 hu
   k61 p18 p21 p24
  have k491:c 1 = 0 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k194 a1 hu
   let p1:=nn (fun hu=>k63 a3 hu p0)
   let p2:=fun hu=>k101 hu p1
   let p3:=fun hu=>k490 hu a0 a1 a2 a3
   let p4:=fun hu=>k208 a0 hu
   let p5:=fun hu=>k489 hu a0 a1 a2 a3
   let p6:=fun hu=>k467 a0 hu
   let p7:=fun hu=>k311 hu p4 p5 p6
   let p8:=fun hu=>k312 hu p7
   let p9:=nn (fun hu=>k363 hu p2 p3 p8)
   let p10:=fun hu=>k170 hu p9
   let p11:=fun hu=>k7 a0 hu
   let p12:=fun hu=>k488 hu a0 a1 a2 a3
   let p13:=fun hu=>k106 a0 hu
   let p14:=nn (fun hu=>k326 p10 p11 p12 p5 p13 hu p6)
   let p15:=fun hu=>k151 a0 hu
   let p16:=nn (fun hu=>k26 p15 hu p12)
   let p17:=fun hu=>k242 p16 hu
   let p18:=fun hu=>k431 hu p3 a2
   let p19:=fun hu=>k483 hu p5 p18 p4 p13 p11 p0 a2 a3
   let p20:=nn (fun hu=>k64 hu p17 p19)
   let p21:=fun hu=>k251 hu p20
   let p22:=nn (fun hu=>k484 p12 hu p21 p9 p19 p5 p15 p13 p11)
   k200 p14 p22
  have k492:c 33 = 2 → c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k485 hu a1 a2 a3)
   let p1:=fun hu=>k206 p0 hu
   let p2:=fun hu=>k22 p0 hu
   let p3:=fun hu=>k491 hu a1 a2 a3
   let p4:=fun hu=>k341 hu p1 p2 p3
   let p5:=fun hu=>k170 hu a0
   let p6:=fun hu=>k73 hu p0
   let p7:=fun hu=>k137 p0 hu
   let p8:=fun hu=>k79 a0 hu
   let p9:=fun hu=>k431 hu p8 a2
   let p10:=nn (fun hu=>k62 hu p7 p9)
   let p11:=fun hu=>k179 hu p10
   let p12:=nn (fun hu=>k16 p11 a2 hu)
   let p13:=fun hu=>k204 p12 hu
   let p14:=fun hu=>k104 p0 hu
   let p15:=nn (fun hu=>k32 hu p14 p13)
   let p16:=fun hu=>k234 p15 hu
   let p17:=fun hu=>k482 hu p13 p16 a2 a3
   let p18:=fun hu=>k473 hu
   let p19:=nn (fun hu=>k326 p5 p6 p4 p17 p16 hu p18)
   let p20:=fun hu=>k200 p19 hu
   let p21:=nn (fun hu=>k6 p3 p6 hu)
   let p22:=fun hu=>k108 p21 hu
   let p23:=nn (fun hu=>k432 p15 p22 a3 a2 hu)
   let p24:=fun hu=>k154 hu p23
   let p25:=fun hu=>k102 a0 hu
   let p26:=fun hu=>k483 hu p17 p9 p24 p16 p6 p25 a2 a3
   let p27:=fun hu=>k210 p21 hu
   let p28:=nn (fun hu=>k8 p24 hu p27)
   let p29:=nn (fun hu=>k299 p28 hu p17)
   let p30:=fun hu=>k165 p29 hu
   let p31:=nn (fun hu=>k57 p30 p20 hu)
   let p32:=fun hu=>k164 hu p31
   let p33:=nn (fun hu=>k23 hu p18 p32)
   let p34:=fun hu=>k238 p33 hu
   let p35:=nn (fun hu=>k484 p4 p20 hu a0 p26 p17 p34 p16 p6)
   let p36:=fun hu=>k251 p35 hu
   let p37:=nn (fun hu=>k26 p34 hu p4)
   let p38:=fun hu=>k242 p37 hu
   k64 p36 p38 p26
  have k493:c 36 = 2 → c 0 ≠ 1 → c 37 ≠ 0 → c 33 ≠ 2 → c 15 ≠ 2 → c 21 ≠ 1 → c 42 ≠ 1 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k351 a0 a7 hu)
   let p1:=fun hu=>k117 hu a0
   let p2:=nn (fun hu=>k16 hu a7 p1)
   let p3:=fun hu=>k202 p2 hu
   let p4:=nn (fun hu=>k32 p3 a5 hu)
   let p5:=fun hu=>k273 p4 hu
   let p6:=fun hu=>k473 hu
   let p7:=nn (fun hu=>k297 p0 hu p5 a3 a1 p6 a2 a4)
   let p8:=nn (fun hu=>k61 hu a6 p5)
   k189 p7 p8
  have k494:c 30 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k194 a0 hu
   let p1:=nn (fun hu=>k63 a2 hu p0)
   let p2:=fun hu=>k101 hu p1
   let p3:=fun hu=>k492 hu a0 a1 a2
   let p4:=nn (fun hu=>k50 hu p2 p3)
   let p5:=fun hu=>k77 p4 hu
   let p6:=fun hu=>k159 p4 hu
   let p7:=fun hu=>k143 a0 hu
   let p8:=nn (fun hu=>k55 p6 hu p7)
   let p9:=fun hu=>k221 hu p8
   let p10:=nn (fun hu=>k485 hu a0 a1 a2)
   let p11:=fun hu=>k206 p10 hu
   let p12:=fun hu=>k22 p10 hu
   let p13:=fun hu=>k491 hu a0 a1 a2
   let p14:=fun hu=>k341 hu p11 p12 p13
   let p15:=fun hu=>k104 p10 hu
   let p16:=fun hu=>k227 hu p1
   let p17:=fun hu=>k493 hu p9 p6 p3 p14 p15 p16 a1
   let p18:=nn (fun hu=>k53 p5 hu p17)
   let p19:=nn (fun hu=>k347 p18 p3 hu)
   let p20:=fun hu=>k40 p19 hu
   let p21:=fun hu=>k73 hu p10
   let p22:=fun hu=>k137 p10 hu
   let p23:=fun hu=>k431 hu p17 a1
   let p24:=nn (fun hu=>k62 hu p22 p23)
   let p25:=fun hu=>k179 hu p24
   let p26:=nn (fun hu=>k16 p25 a1 hu)
   let p27:=fun hu=>k204 p26 hu
   let p28:=nn (fun hu=>k32 hu p15 p27)
   let p29:=fun hu=>k234 p28 hu
   let p30:=fun hu=>k473 hu
   let p31:=nn (fun hu=>k326 p20 p21 p14 hu p29 p9 p30)
   let p32:=nn (fun hu=>k376 p31 hu p29)
   let p33:=fun hu=>k271 p28 hu
   let p34:=fun hu=>k217 hu a0
   k435 p32 p33 p34
  have k495:c 1 = 1 → c 15 ≠ 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k152 a0 hu
   let p1:=nn (fun hu=>k26 hu p0 a1)
   let p2:=fun hu=>k438 a2 a0 hu
   let p3:=fun hu=>k473 hu
   let p4:=fun hu=>k324 a0 a2 hu
   k355 p1 p2 p3 p4
  have k496:c 29 ≠ 0 → c 21 ≠ 2 → c 1 ≠ 1 → c 15 ≠ 2 → c 25 = 1 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k40 a4 hu
   let p1:=fun hu=>k482 hu a1 a0 a5 a6
   let p2:=fun hu=>k212 hu a4
   let p3:=fun hu=>k471 a1 hu
   k326 p0 a2 a3 p1 a0 p2 p3
  have k497:c 21 ≠ 2 → c 15 ≠ 2 → c 43 ≠ 2 → c 25 = 1 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k495 hu a1 a2
   let p1:=nn (fun hu=>k496 hu a0 p0 a1 a3 a4 a5)
   let p2:=fun hu=>k106 hu p1
   let p3:=fun hu=>k234 hu p1
   let p4:=nn (fun hu=>k32 p3 hu a0)
   let p5:=fun hu=>k104 hu p4
   let p6:=nn (fun hu=>k479 a2 a1 hu p2 p5)
   let p7:=fun hu=>k356 p5 hu a2 p2
   let p8:=nn (fun hu=>k26 hu p7 a1)
   let p9:=fun hu=>k471 a0 hu
   let p10:=fun hu=>k135 p6 hu
   let p11:=nn (fun hu=>k355 p8 hu p9 p10)
   k440 p6 p11
  have k498:c 15 ≠ 2 → c 36 ≠ 2 → c 25 = 1 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k431 hu a1 a3
   let p1:=nn (fun hu=>k497 hu a0 p0 a2 a3 a4)
   let p2:=fun hu=>k204 hu p1
   let p3:=nn (fun hu=>k16 hu a3 p2)
   let p4:=fun hu=>k179 p3 hu
   let p5:=nn (fun hu=>k62 p4 hu p0)
   let p6:=fun hu=>k137 hu p5
   let p7:=fun hu=>k354 hu p6 p0
   let p8:=fun hu=>k105 hu p1
   let p9:=nn (fun hu=>k19 hu p6 p8)
   let p10:=fun hu=>k72 hu p9
   let p11:=fun hu=>k352 hu p7 p6 p10
   let p12:=nn (fun hu=>k26 hu p11 a0)
   let p13:=fun hu=>k316 hu p0
   let p14:=fun hu=>k70 hu p5
   let p15:=nn (fun hu=>k9 p13 p14 hu)
   let p16:=fun hu=>k205 p9 hu
   let p17:=nn (fun hu=>k308 p15 p16 hu)
   let p18:=fun hu=>k440 p17 hu
   let p19:=fun hu=>k473 hu
   let p20:=fun hu=>k315 p1 a3 a1 p0 hu
   k355 p12 p18 p19 p20
  have k499:c 25 = 1 → c 33 ≠ 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k312 a0 hu)
   let p1:=fun hu=>k473 hu
   let p2:=nn (fun hu=>k292 a0 hu a1)
   let p3:=fun hu=>k54 p2 hu
   let p4:=nn (fun hu=>k498 hu p3 a0 a2 a3)
   let p5:=fun hu=>k240 hu p4
   let p6:=nn (fun hu=>k23 hu p1 p5)
   let p7:=fun hu=>k80 hu p6
   let p8:=nn (fun hu=>k311 p0 p7 hu p1)
   let p9:=fun hu=>k156 hu p8
   let p10:=nn (fun hu=>k8 p7 hu p9)
   let p11:=fun hu=>k209 hu p10
   let p12:=fun hu=>k153 hu p4
   let p13:=nn (fun hu=>k6 hu p11 p12)
   let p14:=fun hu=>k106 p13 hu
   let p15:=nn (fun hu=>k482 p8 hu p14 a2 a3)
   let p16:=fun hu=>k204 hu p15
   let p17:=nn (fun hu=>k16 hu a2 p16)
   let p18:=fun hu=>k179 p17 hu
   let p19:=fun hu=>k72 p13 hu
   let p20:=fun hu=>k105 hu p15
   let p21:=nn (fun hu=>k19 p19 hu p20)
   let p22:=fun hu=>k137 p21 hu
   let p23:=fun hu=>k431 hu p3 a2
   k62 p18 p22 p23
  have k500:c 40 = 2 → c 14 = 0 → c 21 ≠ 0 → c 25 ≠ 1 → c 33 ≠ 2 → c 30 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k59 hu a0
   let p1:=nn (fun hu=>k449 hu a2 a5 a6 p0)
   let p2:=fun hu=>k141 p1 hu
   let p3:=fun hu=>k288 hu a3 a4 p2
   let p4:=fun hu=>k24 a1 hu
   let p5:=fun hu=>k286 hu a0 p4
   let p6:=fun hu=>k280 hu
   let p7:=fun hu=>k188 hu a0
   let p8:=nn (fun hu=>k13 hu p6 p7)
   let p9:=fun hu=>k229 hu p8
   let p10:=fun hu=>k156 hu a0
   k390 a1 p3 p5 p4 p9 p10 p0 a3
  have k501:c 1 = 0 → c 21 ≠ 1 → c 26 ≠ 2 → c 40 ≠ 2 → c 39 ≠ 0 → c 28 ≠ 0 → c 45 ≠ 2 → c 23 ≠ 2 → c 21 ≠ 0 → c 25 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k32 a8 a1 hu)
   let p1:=fun hu=>k105 hu p0
   let p2:=fun hu=>k106 a0 hu
   let p3:=fun hu=>k405 hu a3 p2
   let p4:=fun hu=>k72 a0 hu
   let p5:=fun hu=>k7 a0 hu
   let p6:=nn (fun hu=>k464 p1 a8 hu p3 p2 p4 p5)
   let p7:=fun hu=>k215 p6 hu
   let p8:=nn (fun hu=>k48 p7 hu a10)
   let p9:=fun hu=>k142 p8 hu
   let p10:=fun hu=>k266 p8 hu
   let p11:=fun hu=>k406 p3 hu
   let p12:=nn (fun hu=>k65 hu p10 p11)
   let p13:=fun hu=>k459 hu a7 p4 a6
   let p14:=nn (fun hu=>k419 p12 p13 hu)
   let p15:=fun hu=>k176 p14 hu
   let p16:=nn (fun hu=>k55 hu p9 p15)
   let p17:=fun hu=>k220 hu p16
   let p18:=fun hu=>k259 p14 hu
   let p19:=nn (fun hu=>k44 a5 hu p18)
   let p20:=fun hu=>k131 hu p19
   let p21:=nn (fun hu=>k2 p17 p20 hu)
   let p22:=fun hu=>k364 hu p20 a2 a4
   let p23:=nn (fun hu=>k39 p22 a9 hu)
   k213 p21 p23
  have k502:c 21 = 2 → c 26 ≠ 2 → c 40 ≠ 2 → c 39 ≠ 0 → c 28 ≠ 0 → c 45 ≠ 2 → c 1 ≠ 2 → c 23 ≠ 2 → c 15 ≠ 1 → c 21 ≠ 0 → c 43 = 2 → c 25 ≠ 1 → c 30 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k34 hu a0
   let p1:=fun hu=>k501 hu p0 a1 a2 a3 a4 a5 a7 a9 a11 a12
   let p2:=nn (fun hu=>k415 a10 hu a5 p1 a8)
   let p3:=fun hu=>k123 p2 hu
   let p4:=nn (fun hu=>k6 p1 hu a6)
   let p5:=fun hu=>k107 p4 hu
   let p6:=fun hu=>k236 a0 hu
   let p7:=nn (fun hu=>k46 hu p5 p6)
   let p8:=fun hu=>k89 p7 hu
   let p9:=nn (fun hu=>k449 hu a9 a12 a13 p8)
   let p10:=fun hu=>k265 p9 hu
   let p11:=fun hu=>k412 hu
   let p12:=nn (fun hu=>k65 p10 hu p11)
   let p13:=fun hu=>k149 hu p12
   let p14:=fun hu=>k251 p2 hu
   let p15:=nn (fun hu=>k64 p14 hu a5)
   let p16:=fun hu=>k185 hu p15
   let p17:=nn (fun hu=>k44 a4 p16 hu)
   let p18:=fun hu=>k259 hu p17
   k14 p3 p13 p18
  have k503:c 15 = 2 → c 33 ≠ 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k499 hu a1 a2 a3
   let p1:=nn (fun hu=>k365 a1 hu a3 a2 p0)
   let p2:=fun hu=>k117 hu p1
   let p3:=nn (fun hu=>k16 hu a2 p2)
   let p4:=fun hu=>k202 p3 hu
   let p5:=fun hu=>k473 hu
   let p6:=fun hu=>k240 hu a0
   let p7:=nn (fun hu=>k23 hu p5 p6)
   let p8:=fun hu=>k80 hu p7
   let p9:=fun hu=>k494 hu a2 a3
   let p10:=fun hu=>k500 hu p7 p4 p0 a1 p9 a3
   let p11:=fun hu=>k311 hu p8 p10 p5
   let p12:=fun hu=>k162 p7 hu
   let p13:=fun hu=>k95 p7 hu
   let p14:=fun hu=>k243 a0 hu
   let p15:=fun hu=>k153 hu a0
   let p16:=fun hu=>k111 a0 hu
   let p17:=fun hu=>k27 hu a0
   let p18:=nn (fun hu=>k351 p1 a2 hu)
   let p19:=fun hu=>k502 hu p11 p10 p12 p13 p14 p15 p16 p17 p4 p18 p0 p9 a3
   let p20:=nn (fun hu=>k32 p4 hu p19)
   let p21:=fun hu=>k104 hu p20
   let p22:=fun hu=>k138 hu p18
   let p23:=nn (fun hu=>k19 hu p21 p22)
   let p24:=fun hu=>k72 hu p23
   let p25:=nn (fun hu=>k415 p18 hu p14 p24 p17)
   let p26:=fun hu=>k251 p25 hu
   let p27:=nn (fun hu=>k64 p26 hu p14)
   let p28:=fun hu=>k185 hu p27
   let p29:=nn (fun hu=>k44 p13 p28 hu)
   let p30:=fun hu=>k426 hu p21 p19 a2 p9 p29
   let p31:=fun hu=>k123 p25 hu
   let p32:=fun hu=>k259 hu p29
   let p33:=nn (fun hu=>k14 p31 hu p32)
   let p34:=fun hu=>k149 p33 hu
   let p35:=fun hu=>k403 a2 hu
   let p36:=nn (fun hu=>k65 hu p34 p35)
   let p37:=fun hu=>k265 hu p36
   let p38:=fun hu=>k441 hu p37
   let p39:=nn (fun hu=>k15 p30 hu p38)
   let p40:=nn (fun hu=>k48 p37 hu p9)
   k216 p39 p40
  have k504:c 10 = 2 → c 37 ≠ 1 → c 29 ≠ 0 → c 1 ≠ 1 → c 28 ≠ 0 → c 40 ≠ 2 → c 15 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k176 a0 hu
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k220 hu p1
   let p3:=fun hu=>k259 a0 hu
   let p4:=nn (fun hu=>k44 a4 hu p3)
   let p5:=fun hu=>k131 hu p4
   let p6:=nn (fun hu=>k2 p2 p5 hu)
   let p7:=fun hu=>k473 hu
   let p8:=nn (fun hu=>k326 hu a3 a6 a5 a2 p5 p7)
   k213 p6 p8
  have k505:c 14 = 0 → c 40 ≠ 2 → c 15 ≠ 2 → c 21 ≠ 0 → c 13 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k95 a0 hu
   let p1:=fun hu=>k24 a0 hu
   let p2:=nn (fun hu=>k296 a0 a3 hu a1 a4 p1 a2)
   let p3:=fun hu=>k235 hu p2
   let p4:=fun hu=>k80 hu a0
   let p5:=fun hu=>k330 hu p4 p1 a2
   let p6:=fun hu=>k47 hu p2
   let p7:=fun hu=>k405 hu a1 p6
   let p8:=nn (fun hu=>k466 p3 p5 a3 hu p7 p6)
   let p9:=fun hu=>k215 p8 hu
   let p10:=nn (fun hu=>k48 p9 hu a5)
   let p11:=fun hu=>k266 p10 hu
   let p12:=fun hu=>k411 p1 hu
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=fun hu=>k148 hu p13
   let p15:=fun hu=>k142 p10 hu
   let p16:=fun hu=>k504 hu p15 p6 p5 p0 a1 a2
   let p17:=nn (fun hu=>k14 p14 hu p16)
   let p18:=fun hu=>k258 p17 hu
   let p19:=nn (fun hu=>k44 p0 p18 hu)
   let p20:=nn (fun hu=>k419 p13 hu p16)
   let p21:=fun hu=>k251 p20 hu
   let p22:=fun hu=>k238 a0 hu
   let p23:=nn (fun hu=>k26 p22 hu a2)
   let p24:=fun hu=>k242 p23 hu
   let p25:=nn (fun hu=>k64 p21 p24 hu)
   k186 p19 p25
  have k506:c 3 ≠ 0 → c 40 ≠ 2 → c 15 ≠ 2 → c 21 ≠ 0 → c 13 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k505 hu a1 a2 a3 a4 a5
   let p1:=fun hu=>k473 hu
   let p2:=nn (fun hu=>k23 p0 p1 hu)
   let p3:=fun hu=>k82 hu p2
   let p4:=nn (fun hu=>k8 a0 hu p3)
   let p5:=fun hu=>k155 p4 hu
   let p6:=nn (fun hu=>k58 hu p5 a1)
   let p7:=fun hu=>k89 hu p6
   let p8:=fun hu=>k330 hu a0 p1 a2
   let p9:=fun hu=>k295 hu p8 a3 a4
   let p10:=nn (fun hu=>k46 p7 hu p9)
   let p11:=fun hu=>k235 hu p10
   let p12:=fun hu=>k405 hu a1 p7
   let p13:=nn (fun hu=>k466 p11 p8 a3 hu p12 p7)
   let p14:=fun hu=>k215 p13 hu
   let p15:=nn (fun hu=>k48 p14 hu a5)
   let p16:=fun hu=>k266 p15 hu
   let p17:=fun hu=>k412 hu
   let p18:=nn (fun hu=>k65 hu p16 p17)
   let p19:=fun hu=>k148 hu p18
   let p20:=nn (fun hu=>k299 p4 hu a1)
   let p21:=fun hu=>k165 p20 hu
   let p22:=fun hu=>k164 p2 hu
   let p23:=nn (fun hu=>k57 p21 hu p22)
   let p24:=fun hu=>k200 hu p23
   let p25:=nn (fun hu=>k326 hu p8 a2 a1 p7 p24 p1)
   let p26:=fun hu=>k213 hu p25
   let p27:=nn (fun hu=>k2 hu p24 p26)
   let p28:=fun hu=>k130 p27 hu
   let p29:=fun hu=>k97 p2 hu
   let p30:=nn (fun hu=>k44 p28 hu p29)
   let p31:=fun hu=>k258 hu p30
   let p32:=fun hu=>k142 p15 hu
   let p33:=fun hu=>k504 hu p32 p7 p8 p28 a1 a2
   k14 p19 p31 p33
  have k507:c 40 ≠ 2 → c 33 ≠ 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k499 hu a1 a2 a3
   let p1:=nn (fun hu=>k365 a1 hu a3 a2 p0)
   let p2:=nn (fun hu=>k351 p1 a2 hu)
   let p3:=fun hu=>k503 hu a1 a2 a3
   let p4:=fun hu=>k117 hu p1
   let p5:=nn (fun hu=>k16 hu a2 p4)
   let p6:=fun hu=>k202 p5 hu
   let p7:=fun hu=>k138 hu p2
   let p8:=fun hu=>k494 hu a2 a3
   let p9:=nn (fun hu=>k506 hu a0 p3 p6 p7 p8)
   let p10:=fun hu=>k154 p9 hu
   let p11:=fun hu=>k447 p2 a2 a3 hu p10
   let p12:=fun hu=>k505 hu a0 p3 p6 p7 p8
   let p13:=fun hu=>k473 hu
   let p14:=nn (fun hu=>k23 p12 p13 hu)
   let p15:=fun hu=>k97 p14 hu
   let p16:=nn (fun hu=>k44 p11 hu p15)
   let p17:=fun hu=>k131 hu p16
   let p18:=nn (fun hu=>k449 hu p6 p8 a3 p10)
   let p19:=fun hu=>k141 p18 hu
   let p20:=fun hu=>k288 hu p0 a1 p19
   let p21:=nn (fun hu=>k2 hu p17 p20)
   let p22:=fun hu=>k211 p21 hu
   let p23:=nn (fun hu=>k39 p22 p0 hu)
   let p24:=fun hu=>k199 p21 hu
   let p25:=nn (fun hu=>k302 p9 hu p24 p13)
   k122 p23 p25
  have k508:c 33 ≠ 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k507 hu a0 a1 a2)
   let p1:=fun hu=>k499 hu a0 a1 a2
   let p2:=fun hu=>k91 hu p0
   let p3:=fun hu=>k59 hu p0
   let p4:=fun hu=>k432 hu p2 a2 a1 p3
   let p5:=fun hu=>k494 hu a1 a2
   let p6:=nn (fun hu=>k449 hu p4 p5 a2 p3)
   let p7:=fun hu=>k450 p6 p1 a0 hu
   let p8:=fun hu=>k500 p0 hu p4 p1 a0 p5 a2
   let p9:=fun hu=>k473 hu
   let p10:=nn (fun hu=>k23 p8 p9 hu)
   let p11:=fun hu=>k97 p10 hu
   let p12:=nn (fun hu=>k44 p7 hu p11)
   let p13:=fun hu=>k131 hu p12
   let p14:=fun hu=>k141 p6 hu
   let p15:=fun hu=>k503 hu a0 a1 a2
   let p16:=fun hu=>k293 hu p1 a0 p13 p9 p14 p15
   let p17:=nn (fun hu=>k365 a0 hu a2 a1 p1)
   let p18:=nn (fun hu=>k351 p17 a1 hu)
   let p19:=fun hu=>k338 p15 p14 p13 p18 p9 hu p5
   k376 p0 p16 p19
  have k509:c 29 ≠ 0 → c 28 ≠ 0 → c 15 ≠ 2 → c 40 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k482 a3 hu a0 a4 a5)
   let p1:=fun hu=>k204 hu p0
   let p2:=nn (fun hu=>k16 hu a4 p1)
   let p3:=fun hu=>k179 p2 hu
   let p4:=nn (fun hu=>k508 hu a4 a5)
   let p5:=fun hu=>k79 p4 hu
   let p6:=fun hu=>k431 hu p5 a4
   let p7:=nn (fun hu=>k62 p3 hu p6)
   let p8:=fun hu=>k137 hu p7
   let p9:=fun hu=>k473 hu
   let p10:=fun hu=>k315 p0 a4 p5 p6 hu
   let p11:=fun hu=>k355 hu a1 p9 p10
   let p12:=nn (fun hu=>k26 p11 hu a2)
   let p13:=nn (fun hu=>k356 p8 p12 p6 hu)
   let p14:=fun hu=>k105 hu p0
   let p15:=nn (fun hu=>k19 hu p8 p14)
   k72 p13 p15
  have k510:c 13 = 1 → c 21 ≠ 0 → c 43 ≠ 2 → c 12 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a2)
   let p2:=fun hu=>k179 hu p1
   let p3:=fun hu=>k104 a0 hu
   let p4:=nn (fun hu=>k32 a1 p3 hu)
   let p5:=fun hu=>k204 hu p4
   k16 p2 a3 p5
  have k511:c 29 = 0 → c 15 ≠ 2 → c 13 ≠ 1 → c 0 ≠ 1 → c 37 ≠ 0 → c 43 ≠ 2 → c 44 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k106 hu a0
   let p1:=nn (fun hu=>k479 a5 a1 hu p0 a2)
   let p2:=fun hu=>k356 a2 hu a5 p0
   let p3:=nn (fun hu=>k26 hu p2 a1)
   let p4:=fun hu=>k473 hu
   let p5:=fun hu=>k135 p1 hu
   let p6:=nn (fun hu=>k355 p3 hu p4 p5)
   k440 p1 p6
  have k512:c 15 ≠ 2 → c 40 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k508 hu a2 a3)
   let p1:=fun hu=>k79 p0 hu
   let p2:=fun hu=>k431 hu p1 a2
   let p3:=fun hu=>k91 hu a1
   let p4:=fun hu=>k59 hu a1
   let p5:=fun hu=>k432 hu p3 a3 a2 p4
   let p6:=fun hu=>k510 hu p5 p2 a2
   let p7:=fun hu=>k494 hu a2 a3
   let p8:=nn (fun hu=>k449 hu p5 p7 a3 p4)
   let p9:=fun hu=>k141 p8 hu
   let p10:=fun hu=>k161 p0 hu
   let p11:=nn (fun hu=>k55 p9 hu p10)
   let p12:=fun hu=>k221 hu p11
   let p13:=fun hu=>k102 p0 hu
   let p14:=fun hu=>k511 hu a0 p6 p12 p9 p2 p13 p7
   let p15:=nn (fun hu=>k509 p14 hu a0 a1 a2 a3)
   let p16:=fun hu=>k440 hu p15
   let p17:=nn (fun hu=>k479 p2 a0 p16 hu p6)
   let p18:=nn (fun hu=>k482 a1 hu p14 a2 a3)
   let p19:=fun hu=>k105 hu p18
   let p20:=nn (fun hu=>k19 hu p6 p19)
   k72 p17 p20
  have k513:c 40 = 2 → c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k473 hu
   let p1:=nn (fun hu=>k512 hu a0 a1 a2)
   let p2:=fun hu=>k240 hu p1
   let p3:=nn (fun hu=>k23 hu p0 p2)
   let p4:=fun hu=>k80 hu p3
   let p5:=fun hu=>k156 hu a0
   let p6:=nn (fun hu=>k8 p4 hu p5)
   let p7:=fun hu=>k209 hu p6
   let p8:=fun hu=>k153 hu p1
   let p9:=nn (fun hu=>k6 hu p7 p8)
   let p10:=fun hu=>k72 p9 hu
   let p11:=fun hu=>k91 hu a0
   let p12:=fun hu=>k59 hu a0
   let p13:=fun hu=>k432 hu p11 a2 a1 p12
   let p14:=nn (fun hu=>k508 hu a1 a2)
   let p15:=fun hu=>k79 p14 hu
   let p16:=fun hu=>k431 hu p15 a1
   let p17:=fun hu=>k510 hu p13 p16 a1
   let p18:=nn (fun hu=>k19 p10 p17 hu)
   let p19:=fun hu=>k106 p9 hu
   let p20:=nn (fun hu=>k482 a0 hu p19 a1 a2)
   k105 p18 p20
  have k514:c 14 = 0 → c 40 ≠ 2 → c 0 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k80 hu a0
   let p1:=fun hu=>k24 a0 hu
   let p2:=fun hu=>k311 hu p0 a1 p1
   let p3:=fun hu=>k162 a0 hu
   let p4:=fun hu=>k364 hu a2 p2 p3
   let p5:=fun hu=>k312 hu p2
   k39 p4 p5 a3
  have k515:c 12 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k508 hu a0 a1)
   let p1:=fun hu=>k170 hu p0
   let p2:=fun hu=>k513 hu a0 a1
   let p3:=fun hu=>k102 p0 hu
   let p4:=nn (fun hu=>k63 a1 hu p3)
   let p5:=fun hu=>k193 hu p4
   let p6:=fun hu=>k494 hu a0 a1
   let p7:=nn (fun hu=>k48 hu p5 p6)
   let p8:=fun hu=>k141 p7 hu
   let p9:=fun hu=>k161 p0 hu
   let p10:=nn (fun hu=>k55 p8 hu p9)
   let p11:=fun hu=>k221 hu p10
   let p12:=fun hu=>k514 hu p2 p11 p1
   let p13:=fun hu=>k473 hu
   let p14:=nn (fun hu=>k23 p12 p13 hu)
   let p15:=fun hu=>k240 p14 hu
   let p16:=fun hu=>k79 p0 hu
   let p17:=fun hu=>k431 hu p16 a0
   let p18:=fun hu=>k495 hu p15 p17
   let p19:=nn (fun hu=>k326 p1 p18 p15 p2 hu p11 p13)
   let p20:=nn (fun hu=>k511 p19 p15 hu p11 p8 p17 p3 p6)
   let p21:=fun hu=>k234 hu p19
   k510 p20 p21 p17 a0
  have k516:c 0 ≠ 1 → c 25 ≠ 2 → c 15 ≠ 2 → c 40 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k515 hu a4)
   let p1:=fun hu=>k116 p0 hu
   let p2:=fun hu=>k224 p0 hu
   let p3:=nn (fun hu=>k63 a4 p2 hu)
   let p4:=fun hu=>k102 hu p3
   let p5:=fun hu=>k292 hu p1 p4
   let p6:=nn (fun hu=>k39 hu p5 a1)
   let p7:=fun hu=>k211 hu p6
   let p8:=nn (fun hu=>k2 p7 a0 hu)
   let p9:=nn (fun hu=>k288 p8 p5 p4 hu)
   let p10:=fun hu=>k141 hu p9
   let p11:=fun hu=>k194 hu p3
   let p12:=nn (fun hu=>k48 p10 hu p11)
   let p13:=fun hu=>k216 hu p12
   let p14:=fun hu=>k441 hu p10
   let p15:=nn (fun hu=>k15 hu p13 p14)
   let p16:=fun hu=>k244 p15 hu
   let p17:=fun hu=>k435 hu p16 p14
   let p18:=fun hu=>k203 p0 hu
   let p19:=fun hu=>k423 hu p17 p16 p18
   let p20:=fun hu=>k473 hu
   let p21:=nn (fun hu=>k326 a1 hu a2 a3 p19 a0 p20)
   let p22:=fun hu=>k73 p21 hu
   let p23:=nn (fun hu=>k495 p21 a2 hu)
   let p24:=fun hu=>k138 hu p23
   let p25:=nn (fun hu=>k19 hu p22 p24)
   let p26:=nn (fun hu=>k330 p21 hu p20 a2)
   let p27:=fun hu=>k154 p26 hu
   let p28:=nn (fun hu=>k445 p12 p14 hu a4 p27)
   k103 p25 p28
  have k517:c 0 = 1 → c 14 = 2 → c 40 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k212 a0 hu
   let p1:=nn (fun hu=>k515 hu a3)
   let p2:=fun hu=>k224 p1 hu
   let p3:=nn (fun hu=>k63 a3 p2 hu)
   let p4:=fun hu=>k102 hu p3
   let p5:=fun hu=>k131 a0 hu
   let p6:=fun hu=>k97 a1 hu
   let p7:=nn (fun hu=>k44 hu p5 p6)
   let p8:=fun hu=>k450 hu p0 p4 p7
   let p9:=fun hu=>k194 hu p3
   let p10:=nn (fun hu=>k48 p8 hu p9)
   let p11:=fun hu=>k441 hu p8
   let p12:=fun hu=>k200 a0 hu
   let p13:=fun hu=>k164 a1 hu
   let p14:=nn (fun hu=>k57 hu p12 p13)
   let p15:=fun hu=>k165 hu p14
   let p16:=fun hu=>k299 hu p15 a2
   let p17:=fun hu=>k82 hu a1
   let p18:=nn (fun hu=>k8 hu p16 p17)
   let p19:=fun hu=>k154 p18 hu
   let p20:=nn (fun hu=>k445 p10 p11 hu a3 p19)
   let p21:=nn (fun hu=>k58 p19 hu a2)
   let p22:=fun hu=>k90 hu p21
   let p23:=fun hu=>k17 hu p1
   let p24:=fun hu=>k208 hu p18
   let p25:=fun hu=>k439 hu p23 p7 p24
   let p26:=nn (fun hu=>k46 hu p22 p25)
   k234 p20 p26
  have k518:c 30 = 1 → c 29 ≠ 0 → c 1 ≠ 1 → c 10 ≠ 1 → c 28 ≠ 0 → c 15 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k142 a0 hu
   let p1:=fun hu=>k504 hu p0 a1 a2 a4 a6 a5
   let p2:=nn (fun hu=>k14 hu a3 p1)
   let p3:=fun hu=>k266 a0 hu
   let p4:=fun hu=>k405 hu a6 a1
   let p5:=fun hu=>k406 p4 hu
   let p6:=nn (fun hu=>k65 hu p3 p5)
   k148 p2 p6
  have k519:c 14 = 2 → c 40 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k515 hu a2)
   let p1:=fun hu=>k203 p0 hu
   let p2:=fun hu=>k517 hu a0 a1 a2
   let p3:=fun hu=>k240 a0 hu
   let p4:=nn (fun hu=>k516 p2 hu p3 a1 a2)
   let p5:=fun hu=>k122 p4 hu
   let p6:=fun hu=>k213 hu p4
   let p7:=nn (fun hu=>k2 hu p2 p6)
   let p8:=fun hu=>k199 p7 hu
   let p9:=fun hu=>k25 hu a0
   let p10:=fun hu=>k302 hu p5 p8 p9
   let p11:=fun hu=>k330 hu p10 p9 p3
   let p12:=fun hu=>k18 p0 hu
   let p13:=fun hu=>k82 hu a0
   let p14:=nn (fun hu=>k8 p10 hu p13)
   let p15:=fun hu=>k155 p14 hu
   let p16:=nn (fun hu=>k58 hu p15 a1)
   let p17:=fun hu=>k89 hu p16
   let p18:=fun hu=>k130 p7 hu
   let p19:=fun hu=>k97 a0 hu
   let p20:=nn (fun hu=>k44 p18 hu p19)
   let p21:=fun hu=>k258 hu p20
   let p22:=fun hu=>k518 hu p17 p11 p21 p18 p3 a1
   let p23:=fun hu=>k224 p0 hu
   let p24:=nn (fun hu=>k63 a2 p23 hu)
   let p25:=fun hu=>k194 hu p24
   let p26:=nn (fun hu=>k48 hu p22 p25)
   let p27:=fun hu=>k215 hu p26
   let p28:=fun hu=>k40 hu p4
   let p29:=fun hu=>k102 hu p24
   let p30:=fun hu=>k220 p7 hu
   let p31:=fun hu=>k293 hu p28 p29 p2 p9 p30 p3
   let p32:=fun hu=>k463 hu p12 p27 p31 a2
   k466 p1 p11 p32 p27 p31 p17
  have k520:c 11 ≠ 0 → c 27 ≠ 2 → c 29 ≠ 0 → c 1 ≠ 1 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k515 hu a4)
   let p1:=fun hu=>k203 p0 hu
   let p2:=fun hu=>k18 p0 hu
   let p3:=fun hu=>k463 hu p2 a0 a1 a4
   k466 p1 a3 p3 a0 a1 a2
  have k521:c 29 ≠ 0 → c 15 ≠ 2 → c 40 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k405 hu a2 a0
   let p1:=fun hu=>k473 hu
   let p2:=fun hu=>k519 hu a2 a3
   let p3:=nn (fun hu=>k23 hu p1 p2)
   let p4:=fun hu=>k80 hu p3
   let p5:=fun hu=>k330 hu p4 p1 a1
   let p6:=nn (fun hu=>k520 hu p0 a0 p5 a3)
   let p7:=fun hu=>k215 p6 hu
   let p8:=nn (fun hu=>k515 hu a3)
   let p9:=fun hu=>k224 p8 hu
   let p10:=nn (fun hu=>k63 a3 p9 hu)
   let p11:=fun hu=>k194 hu p10
   let p12:=nn (fun hu=>k48 p7 hu p11)
   let p13:=fun hu=>k266 p12 hu
   let p14:=fun hu=>k406 p0 hu
   let p15:=nn (fun hu=>k65 hu p13 p14)
   let p16:=fun hu=>k142 p12 hu
   let p17:=fun hu=>k95 p3 hu
   let p18:=fun hu=>k504 hu p16 a0 p5 p17 a2 a1
   let p19:=nn (fun hu=>k419 p15 hu p18)
   let p20:=fun hu=>k251 p19 hu
   let p21:=fun hu=>k238 p3 hu
   let p22:=nn (fun hu=>k26 p21 hu a1)
   let p23:=fun hu=>k242 p22 hu
   let p24:=nn (fun hu=>k518 p12 a0 p5 hu p17 a1 a2)
   let p25:=fun hu=>k258 p24 hu
   let p26:=nn (fun hu=>k44 p17 p25 hu)
   let p27:=fun hu=>k186 p26 hu
   k64 p20 p23 p27
  have k522:c 15 ≠ 2 → c 40 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k521 hu a0 a1 a2)
   let p1:=fun hu=>k106 hu p0
   let p2:=fun hu=>k473 hu
   let p3:=fun hu=>k519 hu a1 a2
   let p4:=nn (fun hu=>k23 hu p2 p3)
   let p5:=fun hu=>k80 hu p4
   let p6:=fun hu=>k330 hu p5 p2 a0
   let p7:=nn (fun hu=>k6 p1 p6 hu)
   let p8:=fun hu=>k234 hu p0
   let p9:=fun hu=>k47 p0 hu
   let p10:=nn (fun hu=>k296 p4 p8 p9 a1 hu p2 a0)
   k74 p7 p10
  have k523:c 29 = 0 → c 40 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 hu a0
   let p1:=nn (fun hu=>k515 hu a2)
   let p2:=fun hu=>k203 p1 hu
   let p3:=nn (fun hu=>k32 p0 p2 hu)
   let p4:=fun hu=>k473 hu
   let p5:=fun hu=>k519 hu a1 a2
   let p6:=nn (fun hu=>k23 hu p4 p5)
   let p7:=fun hu=>k80 hu p6
   let p8:=fun hu=>k311 hu p7 a1 p4
   let p9:=fun hu=>k162 p6 hu
   let p10:=fun hu=>k95 p6 hu
   let p11:=nn (fun hu=>k522 hu a1 a2)
   let p12:=fun hu=>k243 p11 hu
   let p13:=fun hu=>k153 hu p11
   let p14:=fun hu=>k111 p11 hu
   let p15:=fun hu=>k27 hu p11
   let p16:=fun hu=>k106 hu a0
   let p17:=nn (fun hu=>k6 p16 hu p13)
   let p18:=fun hu=>k73 p17 hu
   let p19:=nn (fun hu=>k362 p1 p18 hu p0)
   let p20:=fun hu=>k312 hu p8
   let p21:=fun hu=>k224 p1 hu
   let p22:=nn (fun hu=>k63 a2 p21 hu)
   let p23:=fun hu=>k194 hu p22
   k502 p3 p8 a1 p9 p10 p12 p13 p14 p15 p0 p19 p20 p23 a2
  have k524:c 1 = 1 → c 40 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k473 hu
   let p1:=fun hu=>k519 hu a1 a2
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k95 p2 hu
   let p4:=nn (fun hu=>k522 hu a1 a2)
   let p5:=fun hu=>k111 p4 hu
   let p6:=nn (fun hu=>k515 hu a2)
   let p7:=fun hu=>k203 p6 hu
   let p8:=fun hu=>k523 hu a1 a2
   let p9:=fun hu=>k107 a0 hu
   let p10:=nn (fun hu=>k46 p8 p9 hu)
   let p11:=fun hu=>k236 hu p10
   let p12:=nn (fun hu=>k32 hu p7 p11)
   let p13:=fun hu=>k103 hu p12
   let p14:=fun hu=>k243 p4 hu
   let p15:=fun hu=>k459 hu p5 p13 p14
   let p16:=fun hu=>k73 a0 hu
   let p17:=nn (fun hu=>k19 p13 p16 hu)
   let p18:=fun hu=>k138 p17 hu
   let p19:=fun hu=>k224 p6 hu
   let p20:=nn (fun hu=>k63 a2 p19 hu)
   let p21:=fun hu=>k194 hu p20
   let p22:=fun hu=>k7 hu a0
   let p23:=fun hu=>k152 a0 hu
   let p24:=fun hu=>k420 p15 p18 p6 p21 hu p22 p23
   let p25:=nn (fun hu=>k44 p3 hu p24)
   let p26:=fun hu=>k131 hu p25
   let p27:=nn (fun hu=>k514 p2 a1 p26 hu)
   let p28:=fun hu=>k213 hu p27
   let p29:=nn (fun hu=>k2 hu p26 p28)
   let p30:=fun hu=>k220 p29 hu
   let p31:=fun hu=>k228 hu p20
   let p32:=fun hu=>k271 p12 hu
   let p33:=fun hu=>k68 hu p10
   let p34:=nn (fun hu=>k383 p31 p32 p33 hu)
   let p35:=fun hu=>k215 p34 hu
   let p36:=nn (fun hu=>k48 p35 hu p21)
   let p37:=fun hu=>k142 p36 hu
   let p38:=fun hu=>k266 p36 hu
   let p39:=fun hu=>k412 hu
   let p40:=nn (fun hu=>k65 hu p38 p39)
   let p41:=nn (fun hu=>k419 p40 p15 hu)
   let p42:=fun hu=>k176 p41 hu
   k55 p30 p37 p42
  have k525:c 40 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k523 hu a0 a1
   let p1:=fun hu=>k405 hu a0 p0
   let p2:=fun hu=>k524 hu a0 a1
   let p3:=nn (fun hu=>k520 hu p1 p0 p2 a1)
   let p4:=fun hu=>k215 p3 hu
   let p5:=nn (fun hu=>k515 hu a1)
   let p6:=fun hu=>k224 p5 hu
   let p7:=nn (fun hu=>k63 a1 p6 hu)
   let p8:=fun hu=>k194 hu p7
   let p9:=nn (fun hu=>k48 p4 hu p8)
   let p10:=fun hu=>k142 p9 hu
   let p11:=fun hu=>k266 p9 hu
   let p12:=fun hu=>k412 hu
   let p13:=nn (fun hu=>k65 hu p11 p12)
   let p14:=nn (fun hu=>k522 hu a0 a1)
   let p15:=fun hu=>k111 p14 hu
   let p16:=fun hu=>k153 hu p14
   let p17:=nn (fun hu=>k6 hu p2 p16)
   let p18:=fun hu=>k72 p17 hu
   let p19:=fun hu=>k243 p14 hu
   let p20:=fun hu=>k459 hu p15 p18 p19
   let p21:=nn (fun hu=>k419 p13 p20 hu)
   let p22:=fun hu=>k176 p21 hu
   let p23:=nn (fun hu=>k55 hu p10 p22)
   let p24:=fun hu=>k220 hu p23
   let p25:=fun hu=>k473 hu
   let p26:=fun hu=>k519 hu a0 a1
   let p27:=nn (fun hu=>k23 hu p25 p26)
   let p28:=fun hu=>k95 p27 hu
   let p29:=fun hu=>k259 p21 hu
   let p30:=nn (fun hu=>k44 p28 hu p29)
   let p31:=fun hu=>k131 hu p30
   let p32:=nn (fun hu=>k2 p24 p31 hu)
   let p33:=nn (fun hu=>k514 p27 a0 p31 hu)
   k213 p32 p33
  have k526:c 30 ≠ 0 → c 11 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k48 a0 hu a2)
   let p1:=fun hu=>k216 hu p0
   let p2:=fun hu=>k441 hu a0
   k15 a1 p1 p2
  have k527:c 27 = 2 → c 44 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k515 hu a1)
   let p1:=fun hu=>k116 p0 hu
   let p2:=fun hu=>k224 p0 hu
   let p3:=nn (fun hu=>k63 a1 p2 hu)
   let p4:=fun hu=>k102 hu p3
   let p5:=fun hu=>k292 hu p1 p4
   let p6:=fun hu=>k473 hu
   let p7:=fun hu=>k283 hu
   let p8:=fun hu=>k256 a0 hu
   let p9:=nn (fun hu=>k49 hu p7 p8)
   let p10:=fun hu=>k85 hu p9
   let p11:=fun hu=>k194 hu p3
   let p12:=nn (fun hu=>k526 hu p10 p11)
   let p13:=fun hu=>k141 p12 hu
   let p14:=fun hu=>k288 hu p5 p4 p13
   let p15:=nn (fun hu=>k525 hu a1)
   let p16:=fun hu=>k286 hu p15 p6
   let p17:=fun hu=>k280 hu
   let p18:=fun hu=>k188 hu p15
   let p19:=nn (fun hu=>k13 hu p17 p18)
   let p20:=fun hu=>k229 hu p19
   let p21:=fun hu=>k156 hu p15
   let p22:=fun hu=>k59 hu p15
   let p23:=fun hu=>k390 hu p14 p16 p6 p20 p21 p22 p5
   let p24:=nn (fun hu=>k23 p23 p6 hu)
   let p25:=fun hu=>k240 p24 hu
   let p26:=nn (fun hu=>k293 a0 p5 p4 hu p6 p13 p25)
   let p27:=fun hu=>k450 p12 p5 p4 hu
   let p28:=fun hu=>k97 p24 hu
   let p29:=nn (fun hu=>k44 p27 hu p28)
   k131 p26 p29
  have k528:c 44 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k525 hu a0)
   let p1:=fun hu=>k527 hu a0
   let p2:=nn (fun hu=>k376 p0 p1 hu)
   let p3:=fun hu=>k234 hu p2
   let p4:=nn (fun hu=>k515 hu a0)
   let p5:=fun hu=>k224 p4 hu
   let p6:=nn (fun hu=>k63 a0 p5 hu)
   let p7:=fun hu=>k194 hu p6
   let p8:=fun hu=>k59 hu p0
   let p9:=nn (fun hu=>k449 hu p3 p7 a0 p8)
   let p10:=fun hu=>k116 p4 hu
   let p11:=fun hu=>k102 hu p6
   let p12:=fun hu=>k292 hu p10 p11
   let p13:=fun hu=>k450 p9 p12 p11 hu
   let p14:=fun hu=>k500 p0 hu p3 p12 p11 p7 a0
   let p15:=fun hu=>k473 hu
   let p16:=nn (fun hu=>k23 p14 p15 hu)
   let p17:=fun hu=>k97 p16 hu
   let p18:=nn (fun hu=>k44 p13 hu p17)
   let p19:=fun hu=>k131 hu p18
   let p20:=fun hu=>k141 p9 hu
   let p21:=fun hu=>k288 hu p12 p11 p20
   let p22:=nn (fun hu=>k2 hu p19 p21)
   let p23:=fun hu=>k211 p22 hu
   let p24:=nn (fun hu=>k39 p23 p12 hu)
   let p25:=fun hu=>k199 p22 hu
   let p26:=nn (fun hu=>k289 p0 p25 hu p15)
   k122 p24 p26
  have k529:c 33 = 0 → False :=fun a0=>
   let p0:=fun hu=>k100 a0 hu
   k528 p0
  have k530:c 30 = 0 → False :=fun a0=>
   let p0:=fun hu=>k192 a0 hu
   k528 p0
  have k531:c 12 = 0 → False :=fun a0=>
   let p0:=fun hu=>k17 a0 hu
   let p1:=fun hu=>k223 a0 hu
   k515 p0 p1
  have k532:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k226 a0 hu
   k528 p0
  have k533:c 11 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k441 a0 hu)
   k530 p0
  have k534:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k532 hu
   let p1:=fun hu=>k533 hu
   k435 a0 p0 p1
  have k535:c 15 ≠ 2 → c 28 ≠ 0 → c 29 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k534 hu
   let p1:=fun hu=>k532 hu
   let p2:=nn (fun hu=>k423 a2 p0 p1 hu)
   let p3:=fun hu=>k104 hu p2
   let p4:=fun hu=>k531 hu
   let p5:=fun hu=>k203 hu p2
   let p6:=nn (fun hu=>k16 p4 p5 hu)
   let p7:=fun hu=>k181 p6 hu
   let p8:=fun hu=>k106 hu a2
   let p9:=fun hu=>k356 p3 hu p7 p8
   let p10:=nn (fun hu=>k26 hu p9 a0)
   let p11:=fun hu=>k473 hu
   let p12:=nn (fun hu=>k479 p7 a0 hu p8 p3)
   let p13:=fun hu=>k135 p12 hu
   k355 p10 a1 p11 p13
  have k536:c 15 = 2 → c 40 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k534 hu
   let p1:=nn (fun hu=>k376 a1 p0 hu)
   let p2:=fun hu=>k106 hu p1
   let p3:=fun hu=>k473 hu
   let p4:=fun hu=>k240 hu a0
   let p5:=nn (fun hu=>k23 hu p3 p4)
   let p6:=fun hu=>k80 hu p5
   let p7:=fun hu=>k156 hu a1
   let p8:=nn (fun hu=>k8 p6 hu p7)
   let p9:=fun hu=>k209 hu p8
   let p10:=fun hu=>k153 hu a0
   k6 p2 p9 p10
  have k537:c 40 = 2 → False :=fun a0=>
   let p0:=fun hu=>k531 hu
   let p1:=fun hu=>k534 hu
   let p2:=nn (fun hu=>k376 a0 p1 hu)
   let p3:=fun hu=>k532 hu
   let p4:=nn (fun hu=>k423 p2 p1 p3 hu)
   let p5:=fun hu=>k203 hu p4
   let p6:=nn (fun hu=>k16 p0 p5 hu)
   let p7:=fun hu=>k536 hu a0
   let p8:=nn (fun hu=>k535 p7 hu p2)
   let p9:=fun hu=>k440 hu p8
   let p10:=fun hu=>k106 hu p2
   let p11:=fun hu=>k104 hu p4
   let p12:=nn (fun hu=>k479 hu p7 p9 p10 p11)
   k181 p6 p12
  have k538:c 28 = 0 → c 29 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k531 hu
   let p1:=fun hu=>k534 hu
   let p2:=fun hu=>k532 hu
   let p3:=nn (fun hu=>k423 a1 p1 p2 hu)
   let p4:=fun hu=>k203 hu p3
   let p5:=nn (fun hu=>k16 p0 p4 hu)
   let p6:=fun hu=>k95 hu a0
   let p7:=fun hu=>k455 a0 hu
   let p8:=nn (fun hu=>k23 p6 p7 hu)
   let p9:=fun hu=>k240 p8 hu
   let p10:=fun hu=>k440 hu a0
   let p11:=fun hu=>k106 hu a1
   let p12:=fun hu=>k104 hu p3
   let p13:=nn (fun hu=>k479 hu p9 p10 p11 p12)
   k181 p5 p13
  have k539:c 29 = 0 → c 30 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k538 hu a0
   let p1:=fun hu=>k530 hu
   let p2:=nn (fun hu=>k526 p1 hu a1)
   let p3:=fun hu=>k534 hu
   let p4:=fun hu=>k532 hu
   let p5:=nn (fun hu=>k423 a0 p3 p4 hu)
   let p6:=fun hu=>k104 hu p5
   let p7:=fun hu=>k34 p5 hu
   let p8:=fun hu=>k203 hu p5
   let p9:=fun hu=>k426 p2 p6 p7 p8 a1 hu
   let p10:=nn (fun hu=>k44 p0 hu p9)
   let p11:=fun hu=>k131 hu p10
   let p12:=fun hu=>k473 hu
   let p13:=nn (fun hu=>k535 hu p0 a0)
   let p14:=fun hu=>k240 hu p13
   let p15:=nn (fun hu=>k23 hu p12 p14)
   let p16:=fun hu=>k537 hu
   let p17:=nn (fun hu=>k514 p15 p16 p11 hu)
   let p18:=fun hu=>k213 hu p17
   let p19:=nn (fun hu=>k2 hu p11 p18)
   let p20:=nn (fun hu=>k48 p1 hu a1)
   let p21:=fun hu=>k142 p20 hu
   let p22:=fun hu=>k266 p20 hu
   let p23:=fun hu=>k372 a0 hu
   let p24:=nn (fun hu=>k65 hu p22 p23)
   let p25:=fun hu=>k148 hu p24
   let p26:=fun hu=>k258 hu p10
   let p27:=nn (fun hu=>k14 p25 p26 hu)
   let p28:=fun hu=>k176 p27 hu
   let p29:=nn (fun hu=>k55 hu p21 p28)
   k220 p19 p29
  have k540:c 28 = 1 → c 14 = 0 → c 30 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k131 hu a0
   let p1:=fun hu=>k537 hu
   let p2:=nn (fun hu=>k514 a1 p1 p0 hu)
   let p3:=fun hu=>k213 hu p2
   let p4:=nn (fun hu=>k2 hu p0 p3)
   let p5:=fun hu=>k142 a2 hu
   let p6:=fun hu=>k266 a2 hu
   let p7:=fun hu=>k24 a1 hu
   let p8:=fun hu=>k411 p7 hu
   let p9:=nn (fun hu=>k65 hu p6 p8)
   let p10:=fun hu=>k148 hu p9
   let p11:=fun hu=>k258 hu a0
   let p12:=nn (fun hu=>k14 p10 p11 hu)
   let p13:=fun hu=>k176 p12 hu
   let p14:=nn (fun hu=>k55 hu p5 p13)
   k220 p4 p14
  have k541:c 15 = 2 → c 13 ≠ 1 → c 28 ≠ 0 → c 30 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k266 a3 hu
   let p1:=fun hu=>k412 hu
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k473 hu
   let p4:=fun hu=>k240 hu a0
   let p5:=nn (fun hu=>k23 hu p3 p4)
   let p6:=fun hu=>k540 hu p5 a3
   let p7:=nn (fun hu=>k44 a2 p6 hu)
   let p8:=fun hu=>k259 hu p7
   let p9:=nn (fun hu=>k419 p2 hu p8)
   let p10:=fun hu=>k111 a0 hu
   let p11:=fun hu=>k243 a0 hu
   let p12:=nn (fun hu=>k459 p9 p10 hu p11)
   let p13:=fun hu=>k205 p12 hu
   let p14:=fun hu=>k247 p9 hu
   let p15:=fun hu=>k276 hu
   let p16:=nn (fun hu=>k38 p14 p15 hu)
   let p17:=fun hu=>k261 hu p16
   let p18:=nn (fun hu=>k425 hu p13 p17 a1)
   let p19:=fun hu=>k72 hu p12
   let p20:=fun hu=>k153 hu a0
   let p21:=nn (fun hu=>k6 p19 hu p20)
   let p22:=nn (fun hu=>k528 hu)
   k456 p18 p21 p22
  have k542:c 14 = 0 → c 15 ≠ 2 → c 28 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k530 hu
   let p1:=nn (fun hu=>k48 p0 hu a3)
   let p2:=fun hu=>k266 p1 hu
   let p3:=fun hu=>k24 a0 hu
   let p4:=fun hu=>k411 p3 hu
   let p5:=nn (fun hu=>k65 hu p2 p4)
   let p6:=fun hu=>k142 p1 hu
   let p7:=fun hu=>k535 a1 a2 hu
   let p8:=fun hu=>k80 hu a0
   let p9:=fun hu=>k330 hu p8 p3 a1
   let p10:=fun hu=>k537 hu
   let p11:=fun hu=>k504 hu p6 p7 p9 a2 p10 a1
   let p12:=nn (fun hu=>k419 p5 hu p11)
   let p13:=fun hu=>k238 a0 hu
   let p14:=nn (fun hu=>k26 p13 hu a1)
   let p15:=fun hu=>k242 p14 hu
   let p16:=fun hu=>k540 hu a0 p1
   let p17:=nn (fun hu=>k44 a2 p16 hu)
   let p18:=fun hu=>k186 p17 hu
   let p19:=nn (fun hu=>k64 hu p15 p18)
   k251 p12 p19
  have k543:c 10 ≠ 1 → c 15 ≠ 2 → c 30 = 1 → c 29 ≠ 0 → c 28 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k537 hu
   let p1:=nn (fun hu=>k518 a2 a3 hu a0 a4 a1 p0)
   let p2:=nn (fun hu=>k528 hu)
   let p3:=fun hu=>k456 hu p1 p2
   k495 p1 a1 p3
  have k544:c 15 ≠ 2 → c 28 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k530 hu
   let p1:=nn (fun hu=>k48 p0 hu a2)
   let p2:=fun hu=>k535 a0 a1 hu
   let p3:=nn (fun hu=>k543 hu a0 p1 p2 a1)
   let p4:=fun hu=>k542 hu a0 a1 a2
   let p5:=fun hu=>k473 hu
   let p6:=nn (fun hu=>k23 p4 p5 hu)
   let p7:=fun hu=>k97 p6 hu
   let p8:=nn (fun hu=>k44 a1 hu p7)
   k258 p3 p8
  have k545:c 28 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k530 hu
   let p1:=nn (fun hu=>k48 p0 hu a1)
   let p2:=fun hu=>k266 p1 hu
   let p3:=fun hu=>k412 hu
   let p4:=nn (fun hu=>k65 hu p2 p3)
   let p5:=nn (fun hu=>k544 hu a0 a1)
   let p6:=fun hu=>k111 p5 hu
   let p7:=nn (fun hu=>k541 p5 hu a0 p1)
   let p8:=fun hu=>k20 hu p7
   let p9:=fun hu=>k243 p5 hu
   let p10:=fun hu=>k459 hu p6 p8 p9
   let p11:=fun hu=>k473 hu
   let p12:=fun hu=>k240 hu p5
   let p13:=nn (fun hu=>k23 hu p11 p12)
   let p14:=fun hu=>k540 hu p13 p1
   let p15:=nn (fun hu=>k44 a0 p14 hu)
   let p16:=fun hu=>k259 hu p15
   k419 p4 p10 p16
  have k546:c 0 ≠ 1 → c 1 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k545 hu a2)
   let p1:=fun hu=>k130 hu p0
   let p2:=nn (fun hu=>k2 p1 a0 hu)
   let p3:=fun hu=>k213 p2 hu
   let p4:=fun hu=>k95 hu p0
   let p5:=fun hu=>k473 hu
   let p6:=nn (fun hu=>k23 p4 p5 hu)
   let p7:=fun hu=>k240 p6 hu
   let p8:=fun hu=>k537 hu
   let p9:=fun hu=>k539 hu a2
   k326 p3 a1 p7 p8 p9 a0 p5
  have k547:c 3 = 0 → c 30 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k539 hu a1
   let p1:=fun hu=>k534 hu
   let p2:=fun hu=>k154 a0 hu
   let p3:=nn (fun hu=>k421 p0 p1 hu p2)
   let p4:=fun hu=>k531 hu
   let p5:=nn (fun hu=>k545 hu a1)
   let p6:=fun hu=>k208 hu a0
   k439 p3 p4 p5 p6
  have k548:c 30 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k547 hu a0
   let p1:=nn (fun hu=>k545 hu a0)
   let p2:=fun hu=>k95 hu p1
   let p3:=fun hu=>k473 hu
   let p4:=nn (fun hu=>k23 p2 p3 hu)
   let p5:=fun hu=>k82 hu p4
   let p6:=nn (fun hu=>k8 p0 hu p5)
   let p7:=fun hu=>k537 hu
   let p8:=nn (fun hu=>k299 p6 hu p7)
   let p9:=fun hu=>k240 p4 hu
   let p10:=fun hu=>k330 hu p0 p3 p9
   let p11:=nn (fun hu=>k546 hu p10 a0)
   let p12:=fun hu=>k200 p11 hu
   let p13:=fun hu=>k164 p4 hu
   let p14:=nn (fun hu=>k57 hu p12 p13)
   k165 p8 p14
  have k549:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k143 hu a0
   k548 p0
  have k550:c 3 ≠ 0 → c 28 = 0 → c 29 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k130 hu a1
   let p1:=fun hu=>k95 hu a1
   let p2:=fun hu=>k455 a1 hu
   let p3:=nn (fun hu=>k23 p1 p2 hu)
   let p4:=fun hu=>k82 hu p3
   let p5:=nn (fun hu=>k8 a0 hu p4)
   let p6:=fun hu=>k537 hu
   let p7:=nn (fun hu=>k299 p5 hu p6)
   let p8:=fun hu=>k165 p7 hu
   let p9:=fun hu=>k164 p3 hu
   let p10:=nn (fun hu=>k57 p8 hu p9)
   let p11:=fun hu=>k200 hu p10
   let p12:=nn (fun hu=>k2 p0 p11 hu)
   let p13:=fun hu=>k240 p3 hu
   let p14:=fun hu=>k330 hu a0 p2 p13
   let p15:=nn (fun hu=>k326 hu p14 p13 p6 a2 p11 p2)
   k213 p12 p15
  have k551:c 28 = 0 → c 29 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k534 hu
   let p1:=nn (fun hu=>k550 hu a0 a1)
   let p2:=fun hu=>k154 p1 hu
   let p3:=nn (fun hu=>k421 a1 p0 hu p2)
   let p4:=fun hu=>k531 hu
   let p5:=fun hu=>k208 hu p1
   k439 p3 p4 a0 p5
  have k552:c 3 = 0 → c 29 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k208 hu a0
   let p1:=fun hu=>k534 hu
   let p2:=fun hu=>k154 a0 hu
   let p3:=nn (fun hu=>k421 a1 p1 hu p2)
   let p4:=fun hu=>k108 hu p3
   let p5:=nn (fun hu=>k6 p0 hu p4)
   let p6:=fun hu=>k80 a0 hu
   let p7:=fun hu=>k452 a0 hu
   let p8:=nn (fun hu=>k23 p6 p7 hu)
   let p9:=fun hu=>k240 p8 hu
   let p10:=nn (fun hu=>k528 hu)
   let p11:=fun hu=>k456 hu p5 p10
   k495 p5 p9 p11
  have k553:c 0 ≠ 1 → c 14 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k537 hu
   let p1:=nn (fun hu=>k514 a1 p0 a0 hu)
   let p2:=fun hu=>k213 hu p1
   let p3:=nn (fun hu=>k2 hu a0 p2)
   let p4:=fun hu=>k220 p3 hu
   let p5:=fun hu=>k529 hu
   let p6:=fun hu=>k170 p1 hu
   let p7:=nn (fun hu=>k50 p5 hu p6)
   let p8:=fun hu=>k160 p7 hu
   let p9:=fun hu=>k549 hu
   k55 p4 p8 p9
  have k554:c 14 = 0 → c 1 ≠ 0 → c 28 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k553 hu a0)
   let p1:=fun hu=>k221 p0 hu
   let p2:=fun hu=>k549 hu
   let p3:=nn (fun hu=>k55 hu p1 p2)
   let p4:=fun hu=>k174 hu p3
   let p5:=fun hu=>k131 p0 hu
   let p6:=nn (fun hu=>k44 a2 p5 hu)
   let p7:=fun hu=>k259 hu p6
   let p8:=nn (fun hu=>k14 p4 hu p7)
   let p9:=fun hu=>k149 p8 hu
   let p10:=fun hu=>k24 a0 hu
   let p11:=fun hu=>k411 p10 hu
   let p12:=nn (fun hu=>k65 hu p9 p11)
   let p13:=nn (fun hu=>k419 p12 hu p7)
   let p14:=fun hu=>k251 p13 hu
   let p15:=fun hu=>k186 p6 hu
   let p16:=nn (fun hu=>k64 p14 hu p15)
   let p17:=fun hu=>k134 hu p16
   let p18:=fun hu=>k247 p13 hu
   let p19:=fun hu=>k276 hu
   let p20:=nn (fun hu=>k38 p18 p19 hu)
   let p21:=fun hu=>k261 hu p20
   let p22:=nn (fun hu=>k10 hu p17 p21)
   let p23:=fun hu=>k126 p22 hu
   let p24:=fun hu=>k238 a0 hu
   let p25:=fun hu=>k242 hu p16
   let p26:=nn (fun hu=>k26 p24 p25 hu)
   let p27:=fun hu=>k111 p26 hu
   let p28:=nn (fun hu=>k459 p13 p27 hu p15)
   let p29:=fun hu=>k20 p28 hu
   let p30:=nn (fun hu=>k425 hu p23 p21 p29)
   let p31:=fun hu=>k153 hu p26
   let p32:=nn (fun hu=>k6 a1 hu p31)
   let p33:=nn (fun hu=>k528 hu)
   k456 p30 p32 p33
  have k555:c 0 ≠ 1 → c 15 ≠ 2 → c 1 ≠ 1 → c 29 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k537 hu
   let p1:=fun hu=>k473 hu
   let p2:=nn (fun hu=>k326 hu a2 a1 p0 a3 a0 p1)
   let p3:=fun hu=>k213 hu p2
   let p4:=nn (fun hu=>k2 hu a0 p3)
   let p5:=fun hu=>k220 p4 hu
   let p6:=fun hu=>k529 hu
   let p7:=fun hu=>k170 p2 hu
   let p8:=nn (fun hu=>k50 p6 hu p7)
   let p9:=fun hu=>k160 p8 hu
   let p10:=fun hu=>k549 hu
   k55 p5 p9 p10
  have k556:c 14 = 2 → c 29 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k551 hu a1
   let p1:=fun hu=>k97 a0 hu
   let p2:=nn (fun hu=>k44 p0 hu p1)
   let p3:=fun hu=>k131 hu p2
   let p4:=fun hu=>k240 a0 hu
   let p5:=fun hu=>k552 hu a1
   let p6:=fun hu=>k82 hu a0
   let p7:=nn (fun hu=>k8 p5 hu p6)
   let p8:=fun hu=>k209 hu p7
   k555 p3 p4 p8 a1
  have k557:c 29 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k473 hu
   let p1:=fun hu=>k556 hu a0
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k238 p2 hu
   let p4:=nn (fun hu=>k553 hu p2)
   let p5:=fun hu=>k221 p4 hu
   let p6:=fun hu=>k549 hu
   let p7:=nn (fun hu=>k55 hu p5 p6)
   let p8:=fun hu=>k174 hu p7
   let p9:=fun hu=>k551 hu a0
   let p10:=fun hu=>k131 p4 hu
   let p11:=nn (fun hu=>k44 p9 p10 hu)
   let p12:=fun hu=>k259 hu p11
   let p13:=nn (fun hu=>k14 p8 hu p12)
   let p14:=fun hu=>k149 p13 hu
   let p15:=fun hu=>k412 hu
   let p16:=nn (fun hu=>k65 hu p14 p15)
   let p17:=nn (fun hu=>k419 p16 hu p12)
   let p18:=nn (fun hu=>k554 p2 hu p9)
   let p19:=fun hu=>k72 p18 hu
   let p20:=fun hu=>k186 p11 hu
   let p21:=nn (fun hu=>k459 p17 hu p19 p20)
   let p22:=fun hu=>k111 hu p21
   let p23:=nn (fun hu=>k26 p3 hu p22)
   let p24:=fun hu=>k251 p17 hu
   let p25:=nn (fun hu=>k64 p24 hu p20)
   k242 p23 p25
  have k558:c 1 = 0 → False :=fun a0=>
   let p0:=fun hu=>k106 a0 hu
   k557 p0
  have k559:c 28 = 0 → False :=fun a0=>
   let p0:=fun hu=>k538 a0 hu
   k551 a0 p0
  have k560:c 14 = 0 → False :=fun a0=>
   let p0:=fun hu=>k95 a0 hu
   let p1:=nn (fun hu=>k554 a0 hu p0)
   k558 p1
  have k561:c 15 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k559 hu
   let p1:=nn (fun hu=>k557 hu)
   k535 a0 p0 p1
  have k562:c 14 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k560 hu
   let p1:=fun hu=>k473 hu
   k23 p0 p1 a0
  have k563:False :=
   let p0:=nn (fun hu=>k562 hu)
   let p1:=nn (fun hu=>k561 hu)
   k240 p0 p1
  exact k563
