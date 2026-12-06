import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27569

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

end PEqualNP.Outside.L_lib_27569

open PEqualNP.Outside.L_lib_27569 in
theorem PEqualNP.Outside.L_lib_27569 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 3), (0, 20), (1, 2), (1, 14), (1, 45), (2, 4), (2, 13), (2, 15), (2, 17), (2, 19), (2, 21), (2, 22), (2, 23), (2, 26), (2, 27), (2, 28), (2, 33), (2, 46), (3, 6), (3, 11), (3, 21), (4, 37), (4, 43), (5, 11), (5, 14), (5, 16), (5, 36), (6, 20), (6, 30), (6, 35), (7, 23), (7, 27), (7, 38), (7, 39), (8, 9), (8, 27), (8, 33), (8, 39), (9, 16), (9, 36), (9, 42), (10, 24), (10, 31), (10, 38), (10, 43), (11, 29), (11, 35), (12, 15), (12, 23), (12, 31), (12, 38), (13, 14), (13, 36), (14, 35), (15, 40), (16, 18), (16, 29), (16, 32), (17, 18), (17, 37), (18, 26), (18, 42), (19, 20), (19, 40), (20, 25), (21, 29), (22, 41), (22, 45), (24, 28), (24, 44), (24, 46), (25, 30), (25, 40), (25, 44), (26, 29), (28, 41), (30, 41), (30, 45), (31, 40), (31, 44), (32, 40), (32, 42), (33, 36), (34, 37), (34, 38), (34, 39), (34, 43), (35, 45), (37, 42), (39, 42), (41, 44), (43, 46)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col0, h0⟩
  have h0_cur := h0
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 0) (col0 2) (col0 n)
  have h : ∀ e ∈ [(0, 2), (0, 3), (0, 20), (1, 2), (1, 14), (1, 45), (2, 4), (2, 13), (2, 15), (2, 17), (2, 19), (2, 21), (2, 22), (2, 23), (2, 26), (2, 27), (2, 28), (2, 33), (2, 46), (3, 6), (3, 11), (3, 21), (4, 37), (4, 43), (5, 11), (5, 14), (5, 16), (5, 36), (6, 20), (6, 30), (6, 35), (7, 23), (7, 27), (7, 38), (7, 39), (8, 9), (8, 27), (8, 33), (8, 39), (9, 16), (9, 36), (9, 42), (10, 24), (10, 31), (10, 38), (10, 43), (11, 29), (11, 35), (12, 15), (12, 23), (12, 31), (12, 38), (13, 14), (13, 36), (14, 35), (15, 40), (16, 18), (16, 29), (16, 32), (17, 18), (17, 37), (18, 26), (18, 42), (19, 20), (19, 40), (20, 25), (21, 29), (22, 41), (22, 45), (24, 28), (24, 44), (24, 46), (25, 30), (25, 40), (25, 44), (26, 29), (28, 41), (30, 41), (30, 45), (31, 40), (31, 44), (32, 40), (32, 42), (33, 36), (34, 37), (34, 38), (34, 39), (34, 43), (35, 45), (37, 42), (39, 42), (41, 44), (43, 46)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 0) (col0 2) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 0 = 0 := perm_left (col0 0) (col0 2)
  have cv0 : c 2 = 1 := perm_right (col0 0) (col0 2) h_uv
  have ⟨_, h⟩ := peel h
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
  have e92 := (peel h).1
  have k0 : c 0 ≠ 0 → False := fun h => h cu0
  have k1 : c 2 ≠ 1 → False := fun h => h cv0
  have k2 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k3 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k4 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k5 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k6 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k7 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k8 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 9 = 1 → c 9 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k14 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k15 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k16 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k17 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k18 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k19 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k20 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k21 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k22 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k23 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k24 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k25 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k26 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k27 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k28 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k29 : c 24 = 0 → c 24 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k30 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k31 : c 25 = 1 → c 25 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k33 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k34 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k35 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k36 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k37 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k38 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k39 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k40 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k41 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k42 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k43 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k44 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k45 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k46 : c 34 = 1 → c 34 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k47 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k48 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k49 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k50 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k51 : c 37 = 0 → c 37 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k52 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k53 : c 38 = 0 → c 38 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k54 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k56 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k57 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k58 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k59 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k60 : c 40 = 0 → c 40 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k62 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k63 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k64 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k65 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k66 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k67 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k68 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k69 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k70 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k71 : c 0 = 0 → c 3 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k72 : c 0 = 0 → c 20 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k73 : c 1 = 1 → c 2 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k74 : c 1 = 0 → c 14 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k75 : c 1 = 2 → c 14 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k76 : c 1 = 0 → c 45 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k77 : c 1 = 2 → c 45 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k78 : c 2 = 1 → c 4 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k79 : c 2 = 1 → c 13 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k80 : c 2 = 1 → c 15 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k81 : c 2 = 1 → c 17 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k82 : c 2 = 1 → c 19 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k83 : c 2 = 1 → c 21 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k84 : c 2 = 1 → c 22 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k85 : c 2 = 1 → c 23 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k86 : c 2 = 1 → c 26 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k87 : c 2 = 1 → c 27 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k88 : c 2 = 1 → c 28 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k89 : c 2 = 1 → c 33 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k90 : c 2 = 1 → c 46 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k91 : c 3 = 1 → c 6 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k92 : c 3 = 2 → c 6 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k93 : c 3 = 1 → c 11 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k94 : c 3 = 2 → c 11 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k95 : c 3 = 2 → c 21 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k96 : c 4 = 0 → c 37 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k97 : c 4 = 2 → c 37 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k98 : c 4 = 0 → c 43 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k99 : c 4 = 2 → c 43 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k100 : c 5 = 0 → c 11 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k101 : c 5 = 1 → c 11 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k102 : c 5 = 2 → c 11 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k103 : c 5 = 0 → c 14 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k104 : c 5 = 1 → c 14 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k105 : c 5 = 2 → c 14 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k106 : c 5 = 0 → c 16 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k107 : c 5 = 1 → c 16 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k108 : c 5 = 2 → c 16 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k109 : c 5 = 0 → c 36 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k110 : c 5 = 1 → c 36 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k111 : c 5 = 2 → c 36 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k112 : c 6 = 1 → c 20 = 1 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k113 : c 6 = 2 → c 20 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k114 : c 6 = 0 → c 30 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k115 : c 6 = 1 → c 30 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k116 : c 6 = 2 → c 30 = 2 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k117 : c 6 = 0 → c 35 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k118 : c 6 = 1 → c 35 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k119 : c 6 = 2 → c 35 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k120 : c 7 = 0 → c 23 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k121 : c 7 = 2 → c 23 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k122 : c 7 = 0 → c 27 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k123 : c 7 = 2 → c 27 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k124 : c 7 = 0 → c 38 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k125 : c 7 = 1 → c 38 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k126 : c 7 = 2 → c 38 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k127 : c 7 = 0 → c 39 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k128 : c 7 = 1 → c 39 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k129 : c 7 = 2 → c 39 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k130 : c 8 = 0 → c 9 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k131 : c 8 = 1 → c 9 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k132 : c 8 = 2 → c 9 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k133 : c 8 = 0 → c 27 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k134 : c 8 = 2 → c 27 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k135 : c 8 = 0 → c 33 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k136 : c 8 = 2 → c 33 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k137 : c 8 = 0 → c 39 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k138 : c 8 = 1 → c 39 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k139 : c 8 = 2 → c 39 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k140 : c 9 = 0 → c 16 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k141 : c 9 = 1 → c 16 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k142 : c 9 = 2 → c 16 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k143 : c 9 = 0 → c 36 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k144 : c 9 = 1 → c 36 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k145 : c 9 = 2 → c 36 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k146 : c 9 = 0 → c 42 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k147 : c 9 = 1 → c 42 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k148 : c 9 = 2 → c 42 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k149 : c 10 = 0 → c 24 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k150 : c 10 = 1 → c 24 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k151 : c 10 = 2 → c 24 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k152 : c 10 = 0 → c 31 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k153 : c 10 = 1 → c 31 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k154 : c 10 = 2 → c 31 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k155 : c 10 = 0 → c 38 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k156 : c 10 = 1 → c 38 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k157 : c 10 = 2 → c 38 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k158 : c 10 = 0 → c 43 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k159 : c 10 = 1 → c 43 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k160 : c 10 = 2 → c 43 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k161 : c 11 = 0 → c 29 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k162 : c 11 = 1 → c 29 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k163 : c 11 = 2 → c 29 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k164 : c 11 = 0 → c 35 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k165 : c 11 = 1 → c 35 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k166 : c 11 = 2 → c 35 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k167 : c 12 = 0 → c 15 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k168 : c 12 = 2 → c 15 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k169 : c 12 = 0 → c 23 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k170 : c 12 = 2 → c 23 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k171 : c 12 = 0 → c 31 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k172 : c 12 = 1 → c 31 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k173 : c 12 = 2 → c 31 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k174 : c 12 = 0 → c 38 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k175 : c 12 = 1 → c 38 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k176 : c 12 = 2 → c 38 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k177 : c 13 = 0 → c 14 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k178 : c 13 = 2 → c 14 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k179 : c 13 = 0 → c 36 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k180 : c 13 = 2 → c 36 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k181 : c 14 = 0 → c 35 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k182 : c 14 = 1 → c 35 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k183 : c 14 = 2 → c 35 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k184 : c 15 = 0 → c 40 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k185 : c 15 = 2 → c 40 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k186 : c 16 = 0 → c 18 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k187 : c 16 = 1 → c 18 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k188 : c 16 = 2 → c 18 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k189 : c 16 = 0 → c 29 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k190 : c 16 = 1 → c 29 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k191 : c 16 = 2 → c 29 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k192 : c 16 = 0 → c 32 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k193 : c 16 = 1 → c 32 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k194 : c 17 = 0 → c 18 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k195 : c 17 = 2 → c 18 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k196 : c 17 = 0 → c 37 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k197 : c 17 = 2 → c 37 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k198 : c 18 = 0 → c 26 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k199 : c 18 = 2 → c 26 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k200 : c 18 = 0 → c 42 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k201 : c 18 = 1 → c 42 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k202 : c 18 = 2 → c 42 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k203 : c 19 = 2 → c 20 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k204 : c 19 = 0 → c 40 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k205 : c 20 = 1 → c 25 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k206 : c 20 = 2 → c 25 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k207 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k208 : c 22 = 0 → c 41 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k209 : c 22 = 2 → c 41 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k210 : c 22 = 0 → c 45 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k211 : c 22 = 2 → c 45 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k212 : c 24 = 0 → c 28 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k213 : c 24 = 2 → c 28 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k214 : c 24 = 0 → c 44 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k215 : c 24 = 1 → c 44 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k216 : c 24 = 2 → c 44 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k217 : c 24 = 0 → c 46 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k218 : c 24 = 2 → c 46 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k219 : c 25 = 0 → c 30 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k220 : c 25 = 1 → c 30 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k221 : c 25 = 2 → c 30 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k222 : c 25 = 0 → c 40 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k223 : c 25 = 1 → c 40 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k224 : c 25 = 2 → c 40 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k225 : c 25 = 0 → c 44 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k226 : c 25 = 1 → c 44 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k227 : c 25 = 2 → c 44 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k228 : c 26 = 0 → c 29 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k229 : c 26 = 2 → c 29 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k230 : c 28 = 0 → c 41 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k231 : c 28 = 2 → c 41 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k232 : c 30 = 0 → c 41 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k233 : c 30 = 1 → c 41 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k234 : c 30 = 2 → c 41 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k235 : c 30 = 0 → c 45 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k236 : c 30 = 1 → c 45 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k237 : c 30 = 2 → c 45 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k238 : c 31 = 0 → c 40 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k239 : c 31 = 1 → c 40 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k240 : c 31 = 2 → c 40 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k241 : c 31 = 0 → c 44 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k242 : c 31 = 1 → c 44 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k243 : c 31 = 2 → c 44 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k244 : c 32 = 1 → c 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k245 : c 32 = 2 → c 40 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k246 : c 32 = 0 → c 42 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k247 : c 32 = 1 → c 42 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k248 : c 32 = 2 → c 42 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k249 : c 33 = 0 → c 36 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k250 : c 33 = 2 → c 36 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k251 : c 34 = 0 → c 37 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k252 : c 34 = 1 → c 37 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k253 : c 34 = 2 → c 37 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k254 : c 34 = 0 → c 38 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k255 : c 34 = 1 → c 38 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k256 : c 34 = 2 → c 38 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k257 : c 34 = 0 → c 39 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k258 : c 34 = 1 → c 39 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k259 : c 34 = 2 → c 39 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k260 : c 34 = 0 → c 43 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k261 : c 34 = 1 → c 43 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k262 : c 34 = 2 → c 43 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k263 : c 35 = 0 → c 45 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k264 : c 35 = 1 → c 45 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k265 : c 35 = 2 → c 45 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k266 : c 37 = 0 → c 42 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k267 : c 37 = 1 → c 42 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k268 : c 37 = 2 → c 42 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k269 : c 39 = 0 → c 42 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k270 : c 39 = 1 → c 42 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k271 : c 39 = 2 → c 42 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k272 : c 41 = 0 → c 44 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k273 : c 41 = 1 → c 44 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k274 : c 41 = 2 → c 44 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k275 : c 43 = 0 → c 46 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k276 : c 43 = 2 → c 46 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k277:c 3 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k71 p0 a0
  have k278:c 20 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k72 p0 a0
  have k279:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k73 a0 p0
  have k280:c 4 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k78 p0 a0
  have k281:c 13 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k79 p0 a0
  have k282:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k80 p0 a0
  have k283:c 17 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k81 p0 a0
  have k284:c 19 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k82 p0 a0
  have k285:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k83 p0 a0
  have k286:c 22 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k84 p0 a0
  have k287:c 23 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k85 p0 a0
  have k288:c 26 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k86 p0 a0
  have k289:c 27 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k87 p0 a0
  have k290:c 28 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k88 p0 a0
  have k291:c 33 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k89 p0 a0
  have k292:c 46 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k90 p0 a0
  have k293:c 7 = 0 → c 10 ≠ 1 → c 12 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k120 a0 hu
   let p1:=fun hu=>k287 hu
   let p2:=nn (fun hu=>k27 p0 p1 hu)
   let p3:=fun hu=>k170 hu p2
   let p4:=nn (fun hu=>k16 a2 hu p3)
   let p5:=fun hu=>k172 p4 hu
   let p6:=nn (fun hu=>k38 hu p5 a3)
   let p7:=fun hu=>k152 hu p6
   let p8:=fun hu=>k124 a0 hu
   let p9:=fun hu=>k175 p4 hu
   let p10:=nn (fun hu=>k52 p8 p9 hu)
   let p11:=fun hu=>k157 hu p10
   k14 p7 a1 p11
  have k294:c 38 = 2 → c 10 ≠ 1 → c 12 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k157 hu a0
   let p1:=nn (fun hu=>k14 hu a1 p0)
   let p2:=fun hu=>k152 p1 hu
   let p3:=fun hu=>k176 hu a0
   let p4:=nn (fun hu=>k16 a2 hu p3)
   let p5:=fun hu=>k172 p4 hu
   k38 p2 p5 a3
  have k295:c 42 = 2 → c 8 ≠ 0 → c 18 ≠ 0 → c 16 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k202 hu a0
   let p1:=nn (fun hu=>k22 a2 hu p0)
   let p2:=fun hu=>k187 hu p1
   let p3:=nn (fun hu=>k20 hu p2 a3)
   let p4:=fun hu=>k140 hu p3
   let p5:=fun hu=>k148 hu a0
   let p6:=nn (fun hu=>k12 p4 hu p5)
   let p7:=fun hu=>k144 p6 hu
   let p8:=fun hu=>k106 hu p3
   let p9:=nn (fun hu=>k5 p8 a4 hu)
   let p10:=fun hu=>k111 p9 hu
   let p11:=nn (fun hu=>k48 hu p7 p10)
   let p12:=fun hu=>k249 hu p11
   let p13:=fun hu=>k291 hu
   let p14:=fun hu=>k131 hu p6
   let p15:=nn (fun hu=>k11 a1 p14 hu)
   let p16:=fun hu=>k136 p15 hu
   k43 p12 p13 p16
  have k296:c 42 = 1 → c 37 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 hu a0
   let p1:=nn (fun hu=>k50 hu p0 a1)
   let p2:=fun hu=>k196 hu p1
   let p3:=fun hu=>k283 hu
   let p4:=fun hu=>k201 hu a0
   let p5:=nn (fun hu=>k22 a2 p4 hu)
   let p6:=fun hu=>k195 hu p5
   k21 p2 p3 p6
  have k297:c 42 = 0 → c 39 ≠ 2 → c 7 ≠ 0 → c 16 ≠ 2 → c 5 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k291 hu
   let p1:=fun hu=>k289 hu
   let p2:=fun hu=>k269 hu a0
   let p3:=nn (fun hu=>k55 p2 hu a1)
   let p4:=fun hu=>k128 hu p3
   let p5:=nn (fun hu=>k9 a2 p4 hu)
   let p6:=fun hu=>k123 p5 hu
   let p7:=nn (fun hu=>k33 hu p1 p6)
   let p8:=fun hu=>k133 hu p7
   let p9:=fun hu=>k138 hu p3
   let p10:=nn (fun hu=>k11 p8 p9 hu)
   let p11:=fun hu=>k136 p10 hu
   let p12:=nn (fun hu=>k43 hu p0 p11)
   let p13:=fun hu=>k249 p12 hu
   let p14:=fun hu=>k146 hu a0
   let p15:=fun hu=>k132 p10 hu
   let p16:=nn (fun hu=>k12 p14 hu p15)
   let p17:=fun hu=>k144 p16 hu
   let p18:=fun hu=>k246 hu a0
   let p19:=nn (fun hu=>k42 p18 hu a5)
   let p20:=fun hu=>k193 hu p19
   let p21:=nn (fun hu=>k20 hu p20 a3)
   let p22:=fun hu=>k106 hu p21
   let p23:=nn (fun hu=>k5 p22 a4 hu)
   let p24:=fun hu=>k111 p23 hu
   k48 p13 p17 p24
  have k298:c 34 = 2 → c 7 ≠ 0 → c 18 ≠ 0 → c 16 ≠ 2 → c 5 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=fun hu=>k297 hu p0 a1 a3 a4 a5
   let p2:=fun hu=>k253 a0 hu
   let p3:=fun hu=>k296 hu p2 a2
   let p4:=nn (fun hu=>k62 p1 p3 hu)
   let p5:=nn (fun hu=>k295 p4 hu a2 a3 a4)
   let p6:=fun hu=>k137 p5 hu
   let p7:=nn (fun hu=>k55 p6 hu p0)
   let p8:=fun hu=>k128 hu p7
   let p9:=fun hu=>k133 p5 hu
   let p10:=fun hu=>k289 hu
   let p11:=nn (fun hu=>k33 p9 p10 hu)
   let p12:=fun hu=>k123 hu p11
   k9 a1 p8 p12
  have k299:c 43 = 1 → c 18 ≠ 0 → c 16 ≠ 2 → c 12 ≠ 0 → c 5 ≠ 1 → c 32 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k159 hu a0
   let p1:=fun hu=>k293 hu p0 a3 a6
   let p2:=fun hu=>k261 hu a0
   let p3:=fun hu=>k298 hu p1 a1 a2 a4 a5
   let p4:=nn (fun hu=>k44 hu p2 p3)
   let p5:=fun hu=>k254 p4 hu
   let p6:=fun hu=>k294 hu p0 a3 a6
   let p7:=nn (fun hu=>k52 p5 hu p6)
   let p8:=fun hu=>k125 hu p7
   let p9:=nn (fun hu=>k9 p1 p8 hu)
   let p10:=fun hu=>k129 p9 hu
   let p11:=fun hu=>k297 hu p10 p1 a2 a4 a5
   let p12:=fun hu=>k257 p4 hu
   let p13:=nn (fun hu=>k55 p12 hu p10)
   let p14:=fun hu=>k270 p13 hu
   let p15:=fun hu=>k289 hu
   let p16:=fun hu=>k123 p9 hu
   let p17:=nn (fun hu=>k33 hu p15 p16)
   let p18:=fun hu=>k133 hu p17
   let p19:=fun hu=>k295 hu p18 a1 a2 a4
   k62 p11 p14 p19
  have k300:c 34 = 2 → c 18 ≠ 0 → c 16 ≠ 2 → c 12 ≠ 0 → c 5 ≠ 1 → c 32 ≠ 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k298 a0 hu a1 a2 a4 a5)
   let p1:=nn (fun hu=>k293 p0 hu a3 a6)
   let p2:=fun hu=>k124 p0 hu
   let p3:=fun hu=>k256 a0 hu
   let p4:=nn (fun hu=>k52 p2 hu p3)
   k156 p1 p4
  have k301:c 44 = 2 → c 45 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k288 hu
   let p1:=fun hu=>k285 hu
   let p2:=fun hu=>k277 hu
   let p3:=fun hu=>k286 hu
   let p4:=fun hu=>k211 hu a1
   let p5:=nn (fun hu=>k26 hu p3 p4)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k274 hu a0
   let p8:=nn (fun hu=>k61 p6 hu p7)
   let p9:=fun hu=>k233 hu p8
   let p10:=fun hu=>k237 hu a1
   let p11:=nn (fun hu=>k36 hu p9 p10)
   let p12:=fun hu=>k114 hu p11
   let p13:=fun hu=>k278 hu
   let p14:=fun hu=>k219 hu p11
   let p15:=fun hu=>k227 hu a0
   let p16:=nn (fun hu=>k30 p14 hu p15)
   let p17:=fun hu=>k205 hu p16
   let p18:=nn (fun hu=>k24 p13 p17 hu)
   let p19:=fun hu=>k113 hu p18
   let p20:=nn (fun hu=>k7 p12 hu p19)
   let p21:=fun hu=>k91 hu p20
   let p22:=nn (fun hu=>k3 p2 p21 hu)
   let p23:=fun hu=>k95 p22 hu
   let p24:=nn (fun hu=>k25 hu p1 p23)
   let p25:=fun hu=>k207 p24 hu
   let p26:=fun hu=>k118 p20 hu
   let p27:=fun hu=>k265 hu a1
   let p28:=nn (fun hu=>k47 hu p26 p27)
   let p29:=fun hu=>k164 hu p28
   let p30:=fun hu=>k94 p22 hu
   let p31:=nn (fun hu=>k15 p29 hu p30)
   let p32:=fun hu=>k162 p31 hu
   let p33:=nn (fun hu=>k35 p25 p32 hu)
   let p34:=fun hu=>k229 hu p33
   let p35:=nn (fun hu=>k32 hu p0 p34)
   let p36:=fun hu=>k198 hu p35
   let p37:=fun hu=>k191 hu p33
   let p38:=fun hu=>k282 hu
   let p39:=fun hu=>k284 hu
   let p40:=fun hu=>k203 hu p18
   let p41:=nn (fun hu=>k23 hu p39 p40)
   let p42:=fun hu=>k204 p41 hu
   let p43:=fun hu=>k223 p16 hu
   let p44:=nn (fun hu=>k59 p42 p43 hu)
   let p45:=fun hu=>k185 hu p44
   let p46:=nn (fun hu=>k19 hu p38 p45)
   let p47:=fun hu=>k167 hu p46
   let p48:=fun hu=>k101 hu p31
   let p49:=fun hu=>k245 hu p44
   let p50:=fun hu=>k243 hu a0
   let p51:=fun hu=>k299 hu p36 p37 p47 p48 p49 p50
   let p52:=nn (fun hu=>k64 hu p51 a2)
   let p53:=fun hu=>k260 hu p52
   let p54:=fun hu=>k300 hu p36 p37 p47 p48 p49 p50
   let p55:=nn (fun hu=>k44 p53 hu p54)
   let p56:=fun hu=>k252 p55 hu
   let p57:=fun hu=>k98 hu p52
   let p58:=fun hu=>k280 hu
   let p59:=nn (fun hu=>k4 p57 p58 hu)
   let p60:=fun hu=>k97 p59 hu
   let p61:=nn (fun hu=>k50 hu p56 p60)
   let p62:=fun hu=>k266 p61 hu
   let p63:=fun hu=>k296 hu p60 p36
   let p64:=nn (fun hu=>k62 p62 p63 hu)
   let p65:=nn (fun hu=>k295 p64 hu p36 p37 p48)
   let p66:=fun hu=>k258 p55 hu
   let p67:=fun hu=>k271 hu p64
   let p68:=nn (fun hu=>k55 hu p66 p67)
   k137 p65 p68
  have k302:c 11 = 1 → c 29 = 2 → c 34 ≠ 2 → c 45 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 hu
   let p1:=fun hu=>k229 hu a1
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k198 hu p2
   let p4:=fun hu=>k191 hu a1
   let p5:=fun hu=>k282 hu
   let p6:=fun hu=>k284 hu
   let p7:=fun hu=>k278 hu
   let p8:=fun hu=>k165 a0 hu
   let p9:=fun hu=>k265 hu a3
   let p10:=nn (fun hu=>k47 hu p8 p9)
   let p11:=fun hu=>k117 hu p10
   let p12:=fun hu=>k277 hu
   let p13:=fun hu=>k93 hu a0
   let p14:=nn (fun hu=>k3 p12 p13 hu)
   let p15:=fun hu=>k92 p14 hu
   let p16:=nn (fun hu=>k7 p11 hu p15)
   let p17:=fun hu=>k112 p16 hu
   let p18:=nn (fun hu=>k24 p7 p17 hu)
   let p19:=fun hu=>k203 hu p18
   let p20:=nn (fun hu=>k23 hu p6 p19)
   let p21:=fun hu=>k204 p20 hu
   let p22:=fun hu=>k115 p16 hu
   let p23:=fun hu=>k237 hu a3
   let p24:=nn (fun hu=>k36 hu p22 p23)
   let p25:=fun hu=>k219 hu p24
   let p26:=fun hu=>k206 p18 hu
   let p27:=nn (fun hu=>k30 p25 hu p26)
   let p28:=fun hu=>k223 p27 hu
   let p29:=nn (fun hu=>k59 p21 p28 hu)
   let p30:=fun hu=>k185 hu p29
   let p31:=nn (fun hu=>k19 hu p5 p30)
   let p32:=fun hu=>k167 hu p31
   let p33:=fun hu=>k101 hu a0
   let p34:=fun hu=>k245 hu p29
   let p35:=fun hu=>k240 hu p29
   let p36:=fun hu=>k299 hu p3 p4 p32 p33 p34 p35
   let p37:=nn (fun hu=>k64 hu p36 a4)
   let p38:=fun hu=>k260 hu p37
   let p39:=nn (fun hu=>k44 p38 hu a2)
   let p40:=fun hu=>k252 p39 hu
   let p41:=fun hu=>k98 hu p37
   let p42:=fun hu=>k280 hu
   let p43:=nn (fun hu=>k4 p41 p42 hu)
   let p44:=fun hu=>k97 p43 hu
   let p45:=nn (fun hu=>k50 hu p40 p44)
   let p46:=fun hu=>k266 p45 hu
   let p47:=fun hu=>k296 hu p44 p3
   let p48:=nn (fun hu=>k62 p46 p47 hu)
   let p49:=nn (fun hu=>k295 p48 hu p3 p4 p33)
   let p50:=fun hu=>k258 p39 hu
   let p51:=fun hu=>k271 hu p48
   let p52:=nn (fun hu=>k55 hu p50 p51)
   k137 p49 p52
  have k303:c 30 = 0 → c 25 ≠ 2 → c 6 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k219 hu a0
   let p2:=nn (fun hu=>k30 p1 hu a1)
   let p3:=fun hu=>k205 hu p2
   let p4:=fun hu=>k114 hu a0
   let p5:=nn (fun hu=>k7 p4 a2 hu)
   let p6:=fun hu=>k113 p5 hu
   k24 p0 p3 p6
  have k304:c 25 ≠ 2 → c 6 ≠ 1 → c 44 ≠ 2 → c 41 ≠ 0 → c 30 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k290 hu
   let p1:=fun hu=>k303 hu a0 a1
   let p2:=nn (fun hu=>k36 p1 hu a4)
   let p3:=fun hu=>k233 p2 hu
   let p4:=nn (fun hu=>k61 a3 p3 hu)
   let p5:=fun hu=>k231 hu p4
   let p6:=nn (fun hu=>k34 hu p0 p5)
   let p7:=fun hu=>k212 hu p6
   let p8:=fun hu=>k220 hu p2
   let p9:=nn (fun hu=>k30 hu p8 a0)
   let p10:=fun hu=>k225 p9 hu
   let p11:=nn (fun hu=>k65 p10 hu a2)
   let p12:=fun hu=>k215 hu p11
   k28 p7 p12 a5
  have k305:c 31 = 1 → c 12 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k239 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a2)
   let p2:=fun hu=>k184 hu p1
   let p3:=fun hu=>k282 hu
   let p4:=fun hu=>k172 hu a0
   let p5:=nn (fun hu=>k16 a1 p4 hu)
   let p6:=fun hu=>k168 p5 hu
   k19 p2 p3 p6
  have k306:c 44 = 1 → c 41 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k215 hu a0
   let p1:=nn (fun hu=>k28 hu p0 a2)
   let p2:=fun hu=>k212 p1 hu
   let p3:=fun hu=>k290 hu
   let p4:=fun hu=>k273 hu a0
   let p5:=nn (fun hu=>k61 a1 p4 hu)
   let p6:=fun hu=>k231 hu p5
   k34 p2 p3 p6
  have k307:c 12 = 0 → c 8 = 2 → c 34 ≠ 2 → c 10 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=fun hu=>k289 hu
   let p2:=fun hu=>k134 a1 hu
   let p3:=nn (fun hu=>k33 hu p1 p2)
   let p4:=fun hu=>k122 hu p3
   let p5:=fun hu=>k169 a0 hu
   let p6:=fun hu=>k287 hu
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k121 hu p7
   let p9:=nn (fun hu=>k9 p4 hu p8)
   let p10:=fun hu=>k125 p9 hu
   let p11:=nn (fun hu=>k52 p0 p10 hu)
   let p12:=fun hu=>k157 hu p11
   let p13:=nn (fun hu=>k14 hu a3 p12)
   let p14:=fun hu=>k158 p13 hu
   let p15:=fun hu=>k128 p9 hu
   let p16:=fun hu=>k139 a1 hu
   let p17:=nn (fun hu=>k55 hu p15 p16)
   let p18:=fun hu=>k257 hu p17
   let p19:=nn (fun hu=>k44 p18 hu a2)
   let p20:=fun hu=>k261 p19 hu
   k64 p14 p20 a4
  have k308:c 29 = 2 → c 34 ≠ 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k286 hu
   let p1:=fun hu=>k211 hu a2
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k208 p2 hu
   let p4:=fun hu=>k218 hu a3
   let p5:=fun hu=>k306 hu p3 p4
   let p6:=fun hu=>k276 hu a3
   let p7:=fun hu=>k301 hu a2 p6
   let p8:=nn (fun hu=>k65 hu p5 p7)
   let p9:=fun hu=>k214 hu p8
   let p10:=nn (fun hu=>k28 p9 hu p4)
   let p11:=fun hu=>k150 hu p10
   let p12:=fun hu=>k241 hu p8
   let p13:=fun hu=>k291 hu
   let p14:=fun hu=>k281 hu
   let p15:=fun hu=>k279 hu
   let p16:=fun hu=>k77 hu a2
   let p17:=nn (fun hu=>k2 hu p15 p16)
   let p18:=fun hu=>k74 p17 hu
   let p19:=fun hu=>k302 hu a0 a1 a2 p6
   let p20:=fun hu=>k163 hu a0
   let p21:=nn (fun hu=>k15 hu p19 p20)
   let p22:=fun hu=>k164 p21 hu
   let p23:=fun hu=>k265 hu a2
   let p24:=nn (fun hu=>k47 p22 hu p23)
   let p25:=fun hu=>k182 hu p24
   let p26:=nn (fun hu=>k18 p18 p25 hu)
   let p27:=fun hu=>k178 hu p26
   let p28:=nn (fun hu=>k17 hu p14 p27)
   let p29:=fun hu=>k179 p28 hu
   let p30:=fun hu=>k100 hu p21
   let p31:=fun hu=>k105 hu p26
   let p32:=nn (fun hu=>k5 p30 hu p31)
   let p33:=fun hu=>k110 p32 hu
   let p34:=nn (fun hu=>k48 p29 p33 hu)
   let p35:=fun hu=>k250 hu p34
   let p36:=nn (fun hu=>k43 hu p13 p35)
   let p37:=fun hu=>k135 hu p36
   let p38:=fun hu=>k107 p32 hu
   let p39:=fun hu=>k191 hu a0
   let p40:=nn (fun hu=>k20 hu p38 p39)
   let p41:=fun hu=>k140 hu p40
   let p42:=fun hu=>k145 hu p34
   let p43:=nn (fun hu=>k12 p41 hu p42)
   let p44:=fun hu=>k131 hu p43
   let p45:=nn (fun hu=>k11 p37 p44 hu)
   let p46:=fun hu=>k307 hu p45 a1 p11 p6
   let p47:=fun hu=>k118 hu p24
   let p48:=fun hu=>k237 hu a2
   let p49:=nn (fun hu=>k304 hu p47 p7 p3 p48 p4)
   let p50:=fun hu=>k224 p49 hu
   let p51:=fun hu=>k305 hu p46 p50
   let p52:=nn (fun hu=>k38 p12 p51 hu)
   let p53:=fun hu=>k154 hu p52
   let p54:=nn (fun hu=>k14 hu p11 p53)
   let p55:=fun hu=>k158 p54 hu
   let p56:=nn (fun hu=>k64 p55 hu p6)
   let p57:=fun hu=>k261 hu p56
   let p58:=nn (fun hu=>k44 hu p57 a1)
   let p59:=fun hu=>k257 p58 hu
   let p60:=fun hu=>k289 hu
   let p61:=fun hu=>k134 p45 hu
   let p62:=nn (fun hu=>k33 hu p60 p61)
   let p63:=fun hu=>k122 hu p62
   let p64:=fun hu=>k155 p54 hu
   let p65:=fun hu=>k173 hu p52
   let p66:=nn (fun hu=>k16 p46 hu p65)
   let p67:=fun hu=>k175 p66 hu
   let p68:=nn (fun hu=>k52 p64 p67 hu)
   let p69:=fun hu=>k126 hu p68
   let p70:=nn (fun hu=>k9 p63 hu p69)
   let p71:=fun hu=>k128 p70 hu
   let p72:=fun hu=>k139 p45 hu
   k55 p59 p71 p72
  have k309:c 39 = 1 → c 8 ≠ 0 → c 7 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k128 hu a0
   let p1:=nn (fun hu=>k9 hu p0 a2)
   let p2:=fun hu=>k122 p1 hu
   let p3:=fun hu=>k289 hu
   let p4:=fun hu=>k138 hu a0
   let p5:=nn (fun hu=>k11 a1 p4 hu)
   let p6:=fun hu=>k134 p5 hu
   k33 p2 p3 p6
  have k310:c 5 = 1 → c 16 ≠ 2 → c 36 ≠ 0 → c 9 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 a0 hu
   let p1:=nn (fun hu=>k20 hu p0 a1)
   let p2:=fun hu=>k140 hu p1
   let p3:=fun hu=>k110 a0 hu
   let p4:=nn (fun hu=>k48 a2 p3 hu)
   let p5:=fun hu=>k145 hu p4
   k12 p2 a3 p5
  have k311:c 18 = 0 → c 42 ≠ 2 → c 37 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k200 a0 hu
   let p1:=nn (fun hu=>k62 p0 hu a1)
   let p2:=fun hu=>k267 hu p1
   let p3:=fun hu=>k194 hu a0
   let p4:=fun hu=>k283 hu
   let p5:=nn (fun hu=>k21 p3 p4 hu)
   let p6:=fun hu=>k197 p5 hu
   k50 a2 p2 p6
  have k312:c 18 = 2 → c 14 = 2 → c 9 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k188 hu a0
   let p1:=fun hu=>k281 hu
   let p2:=fun hu=>k178 hu a1
   let p3:=nn (fun hu=>k17 hu p1 p2)
   let p4:=fun hu=>k179 p3 hu
   let p5:=fun hu=>k310 hu p0 p4 a2
   let p6:=fun hu=>k105 hu a1
   let p7:=nn (fun hu=>k5 hu p5 p6)
   let p8:=fun hu=>k106 p7 hu
   let p9:=fun hu=>k288 hu
   let p10:=fun hu=>k199 a0 hu
   let p11:=nn (fun hu=>k32 hu p9 p10)
   let p12:=fun hu=>k228 p11 hu
   let p13:=nn (fun hu=>k35 p12 hu a3)
   let p14:=fun hu=>k190 hu p13
   k20 p8 p14 p0
  have k313:c 14 = 2 → c 18 ≠ 0 → c 9 ≠ 1 → c 42 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k312 hu a0 a2 a4
   let p1:=nn (fun hu=>k22 a1 hu p0)
   let p2:=fun hu=>k201 p1 hu
   let p3:=nn (fun hu=>k62 hu p2 a3)
   let p4:=fun hu=>k146 hu p3
   let p5:=nn (fun hu=>k12 p4 a2 hu)
   let p6:=fun hu=>k142 p5 hu
   let p7:=fun hu=>k281 hu
   let p8:=fun hu=>k178 hu a0
   let p9:=nn (fun hu=>k17 hu p7 p8)
   let p10:=fun hu=>k179 p9 hu
   let p11:=fun hu=>k310 hu p6 p10 a2
   let p12:=fun hu=>k105 hu a0
   let p13:=nn (fun hu=>k5 hu p11 p12)
   let p14:=fun hu=>k187 hu p1
   let p15:=nn (fun hu=>k20 hu p14 p6)
   k106 p13 p15
  have k314:c 18 = 1 → c 16 ≠ 0 → c 9 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k201 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a3)
   let p2:=fun hu=>k146 hu p1
   let p3:=fun hu=>k187 hu a0
   let p4:=nn (fun hu=>k20 a1 p3 hu)
   let p5:=fun hu=>k142 hu p4
   k12 p2 a2 p5
  have k315:c 16 ≠ 0 → c 18 ≠ 0 → c 9 ≠ 1 → c 42 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 hu
   let p1:=fun hu=>k314 hu a0 a2 a3
   let p2:=nn (fun hu=>k22 a1 p1 hu)
   let p3:=fun hu=>k199 p2 hu
   let p4:=nn (fun hu=>k32 hu p0 p3)
   let p5:=fun hu=>k228 p4 hu
   let p6:=fun hu=>k188 hu p2
   let p7:=nn (fun hu=>k20 a0 hu p6)
   let p8:=fun hu=>k190 p7 hu
   k35 p5 p8 a4
  have k316:c 8 ≠ 0 → c 39 ≠ 0 → c 37 ≠ 0 → c 7 ≠ 2 → c 29 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k77 hu a5
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k74 p2 hu
   let p4:=fun hu=>k309 hu a0 a3
   let p5:=nn (fun hu=>k55 a1 p4 hu)
   let p6:=fun hu=>k271 p5 hu
   let p7:=fun hu=>k311 hu p6 a2
   let p8:=fun hu=>k139 hu p5
   let p9:=nn (fun hu=>k11 a0 hu p8)
   let p10:=fun hu=>k131 p9 hu
   let p11:=fun hu=>k313 hu p7 p10 p6 a4
   let p12:=nn (fun hu=>k18 p3 hu p11)
   let p13:=fun hu=>k182 p12 hu
   let p14:=fun hu=>k265 hu a5
   let p15:=nn (fun hu=>k47 hu p13 p14)
   let p16:=fun hu=>k164 hu p15
   let p17:=nn (fun hu=>k315 hu p7 p10 p6 a4)
   let p18:=fun hu=>k189 p17 hu
   let p19:=nn (fun hu=>k35 p18 hu a4)
   let p20:=fun hu=>k162 hu p19
   let p21:=fun hu=>k106 hu p17
   let p22:=fun hu=>k104 hu p12
   let p23:=nn (fun hu=>k5 p21 p22 hu)
   let p24:=fun hu=>k102 p23 hu
   k15 p16 p20 p24
  have k317:c 14 = 1 → c 11 ≠ 1 → c 5 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=nn (fun hu=>k47 hu p0 a3)
   let p2:=fun hu=>k164 hu p1
   let p3:=fun hu=>k104 hu a0
   let p4:=nn (fun hu=>k5 a2 p3 hu)
   let p5:=fun hu=>k102 p4 hu
   k15 p2 a1 p5
  have k318:c 16 = 0 → c 36 ≠ 2 → c 29 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k279 hu
   let p2:=fun hu=>k77 hu a3
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k74 p3 hu
   let p5:=fun hu=>k189 a0 hu
   let p6:=nn (fun hu=>k35 p5 hu a2)
   let p7:=fun hu=>k162 hu p6
   let p8:=fun hu=>k106 hu a0
   let p9:=fun hu=>k265 hu a3
   let p10:=fun hu=>k317 hu p7 p8 p9
   let p11:=nn (fun hu=>k18 p4 p10 hu)
   let p12:=fun hu=>k178 hu p11
   let p13:=nn (fun hu=>k17 hu p0 p12)
   let p14:=fun hu=>k179 p13 hu
   let p15:=fun hu=>k105 hu p11
   let p16:=nn (fun hu=>k5 p8 hu p15)
   let p17:=fun hu=>k110 p16 hu
   k48 p14 p17 a1
  have k319:c 29 = 1 → c 5 ≠ 0 → c 16 ≠ 0 → c 36 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k279 hu
   let p2:=fun hu=>k77 hu a4
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k74 p3 hu
   let p5:=fun hu=>k162 hu a0
   let p6:=fun hu=>k265 hu a4
   let p7:=fun hu=>k317 hu p5 a1 p6
   let p8:=nn (fun hu=>k18 p4 p7 hu)
   let p9:=fun hu=>k178 hu p8
   let p10:=nn (fun hu=>k17 hu p0 p9)
   let p11:=fun hu=>k190 hu a0
   let p12:=nn (fun hu=>k20 a2 p11 hu)
   let p13:=fun hu=>k108 hu p12
   let p14:=nn (fun hu=>k5 a1 hu p13)
   let p15:=fun hu=>k110 p14 hu
   let p16:=nn (fun hu=>k48 hu p15 a3)
   k179 p10 p16
  have k320:c 5 ≠ 0 → c 36 ≠ 2 → c 29 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k279 hu
   let p2:=fun hu=>k77 hu a3
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k74 p3 hu
   let p5:=fun hu=>k277 hu
   let p6:=fun hu=>k318 hu a1 a2 a3
   let p7:=fun hu=>k319 hu a0 p6 a1 a3
   let p8:=nn (fun hu=>k35 hu p7 a2)
   let p9:=fun hu=>k207 hu p8
   let p10:=fun hu=>k285 hu
   let p11:=nn (fun hu=>k25 p9 p10 hu)
   let p12:=fun hu=>k95 hu p11
   let p13:=nn (fun hu=>k3 p5 hu p12)
   let p14:=fun hu=>k93 p13 hu
   let p15:=fun hu=>k265 hu a3
   let p16:=fun hu=>k317 hu p14 a0 p15
   let p17:=nn (fun hu=>k18 p4 p16 hu)
   let p18:=fun hu=>k178 hu p17
   let p19:=nn (fun hu=>k17 hu p0 p18)
   let p20:=fun hu=>k179 p19 hu
   let p21:=fun hu=>k161 hu p8
   let p22:=nn (fun hu=>k15 p21 p14 hu)
   let p23:=fun hu=>k102 hu p22
   let p24:=nn (fun hu=>k5 a0 hu p23)
   let p25:=fun hu=>k110 p24 hu
   k48 p20 p25 a1
  have k321:c 39 ≠ 0 → c 37 ≠ 0 → c 45 = 2 → c 7 ≠ 2 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k316 hu a0 a1 a3 a4 a2)
   let p1:=fun hu=>k135 p0 hu
   let p2:=fun hu=>k291 hu
   let p3:=nn (fun hu=>k43 p1 p2 hu)
   let p4:=fun hu=>k250 p3 hu
   let p5:=fun hu=>k318 hu p4 a4 a2
   let p6:=fun hu=>k130 p0 hu
   let p7:=nn (fun hu=>k320 hu p4 a4 a2)
   let p8:=fun hu=>k109 p7 hu
   let p9:=nn (fun hu=>k48 p8 hu p4)
   let p10:=fun hu=>k144 hu p9
   let p11:=nn (fun hu=>k12 p6 p10 hu)
   let p12:=fun hu=>k148 p11 hu
   let p13:=fun hu=>k311 hu p12 a1
   k315 p5 p13 p10 p12 a4
  have k322:c 12 ≠ 0 → c 40 ≠ 2 → c 29 ≠ 2 → c 34 ≠ 2 → c 10 ≠ 1 → c 31 ≠ 0 → c 45 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k305 hu a0 a1
   let p1:=nn (fun hu=>k38 a5 p0 hu)
   let p2:=fun hu=>k154 hu p1
   let p3:=nn (fun hu=>k14 hu a4 p2)
   let p4:=fun hu=>k158 p3 hu
   let p5:=nn (fun hu=>k64 p4 hu a7)
   let p6:=fun hu=>k261 hu p5
   let p7:=nn (fun hu=>k44 hu p6 a3)
   let p8:=fun hu=>k257 p7 hu
   let p9:=fun hu=>k251 p7 hu
   let p10:=fun hu=>k155 p3 hu
   let p11:=fun hu=>k173 hu p1
   let p12:=nn (fun hu=>k16 a0 hu p11)
   let p13:=fun hu=>k175 p12 hu
   let p14:=nn (fun hu=>k52 p10 p13 hu)
   let p15:=fun hu=>k126 hu p14
   k321 p8 p9 a6 p15 a2
  have k323:c 39 = 0 → c 12 = 0 → c 34 ≠ 2 → c 10 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k257 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a2)
   let p2:=fun hu=>k261 p1 hu
   let p3:=nn (fun hu=>k64 hu p2 a4)
   let p4:=fun hu=>k158 hu p3
   let p5:=fun hu=>k174 a1 hu
   let p6:=fun hu=>k255 p1 hu
   let p7:=nn (fun hu=>k52 p5 p6 hu)
   let p8:=fun hu=>k157 hu p7
   k14 p4 a3 p8
  have k324:c 12 = 0 → c 29 ≠ 2 → c 34 ≠ 2 → c 10 ≠ 1 → c 45 = 2 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k323 hu a0 a2 a3 a5
   let p1:=fun hu=>k169 a0 hu
   let p2:=fun hu=>k287 hu
   let p3:=nn (fun hu=>k27 p1 p2 hu)
   let p4:=fun hu=>k121 hu p3
   let p5:=nn (fun hu=>k321 p0 hu a4 p4 a1)
   let p6:=fun hu=>k251 hu p5
   let p7:=nn (fun hu=>k44 p6 hu a2)
   let p8:=fun hu=>k261 p7 hu
   let p9:=nn (fun hu=>k64 hu p8 a5)
   let p10:=fun hu=>k158 hu p9
   let p11:=fun hu=>k174 a0 hu
   let p12:=fun hu=>k255 p7 hu
   let p13:=nn (fun hu=>k52 p11 p12 hu)
   let p14:=fun hu=>k157 hu p13
   k14 p10 a3 p14
  have k325:c 34 ≠ 2 → c 45 = 2 → c 46 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 hu
   let p1:=fun hu=>k277 hu
   let p2:=fun hu=>k308 hu a0 a1 a2
   let p3:=fun hu=>k286 hu
   let p4:=fun hu=>k211 hu a1
   let p5:=nn (fun hu=>k26 hu p3 p4)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k218 hu a2
   let p8:=fun hu=>k306 hu p6 p7
   let p9:=fun hu=>k276 hu a2
   let p10:=fun hu=>k301 hu a1 p9
   let p11:=nn (fun hu=>k65 hu p8 p10)
   let p12:=fun hu=>k214 hu p11
   let p13:=nn (fun hu=>k28 p12 hu p7)
   let p14:=fun hu=>k150 hu p13
   let p15:=fun hu=>k324 hu p2 a0 p14 a1 p9
   let p16:=fun hu=>k241 hu p11
   let p17:=nn (fun hu=>k322 p15 hu p2 a0 p14 p16 a1 p9)
   let p18:=fun hu=>k224 hu p17
   let p19:=fun hu=>k237 hu a1
   let p20:=nn (fun hu=>k304 p18 hu p10 p6 p19 p7)
   let p21:=fun hu=>k91 hu p20
   let p22:=nn (fun hu=>k3 p1 p21 hu)
   let p23:=fun hu=>k95 p22 hu
   let p24:=nn (fun hu=>k25 hu p0 p23)
   let p25:=fun hu=>k207 p24 hu
   let p26:=fun hu=>k118 p20 hu
   let p27:=fun hu=>k265 hu a1
   let p28:=nn (fun hu=>k47 hu p26 p27)
   let p29:=fun hu=>k164 hu p28
   let p30:=fun hu=>k94 p22 hu
   let p31:=nn (fun hu=>k15 p29 hu p30)
   let p32:=fun hu=>k162 p31 hu
   k35 p25 p32 p2
  have k326:c 6 = 1 → c 29 ≠ 2 → c 35 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 hu
   let p1:=fun hu=>k277 hu
   let p2:=fun hu=>k91 hu a0
   let p3:=nn (fun hu=>k3 p1 p2 hu)
   let p4:=fun hu=>k95 p3 hu
   let p5:=nn (fun hu=>k25 hu p0 p4)
   let p6:=fun hu=>k207 p5 hu
   let p7:=fun hu=>k118 a0 hu
   let p8:=nn (fun hu=>k47 hu p7 a2)
   let p9:=fun hu=>k164 hu p8
   let p10:=fun hu=>k94 p3 hu
   let p11:=nn (fun hu=>k15 p9 hu p10)
   let p12:=fun hu=>k162 p11 hu
   k35 p6 p12 a1
  have k327:c 12 ≠ 0 → c 40 ≠ 2 → c 38 ≠ 2 → c 10 ≠ 1 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k305 hu a0 a1
   let p1:=nn (fun hu=>k38 a4 p0 hu)
   let p2:=fun hu=>k154 hu p1
   let p3:=nn (fun hu=>k14 hu a3 p2)
   let p4:=fun hu=>k155 p3 hu
   let p5:=fun hu=>k173 hu p1
   let p6:=nn (fun hu=>k16 a0 hu p5)
   let p7:=fun hu=>k175 p6 hu
   k52 p4 p7 a2
  have k328:c 29 ≠ 2 → c 39 ≠ 2 → c 38 ≠ 2 → c 44 ≠ 2 → c 45 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k265 hu a4
   let p1:=fun hu=>k326 hu a0 p0
   let p2:=fun hu=>k286 hu
   let p3:=fun hu=>k211 hu a4
   let p4:=nn (fun hu=>k26 hu p2 p3)
   let p5:=fun hu=>k208 p4 hu
   let p6:=fun hu=>k237 hu a4
   let p7:=nn (fun hu=>k304 hu p1 a3 p5 p6 a5)
   let p8:=fun hu=>k224 p7 hu
   let p9:=fun hu=>k306 hu p5 a5
   let p10:=nn (fun hu=>k65 hu p9 a3)
   let p11:=fun hu=>k214 hu p10
   let p12:=nn (fun hu=>k28 p11 hu a5)
   let p13:=fun hu=>k150 hu p12
   let p14:=fun hu=>k241 hu p10
   let p15:=nn (fun hu=>k327 hu p8 a2 p13 p14)
   let p16:=fun hu=>k174 p15 hu
   let p17:=nn (fun hu=>k52 p16 hu a2)
   let p18:=fun hu=>k125 hu p17
   let p19:=fun hu=>k169 p15 hu
   let p20:=fun hu=>k287 hu
   let p21:=nn (fun hu=>k27 p19 p20 hu)
   let p22:=fun hu=>k121 hu p21
   let p23:=nn (fun hu=>k9 hu p18 p22)
   let p24:=fun hu=>k127 p23 hu
   let p25:=nn (fun hu=>k55 p24 hu a1)
   let p26:=nn (fun hu=>k309 p25 hu p22)
   let p27:=fun hu=>k135 p26 hu
   let p28:=fun hu=>k291 hu
   let p29:=nn (fun hu=>k43 p27 p28 hu)
   let p30:=fun hu=>k250 p29 hu
   let p31:=nn (fun hu=>k320 hu p30 a0 a4)
   let p32:=fun hu=>k130 p26 hu
   let p33:=nn (fun hu=>k321 p24 hu a4 p22 a0)
   let p34:=fun hu=>k266 p33 hu
   let p35:=fun hu=>k270 p25 hu
   let p36:=nn (fun hu=>k62 p34 p35 hu)
   let p37:=fun hu=>k148 hu p36
   let p38:=nn (fun hu=>k12 p32 hu p37)
   let p39:=fun hu=>k144 p38 hu
   let p40:=nn (fun hu=>k48 hu p39 p30)
   k109 p31 p40
  have k329:c 14 = 1 → c 5 ≠ 0 → c 6 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k277 hu
   let p1:=nn (fun hu=>k317 a0 hu a1 a3)
   let p2:=fun hu=>k93 hu p1
   let p3:=nn (fun hu=>k3 p0 p2 hu)
   let p4:=fun hu=>k182 a0 hu
   let p5:=nn (fun hu=>k47 hu p4 a3)
   let p6:=fun hu=>k117 hu p5
   let p7:=nn (fun hu=>k7 p6 a2 hu)
   k92 p3 p7
  have k330:c 5 ≠ 0 → c 36 ≠ 2 → c 6 ≠ 1 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 hu
   let p1:=fun hu=>k279 hu
   let p2:=fun hu=>k77 hu a3
   let p3:=nn (fun hu=>k2 hu p1 p2)
   let p4:=fun hu=>k74 p3 hu
   let p5:=fun hu=>k265 hu a3
   let p6:=fun hu=>k329 hu a0 a2 p5
   let p7:=nn (fun hu=>k18 p4 p6 hu)
   let p8:=fun hu=>k178 hu p7
   let p9:=nn (fun hu=>k17 hu p0 p8)
   let p10:=fun hu=>k179 p9 hu
   let p11:=fun hu=>k105 hu p7
   let p12:=nn (fun hu=>k5 a0 hu p11)
   let p13:=fun hu=>k110 p12 hu
   k48 p10 p13 a1
  have k331:c 25 = 2 → c 11 ≠ 2 → c 39 ≠ 2 → c 38 ≠ 2 → c 10 ≠ 1 → c 31 ≠ 0 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=nn (fun hu=>k327 hu p0 a3 a4 a5)
   let p2:=fun hu=>k174 p1 hu
   let p3:=nn (fun hu=>k52 p2 hu a3)
   let p4:=fun hu=>k125 hu p3
   let p5:=fun hu=>k169 p1 hu
   let p6:=fun hu=>k287 hu
   let p7:=nn (fun hu=>k27 p5 p6 hu)
   let p8:=fun hu=>k121 hu p7
   let p9:=nn (fun hu=>k9 hu p4 p8)
   let p10:=fun hu=>k127 p9 hu
   let p11:=nn (fun hu=>k55 p10 hu a2)
   let p12:=nn (fun hu=>k309 p11 hu p8)
   let p13:=fun hu=>k135 p12 hu
   let p14:=fun hu=>k291 hu
   let p15:=nn (fun hu=>k43 p13 p14 hu)
   let p16:=fun hu=>k250 p15 hu
   let p17:=fun hu=>k278 hu
   let p18:=fun hu=>k206 hu a0
   let p19:=nn (fun hu=>k24 p17 hu p18)
   let p20:=fun hu=>k112 hu p19
   let p21:=nn (fun hu=>k330 hu p16 p20 a6)
   let p22:=fun hu=>k100 p21 hu
   let p23:=nn (fun hu=>k15 p22 hu a1)
   let p24:=fun hu=>k165 p23 hu
   let p25:=fun hu=>k265 hu a6
   let p26:=nn (fun hu=>k47 hu p24 p25)
   let p27:=fun hu=>k117 hu p26
   let p28:=fun hu=>k277 hu
   let p29:=fun hu=>k93 hu p23
   let p30:=nn (fun hu=>k3 p28 p29 hu)
   let p31:=fun hu=>k92 p30 hu
   k7 p27 p20 p31
  have k332:c 45 = 2 → c 46 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k325 hu a0 a1)
   let p1:=fun hu=>k288 hu
   let p2:=fun hu=>k259 p0 hu
   let p3:=fun hu=>k256 p0 hu
   let p4:=fun hu=>k276 hu a1
   let p5:=fun hu=>k301 hu a0 p4
   let p6:=fun hu=>k218 hu a1
   let p7:=nn (fun hu=>k328 hu p2 p3 p5 a0 p6)
   let p8:=fun hu=>k229 hu p7
   let p9:=nn (fun hu=>k32 hu p1 p8)
   let p10:=fun hu=>k198 hu p9
   let p11:=fun hu=>k191 hu p7
   let p12:=fun hu=>k163 hu p7
   let p13:=fun hu=>k286 hu
   let p14:=fun hu=>k211 hu a0
   let p15:=nn (fun hu=>k26 hu p13 p14)
   let p16:=fun hu=>k208 p15 hu
   let p17:=fun hu=>k306 hu p16 p6
   let p18:=nn (fun hu=>k65 hu p17 p5)
   let p19:=fun hu=>k214 hu p18
   let p20:=nn (fun hu=>k28 p19 hu p6)
   let p21:=fun hu=>k150 hu p20
   let p22:=fun hu=>k241 hu p18
   let p23:=fun hu=>k331 hu p12 p2 p3 p21 p22 a0
   let p24:=fun hu=>k237 hu a0
   let p25:=nn (fun hu=>k304 p23 hu p5 p16 p24 p6)
   let p26:=fun hu=>k118 p25 hu
   let p27:=fun hu=>k265 hu a0
   let p28:=nn (fun hu=>k47 hu p26 p27)
   let p29:=fun hu=>k164 hu p28
   let p30:=nn (fun hu=>k15 p29 hu p12)
   let p31:=fun hu=>k101 hu p30
   let p32:=fun hu=>k284 hu
   let p33:=fun hu=>k278 hu
   let p34:=fun hu=>k225 hu p18
   let p35:=nn (fun hu=>k30 p34 hu p23)
   let p36:=fun hu=>k205 hu p35
   let p37:=nn (fun hu=>k24 p33 p36 hu)
   let p38:=fun hu=>k203 hu p37
   let p39:=nn (fun hu=>k23 hu p32 p38)
   let p40:=fun hu=>k204 p39 hu
   let p41:=fun hu=>k223 p35 hu
   let p42:=nn (fun hu=>k59 p40 p41 hu)
   let p43:=fun hu=>k245 hu p42
   let p44:=fun hu=>k240 hu p42
   let p45:=nn (fun hu=>k300 p0 p10 p11 hu p31 p43 p44)
   let p46:=fun hu=>k282 hu
   let p47:=fun hu=>k185 hu p42
   let p48:=nn (fun hu=>k19 hu p46 p47)
   k167 p45 p48
  have k333:c 40 = 2 → c 34 = 2 → c 5 ≠ 1 → c 18 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k245 hu a0
   let p1:=fun hu=>k240 hu a0
   let p2:=nn (fun hu=>k300 a1 a3 a4 hu a2 p0 p1)
   let p3:=fun hu=>k282 hu
   let p4:=fun hu=>k185 hu a0
   let p5:=nn (fun hu=>k19 hu p3 p4)
   k167 p2 p5
  have k334:c 12 = 0 → c 44 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k174 a0 hu
   let p1:=nn (fun hu=>k52 p0 hu a3)
   let p2:=fun hu=>k156 hu p1
   let p3:=fun hu=>k171 a0 hu
   let p4:=nn (fun hu=>k38 p3 a2 hu)
   let p5:=fun hu=>k154 hu p4
   let p6:=nn (fun hu=>k14 hu p2 p5)
   let p7:=fun hu=>k149 p6 hu
   let p8:=fun hu=>k243 p4 hu
   let p9:=nn (fun hu=>k65 a1 hu p8)
   let p10:=fun hu=>k215 hu p9
   k28 p7 p10 a4
  have k335:c 7 ≠ 0 → c 34 = 2 → c 5 ≠ 1 → c 18 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k253 a1 hu
   let p1:=fun hu=>k296 hu p0 a3
   let p2:=nn (fun hu=>k298 a1 a0 a3 a4 a2 hu)
   let p3:=fun hu=>k248 p2 hu
   let p4:=nn (fun hu=>k62 hu p1 p3)
   let p5:=fun hu=>k146 hu p4
   let p6:=fun hu=>k289 hu
   let p7:=fun hu=>k269 hu p4
   let p8:=fun hu=>k259 a1 hu
   let p9:=nn (fun hu=>k55 p7 hu p8)
   let p10:=fun hu=>k128 hu p9
   let p11:=nn (fun hu=>k9 a0 p10 hu)
   let p12:=fun hu=>k123 p11 hu
   let p13:=nn (fun hu=>k33 hu p6 p12)
   let p14:=fun hu=>k133 hu p13
   let p15:=fun hu=>k138 hu p9
   let p16:=nn (fun hu=>k11 p14 p15 hu)
   let p17:=fun hu=>k132 p16 hu
   let p18:=nn (fun hu=>k12 p5 hu p17)
   let p19:=fun hu=>k141 p18 hu
   let p20:=nn (fun hu=>k20 hu p19 a4)
   let p21:=fun hu=>k106 hu p20
   let p22:=fun hu=>k291 hu
   let p23:=fun hu=>k136 p16 hu
   let p24:=nn (fun hu=>k43 hu p22 p23)
   let p25:=fun hu=>k249 p24 hu
   let p26:=fun hu=>k144 p18 hu
   let p27:=nn (fun hu=>k48 p25 p26 hu)
   let p28:=fun hu=>k111 hu p27
   k5 p21 a2 p28
  have k336:c 10 ≠ 1 → c 44 ≠ 0 → c 10 ≠ 2 → c 12 ≠ 0 → c 7 = 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k14 hu a0 a2)
   let p1:=fun hu=>k149 p0 hu
   let p2:=nn (fun hu=>k28 p1 hu a5)
   let p3:=fun hu=>k215 p2 hu
   let p4:=nn (fun hu=>k293 a4 a0 a3 hu)
   let p5:=fun hu=>k243 p4 hu
   k65 a1 p3 p5
  have k337:c 43 = 0 → c 39 ≠ 0 → c 34 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k260 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a2)
   let p2:=fun hu=>k252 p1 hu
   let p3:=fun hu=>k98 hu a0
   let p4:=fun hu=>k280 hu
   let p5:=nn (fun hu=>k4 p3 p4 hu)
   let p6:=fun hu=>k97 p5 hu
   let p7:=nn (fun hu=>k50 hu p2 p6)
   let p8:=fun hu=>k266 p7 hu
   let p9:=fun hu=>k296 hu p6 a3
   let p10:=fun hu=>k258 p1 hu
   let p11:=nn (fun hu=>k55 a1 p10 hu)
   let p12:=fun hu=>k271 p11 hu
   k62 p8 p9 p12
  have k338:c 12 ≠ 0 → c 10 ≠ 1 → c 7 = 0 → c 38 ≠ 0 → c 20 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k293 a2 a1 a0 hu)
   let p1:=fun hu=>k154 hu p0
   let p2:=nn (fun hu=>k336 a1 hu p1 a0 a2 a5)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k284 hu
   let p5:=fun hu=>k203 hu a4
   let p6:=nn (fun hu=>k23 hu p4 p5)
   let p7:=fun hu=>k204 p6 hu
   let p8:=fun hu=>k240 p0 hu
   let p9:=nn (fun hu=>k59 p7 hu p8)
   let p10:=fun hu=>k223 hu p9
   let p11:=fun hu=>k206 a4 hu
   k30 p3 p10 p11
  have k339:c 12 = 0 → c 10 ≠ 1 → c 20 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k171 a0 hu
   let p1:=fun hu=>k284 hu
   let p2:=fun hu=>k203 hu a2
   let p3:=nn (fun hu=>k23 hu p1 p2)
   let p4:=fun hu=>k204 p3 hu
   let p5:=fun hu=>k167 a0 hu
   let p6:=fun hu=>k282 hu
   let p7:=nn (fun hu=>k19 p5 p6 hu)
   let p8:=fun hu=>k185 p7 hu
   let p9:=nn (fun hu=>k59 p4 hu p8)
   let p10:=fun hu=>k239 hu p9
   let p11:=nn (fun hu=>k38 p0 p10 hu)
   let p12:=fun hu=>k154 hu p11
   let p13:=nn (fun hu=>k14 hu a1 p12)
   let p14:=fun hu=>k149 p13 hu
   let p15:=fun hu=>k223 hu p9
   let p16:=fun hu=>k206 a2 hu
   let p17:=nn (fun hu=>k30 hu p15 p16)
   let p18:=fun hu=>k225 p17 hu
   let p19:=fun hu=>k243 p11 hu
   let p20:=nn (fun hu=>k65 p18 hu p19)
   let p21:=fun hu=>k215 hu p20
   k28 p14 p21 a3
  have k340:c 31 = 2 → c 44 ≠ 0 → c 10 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 hu a0
   let p1:=nn (fun hu=>k14 hu a2 p0)
   let p2:=fun hu=>k149 p1 hu
   let p3:=fun hu=>k243 a0 hu
   let p4:=nn (fun hu=>k65 a1 hu p3)
   let p5:=fun hu=>k215 hu p4
   k28 p2 p5 a3
  have k341:c 31 ≠ 2 → c 12 ≠ 0 → c 39 ≠ 0 → c 43 = 1 → c 7 ≠ 0 → c 38 ≠ 0 → c 5 ≠ 1 → c 18 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k159 hu a3
   let p1:=fun hu=>k294 hu p0 a1 a0
   let p2:=nn (fun hu=>k52 a5 hu p1)
   let p3:=fun hu=>k125 hu p2
   let p4:=nn (fun hu=>k9 a4 p3 hu)
   let p5:=fun hu=>k129 p4 hu
   let p6:=nn (fun hu=>k55 a2 hu p5)
   let p7:=fun hu=>k270 p6 hu
   let p8:=nn (fun hu=>k299 a3 a7 a8 a1 a6 hu a0)
   let p9:=fun hu=>k248 p8 hu
   let p10:=nn (fun hu=>k62 hu p7 p9)
   let p11:=fun hu=>k146 hu p10
   let p12:=fun hu=>k289 hu
   let p13:=fun hu=>k123 p4 hu
   let p14:=nn (fun hu=>k33 hu p12 p13)
   let p15:=fun hu=>k133 hu p14
   let p16:=fun hu=>k138 hu p6
   let p17:=nn (fun hu=>k11 p15 p16 hu)
   let p18:=fun hu=>k132 p17 hu
   let p19:=nn (fun hu=>k12 p11 hu p18)
   let p20:=fun hu=>k141 p19 hu
   let p21:=nn (fun hu=>k20 hu p20 a8)
   let p22:=fun hu=>k106 hu p21
   let p23:=fun hu=>k291 hu
   let p24:=fun hu=>k136 p17 hu
   let p25:=nn (fun hu=>k43 hu p23 p24)
   let p26:=fun hu=>k249 p25 hu
   let p27:=fun hu=>k144 p19 hu
   let p28:=nn (fun hu=>k48 p26 p27 hu)
   let p29:=fun hu=>k111 hu p28
   k5 p22 a6 p29
  have k342:c 43 = 1 → c 7 ≠ 0 → c 38 ≠ 0 → c 5 ≠ 1 → c 18 ≠ 0 → c 16 ≠ 2 → c 20 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k159 hu a0
   let p1:=fun hu=>k339 hu p0 a6 a7
   let p2:=fun hu=>k261 hu a0
   let p3:=fun hu=>k335 a1 hu a3 a4 a5
   let p4:=nn (fun hu=>k44 hu p2 p3)
   let p5:=fun hu=>k257 p4 hu
   let p6:=nn (fun hu=>k341 hu p1 p5 a0 a1 a2 a3 a4 a5)
   let p7:=nn (fun hu=>k340 p6 hu p0 a7)
   let p8:=fun hu=>k225 hu p7
   let p9:=fun hu=>k284 hu
   let p10:=fun hu=>k203 hu a6
   let p11:=nn (fun hu=>k23 hu p9 p10)
   let p12:=fun hu=>k204 p11 hu
   let p13:=fun hu=>k240 p6 hu
   let p14:=nn (fun hu=>k59 p12 hu p13)
   let p15:=fun hu=>k223 hu p14
   let p16:=fun hu=>k206 a6 hu
   k30 p8 p15 p16
  have k343:c 43 = 0 → c 34 ≠ 2 → c 5 ≠ 1 → c 18 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k337 a0 hu a1 a3)
   let p1:=fun hu=>k269 p0 hu
   let p2:=fun hu=>k98 hu a0
   let p3:=fun hu=>k280 hu
   let p4:=nn (fun hu=>k4 p2 p3 hu)
   let p5:=fun hu=>k97 p4 hu
   let p6:=fun hu=>k296 hu p5 a3
   let p7:=fun hu=>k137 hu p0
   let p8:=fun hu=>k295 hu p7 a3 a4 a2
   k62 p1 p6 p8
  have k344:c 11 = 1 → c 6 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k47 hu p0 a2)
   let p2:=fun hu=>k117 hu p1
   let p3:=fun hu=>k277 hu
   let p4:=fun hu=>k93 hu a0
   let p5:=nn (fun hu=>k3 p3 p4 hu)
   let p6:=fun hu=>k92 p5 hu
   k7 p2 a1 p6
  have k345:c 11 = 2 → c 29 ≠ 0 → c 16 ≠ 2 → c 5 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 hu a0
   let p1:=nn (fun hu=>k5 hu a3 p0)
   let p2:=fun hu=>k106 p1 hu
   let p3:=fun hu=>k163 a0 hu
   let p4:=nn (fun hu=>k35 a1 hu p3)
   let p5:=fun hu=>k190 hu p4
   k20 p2 p5 a2
  have k346:c 12 ≠ 0 → c 31 ≠ 2 → c 16 ≠ 2 → c 18 ≠ 0 → c 5 ≠ 1 → c 34 = 0 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k257 a5 hu
   let p1:=fun hu=>k159 hu a6
   let p2:=fun hu=>k293 hu p1 a0 a1
   let p3:=fun hu=>k254 a5 hu
   k341 a1 a0 p0 a6 p2 p3 a4 a3 a2
  have k347:c 44 ≠ 0 → c 16 ≠ 2 → c 18 ≠ 0 → c 5 ≠ 1 → c 34 = 0 → c 43 = 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k159 hu a5
   let p1:=fun hu=>k340 hu a0 p0 a6
   let p2:=nn (fun hu=>k346 hu p1 a1 a2 a3 a4 a5)
   let p3:=fun hu=>k171 p2 hu
   let p4:=nn (fun hu=>k38 p3 hu p1)
   let p5:=fun hu=>k239 p4 hu
   let p6:=fun hu=>k167 p2 hu
   let p7:=fun hu=>k282 hu
   let p8:=nn (fun hu=>k19 p6 p7 hu)
   let p9:=fun hu=>k185 p8 hu
   let p10:=nn (fun hu=>k59 hu p5 p9)
   let p11:=fun hu=>k222 hu p10
   let p12:=fun hu=>k278 hu
   let p13:=fun hu=>k339 p2 p0 hu a6
   let p14:=nn (fun hu=>k24 p12 hu p13)
   let p15:=fun hu=>k205 p14 hu
   let p16:=fun hu=>k242 p4 hu
   let p17:=nn (fun hu=>k65 a0 p16 hu)
   let p18:=fun hu=>k227 hu p17
   k30 p11 p15 p18
  have k348:c 20 = 2 → c 16 ≠ 2 → c 18 ≠ 0 → c 5 ≠ 1 → c 34 ≠ 2 → c 43 = 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k159 hu a5
   let p1:=fun hu=>k218 hu a6
   let p2:=fun hu=>k339 hu p0 a0 p1
   let p3:=fun hu=>k261 hu a5
   let p4:=nn (fun hu=>k44 hu p3 a4)
   let p5:=fun hu=>k254 p4 hu
   let p6:=fun hu=>k338 p2 p0 hu p5 a0 p1
   k342 a5 p6 p5 a3 a2 a1 a0 p1
  have k349:c 30 = 1 → c 41 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=nn (fun hu=>k69 hu p0 a2)
   let p2:=fun hu=>k210 hu p1
   let p3:=fun hu=>k286 hu
   let p4:=fun hu=>k233 a0 hu
   let p5:=nn (fun hu=>k61 a1 p4 hu)
   let p6:=fun hu=>k209 hu p5
   k26 p2 p3 p6
  have k350:c 18 ≠ 0 → c 34 ≠ 2 → c 43 = 1 → c 16 ≠ 2 → c 5 ≠ 1 → c 46 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k261 hu a2
   let p1:=nn (fun hu=>k44 hu p0 a1)
   let p2:=fun hu=>k218 hu a5
   let p3:=nn (fun hu=>k347 hu a3 a0 a4 p1 a2 p2)
   let p4:=fun hu=>k272 hu p3
   let p5:=fun hu=>k332 hu a5
   let p6:=fun hu=>k349 hu p4 p5
   let p7:=fun hu=>k225 hu p3
   let p8:=fun hu=>k278 hu
   let p9:=fun hu=>k348 hu a3 a0 a4 a1 a2 a5
   let p10:=nn (fun hu=>k24 p8 hu p9)
   let p11:=fun hu=>k205 p10 hu
   let p12:=nn (fun hu=>k30 p7 p11 hu)
   let p13:=fun hu=>k221 p12 hu
   let p14:=nn (fun hu=>k36 hu p6 p13)
   let p15:=fun hu=>k235 p14 hu
   let p16:=nn (fun hu=>k69 p15 hu p5)
   let p17:=fun hu=>k264 hu p16
   let p18:=fun hu=>k114 hu p14
   let p19:=fun hu=>k112 hu p10
   let p20:=nn (fun hu=>k7 p18 p19 hu)
   let p21:=fun hu=>k119 p20 hu
   let p22:=nn (fun hu=>k47 hu p17 p21)
   let p23:=fun hu=>k164 hu p22
   let p24:=fun hu=>k344 hu p19 p21
   let p25:=nn (fun hu=>k15 p23 p24 hu)
   let p26:=fun hu=>k102 hu p25
   let p27:=nn (fun hu=>k5 hu a4 p26)
   let p28:=fun hu=>k106 p27 hu
   let p29:=nn (fun hu=>k20 p28 hu a3)
   let p30:=fun hu=>k187 p29 hu
   let p31:=nn (fun hu=>k345 p25 hu a3 a4)
   let p32:=fun hu=>k228 hu p31
   let p33:=fun hu=>k288 hu
   let p34:=nn (fun hu=>k32 p32 p33 hu)
   let p35:=fun hu=>k199 hu p34
   k22 a0 p30 p35
  have k351:c 6 = 1 → c 11 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k285 hu
   let p1:=fun hu=>k277 hu
   let p2:=fun hu=>k91 hu a0
   let p3:=nn (fun hu=>k3 p1 p2 hu)
   let p4:=fun hu=>k95 p3 hu
   let p5:=nn (fun hu=>k25 hu p0 p4)
   let p6:=fun hu=>k207 p5 hu
   let p7:=fun hu=>k94 p3 hu
   let p8:=nn (fun hu=>k15 a1 hu p7)
   let p9:=fun hu=>k162 p8 hu
   k35 p6 p9 a2
  have k352:c 8 = 0 → c 36 ≠ 0 → c 9 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k12 p0 hu a2)
   let p2:=fun hu=>k144 p1 hu
   let p3:=fun hu=>k135 a0 hu
   let p4:=fun hu=>k291 hu
   let p5:=nn (fun hu=>k43 p3 p4 hu)
   let p6:=fun hu=>k250 p5 hu
   k48 a1 p2 p6
  have k353:c 7 = 2 → c 40 ≠ 2 → c 10 ≠ 1 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=nn (fun hu=>k327 hu a1 p0 a2 a3)
   let p2:=fun hu=>k287 hu
   let p3:=fun hu=>k121 a0 hu
   let p4:=nn (fun hu=>k27 hu p2 p3)
   k169 p1 p4
  have k354:c 29 ≠ 2 → c 37 ≠ 0 → c 9 ≠ 1 → c 42 ≠ 2 → c 39 ≠ 0 → c 41 ≠ 0 → c 25 = 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k311 hu a3 a1
   let p1:=nn (fun hu=>k315 hu p0 a2 a3 a0)
   let p2:=fun hu=>k189 p1 hu
   let p3:=nn (fun hu=>k35 p2 hu a0)
   let p4:=fun hu=>k162 hu p3
   let p5:=fun hu=>k106 hu p1
   let p6:=fun hu=>k321 a4 a1 hu a7 a0
   let p7:=fun hu=>k349 hu a5 p6
   let p8:=fun hu=>k221 a6 hu
   let p9:=nn (fun hu=>k36 hu p7 p8)
   let p10:=fun hu=>k114 hu p9
   let p11:=fun hu=>k278 hu
   let p12:=fun hu=>k206 hu a6
   let p13:=nn (fun hu=>k24 p11 hu p12)
   let p14:=fun hu=>k112 hu p13
   let p15:=nn (fun hu=>k7 p10 p14 hu)
   let p16:=fun hu=>k119 p15 hu
   let p17:=fun hu=>k317 hu p4 p5 p16
   let p18:=fun hu=>k313 hu p0 a2 a3 a0
   let p19:=nn (fun hu=>k18 hu p17 p18)
   let p20:=fun hu=>k235 p9 hu
   let p21:=nn (fun hu=>k69 p20 hu p6)
   let p22:=fun hu=>k264 hu p21
   let p23:=nn (fun hu=>k47 hu p22 p16)
   k181 p19 p23
  have k355:c 45 ≠ 2 → c 11 ≠ 2 → c 41 ≠ 0 → c 25 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k206 hu a3
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k112 hu p2
   let p4:=fun hu=>k349 hu a2 a0
   let p5:=fun hu=>k221 a3 hu
   let p6:=nn (fun hu=>k36 hu p4 p5)
   let p7:=fun hu=>k114 hu p6
   let p8:=nn (fun hu=>k7 p7 p3 hu)
   let p9:=fun hu=>k119 p8 hu
   let p10:=fun hu=>k344 hu p3 p9
   let p11:=nn (fun hu=>k15 hu p10 a1)
   let p12:=fun hu=>k235 p6 hu
   let p13:=nn (fun hu=>k69 p12 hu a0)
   let p14:=fun hu=>k264 hu p13
   let p15:=nn (fun hu=>k47 hu p14 p9)
   k164 p11 p15
  have k356:c 39 = 1 → c 8 ≠ 0 → c 43 ≠ 0 → c 31 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k309 a0 a1 hu)
   let p1:=nn (fun hu=>k353 p0 a4 hu a3)
   let p2:=fun hu=>k156 p1 hu
   let p3:=fun hu=>k126 p0 hu
   let p4:=nn (fun hu=>k52 hu p2 p3)
   let p5:=fun hu=>k254 hu p4
   let p6:=fun hu=>k258 hu a0
   let p7:=fun hu=>k159 p1 hu
   let p8:=nn (fun hu=>k64 a2 p7 hu)
   let p9:=fun hu=>k262 hu p8
   k44 p5 p6 p9
  have k357:c 43 = 2 → c 37 ≠ 2 → c 34 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k280 hu
   let p1:=fun hu=>k99 hu a0
   let p2:=nn (fun hu=>k4 hu p0 p1)
   let p3:=fun hu=>k96 p2 hu
   let p4:=fun hu=>k262 hu a0
   let p5:=nn (fun hu=>k44 a2 hu p4)
   let p6:=fun hu=>k252 p5 hu
   k50 p3 p6 a1
  have k358:c 44 = 0 → c 25 = 2 → c 29 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k206 hu a1
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k112 hu p2
   let p4:=fun hu=>k163 hu a2
   let p5:=fun hu=>k272 hu a0
   let p6:=nn (fun hu=>k355 hu p4 p5 a1)
   let p7:=fun hu=>k265 hu p6
   let p8:=fun hu=>k344 hu p3 p7
   let p9:=nn (fun hu=>k15 hu p8 p4)
   let p10:=fun hu=>k100 hu p9
   let p11:=nn (fun hu=>k330 p10 hu p3 p6)
   let p12:=fun hu=>k49 hu p11
   let p13:=fun hu=>k145 hu p11
   let p14:=fun hu=>k352 hu p12 p13
   let p15:=fun hu=>k292 hu
   let p16:=fun hu=>k332 p6 hu
   let p17:=nn (fun hu=>k70 hu p15 p16)
   let p18:=fun hu=>k275 hu p17
   let p19:=fun hu=>k241 hu a0
   let p20:=fun hu=>k224 a1 hu
   let p21:=fun hu=>k356 hu p14 p18 p19 p20
   let p22:=fun hu=>k279 hu
   let p23:=fun hu=>k77 hu p6
   let p24:=nn (fun hu=>k2 hu p22 p23)
   let p25:=fun hu=>k74 p24 hu
   let p26:=fun hu=>k317 hu p8 p10 p7
   let p27:=nn (fun hu=>k18 p25 p26 hu)
   let p28:=fun hu=>k105 hu p27
   let p29:=nn (fun hu=>k5 p10 hu p28)
   let p30:=fun hu=>k191 hu a2
   let p31:=nn (fun hu=>k310 p29 p30 p12 hu)
   let p32:=fun hu=>k131 hu p31
   let p33:=nn (fun hu=>k11 p14 p32 hu)
   let p34:=fun hu=>k139 p33 hu
   let p35:=nn (fun hu=>k55 hu p21 p34)
   let p36:=fun hu=>k257 hu p35
   let p37:=fun hu=>k269 p35 hu
   let p38:=fun hu=>k147 p31 hu
   let p39:=nn (fun hu=>k62 p37 p38 hu)
   let p40:=fun hu=>k268 hu p39
   let p41:=fun hu=>k357 hu p40 p36
   let p42:=nn (fun hu=>k64 p18 hu p41)
   let p43:=fun hu=>k261 hu p42
   let p44:=nn (fun hu=>k44 p36 p43 hu)
   let p45:=fun hu=>k159 hu p42
   let p46:=nn (fun hu=>k331 a1 p4 p34 hu p45 p19 p6)
   k256 p44 p46
  have k359:c 34 = 2 → c 39 = 0 → c 25 = 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu
   let p1:=fun hu=>k279 hu
   let p2:=fun hu=>k281 hu
   let p3:=fun hu=>k291 hu
   let p4:=fun hu=>k137 hu a1
   let p5:=fun hu=>k127 hu a1
   let p6:=fun hu=>k288 hu
   let p7:=fun hu=>k229 hu a3
   let p8:=nn (fun hu=>k32 hu p6 p7)
   let p9:=fun hu=>k198 hu p8
   let p10:=fun hu=>k191 hu a3
   let p11:=nn (fun hu=>k335 p5 a0 hu p9 p10)
   let p12:=fun hu=>k107 p11 hu
   let p13:=nn (fun hu=>k20 hu p12 p10)
   let p14:=fun hu=>k140 hu p13
   let p15:=fun hu=>k269 a1 hu
   let p16:=fun hu=>k253 a0 hu
   let p17:=fun hu=>k296 hu p16 p9
   let p18:=nn (fun hu=>k62 p15 p17 hu)
   let p19:=fun hu=>k148 hu p18
   let p20:=nn (fun hu=>k12 p14 hu p19)
   let p21:=fun hu=>k131 hu p20
   let p22:=nn (fun hu=>k11 p4 p21 hu)
   let p23:=fun hu=>k136 p22 hu
   let p24:=nn (fun hu=>k43 hu p3 p23)
   let p25:=fun hu=>k249 p24 hu
   let p26:=fun hu=>k110 p11 hu
   let p27:=nn (fun hu=>k48 p25 p26 hu)
   let p28:=fun hu=>k180 hu p27
   let p29:=nn (fun hu=>k17 hu p2 p28)
   let p30:=fun hu=>k177 p29 hu
   let p31:=fun hu=>k104 p11 hu
   let p32:=nn (fun hu=>k18 p30 p31 hu)
   let p33:=fun hu=>k75 hu p32
   let p34:=nn (fun hu=>k2 hu p1 p33)
   let p35:=fun hu=>k76 p34 hu
   let p36:=fun hu=>k101 p11 hu
   let p37:=fun hu=>k163 hu a3
   let p38:=nn (fun hu=>k15 hu p36 p37)
   let p39:=fun hu=>k164 p38 hu
   let p40:=fun hu=>k183 p32 hu
   let p41:=nn (fun hu=>k47 p39 hu p40)
   let p42:=fun hu=>k264 p41 hu
   let p43:=nn (fun hu=>k69 p35 p42 hu)
   let p44:=fun hu=>k332 p43 hu
   let p45:=nn (fun hu=>k70 hu p0 p44)
   let p46:=fun hu=>k275 hu p45
   let p47:=fun hu=>k57 a1 hu
   let p48:=fun hu=>k256 a0 hu
   let p49:=fun hu=>k192 p13 hu
   let p50:=fun hu=>k248 hu p18
   let p51:=nn (fun hu=>k42 p49 hu p50)
   let p52:=fun hu=>k244 p51 hu
   let p53:=fun hu=>k224 a2 hu
   let p54:=nn (fun hu=>k59 hu p52 p53)
   let p55:=fun hu=>k238 hu p54
   let p56:=nn (fun hu=>k331 a2 p37 p47 p48 hu p55 p43)
   let p57:=fun hu=>k159 p56 hu
   let p58:=fun hu=>k262 a0 hu
   k64 p46 p57 p58
  have k360:c 43 = 0 → c 39 = 0 → c 25 = 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu a1 a2 a3
   let p1:=fun hu=>k288 hu
   let p2:=fun hu=>k229 hu a3
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k198 hu p3
   let p5:=fun hu=>k191 hu a3
   let p6:=nn (fun hu=>k343 a0 p0 hu p4 p5)
   let p7:=fun hu=>k104 p6 hu
   let p8:=fun hu=>k358 hu a2 a3
   let p9:=fun hu=>k227 a2 hu
   let p10:=nn (fun hu=>k65 p8 hu p9)
   let p11:=fun hu=>k275 a0 hu
   let p12:=fun hu=>k292 hu
   let p13:=nn (fun hu=>k70 p11 p12 hu)
   let p14:=fun hu=>k218 hu p13
   let p15:=nn (fun hu=>k306 p10 hu p14)
   let p16:=fun hu=>k232 hu p15
   let p17:=fun hu=>k221 a2 hu
   let p18:=nn (fun hu=>k36 p16 hu p17)
   let p19:=fun hu=>k236 p18 hu
   let p20:=fun hu=>k332 hu p13
   let p21:=nn (fun hu=>k69 hu p19 p20)
   let p22:=fun hu=>k76 hu p21
   let p23:=fun hu=>k279 hu
   let p24:=nn (fun hu=>k2 p22 p23 hu)
   let p25:=fun hu=>k75 p24 hu
   let p26:=nn (fun hu=>k18 hu p7 p25)
   let p27:=fun hu=>k177 hu p26
   let p28:=fun hu=>k281 hu
   let p29:=nn (fun hu=>k17 p27 p28 hu)
   let p30:=fun hu=>k291 hu
   let p31:=fun hu=>k137 hu a1
   let p32:=fun hu=>k107 p6 hu
   let p33:=nn (fun hu=>k20 hu p32 p5)
   let p34:=fun hu=>k140 hu p33
   let p35:=fun hu=>k269 a1 hu
   let p36:=fun hu=>k98 hu a0
   let p37:=fun hu=>k280 hu
   let p38:=nn (fun hu=>k4 p36 p37 hu)
   let p39:=fun hu=>k97 p38 hu
   let p40:=fun hu=>k296 hu p39 p4
   let p41:=nn (fun hu=>k62 p35 p40 hu)
   let p42:=fun hu=>k148 hu p41
   let p43:=nn (fun hu=>k12 p34 hu p42)
   let p44:=fun hu=>k131 hu p43
   let p45:=nn (fun hu=>k11 p31 p44 hu)
   let p46:=fun hu=>k136 p45 hu
   let p47:=nn (fun hu=>k43 hu p30 p46)
   let p48:=fun hu=>k249 p47 hu
   let p49:=fun hu=>k110 p6 hu
   let p50:=nn (fun hu=>k48 p48 p49 hu)
   k180 p29 p50
  have k361:c 39 = 0 → c 34 ≠ 0 → c 25 = 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k206 hu a2
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k112 hu p2
   let p4:=fun hu=>k163 hu a3
   let p5:=fun hu=>k290 hu
   let p6:=fun hu=>k292 hu
   let p7:=fun hu=>k360 hu a0 a2 a3
   let p8:=fun hu=>k359 hu a0 a2 a3
   let p9:=nn (fun hu=>k44 a1 hu p8)
   let p10:=fun hu=>k261 p9 hu
   let p11:=nn (fun hu=>k64 p7 p10 hu)
   let p12:=fun hu=>k276 p11 hu
   let p13:=nn (fun hu=>k70 hu p6 p12)
   let p14:=fun hu=>k217 hu p13
   let p15:=fun hu=>k358 hu a2 a3
   let p16:=fun hu=>k227 a2 hu
   let p17:=nn (fun hu=>k65 p15 hu p16)
   let p18:=fun hu=>k215 hu p17
   let p19:=nn (fun hu=>k28 p14 p18 hu)
   let p20:=fun hu=>k213 p19 hu
   let p21:=nn (fun hu=>k34 hu p5 p20)
   let p22:=fun hu=>k230 p21 hu
   let p23:=nn (fun hu=>k355 hu p4 p22 a2)
   let p24:=fun hu=>k265 hu p23
   let p25:=fun hu=>k344 hu p3 p24
   let p26:=nn (fun hu=>k15 hu p25 p4)
   let p27:=fun hu=>k100 hu p26
   let p28:=fun hu=>k191 hu a3
   let p29:=nn (fun hu=>k330 p27 hu p3 p23)
   let p30:=fun hu=>k49 hu p29
   let p31:=fun hu=>k269 a0 hu
   let p32:=nn (fun hu=>k357 p11 hu a1)
   let p33:=fun hu=>k268 p32 hu
   let p34:=nn (fun hu=>k62 p31 hu p33)
   let p35:=fun hu=>k147 hu p34
   let p36:=fun hu=>k310 hu p28 p30 p35
   let p37:=fun hu=>k279 hu
   let p38:=fun hu=>k77 hu p23
   let p39:=nn (fun hu=>k2 hu p37 p38)
   let p40:=fun hu=>k74 p39 hu
   let p41:=fun hu=>k317 hu p25 p27 p24
   let p42:=nn (fun hu=>k18 p40 p41 hu)
   let p43:=fun hu=>k105 hu p42
   k5 p27 p36 p43
  have k362:c 34 ≠ 2 → c 34 ≠ 0 → c 25 = 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k206 hu a2
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k112 hu p2
   let p4:=fun hu=>k163 hu a3
   let p5:=fun hu=>k290 hu
   let p6:=fun hu=>k292 hu
   let p7:=fun hu=>k361 hu a1 a2 a3
   let p8:=fun hu=>k288 hu
   let p9:=fun hu=>k229 hu a3
   let p10:=nn (fun hu=>k32 hu p8 p9)
   let p11:=fun hu=>k198 hu p10
   let p12:=fun hu=>k337 hu p7 a0 p11
   let p13:=nn (fun hu=>k44 a1 hu a0)
   let p14:=fun hu=>k261 p13 hu
   let p15:=nn (fun hu=>k64 p12 p14 hu)
   let p16:=fun hu=>k276 p15 hu
   let p17:=nn (fun hu=>k70 hu p6 p16)
   let p18:=fun hu=>k217 hu p17
   let p19:=fun hu=>k358 hu a2 a3
   let p20:=fun hu=>k227 a2 hu
   let p21:=nn (fun hu=>k65 p19 hu p20)
   let p22:=fun hu=>k215 hu p21
   let p23:=nn (fun hu=>k28 p18 p22 hu)
   let p24:=fun hu=>k213 p23 hu
   let p25:=nn (fun hu=>k34 hu p5 p24)
   let p26:=fun hu=>k230 p25 hu
   let p27:=nn (fun hu=>k355 hu p4 p26 a2)
   let p28:=fun hu=>k265 hu p27
   let p29:=fun hu=>k344 hu p3 p28
   let p30:=nn (fun hu=>k15 hu p29 p4)
   let p31:=fun hu=>k100 hu p30
   let p32:=fun hu=>k279 hu
   let p33:=fun hu=>k77 hu p27
   let p34:=nn (fun hu=>k2 hu p32 p33)
   let p35:=fun hu=>k74 p34 hu
   let p36:=fun hu=>k317 hu p29 p31 p28
   let p37:=nn (fun hu=>k18 p35 p36 hu)
   let p38:=fun hu=>k105 hu p37
   let p39:=nn (fun hu=>k5 p31 hu p38)
   let p40:=fun hu=>k191 hu a3
   let p41:=nn (fun hu=>k330 p31 hu p3 p27)
   let p42:=fun hu=>k49 hu p41
   let p43:=fun hu=>k145 hu p41
   let p44:=fun hu=>k352 hu p42 p43
   let p45:=fun hu=>k258 p13 hu
   let p46:=nn (fun hu=>k55 p7 p45 hu)
   let p47:=fun hu=>k139 hu p46
   let p48:=nn (fun hu=>k11 p44 hu p47)
   let p49:=fun hu=>k131 p48 hu
   k310 p39 p40 p42 p49
  have k363:c 7 = 0 → c 12 ≠ 0 → c 38 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k124 a0 hu
   let p1:=nn (fun hu=>k52 p0 hu a2)
   let p2:=fun hu=>k175 hu p1
   let p3:=fun hu=>k120 a0 hu
   let p4:=fun hu=>k287 hu
   let p5:=nn (fun hu=>k27 p3 p4 hu)
   let p6:=fun hu=>k170 hu p5
   k16 a1 p2 p6
  have k364:c 46 = 2 → c 34 ≠ 0 → c 25 = 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 hu
   let p1:=fun hu=>k289 hu
   let p2:=fun hu=>k358 hu a2 a3
   let p3:=fun hu=>k227 a2 hu
   let p4:=nn (fun hu=>k65 p2 hu p3)
   let p5:=fun hu=>k242 hu p4
   let p6:=nn (fun hu=>k362 hu a1 a2 a3)
   let p7:=fun hu=>k256 p6 hu
   let p8:=fun hu=>k218 hu a0
   let p9:=fun hu=>k334 hu p2 p5 p7 p8
   let p10:=fun hu=>k363 hu p9 p7
   let p11:=fun hu=>k361 hu a1 a2 a3
   let p12:=fun hu=>k259 p6 hu
   let p13:=nn (fun hu=>k55 p11 hu p12)
   let p14:=fun hu=>k128 hu p13
   let p15:=nn (fun hu=>k9 p10 p14 hu)
   let p16:=fun hu=>k123 p15 hu
   let p17:=nn (fun hu=>k33 hu p1 p16)
   let p18:=fun hu=>k133 hu p17
   let p19:=fun hu=>k138 hu p13
   let p20:=nn (fun hu=>k11 p18 p19 hu)
   let p21:=fun hu=>k136 p20 hu
   let p22:=nn (fun hu=>k43 hu p0 p21)
   let p23:=fun hu=>k249 p22 hu
   let p24:=fun hu=>k288 hu
   let p25:=fun hu=>k229 hu a3
   let p26:=nn (fun hu=>k32 hu p24 p25)
   let p27:=fun hu=>k198 hu p26
   let p28:=fun hu=>k191 hu a3
   let p29:=nn (fun hu=>k335 p10 p6 hu p27 p28)
   let p30:=fun hu=>k110 p29 hu
   let p31:=fun hu=>k104 p29 hu
   let p32:=fun hu=>k332 hu a0
   let p33:=fun hu=>k163 hu a3
   let p34:=nn (fun hu=>k355 p32 p33 hu a2)
   let p35:=fun hu=>k232 hu p34
   let p36:=fun hu=>k221 a2 hu
   let p37:=nn (fun hu=>k36 p35 hu p36)
   let p38:=fun hu=>k236 p37 hu
   let p39:=nn (fun hu=>k69 hu p38 p32)
   let p40:=fun hu=>k76 hu p39
   let p41:=fun hu=>k279 hu
   let p42:=nn (fun hu=>k2 p40 p41 hu)
   let p43:=fun hu=>k75 p42 hu
   let p44:=nn (fun hu=>k18 hu p31 p43)
   let p45:=fun hu=>k177 hu p44
   let p46:=fun hu=>k281 hu
   let p47:=nn (fun hu=>k17 p45 p46 hu)
   let p48:=fun hu=>k180 p47 hu
   k48 p23 p30 p48
  have k365:c 34 ≠ 0 → c 25 = 2 → c 29 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k163 hu a2
   let p1:=nn (fun hu=>k362 hu a0 a1 a2)
   let p2:=fun hu=>k259 p1 hu
   let p3:=fun hu=>k256 p1 hu
   let p4:=fun hu=>k292 hu
   let p5:=fun hu=>k364 hu a0 a1 a2
   let p6:=nn (fun hu=>k70 hu p4 p5)
   let p7:=fun hu=>k275 hu p6
   let p8:=fun hu=>k262 p1 hu
   let p9:=nn (fun hu=>k64 p7 hu p8)
   let p10:=fun hu=>k159 hu p9
   let p11:=fun hu=>k217 hu p6
   let p12:=fun hu=>k358 hu a1 a2
   let p13:=fun hu=>k227 a1 hu
   let p14:=nn (fun hu=>k65 p12 hu p13)
   let p15:=fun hu=>k215 hu p14
   let p16:=nn (fun hu=>k28 p11 p15 hu)
   let p17:=fun hu=>k151 hu p16
   let p18:=nn (fun hu=>k14 hu p10 p17)
   let p19:=fun hu=>k152 p18 hu
   let p20:=fun hu=>k331 a1 p0 p2 p3 p10 p19 hu
   let p21:=fun hu=>k290 hu
   let p22:=fun hu=>k213 p16 hu
   let p23:=nn (fun hu=>k34 hu p21 p22)
   let p24:=fun hu=>k230 p23 hu
   k355 p20 p0 p24 a1
  have k366:c 24 = 2 → c 25 = 2 → c 29 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k365 hu a1 a2)
   let p1:=fun hu=>k257 p0 hu
   let p2:=fun hu=>k278 hu
   let p3:=fun hu=>k206 hu a1
   let p4:=nn (fun hu=>k24 p2 hu p3)
   let p5:=fun hu=>k112 hu p4
   let p6:=fun hu=>k163 hu a2
   let p7:=fun hu=>k290 hu
   let p8:=fun hu=>k213 a0 hu
   let p9:=nn (fun hu=>k34 hu p7 p8)
   let p10:=fun hu=>k230 p9 hu
   let p11:=nn (fun hu=>k355 hu p6 p10 a1)
   let p12:=fun hu=>k265 hu p11
   let p13:=fun hu=>k344 hu p5 p12
   let p14:=nn (fun hu=>k15 hu p13 p6)
   let p15:=fun hu=>k100 hu p14
   let p16:=nn (fun hu=>k330 p15 hu p5 p11)
   let p17:=fun hu=>k49 hu p16
   let p18:=fun hu=>k145 hu p16
   let p19:=fun hu=>k352 hu p17 p18
   let p20:=fun hu=>k279 hu
   let p21:=fun hu=>k77 hu p11
   let p22:=nn (fun hu=>k2 hu p20 p21)
   let p23:=fun hu=>k74 p22 hu
   let p24:=fun hu=>k317 hu p13 p15 p12
   let p25:=nn (fun hu=>k18 p23 p24 hu)
   let p26:=fun hu=>k105 hu p25
   let p27:=nn (fun hu=>k5 p15 hu p26)
   let p28:=fun hu=>k191 hu a2
   let p29:=nn (fun hu=>k310 p27 p28 p17 hu)
   let p30:=fun hu=>k131 hu p29
   let p31:=nn (fun hu=>k11 p19 p30 hu)
   let p32:=fun hu=>k139 p31 hu
   let p33:=nn (fun hu=>k55 p1 hu p32)
   let p34:=fun hu=>k260 p0 hu
   let p35:=fun hu=>k224 a1 hu
   let p36:=nn (fun hu=>k356 p33 p19 p34 hu p35)
   let p37:=fun hu=>k152 hu p36
   let p38:=fun hu=>k151 hu a0
   let p39:=nn (fun hu=>k14 p37 hu p38)
   let p40:=fun hu=>k254 p0 hu
   let p41:=nn (fun hu=>k309 p33 p19 hu)
   let p42:=fun hu=>k126 p41 hu
   let p43:=nn (fun hu=>k52 p40 hu p42)
   k156 p39 p43
  have k367:c 25 = 2 → c 29 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k289 hu
   let p1:=nn (fun hu=>k365 hu a0 a1)
   let p2:=fun hu=>k260 p1 hu
   let p3:=fun hu=>k358 hu a0 a1
   let p4:=fun hu=>k227 a0 hu
   let p5:=nn (fun hu=>k65 p3 hu p4)
   let p6:=fun hu=>k215 hu p5
   let p7:=fun hu=>k366 hu a0 a1
   let p8:=nn (fun hu=>k28 hu p6 p7)
   let p9:=fun hu=>k217 p8 hu
   let p10:=fun hu=>k292 hu
   let p11:=nn (fun hu=>k70 p9 p10 hu)
   let p12:=fun hu=>k276 hu p11
   let p13:=nn (fun hu=>k64 p2 hu p12)
   let p14:=fun hu=>k159 hu p13
   let p15:=fun hu=>k242 hu p5
   let p16:=fun hu=>k340 hu p3 p14 p7
   let p17:=nn (fun hu=>k38 hu p15 p16)
   let p18:=fun hu=>k171 hu p17
   let p19:=fun hu=>k293 hu p14 p18 p16
   let p20:=fun hu=>k254 p1 hu
   let p21:=fun hu=>k149 hu p8
   let p22:=nn (fun hu=>k14 p21 p14 hu)
   let p23:=fun hu=>k157 p22 hu
   let p24:=nn (fun hu=>k52 p20 hu p23)
   let p25:=fun hu=>k125 hu p24
   let p26:=nn (fun hu=>k9 p19 p25 hu)
   let p27:=fun hu=>k123 p26 hu
   let p28:=nn (fun hu=>k33 hu p0 p27)
   let p29:=fun hu=>k133 hu p28
   let p30:=fun hu=>k257 p1 hu
   let p31:=fun hu=>k129 p26 hu
   let p32:=nn (fun hu=>k55 p30 hu p31)
   let p33:=fun hu=>k138 hu p32
   let p34:=nn (fun hu=>k11 p29 p33 hu)
   let p35:=fun hu=>k191 hu a1
   let p36:=fun hu=>k288 hu
   let p37:=fun hu=>k229 hu a1
   let p38:=nn (fun hu=>k32 hu p36 p37)
   let p39:=fun hu=>k198 hu p38
   let p40:=nn (fun hu=>k347 p3 p35 p39 hu p1 p13 p7)
   let p41:=fun hu=>k110 p40 hu
   let p42:=fun hu=>k104 p40 hu
   let p43:=nn (fun hu=>k306 p5 hu p7)
   let p44:=fun hu=>k232 hu p43
   let p45:=fun hu=>k221 a0 hu
   let p46:=nn (fun hu=>k36 p44 hu p45)
   let p47:=fun hu=>k236 p46 hu
   let p48:=fun hu=>k208 hu p43
   let p49:=fun hu=>k286 hu
   let p50:=nn (fun hu=>k26 p48 p49 hu)
   let p51:=fun hu=>k211 p50 hu
   let p52:=nn (fun hu=>k69 hu p47 p51)
   let p53:=fun hu=>k76 hu p52
   let p54:=fun hu=>k279 hu
   let p55:=nn (fun hu=>k2 p53 p54 hu)
   let p56:=fun hu=>k75 p55 hu
   let p57:=nn (fun hu=>k18 hu p42 p56)
   let p58:=fun hu=>k177 hu p57
   let p59:=fun hu=>k281 hu
   let p60:=nn (fun hu=>k17 p58 p59 hu)
   let p61:=fun hu=>k180 p60 hu
   let p62:=nn (fun hu=>k48 hu p41 p61)
   let p63:=fun hu=>k249 hu p62
   let p64:=fun hu=>k291 hu
   let p65:=nn (fun hu=>k43 p63 p64 hu)
   k136 p34 p65
  have k368:c 8 = 1 → c 9 ≠ 0 → c 34 ≠ 1 → c 39 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k138 a0 hu
   let p1:=nn (fun hu=>k55 hu p0 a3)
   let p2:=fun hu=>k269 p1 hu
   let p3:=fun hu=>k131 a0 hu
   let p4:=nn (fun hu=>k12 a1 p3 hu)
   let p5:=fun hu=>k148 p4 hu
   let p6:=nn (fun hu=>k62 p2 hu p5)
   let p7:=fun hu=>k257 hu p1
   let p8:=nn (fun hu=>k44 p7 a2 hu)
   let p9:=fun hu=>k253 p8 hu
   k296 p6 p9 a4
  have k369:c 8 = 0 → c 7 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k137 a0 hu
   let p1:=nn (fun hu=>k55 p0 hu a2)
   let p2:=fun hu=>k128 hu p1
   let p3:=fun hu=>k133 a0 hu
   let p4:=fun hu=>k289 hu
   let p5:=nn (fun hu=>k33 p3 p4 hu)
   let p6:=fun hu=>k123 hu p5
   k9 a1 p2 p6
  have k370:c 5 = 1 → c 8 ≠ 0 → c 34 ≠ 1 → c 39 ≠ 2 → c 45 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k281 hu
   let p2:=fun hu=>k291 hu
   let p3:=fun hu=>k107 a0 hu
   let p4:=fun hu=>k191 hu a5
   let p5:=nn (fun hu=>k20 hu p3 p4)
   let p6:=fun hu=>k140 hu p5
   let p7:=fun hu=>k186 p5 hu
   let p8:=fun hu=>k368 hu p6 a2 a3 p7
   let p9:=nn (fun hu=>k11 a1 p8 hu)
   let p10:=fun hu=>k136 p9 hu
   let p11:=nn (fun hu=>k43 hu p2 p10)
   let p12:=fun hu=>k249 p11 hu
   let p13:=fun hu=>k110 a0 hu
   let p14:=nn (fun hu=>k48 p12 p13 hu)
   let p15:=fun hu=>k180 hu p14
   let p16:=nn (fun hu=>k17 hu p1 p15)
   let p17:=fun hu=>k177 p16 hu
   let p18:=fun hu=>k104 a0 hu
   let p19:=nn (fun hu=>k18 p17 p18 hu)
   let p20:=fun hu=>k75 hu p19
   let p21:=nn (fun hu=>k2 hu p0 p20)
   let p22:=fun hu=>k76 p21 hu
   let p23:=fun hu=>k101 a0 hu
   let p24:=fun hu=>k163 hu a5
   let p25:=nn (fun hu=>k15 hu p23 p24)
   let p26:=fun hu=>k164 p25 hu
   let p27:=fun hu=>k183 p19 hu
   let p28:=nn (fun hu=>k47 p26 hu p27)
   let p29:=fun hu=>k264 p28 hu
   k69 p22 p29 a4
  have k371:c 31 = 0 → c 10 ≠ 1 → c 43 ≠ 0 → c 39 ≠ 2 → c 44 ≠ 0 → c 45 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k171 hu a0
   let p1:=fun hu=>k40 a0 hu
   let p2:=fun hu=>k191 hu a8
   let p3:=fun hu=>k288 hu
   let p4:=fun hu=>k229 hu a8
   let p5:=nn (fun hu=>k32 hu p3 p4)
   let p6:=fun hu=>k198 hu p5
   let p7:=fun hu=>k293 hu a1 p0 p1
   let p8:=fun hu=>k369 hu p7 a3
   let p9:=fun hu=>k152 hu a0
   let p10:=nn (fun hu=>k14 p9 a1 hu)
   let p11:=fun hu=>k160 p10 hu
   let p12:=nn (fun hu=>k64 a2 hu p11)
   let p13:=fun hu=>k261 hu p12
   let p14:=fun hu=>k370 hu p8 p13 a3 a5 a8
   let p15:=fun hu=>k346 p0 p1 p2 p6 p14 hu p12
   let p16:=fun hu=>k335 p7 hu p14 p6 p2
   k44 p15 p13 p16
  have k372:c 43 = 1 → c 7 ≠ 0 → c 8 ≠ 0 → c 39 ≠ 2 → c 44 ≠ 0 → c 45 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k191 hu a7
   let p1:=fun hu=>k288 hu
   let p2:=fun hu=>k229 hu a7
   let p3:=nn (fun hu=>k32 hu p1 p2)
   let p4:=fun hu=>k198 hu p3
   let p5:=fun hu=>k261 hu a0
   let p6:=fun hu=>k370 hu a2 p5 a3 a5 a7
   let p7:=fun hu=>k347 a4 p0 p4 p6 hu a0 a6
   let p8:=fun hu=>k335 a1 hu p6 p4 p0
   k44 p7 p5 p8
  have k373:c 7 ≠ 0 → c 8 ≠ 0 → c 10 ≠ 1 → c 43 ≠ 0 → c 39 ≠ 2 → c 44 ≠ 0 → c 45 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k191 hu a9
   let p1:=fun hu=>k372 hu a0 a1 a4 a5 a6 a8 a9
   let p2:=nn (fun hu=>k64 a3 p1 hu)
   let p3:=fun hu=>k160 hu p2
   let p4:=nn (fun hu=>k14 hu a2 p3)
   let p5:=fun hu=>k155 p4 hu
   let p6:=nn (fun hu=>k52 p5 hu a7)
   let p7:=fun hu=>k255 hu p6
   let p8:=fun hu=>k370 hu a1 p7 a4 a6 a9
   let p9:=fun hu=>k125 hu p6
   let p10:=nn (fun hu=>k9 a0 p9 hu)
   let p11:=fun hu=>k371 hu a2 a3 a4 a5 a6 a7 a8 a9
   let p12:=nn (fun hu=>k353 p10 hu a2 p11)
   let p13:=fun hu=>k245 hu p12
   let p14:=fun hu=>k297 hu a4 a0 p0 p8 p13
   let p15:=fun hu=>k262 hu p2
   let p16:=nn (fun hu=>k44 hu p7 p15)
   let p17:=fun hu=>k257 p16 hu
   let p18:=nn (fun hu=>k55 p17 hu a4)
   let p19:=fun hu=>k270 p18 hu
   let p20:=fun hu=>k288 hu
   let p21:=fun hu=>k229 hu a9
   let p22:=nn (fun hu=>k32 hu p20 p21)
   let p23:=fun hu=>k198 hu p22
   let p24:=fun hu=>k295 hu a1 p23 p0 p8
   k62 p14 p19 p24
  have k374:c 8 ≠ 0 → c 10 ≠ 1 → c 29 = 2 → c 43 ≠ 0 → c 39 ≠ 2 → c 44 ≠ 0 → c 45 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k373 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p1:=fun hu=>k127 p0 hu
   let p2:=fun hu=>k10 p0 hu
   let p3:=fun hu=>k309 hu a0 p2
   k55 p1 p3 a4
  have k375:c 10 ≠ 1 → c 43 ≠ 0 → c 39 ≠ 2 → c 44 ≠ 0 → c 45 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k278 hu
   let p1:=nn (fun hu=>k374 hu a0 a7 a1 a2 a3 a4 a5 a6)
   let p2:=nn (fun hu=>k369 p1 hu a2)
   let p3:=fun hu=>k340 hu a3 a0 a6
   let p4:=nn (fun hu=>k293 p2 a0 hu p3)
   let p5:=fun hu=>k339 p4 a0 hu a6
   let p6:=nn (fun hu=>k24 p0 hu p5)
   let p7:=fun hu=>k205 p6 hu
   let p8:=fun hu=>k367 hu a7
   let p9:=nn (fun hu=>k30 hu p7 p8)
   let p10:=fun hu=>k222 p9 hu
   let p11:=fun hu=>k371 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p12:=nn (fun hu=>k38 p11 hu p3)
   let p13:=fun hu=>k239 p12 hu
   let p14:=fun hu=>k167 p4 hu
   let p15:=fun hu=>k282 hu
   let p16:=nn (fun hu=>k19 p14 p15 hu)
   let p17:=fun hu=>k185 p16 hu
   k59 p10 p13 p17
  have k376:c 43 ≠ 0 → c 39 ≠ 2 → c 29 = 2 → c 44 ≠ 0 → c 45 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k375 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k150 p0 hu
   let p2:=nn (fun hu=>k28 hu p1 a6)
   let p3:=fun hu=>k217 p2 hu
   let p4:=fun hu=>k292 hu
   let p5:=fun hu=>k159 p0 hu
   let p6:=nn (fun hu=>k64 a0 p5 hu)
   let p7:=fun hu=>k276 p6 hu
   k70 p3 p4 p7
  have k377:c 39 ≠ 0 → c 40 ≠ 0 → c 8 ≠ 0 → c 43 = 0 → c 39 ≠ 2 → c 45 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k55 a0 hu a4)
   let p1:=nn (fun hu=>k309 p0 a2 hu)
   let p2:=fun hu=>k10 hu p1
   let p3:=fun hu=>k260 hu a3
   let p4:=fun hu=>k258 hu p0
   let p5:=nn (fun hu=>k44 p3 p4 hu)
   let p6:=fun hu=>k370 hu a2 p4 a4 a5 a7
   let p7:=fun hu=>k288 hu
   let p8:=fun hu=>k229 hu a7
   let p9:=nn (fun hu=>k32 hu p7 p8)
   let p10:=fun hu=>k198 hu p9
   let p11:=fun hu=>k191 hu a7
   k335 p2 p5 p6 p10 p11
  have k378:c 31 = 2 → c 8 ≠ 0 → c 43 = 0 → c 39 ≠ 2 → c 44 ≠ 0 → c 45 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k65 a4 hu p0)
   let p2:=fun hu=>k226 hu p1
   let p3:=fun hu=>k367 hu a7
   let p4:=nn (fun hu=>k30 hu p2 p3)
   let p5:=fun hu=>k222 p4 hu
   let p6:=fun hu=>k240 a0 hu
   let p7:=nn (fun hu=>k59 p5 hu p6)
   let p8:=fun hu=>k244 hu p7
   let p9:=nn (fun hu=>k377 hu p5 a1 a2 a3 a5 a6 a7)
   let p10:=fun hu=>k269 p9 hu
   let p11:=fun hu=>k98 hu a2
   let p12:=fun hu=>k280 hu
   let p13:=nn (fun hu=>k4 p11 p12 hu)
   let p14:=fun hu=>k97 p13 hu
   let p15:=fun hu=>k288 hu
   let p16:=fun hu=>k229 hu a7
   let p17:=nn (fun hu=>k32 hu p15 p16)
   let p18:=fun hu=>k198 hu p17
   let p19:=fun hu=>k296 hu p14 p18
   let p20:=nn (fun hu=>k62 p10 p19 hu)
   let p21:=fun hu=>k248 hu p20
   let p22:=nn (fun hu=>k42 hu p8 p21)
   let p23:=fun hu=>k192 hu p22
   let p24:=fun hu=>k191 hu a7
   let p25:=nn (fun hu=>k295 p20 a1 p18 p24 hu)
   let p26:=fun hu=>k107 p25 hu
   k20 p23 p26 p24
  have k379:c 31 ≠ 1 → c 39 ≠ 2 → c 44 ≠ 0 → c 45 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k281 hu
   let p2:=fun hu=>k291 hu
   let p3:=fun hu=>k334 hu a2 a0 a4 a5
   let p4:=fun hu=>k363 hu p3 a4
   let p5:=fun hu=>k369 hu p4 a1
   let p6:=nn (fun hu=>k376 hu a1 a6 a2 a3 a4 a5)
   let p7:=fun hu=>k378 hu p5 p6 a1 a2 a3 a5 a6
   let p8:=nn (fun hu=>k38 hu a0 p7)
   let p9:=fun hu=>k238 p8 hu
   let p10:=nn (fun hu=>k377 hu p9 p5 p6 a1 a3 a5 a6)
   let p11:=fun hu=>k269 p10 hu
   let p12:=fun hu=>k98 hu p6
   let p13:=fun hu=>k280 hu
   let p14:=nn (fun hu=>k4 p12 p13 hu)
   let p15:=fun hu=>k97 p14 hu
   let p16:=fun hu=>k288 hu
   let p17:=fun hu=>k229 hu a6
   let p18:=nn (fun hu=>k32 hu p16 p17)
   let p19:=fun hu=>k198 hu p18
   let p20:=fun hu=>k296 hu p15 p19
   let p21:=nn (fun hu=>k62 p11 p20 hu)
   let p22:=fun hu=>k191 hu a6
   let p23:=nn (fun hu=>k295 p21 p5 p19 p22 hu)
   let p24:=fun hu=>k107 p23 hu
   let p25:=nn (fun hu=>k20 hu p24 p22)
   let p26:=fun hu=>k140 hu p25
   let p27:=fun hu=>k148 hu p21
   let p28:=nn (fun hu=>k12 p26 hu p27)
   let p29:=fun hu=>k131 hu p28
   let p30:=nn (fun hu=>k11 p5 p29 hu)
   let p31:=fun hu=>k136 p30 hu
   let p32:=nn (fun hu=>k43 hu p2 p31)
   let p33:=fun hu=>k249 p32 hu
   let p34:=fun hu=>k110 p23 hu
   let p35:=nn (fun hu=>k48 p33 p34 hu)
   let p36:=fun hu=>k180 hu p35
   let p37:=nn (fun hu=>k17 hu p1 p36)
   let p38:=fun hu=>k177 p37 hu
   let p39:=fun hu=>k104 p23 hu
   let p40:=nn (fun hu=>k18 p38 p39 hu)
   let p41:=fun hu=>k75 hu p40
   let p42:=nn (fun hu=>k2 hu p0 p41)
   let p43:=fun hu=>k76 p42 hu
   let p44:=fun hu=>k101 p23 hu
   let p45:=fun hu=>k163 hu a6
   let p46:=nn (fun hu=>k15 hu p44 p45)
   let p47:=fun hu=>k164 p46 hu
   let p48:=fun hu=>k183 p40 hu
   let p49:=nn (fun hu=>k47 p47 hu p48)
   let p50:=fun hu=>k264 p49 hu
   k69 p43 p50 a3
  have k380:c 42 = 2 → c 8 ≠ 0 → c 45 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k281 hu
   let p2:=fun hu=>k291 hu
   let p3:=fun hu=>k288 hu
   let p4:=fun hu=>k229 hu a3
   let p5:=nn (fun hu=>k32 hu p3 p4)
   let p6:=fun hu=>k198 hu p5
   let p7:=fun hu=>k191 hu a3
   let p8:=nn (fun hu=>k295 a0 a1 p6 p7 hu)
   let p9:=fun hu=>k107 p8 hu
   let p10:=nn (fun hu=>k20 hu p9 p7)
   let p11:=fun hu=>k140 hu p10
   let p12:=fun hu=>k148 hu a0
   let p13:=nn (fun hu=>k12 p11 hu p12)
   let p14:=fun hu=>k131 hu p13
   let p15:=nn (fun hu=>k11 a1 p14 hu)
   let p16:=fun hu=>k136 p15 hu
   let p17:=nn (fun hu=>k43 hu p2 p16)
   let p18:=fun hu=>k249 p17 hu
   let p19:=fun hu=>k110 p8 hu
   let p20:=nn (fun hu=>k48 p18 p19 hu)
   let p21:=fun hu=>k180 hu p20
   let p22:=nn (fun hu=>k17 hu p1 p21)
   let p23:=fun hu=>k177 p22 hu
   let p24:=fun hu=>k104 p8 hu
   let p25:=nn (fun hu=>k18 p23 p24 hu)
   let p26:=fun hu=>k75 hu p25
   let p27:=nn (fun hu=>k2 hu p0 p26)
   let p28:=fun hu=>k76 p27 hu
   let p29:=fun hu=>k101 p8 hu
   let p30:=fun hu=>k163 hu a3
   let p31:=nn (fun hu=>k15 hu p29 p30)
   let p32:=fun hu=>k164 p31 hu
   let p33:=fun hu=>k183 p25 hu
   let p34:=nn (fun hu=>k47 p32 hu p33)
   let p35:=fun hu=>k264 p34 hu
   k69 p28 p35 a2
  have k381:c 8 ≠ 0 → c 10 ≠ 1 → c 31 ≠ 0 → c 43 = 0 → c 39 ≠ 2 → c 45 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k98 hu a3
   let p1:=fun hu=>k280 hu
   let p2:=nn (fun hu=>k4 p0 p1 hu)
   let p3:=fun hu=>k97 p2 hu
   let p4:=fun hu=>k288 hu
   let p5:=fun hu=>k229 hu a7
   let p6:=nn (fun hu=>k32 hu p4 p5)
   let p7:=fun hu=>k198 hu p6
   let p8:=fun hu=>k296 hu p3 p7
   let p9:=fun hu=>k380 hu a0 a5 a7
   let p10:=nn (fun hu=>k62 hu p8 p9)
   let p11:=fun hu=>k269 hu p10
   let p12:=nn (fun hu=>k55 p11 hu a4)
   let p13:=nn (fun hu=>k309 p12 a0 hu)
   let p14:=nn (fun hu=>k377 p11 hu a0 a3 a4 a5 a6 a7)
   let p15:=fun hu=>k60 p14 hu
   k353 p13 p15 a1 a2
  have k382:c 44 ≠ 0 → c 39 ≠ 2 → c 45 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k278 hu
   let p1:=nn (fun hu=>k379 hu a1 a0 a2 a3 a4 a5)
   let p2:=fun hu=>k153 hu p1
   let p3:=fun hu=>k39 hu p1
   let p4:=nn (fun hu=>k376 hu a1 a5 a0 a2 a3 a4)
   let p5:=nn (fun hu=>k381 hu p2 p3 p4 a1 a2 a4 a5)
   let p6:=nn (fun hu=>k369 p5 hu a1)
   let p7:=fun hu=>k41 p1 hu
   let p8:=nn (fun hu=>k293 p6 p2 hu p7)
   let p9:=fun hu=>k339 p8 p2 hu a4
   let p10:=nn (fun hu=>k24 p0 hu p9)
   let p11:=fun hu=>k205 p10 hu
   let p12:=fun hu=>k367 hu a5
   let p13:=nn (fun hu=>k30 hu p11 p12)
   let p14:=fun hu=>k222 p13 hu
   let p15:=fun hu=>k239 p1 hu
   let p16:=fun hu=>k167 p8 hu
   let p17:=fun hu=>k282 hu
   let p18:=nn (fun hu=>k19 p16 p17 hu)
   let p19:=fun hu=>k185 p18 hu
   k59 p14 p15 p19
  have k383:c 42 = 0 → c 32 ≠ 2 → c 7 ≠ 0 → c 39 ≠ 2 → c 45 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k191 hu a5
   let p1:=nn (fun hu=>k297 a0 a3 a2 p0 hu a1)
   let p2:=fun hu=>k369 hu a2 a3
   let p3:=nn (fun hu=>k370 p1 p2 hu a3 a4 a5)
   let p4:=fun hu=>k269 hu a0
   let p5:=nn (fun hu=>k55 p4 hu a3)
   k258 p3 p5
  have k384:c 39 ≠ 2 → c 45 ≠ 2 → c 38 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k382 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k214 hu p0
   let p2:=nn (fun hu=>k28 p1 hu a3)
   let p3:=fun hu=>k150 hu p2
   let p4:=fun hu=>k278 hu
   let p5:=fun hu=>k225 hu p0
   let p6:=fun hu=>k367 hu a4
   let p7:=nn (fun hu=>k30 p5 hu p6)
   let p8:=fun hu=>k205 hu p7
   let p9:=nn (fun hu=>k24 p4 p8 hu)
   let p10:=fun hu=>k339 hu p3 p9 a3
   let p11:=fun hu=>k241 hu p0
   let p12:=nn (fun hu=>k327 p10 hu a2 p3 p11)
   let p13:=fun hu=>k245 hu p12
   let p14:=fun hu=>k363 hu p10 a2
   let p15:=fun hu=>k383 hu p13 p14 a0 a1 a4
   let p16:=fun hu=>k369 hu p14 a0
   let p17:=fun hu=>k380 hu p16 a1 a4
   let p18:=nn (fun hu=>k62 p15 hu p17)
   let p19:=fun hu=>k270 hu p18
   let p20:=nn (fun hu=>k55 hu p19 a0)
   let p21:=fun hu=>k257 hu p20
   let p22:=fun hu=>k288 hu
   let p23:=fun hu=>k229 hu a4
   let p24:=nn (fun hu=>k32 hu p22 p23)
   let p25:=fun hu=>k198 hu p24
   let p26:=nn (fun hu=>k296 p18 hu p25)
   let p27:=fun hu=>k253 hu p26
   let p28:=nn (fun hu=>k44 p21 hu p27)
   let p29:=fun hu=>k255 p28 hu
   let p30:=nn (fun hu=>k52 hu p29 a2)
   let p31:=fun hu=>k155 hu p30
   let p32:=fun hu=>k381 p16 p3 p11 hu a0 a1 a3 a4
   let p33:=fun hu=>k261 p28 hu
   let p34:=nn (fun hu=>k64 p32 p33 hu)
   let p35:=fun hu=>k160 hu p34
   k14 p31 p3 p35
  have k385:c 38 = 0 → c 43 ≠ 0 → c 34 ≠ 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k292 hu
   let p1:=fun hu=>k254 hu a0
   let p2:=nn (fun hu=>k44 p1 hu a2)
   let p3:=fun hu=>k261 p2 hu
   let p4:=nn (fun hu=>k64 a1 p3 hu)
   let p5:=fun hu=>k276 p4 hu
   let p6:=nn (fun hu=>k70 hu p0 p5)
   let p7:=fun hu=>k217 hu p6
   let p8:=fun hu=>k155 hu a0
   let p9:=fun hu=>k160 hu p4
   let p10:=nn (fun hu=>k14 p8 hu p9)
   let p11:=fun hu=>k150 p10 hu
   k28 p7 p11 a3
  have k386:c 39 = 2 → c 38 ≠ 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k57 hu a0
   let p1:=fun hu=>k259 hu a0
   let p2:=fun hu=>k288 hu
   let p3:=fun hu=>k229 hu a3
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k198 hu p4
   let p6:=fun hu=>k337 hu p0 p1 p5
   let p7:=fun hu=>k385 hu p6 p1 a2
   let p8:=nn (fun hu=>k52 p7 hu a1)
   let p9:=fun hu=>k125 hu p8
   let p10:=fun hu=>k129 hu a0
   let p11:=nn (fun hu=>k9 hu p9 p10)
   let p12:=nn (fun hu=>k363 p11 hu a1)
   let p13:=fun hu=>k278 hu
   let p14:=fun hu=>k156 hu p8
   let p15:=fun hu=>k339 p12 p14 hu a2
   let p16:=nn (fun hu=>k24 p13 hu p15)
   let p17:=fun hu=>k205 p16 hu
   let p18:=fun hu=>k367 hu a3
   let p19:=nn (fun hu=>k30 hu p17 p18)
   let p20:=fun hu=>k225 p19 hu
   let p21:=nn (fun hu=>k334 p12 p20 hu a1 a2)
   let p22:=fun hu=>k222 p19 hu
   let p23:=fun hu=>k167 p12 hu
   let p24:=fun hu=>k282 hu
   let p25:=nn (fun hu=>k19 p23 p24 hu)
   let p26:=fun hu=>k185 p25 hu
   let p27:=nn (fun hu=>k59 p22 hu p26)
   k239 p21 p27
  have k387:c 7 = 0 → c 45 = 2 → c 11 ≠ 2 → c 10 ≠ 1 → c 24 ≠ 2 → c 39 = 1 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k10 a0 hu
   let p1:=nn (fun hu=>k309 a5 hu p0)
   let p2:=fun hu=>k135 p1 hu
   let p3:=fun hu=>k291 hu
   let p4:=nn (fun hu=>k43 p2 p3 hu)
   let p5:=fun hu=>k250 p4 hu
   let p6:=fun hu=>k278 hu
   let p7:=nn (fun hu=>k363 a0 hu a6)
   let p8:=fun hu=>k339 p7 a3 hu a4
   let p9:=nn (fun hu=>k24 p6 hu p8)
   let p10:=fun hu=>k112 hu p9
   let p11:=nn (fun hu=>k330 hu p5 p10 a1)
   let p12:=fun hu=>k265 hu a1
   let p13:=fun hu=>k344 hu p10 p12
   let p14:=nn (fun hu=>k15 hu p13 a2)
   k100 p11 p14
  have k388:c 31 = 0 → c 44 ≠ 1 → c 45 = 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=nn (fun hu=>k65 p0 a1 hu)
   let p2:=fun hu=>k152 hu a0
   let p3:=nn (fun hu=>k14 p2 a3 hu)
   let p4:=fun hu=>k160 p3 hu
   k301 p1 a2 p4
  have k389:c 5 ≠ 1 → c 32 ≠ 2 → c 7 ≠ 0 → c 16 ≠ 2 → c 18 ≠ 0 → c 42 ≠ 1 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k297 hu a6 a2 a3 a0 a1
   let p1:=nn (fun hu=>k62 p0 a5 hu)
   let p2:=fun hu=>k369 hu a2 a6
   k295 p1 p2 a4 a3 a0
  have k390:c 29 = 2 → c 18 ≠ 0 → c 10 ≠ 1 → c 24 ≠ 2 → c 39 = 1 → c 38 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k286 hu
   let p1:=nn (fun hu=>k384 a6 hu a5 a3 a0)
   let p2:=fun hu=>k211 hu p1
   let p3:=nn (fun hu=>k26 hu p0 p2)
   let p4:=fun hu=>k208 p3 hu
   let p5:=fun hu=>k367 hu a0
   let p6:=fun hu=>k287 hu
   let p7:=fun hu=>k163 hu a0
   let p8:=fun hu=>k387 hu p1 p7 a2 a3 a4 a5
   let p9:=fun hu=>k128 hu a4
   let p10:=nn (fun hu=>k9 p8 p9 hu)
   let p11:=fun hu=>k121 p10 hu
   let p12:=nn (fun hu=>k27 hu p6 p11)
   let p13:=fun hu=>k169 hu p12
   let p14:=fun hu=>k306 hu p4 a3
   let p15:=fun hu=>k388 hu p14 p1 a2
   let p16:=nn (fun hu=>k327 p13 hu a5 a2 p15)
   let p17:=fun hu=>k245 hu p16
   let p18:=fun hu=>k191 hu a0
   let p19:=fun hu=>k270 a4 hu
   let p20:=nn (fun hu=>k389 hu p17 p8 p18 a1 p19 a6)
   let p21:=fun hu=>k101 p20 hu
   let p22:=nn (fun hu=>k15 hu p21 p7)
   let p23:=fun hu=>k164 p22 hu
   let p24:=fun hu=>k265 hu p1
   let p25:=nn (fun hu=>k47 p23 hu p24)
   let p26:=fun hu=>k118 hu p25
   let p27:=fun hu=>k303 hu p5 p26
   let p28:=fun hu=>k237 hu p1
   let p29:=nn (fun hu=>k36 p27 hu p28)
   let p30:=fun hu=>k233 p29 hu
   let p31:=nn (fun hu=>k304 p5 p26 hu p4 p28 a3)
   let p32:=fun hu=>k274 hu p31
   k61 p4 p30 p32
  have k391:c 45 = 2 → c 29 ≠ 2 → c 24 ≠ 2 → c 38 ≠ 2 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k328 a1 a4 a3 hu a0 a2)
   let p1:=fun hu=>k227 hu p0
   let p2:=fun hu=>k265 hu a0
   let p3:=fun hu=>k326 hu a1 p2
   let p4:=fun hu=>k303 hu p1 p3
   let p5:=fun hu=>k237 hu a0
   let p6:=nn (fun hu=>k36 p4 hu p5)
   let p7:=fun hu=>k286 hu
   let p8:=fun hu=>k211 hu a0
   let p9:=nn (fun hu=>k26 hu p7 p8)
   let p10:=fun hu=>k208 p9 hu
   let p11:=fun hu=>k274 hu p0
   let p12:=nn (fun hu=>k61 p10 hu p11)
   k233 p6 p12
  have k392:c 8 = 2 → c 36 ≠ 2 → c 5 ≠ 0 → c 11 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k291 hu
   let p1:=fun hu=>k136 a0 hu
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k249 p2 hu
   let p4:=nn (fun hu=>k48 p3 hu a1)
   let p5:=fun hu=>k110 hu p4
   let p6:=nn (fun hu=>k5 a2 p5 hu)
   let p7:=fun hu=>k102 p6 hu
   let p8:=nn (fun hu=>k15 hu a3 p7)
   let p9:=fun hu=>k161 p8 hu
   let p10:=fun hu=>k144 hu p4
   let p11:=fun hu=>k132 a0 hu
   let p12:=nn (fun hu=>k12 hu p10 p11)
   let p13:=fun hu=>k140 p12 hu
   let p14:=fun hu=>k108 p6 hu
   let p15:=nn (fun hu=>k20 p13 hu p14)
   let p16:=fun hu=>k190 p15 hu
   k35 p9 p16 a4
  have k393:c 12 = 0 → c 44 = 2 → c 10 ≠ 1 → c 24 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k278 hu
   let p1:=fun hu=>k339 a0 a2 hu a3
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k205 p2 hu
   let p4:=fun hu=>k227 hu a1
   let p5:=nn (fun hu=>k30 hu p3 p4)
   let p6:=fun hu=>k67 hu a1
   let p7:=nn (fun hu=>k334 a0 p6 hu a4 a3)
   let p8:=fun hu=>k239 p7 hu
   let p9:=fun hu=>k167 a0 hu
   let p10:=fun hu=>k282 hu
   let p11:=nn (fun hu=>k19 p9 p10 hu)
   let p12:=fun hu=>k185 p11 hu
   let p13:=nn (fun hu=>k59 hu p8 p12)
   k222 p5 p13
  have k394:c 43 ≠ 0 → c 16 = 0 → c 8 ≠ 2 → c 38 = 0 → c 43 ≠ 2 → c 7 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k385 a3 a0 hu a6)
   let p1:=fun hu=>k259 p0 hu
   let p2:=fun hu=>k369 hu a5 p1
   let p3:=fun hu=>k140 hu a1
   let p4:=nn (fun hu=>k64 a0 hu a4)
   let p5:=fun hu=>k261 hu p4
   let p6:=fun hu=>k186 a1 hu
   let p7:=fun hu=>k368 hu p3 p5 p1 p6
   k11 p2 p7 a2
  have k395:c 16 = 0 → c 8 ≠ 2 → c 38 = 0 → c 32 ≠ 1 → c 43 ≠ 2 → c 7 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k394 hu a0 a1 a2 a4 a5 a6)
   let p1:=fun hu=>k98 hu p0
   let p2:=fun hu=>k280 hu
   let p3:=nn (fun hu=>k4 p1 p2 hu)
   let p4:=fun hu=>k97 p3 hu
   let p5:=fun hu=>k186 a0 hu
   let p6:=fun hu=>k296 hu p4 p5
   let p7:=fun hu=>k192 a0 hu
   let p8:=nn (fun hu=>k42 p7 a3 hu)
   let p9:=fun hu=>k248 p8 hu
   let p10:=nn (fun hu=>k62 hu p6 p9)
   let p11:=fun hu=>k269 hu p10
   let p12:=nn (fun hu=>k337 p0 p11 hu p5)
   let p13:=fun hu=>k259 p12 hu
   let p14:=fun hu=>k369 hu a5 p13
   let p15:=fun hu=>k140 hu a0
   let p16:=fun hu=>k46 hu p12
   let p17:=fun hu=>k368 hu p15 p16 p13 p5
   k11 p14 p17 a1
  have k396:c 8 = 0 → c 38 = 0 → c 9 ≠ 2 → c 7 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k369 a0 a3 hu)
   let p1:=fun hu=>k259 hu p0
   let p2:=nn (fun hu=>k385 a1 hu p1 a4)
   let p3:=fun hu=>k137 a0 hu
   let p4:=fun hu=>k130 a0 hu
   let p5:=nn (fun hu=>k12 p4 hu a2)
   let p6:=fun hu=>k147 p5 hu
   let p7:=fun hu=>k271 p0 hu
   let p8:=nn (fun hu=>k62 hu p6 p7)
   let p9:=fun hu=>k200 hu p8
   k337 p2 p3 p1 p9
  have k397:c 14 = 2 → c 40 ≠ 1 → c 45 ≠ 2 → c 29 ≠ 2 → c 12 ≠ 0 → c 24 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k279 hu
   let p1:=fun hu=>k75 hu a0
   let p2:=nn (fun hu=>k2 hu p0 p1)
   let p3:=fun hu=>k76 p2 hu
   let p4:=nn (fun hu=>k69 p3 hu a2)
   let p5:=fun hu=>k236 hu p4
   let p6:=fun hu=>k264 hu p4
   let p7:=fun hu=>k183 a0 hu
   let p8:=nn (fun hu=>k47 hu p6 p7)
   let p9:=fun hu=>k117 hu p8
   let p10:=fun hu=>k326 hu a3 p7
   let p11:=nn (fun hu=>k7 p9 p10 hu)
   let p12:=fun hu=>k116 p11 hu
   let p13:=nn (fun hu=>k36 hu p5 p12)
   let p14:=nn (fun hu=>k303 p13 hu p10)
   let p15:=fun hu=>k224 p14 hu
   let p16:=nn (fun hu=>k59 hu a1 p15)
   let p17:=fun hu=>k238 hu p16
   let p18:=nn (fun hu=>k327 a4 p15 a6 hu p17)
   let p19:=fun hu=>k232 p13 hu
   let p20:=fun hu=>k306 hu p19 a5
   let p21:=fun hu=>k227 p14 hu
   let p22:=nn (fun hu=>k65 hu p20 p21)
   let p23:=fun hu=>k214 hu p22
   let p24:=nn (fun hu=>k28 p23 hu a5)
   k150 p18 p24
  have k398:c 40 ≠ 1 → c 14 ≠ 0 → c 45 ≠ 2 → c 11 ≠ 1 → c 16 = 2 → c 12 ≠ 0 → c 24 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k191 a4 hu
   let p1:=fun hu=>k397 hu a0 a2 p0 a5 a6 a7
   let p2:=nn (fun hu=>k18 a1 hu p1)
   let p3:=fun hu=>k182 p2 hu
   let p4:=fun hu=>k104 hu p2
   let p5:=fun hu=>k108 hu a4
   let p6:=nn (fun hu=>k5 hu p4 p5)
   let p7:=fun hu=>k100 p6 hu
   let p8:=nn (fun hu=>k15 p7 a3 hu)
   let p9:=fun hu=>k166 p8 hu
   let p10:=nn (fun hu=>k47 hu p3 p9)
   let p11:=fun hu=>k263 p10 hu
   let p12:=nn (fun hu=>k69 p11 hu a2)
   let p13:=fun hu=>k236 hu p12
   let p14:=fun hu=>k117 hu p10
   let p15:=fun hu=>k351 hu p7 p0
   let p16:=nn (fun hu=>k7 p14 p15 hu)
   let p17:=fun hu=>k116 p16 hu
   let p18:=nn (fun hu=>k36 hu p13 p17)
   let p19:=nn (fun hu=>k303 p18 hu p15)
   let p20:=fun hu=>k224 p19 hu
   let p21:=nn (fun hu=>k59 hu a0 p20)
   let p22:=fun hu=>k238 hu p21
   let p23:=nn (fun hu=>k327 a5 p20 a7 hu p22)
   let p24:=fun hu=>k232 p18 hu
   let p25:=fun hu=>k306 hu p24 a6
   let p26:=fun hu=>k227 p19 hu
   let p27:=nn (fun hu=>k65 hu p25 p26)
   let p28:=fun hu=>k214 hu p27
   let p29:=nn (fun hu=>k28 p28 hu a6)
   k150 p23 p29
  have k399:c 35 = 0 → c 30 ≠ 0 → c 6 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=nn (fun hu=>k69 p0 hu a3)
   let p2:=fun hu=>k236 hu p1
   let p3:=fun hu=>k117 hu a0
   let p4:=nn (fun hu=>k7 p3 a2 hu)
   let p5:=fun hu=>k116 p4 hu
   k36 a1 p2 p5
  have k400:c 35 = 1 → c 14 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k264 a0 hu
   let p1:=nn (fun hu=>k69 hu p0 a2)
   let p2:=fun hu=>k76 hu p1
   let p3:=fun hu=>k279 hu
   let p4:=fun hu=>k182 hu a0
   let p5:=nn (fun hu=>k18 a1 p4 hu)
   let p6:=fun hu=>k75 hu p5
   k2 p2 p3 p6
  have k401:c 30 = 0 → c 6 ≠ 1 → c 44 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k303 a0 hu a1)
   let p1:=fun hu=>k232 a0 hu
   let p2:=fun hu=>k306 hu p1 a3
   let p3:=nn (fun hu=>k65 a2 p2 hu)
   k227 p0 p3
  have k402:c 35 ≠ 2 → c 44 ≠ 0 → c 8 ≠ 0 → c 45 ≠ 2 → c 16 = 2 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k191 a4 hu
   let p1:=fun hu=>k326 hu p0 a0
   let p2:=fun hu=>k401 hu p1 a1 a5
   let p3:=fun hu=>k399 hu p2 p1 a3
   let p4:=nn (fun hu=>k47 p3 hu a0)
   let p5:=nn (fun hu=>k400 p4 hu a3)
   let p6:=fun hu=>k103 hu p5
   let p7:=fun hu=>k108 hu a4
   let p8:=nn (fun hu=>k5 p6 hu p7)
   let p9:=fun hu=>k110 p8 hu
   let p10:=fun hu=>k177 hu p5
   let p11:=fun hu=>k281 hu
   let p12:=nn (fun hu=>k17 p10 p11 hu)
   let p13:=fun hu=>k180 p12 hu
   let p14:=nn (fun hu=>k48 hu p9 p13)
   let p15:=fun hu=>k143 hu p14
   let p16:=fun hu=>k344 hu p1 a0
   let p17:=fun hu=>k392 hu p13 p6 p16 p0
   let p18:=nn (fun hu=>k11 a2 hu p17)
   let p19:=fun hu=>k131 p18 hu
   let p20:=fun hu=>k142 hu a4
   k12 p15 p19 p20
  have k403:c 7 = 0 → c 38 ≠ 2 → c 44 ≠ 0 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k363 a0 hu a1)
   let p1:=nn (fun hu=>k334 p0 a2 hu a1 a3)
   let p2:=fun hu=>k124 a0 hu
   let p3:=nn (fun hu=>k52 p2 hu a1)
   let p4:=fun hu=>k156 hu p3
   let p5:=fun hu=>k393 p0 hu p4 a3 a1
   let p6:=nn (fun hu=>k65 a2 hu p5)
   k242 p1 p6
  have k404:c 16 = 2 → c 14 = 0 → c 8 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 hu a1
   let p1:=fun hu=>k108 hu a0
   let p2:=nn (fun hu=>k5 p0 hu p1)
   let p3:=fun hu=>k110 p2 hu
   let p4:=fun hu=>k177 hu a1
   let p5:=fun hu=>k281 hu
   let p6:=nn (fun hu=>k17 p4 p5 hu)
   let p7:=fun hu=>k180 p6 hu
   let p8:=nn (fun hu=>k48 hu p3 p7)
   let p9:=fun hu=>k143 hu p8
   let p10:=fun hu=>k101 p2 hu
   let p11:=fun hu=>k392 hu p7 p0 p10 a3
   let p12:=nn (fun hu=>k11 a2 hu p11)
   let p13:=fun hu=>k131 p12 hu
   let p14:=fun hu=>k142 hu a0
   k12 p9 p13 p14
  have k405:c 44 ≠ 0 → c 31 ≠ 0 → c 44 ≠ 1 → c 10 ≠ 1 → c 38 = 2 → c 24 ≠ 2 → c 40 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k278 hu
   let p1:=nn (fun hu=>k65 a0 a2 hu)
   let p2:=fun hu=>k243 hu p1
   let p3:=nn (fun hu=>k294 a4 a3 hu p2)
   let p4:=fun hu=>k339 p3 a3 hu a5
   let p5:=nn (fun hu=>k24 p0 hu p4)
   let p6:=fun hu=>k205 p5 hu
   let p7:=fun hu=>k227 hu p1
   let p8:=nn (fun hu=>k30 hu p6 p7)
   let p9:=nn (fun hu=>k38 a1 hu p2)
   let p10:=fun hu=>k239 p9 hu
   let p11:=nn (fun hu=>k59 hu p10 a6)
   k222 p8 p11
  have k406:c 25 = 2 → c 41 ≠ 0 → c 14 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k181 a2 hu
   let p1:=fun hu=>k74 hu a2
   let p2:=fun hu=>k279 hu
   let p3:=nn (fun hu=>k2 p1 p2 hu)
   let p4:=fun hu=>k77 p3 hu
   let p5:=nn (fun hu=>k355 p4 hu a1 a0)
   let p6:=fun hu=>k166 p5 hu
   let p7:=nn (fun hu=>k47 p0 hu p6)
   let p8:=fun hu=>k349 hu a1 p4
   let p9:=fun hu=>k221 a0 hu
   let p10:=nn (fun hu=>k36 hu p8 p9)
   let p11:=fun hu=>k235 p10 hu
   let p12:=nn (fun hu=>k69 p11 hu p4)
   k264 p7 p12
  have k407:c 25 = 1 → c 40 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k223 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a1)
   let p2:=fun hu=>k204 hu p1
   let p3:=fun hu=>k284 hu
   let p4:=fun hu=>k278 hu
   let p5:=fun hu=>k205 hu a0
   let p6:=nn (fun hu=>k24 p4 p5 hu)
   let p7:=fun hu=>k203 hu p6
   k23 p2 p3 p7
  have k408:c 38 = 1 → c 9 ≠ 0 → c 16 ≠ 1 → c 8 ≠ 2 → c 29 ≠ 2 → c 14 = 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k9 a6 p0 hu)
   let p2:=fun hu=>k129 p1 hu
   let p3:=fun hu=>k369 hu a6 p2
   let p4:=nn (fun hu=>k11 p3 hu a3)
   let p5:=fun hu=>k255 hu a0
   let p6:=fun hu=>k404 hu a5 p3 a4
   let p7:=nn (fun hu=>k20 hu a2 p6)
   let p8:=fun hu=>k186 p7 hu
   k368 p4 a1 p5 p2 p8
  have k409:c 39 ≠ 2 → c 24 ≠ 2 → c 43 ≠ 2 → c 38 = 0 → c 9 ≠ 0 → c 16 ≠ 1 → c 8 ≠ 2 → c 29 ≠ 2 → c 14 = 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k369 hu a9 a0
   let p1:=nn (fun hu=>k11 p0 hu a6)
   let p2:=fun hu=>k138 p1 hu
   let p3:=nn (fun hu=>k55 hu p2 a0)
   let p4:=fun hu=>k269 p3 hu
   let p5:=fun hu=>k404 hu a8 p0 a7
   let p6:=nn (fun hu=>k20 hu a5 p5)
   let p7:=nn (fun hu=>k395 p6 a6 a3 hu a2 a9 a1)
   let p8:=fun hu=>k247 p7 hu
   let p9:=fun hu=>k131 p1 hu
   let p10:=nn (fun hu=>k12 a4 p9 hu)
   let p11:=fun hu=>k148 p10 hu
   k62 p4 p8 p11
  have k410:c 24 ≠ 2 → c 43 ≠ 2 → c 7 ≠ 0 → c 38 = 0 → c 9 ≠ 0 → c 16 ≠ 1 → c 8 ≠ 2 → c 29 ≠ 2 → c 14 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k409 hu a0 a1 a3 a4 a5 a6 a7 a8 a2)
   let p1:=fun hu=>k259 hu p0
   let p2:=nn (fun hu=>k385 a3 hu p1 a0)
   let p3:=fun hu=>k57 hu p0
   let p4:=nn (fun hu=>k337 p2 p3 p1 hu)
   let p5:=fun hu=>k186 hu p4
   let p6:=nn (fun hu=>k20 p5 a5 hu)
   let p7:=fun hu=>k142 hu p6
   let p8:=fun hu=>k396 hu a3 p7 a2 a0
   k404 p6 a8 p8 a7
  have k411:c 11 = 2 → c 11 ≠ 1 → c 14 = 0 → c 7 ≠ 0 → c 38 ≠ 2 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k103 hu a2
   let p1:=fun hu=>k102 hu a0
   let p2:=nn (fun hu=>k5 p0 hu p1)
   let p3:=fun hu=>k110 p2 hu
   let p4:=fun hu=>k177 hu a2
   let p5:=fun hu=>k281 hu
   let p6:=nn (fun hu=>k17 p4 p5 hu)
   let p7:=fun hu=>k180 p6 hu
   let p8:=nn (fun hu=>k48 hu p3 p7)
   let p9:=fun hu=>k143 hu p8
   let p10:=fun hu=>k107 p2 hu
   let p11:=fun hu=>k163 a0 hu
   let p12:=fun hu=>k392 hu p7 p0 a1 p11
   let p13:=fun hu=>k408 hu p9 p10 p12 p11 a2 a3
   let p14:=nn (fun hu=>k52 hu p13 a4)
   let p15:=fun hu=>k155 hu p14
   let p16:=nn (fun hu=>k14 p15 a5 hu)
   let p17:=fun hu=>k151 p16 hu
   let p18:=fun hu=>k160 p16 hu
   k410 p17 p18 a3 p14 p9 p10 p12 p11 a2
  have k412:c 16 ≠ 1 → c 8 ≠ 2 → c 7 ≠ 0 → c 38 = 0 → c 24 ≠ 2 → c 43 ≠ 2 → c 14 = 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k410 a4 a5 a2 a3 hu a0 a1 a7 a6)
   let p1:=fun hu=>k140 p0 hu
   let p2:=fun hu=>k130 hu p0
   let p3:=fun hu=>k404 hu a6 p2 a7
   k20 p1 a0 p3
  have k413:c 11 ≠ 1 → c 29 ≠ 2 → c 43 ≠ 2 → c 24 ≠ 2 → c 38 = 0 → c 7 ≠ 0 → c 11 ≠ 2 → c 14 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k15 hu a0 a6)
   let p1:=fun hu=>k161 p0 hu
   let p2:=nn (fun hu=>k35 p1 hu a1)
   let p3:=fun hu=>k190 hu p2
   let p4:=fun hu=>k177 hu a7
   let p5:=fun hu=>k281 hu
   let p6:=nn (fun hu=>k17 p4 p5 hu)
   let p7:=fun hu=>k180 p6 hu
   let p8:=fun hu=>k100 hu p0
   let p9:=fun hu=>k392 hu p7 p8 a0 a1
   k412 p3 p9 a5 a4 a3 a2 a7 a1
  have k414:c 29 ≠ 2 → c 43 ≠ 2 → c 14 = 0 → c 24 ≠ 2 → c 38 = 0 → c 7 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k413 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k162 p0 hu
   let p2:=nn (fun hu=>k35 hu p1 a0)
   let p3:=fun hu=>k207 hu p2
   let p4:=fun hu=>k285 hu
   let p5:=fun hu=>k277 hu
   let p6:=fun hu=>k93 hu p0
   let p7:=nn (fun hu=>k3 p5 p6 hu)
   let p8:=fun hu=>k95 p7 hu
   k25 p3 p4 p8
  have k415:c 29 = 2 → c 24 ≠ 2 → c 45 ≠ 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k384 hu a2 a3 a1 a0)
   k386 p0 a3 a1 a0
  have k416:c 38 = 0 → c 10 ≠ 1 → c 7 ≠ 0 → c 38 ≠ 2 → c 11 ≠ 2 → c 14 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k14 p0 a1 hu)
   let p2:=fun hu=>k160 p1 hu
   let p3:=fun hu=>k151 p1 hu
   let p4:=nn (fun hu=>k414 hu p2 a5 p3 a0 a2 a4)
   let p5:=fun hu=>k74 hu a5
   let p6:=fun hu=>k279 hu
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k77 p7 hu
   k415 p4 p3 p8 a3
  have k417:c 34 = 2 → c 7 ≠ 0 → c 45 = 2 → c 24 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k288 hu
   let p1:=fun hu=>k229 hu a4
   let p2:=nn (fun hu=>k32 hu p0 p1)
   let p3:=fun hu=>k198 hu p2
   let p4:=fun hu=>k191 hu a4
   let p5:=nn (fun hu=>k335 a1 a0 hu p3 p4)
   let p6:=fun hu=>k101 p5 hu
   let p7:=fun hu=>k163 hu a4
   let p8:=nn (fun hu=>k15 hu p6 p7)
   let p9:=fun hu=>k367 hu a4
   let p10:=fun hu=>k262 a0 hu
   let p11:=fun hu=>k301 hu a2 p10
   let p12:=fun hu=>k286 hu
   let p13:=fun hu=>k211 hu a2
   let p14:=nn (fun hu=>k26 hu p12 p13)
   let p15:=fun hu=>k208 p14 hu
   let p16:=fun hu=>k237 hu a2
   let p17:=nn (fun hu=>k304 p9 hu p11 p15 p16 a3)
   let p18:=fun hu=>k118 p17 hu
   let p19:=fun hu=>k265 hu a2
   let p20:=nn (fun hu=>k47 hu p18 p19)
   k164 p8 p20
  have k418:c 24 ≠ 2 → c 29 = 2 → c 38 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 hu
   let p1:=nn (fun hu=>k415 a1 a0 hu a2)
   let p2:=fun hu=>k332 p1 hu
   let p3:=nn (fun hu=>k70 hu p0 p2)
   let p4:=fun hu=>k275 hu p3
   let p5:=fun hu=>k288 hu
   let p6:=fun hu=>k229 hu a1
   let p7:=nn (fun hu=>k32 hu p5 p6)
   let p8:=fun hu=>k198 hu p7
   let p9:=fun hu=>k217 hu p3
   let p10:=nn (fun hu=>k28 p9 hu a0)
   let p11:=fun hu=>k150 hu p10
   let p12:=fun hu=>k386 hu a2 a0 a1
   let p13:=fun hu=>k390 a1 p8 p11 a0 hu a2 p12
   let p14:=nn (fun hu=>k55 hu p13 p12)
   let p15:=fun hu=>k127 hu p14
   let p16:=fun hu=>k417 hu p15 p1 a0 a1
   let p17:=fun hu=>k385 hu p4 p16 a0
   let p18:=fun hu=>k257 hu p14
   let p19:=nn (fun hu=>k44 p18 hu p16)
   let p20:=fun hu=>k255 p19 hu
   k52 p17 p20 a2
  have k419:c 11 ≠ 1 → c 9 ≠ 1 → c 45 = 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k163 hu a3
   let p1:=nn (fun hu=>k15 hu a0 p0)
   let p2:=fun hu=>k100 hu p1
   let p3:=fun hu=>k279 hu
   let p4:=fun hu=>k77 hu a2
   let p5:=nn (fun hu=>k2 hu p3 p4)
   let p6:=fun hu=>k74 p5 hu
   let p7:=fun hu=>k265 hu a2
   let p8:=fun hu=>k317 hu a0 p2 p7
   let p9:=nn (fun hu=>k18 p6 p8 hu)
   let p10:=fun hu=>k105 hu p9
   let p11:=nn (fun hu=>k5 p2 hu p10)
   let p12:=fun hu=>k191 hu a3
   let p13:=fun hu=>k164 p1 hu
   let p14:=nn (fun hu=>k47 p13 hu p7)
   let p15:=fun hu=>k118 hu p14
   let p16:=nn (fun hu=>k330 p2 hu p15 a2)
   let p17:=fun hu=>k49 hu p16
   k310 p11 p12 p17 a1
  have k420:c 34 = 1 → c 39 = 0 → c 45 = 2 → c 29 = 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k269 a1 hu
   let p1:=fun hu=>k292 hu
   let p2:=fun hu=>k332 a2 hu
   let p3:=nn (fun hu=>k70 hu p1 p2)
   let p4:=fun hu=>k275 hu p3
   let p5:=fun hu=>k261 a0 hu
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   let p7:=fun hu=>k45 hu a0
   let p8:=nn (fun hu=>k357 p6 hu p7)
   let p9:=fun hu=>k268 p8 hu
   let p10:=nn (fun hu=>k62 p0 hu p9)
   let p11:=fun hu=>k147 hu p10
   let p12:=nn (fun hu=>k419 hu p11 a2 a3)
   let p13:=fun hu=>k265 hu a2
   let p14:=nn (fun hu=>k344 p12 hu p13)
   let p15:=fun hu=>k115 p14 hu
   let p16:=fun hu=>k237 hu a2
   let p17:=nn (fun hu=>k36 hu p15 p16)
   let p18:=fun hu=>k219 hu p17
   let p19:=fun hu=>k367 hu a3
   let p20:=nn (fun hu=>k30 p18 hu p19)
   let p21:=fun hu=>k226 p20 hu
   let p22:=nn (fun hu=>k418 hu a3 a4)
   let p23:=fun hu=>k216 p22 hu
   let p24:=nn (fun hu=>k65 hu p21 p23)
   let p25:=fun hu=>k241 hu p24
   let p26:=fun hu=>k255 a0 hu
   let p27:=nn (fun hu=>k52 hu p26 a4)
   let p28:=fun hu=>k155 hu p27
   let p29:=fun hu=>k151 hu p22
   let p30:=nn (fun hu=>k14 p28 hu p29)
   let p31:=fun hu=>k153 p30 hu
   let p32:=nn (fun hu=>k407 p20 hu)
   let p33:=fun hu=>k240 hu p32
   k38 p25 p31 p33
  have k421:c 34 = 2 → c 7 ≠ 0 → c 45 = 2 → c 29 = 2 → c 38 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k292 hu
   let p1:=fun hu=>k332 a2 hu
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k275 hu p2
   let p4:=fun hu=>k262 a0 hu
   let p5:=nn (fun hu=>k64 p3 hu p4)
   let p6:=fun hu=>k159 hu p5
   let p7:=nn (fun hu=>k417 a0 a1 a2 hu a3)
   let p8:=fun hu=>k151 hu p7
   let p9:=nn (fun hu=>k14 hu p6 p8)
   let p10:=fun hu=>k152 p9 hu
   let p11:=fun hu=>k155 p9 hu
   let p12:=nn (fun hu=>k52 p11 hu a4)
   let p13:=fun hu=>k125 hu p12
   let p14:=nn (fun hu=>k9 a1 p13 hu)
   let p15:=nn (fun hu=>k353 p14 hu p6 p10)
   let p16:=fun hu=>k240 hu p15
   let p17:=nn (fun hu=>k38 p10 hu p16)
   let p18:=fun hu=>k367 hu a3
   let p19:=fun hu=>k288 hu
   let p20:=fun hu=>k229 hu a3
   let p21:=nn (fun hu=>k32 hu p19 p20)
   let p22:=fun hu=>k198 hu p21
   let p23:=fun hu=>k191 hu a3
   let p24:=nn (fun hu=>k335 a1 a0 hu p22 p23)
   let p25:=fun hu=>k101 p24 hu
   let p26:=fun hu=>k163 hu a3
   let p27:=nn (fun hu=>k15 hu p25 p26)
   let p28:=fun hu=>k164 p27 hu
   let p29:=fun hu=>k265 hu a2
   let p30:=nn (fun hu=>k47 p28 hu p29)
   let p31:=fun hu=>k118 hu p30
   let p32:=fun hu=>k303 hu p18 p31
   let p33:=fun hu=>k237 hu a2
   let p34:=nn (fun hu=>k36 p32 hu p33)
   let p35:=fun hu=>k220 hu p34
   let p36:=nn (fun hu=>k30 hu p35 p18)
   let p37:=fun hu=>k225 p36 hu
   let p38:=fun hu=>k301 hu a2 p4
   let p39:=nn (fun hu=>k65 p37 hu p38)
   k242 p17 p39
  have k422:c 34 = 0 → c 38 ≠ 2 → c 10 ≠ 2 → c 31 ≠ 1 → c 39 ≠ 2 → c 8 ≠ 0 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k254 a0 hu
   let p1:=nn (fun hu=>k52 p0 hu a1)
   let p2:=fun hu=>k156 hu p1
   let p3:=nn (fun hu=>k14 hu p2 a2)
   let p4:=fun hu=>k152 p3 hu
   let p5:=nn (fun hu=>k38 p4 a3 hu)
   let p6:=fun hu=>k257 a0 hu
   let p7:=nn (fun hu=>k55 p6 hu a4)
   let p8:=nn (fun hu=>k309 p7 a5 hu)
   let p9:=nn (fun hu=>k353 p8 hu p2 p4)
   k240 p5 p9
  have k423:c 38 ≠ 2 → c 11 ≠ 1 → c 45 = 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k418 hu a3 a0)
   let p1:=fun hu=>k151 hu p0
   let p2:=fun hu=>k367 hu a3
   let p3:=fun hu=>k163 hu a3
   let p4:=nn (fun hu=>k15 hu a1 p3)
   let p5:=fun hu=>k164 p4 hu
   let p6:=fun hu=>k265 hu a2
   let p7:=nn (fun hu=>k47 p5 hu p6)
   let p8:=fun hu=>k118 hu p7
   let p9:=fun hu=>k303 hu p2 p8
   let p10:=fun hu=>k237 hu a2
   let p11:=nn (fun hu=>k36 p9 hu p10)
   let p12:=fun hu=>k220 hu p11
   let p13:=nn (fun hu=>k30 hu p12 p2)
   let p14:=fun hu=>k225 p13 hu
   let p15:=fun hu=>k216 p0 hu
   let p16:=nn (fun hu=>k65 p14 hu p15)
   let p17:=fun hu=>k242 hu p16
   let p18:=fun hu=>k100 hu p4
   let p19:=nn (fun hu=>k330 p18 hu p8 a2)
   let p20:=fun hu=>k49 hu p19
   let p21:=nn (fun hu=>k419 a1 hu a2 a3)
   let p22:=fun hu=>k13 p21 hu
   let p23:=fun hu=>k352 hu p20 p22
   let p24:=fun hu=>k131 hu p21
   let p25:=nn (fun hu=>k11 p23 p24 hu)
   let p26:=fun hu=>k139 p25 hu
   let p27:=fun hu=>k292 hu
   let p28:=fun hu=>k332 a2 hu
   let p29:=nn (fun hu=>k70 hu p27 p28)
   let p30:=fun hu=>k275 hu p29
   let p31:=fun hu=>k422 hu a0 p1 p17 p26 p23 p30
   let p32:=fun hu=>k289 hu
   let p33:=fun hu=>k134 p25 hu
   let p34:=nn (fun hu=>k33 hu p32 p33)
   let p35:=fun hu=>k122 hu p34
   let p36:=fun hu=>k421 hu p35 a2 a3 a0
   let p37:=nn (fun hu=>k44 p31 hu p36)
   let p38:=fun hu=>k420 p37 hu a2 a3 a0
   let p39:=fun hu=>k258 p37 hu
   k55 p38 p39 p26
  have k424:c 11 ≠ 1 → c 45 = 2 → c 29 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 hu
   let p1:=fun hu=>k332 a1 hu
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k275 hu p2
   let p4:=fun hu=>k163 hu a2
   let p5:=nn (fun hu=>k15 hu a0 p4)
   let p6:=fun hu=>k100 hu p5
   let p7:=fun hu=>k164 p5 hu
   let p8:=fun hu=>k265 hu a1
   let p9:=nn (fun hu=>k47 p7 hu p8)
   let p10:=fun hu=>k118 hu p9
   let p11:=nn (fun hu=>k330 p6 hu p10 a1)
   let p12:=fun hu=>k49 hu p11
   let p13:=nn (fun hu=>k419 a0 hu a1 a2)
   let p14:=fun hu=>k13 p13 hu
   let p15:=fun hu=>k352 hu p12 p14
   let p16:=nn (fun hu=>k423 hu a0 a1 a2)
   let p17:=fun hu=>k126 hu p16
   let p18:=fun hu=>k309 hu p15 p17
   let p19:=fun hu=>k131 hu p13
   let p20:=nn (fun hu=>k11 p15 p19 hu)
   let p21:=fun hu=>k139 p20 hu
   let p22:=nn (fun hu=>k55 hu p18 p21)
   let p23:=fun hu=>k257 hu p22
   let p24:=fun hu=>k256 hu p16
   let p25:=nn (fun hu=>k44 p23 hu p24)
   let p26:=fun hu=>k261 p25 hu
   let p27:=fun hu=>k269 p22 hu
   let p28:=fun hu=>k147 p13 hu
   let p29:=nn (fun hu=>k62 p27 p28 hu)
   let p30:=fun hu=>k268 hu p29
   let p31:=fun hu=>k357 hu p30 p23
   k64 p3 p26 p31
  have k425:c 10 = 1 → c 31 ≠ 2 → c 44 ≠ 1 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k38 hu p0 a1)
   let p2:=fun hu=>k241 p1 hu
   let p3:=fun hu=>k150 a0 hu
   let p4:=nn (fun hu=>k28 a3 p3 hu)
   let p5:=fun hu=>k216 p4 hu
   k65 p2 a2 p5
  have k426:c 45 = 2 → c 29 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k424 hu a0 a1)
   let p1:=fun hu=>k265 hu a0
   let p2:=nn (fun hu=>k344 p0 hu p1)
   let p3:=fun hu=>k115 p2 hu
   let p4:=fun hu=>k237 hu a0
   let p5:=nn (fun hu=>k36 hu p3 p4)
   let p6:=fun hu=>k219 hu p5
   let p7:=fun hu=>k367 hu a1
   let p8:=nn (fun hu=>k30 p6 hu p7)
   let p9:=nn (fun hu=>k407 p8 hu)
   let p10:=fun hu=>k240 hu p9
   let p11:=fun hu=>k226 p8 hu
   let p12:=fun hu=>k292 hu
   let p13:=fun hu=>k332 a0 hu
   let p14:=nn (fun hu=>k70 hu p12 p13)
   let p15:=fun hu=>k217 hu p14
   let p16:=fun hu=>k425 hu p10 p11 p15
   let p17:=fun hu=>k282 hu
   let p18:=fun hu=>k185 hu p9
   let p19:=nn (fun hu=>k19 hu p17 p18)
   let p20:=fun hu=>k167 hu p19
   let p21:=fun hu=>k294 hu p16 p20 p10
   let p22:=nn (fun hu=>k418 hu a1 p21)
   let p23:=fun hu=>k151 hu p22
   let p24:=nn (fun hu=>k14 hu p16 p23)
   let p25:=fun hu=>k155 p24 hu
   let p26:=nn (fun hu=>k52 p25 hu p21)
   let p27:=fun hu=>k255 hu p26
   let p28:=fun hu=>k101 hu p0
   let p29:=fun hu=>k288 hu
   let p30:=fun hu=>k229 hu a1
   let p31:=nn (fun hu=>k32 hu p29 p30)
   let p32:=fun hu=>k198 hu p31
   let p33:=fun hu=>k191 hu a1
   let p34:=fun hu=>k333 p9 hu p28 p32 p33
   let p35:=nn (fun hu=>k44 hu p27 p34)
   let p36:=fun hu=>k257 p35 hu
   let p37:=fun hu=>k293 hu p16 p20 p10
   let p38:=fun hu=>k125 hu p26
   let p39:=nn (fun hu=>k9 p37 p38 hu)
   let p40:=fun hu=>k129 p39 hu
   let p41:=nn (fun hu=>k55 p36 hu p40)
   let p42:=fun hu=>k245 hu p9
   let p43:=nn (fun hu=>k389 p28 p42 p37 p33 p32 hu p40)
   k270 p41 p43
  have k427:c 40 = 2 → c 38 = 1 → c 38 ≠ 2 → c 29 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k255 hu a1
   let p1:=fun hu=>k156 hu a1
   let p2:=fun hu=>k282 hu
   let p3:=fun hu=>k185 hu a0
   let p4:=nn (fun hu=>k19 hu p2 p3)
   let p5:=fun hu=>k167 hu p4
   let p6:=fun hu=>k240 hu a0
   let p7:=fun hu=>k293 hu p1 p5 p6
   let p8:=fun hu=>k288 hu
   let p9:=fun hu=>k229 hu a3
   let p10:=nn (fun hu=>k32 hu p8 p9)
   let p11:=fun hu=>k198 hu p10
   let p12:=fun hu=>k191 hu a3
   let p13:=fun hu=>k125 hu a1
   let p14:=nn (fun hu=>k9 p7 p13 hu)
   let p15:=fun hu=>k129 p14 hu
   let p16:=fun hu=>k369 hu p7 p15
   let p17:=fun hu=>k426 hu a3
   let p18:=fun hu=>k370 hu p16 p0 p15 p17 a3
   let p19:=fun hu=>k245 hu a0
   let p20:=fun hu=>k298 hu p7 p11 p12 p18 p19
   let p21:=nn (fun hu=>k44 hu p0 p20)
   let p22:=nn (fun hu=>k389 p18 p19 p7 p12 p11 hu p15)
   let p23:=fun hu=>k270 hu p22
   let p24:=nn (fun hu=>k55 hu p23 p15)
   k257 p21 p24
  have k428:c 25 = 0 → c 30 ≠ 1 → c 41 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k225 a0 hu
   let p1:=nn (fun hu=>k65 p0 hu a3)
   let p2:=fun hu=>k273 hu p1
   let p3:=fun hu=>k219 a0 hu
   let p4:=nn (fun hu=>k36 p3 a1 hu)
   let p5:=fun hu=>k234 p4 hu
   k61 a2 p2 p5
  have k429:c 38 ≠ 2 → c 29 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k290 hu
   let p1:=nn (fun hu=>k418 hu a1 a0)
   let p2:=fun hu=>k213 p1 hu
   let p3:=nn (fun hu=>k34 hu p0 p2)
   let p4:=fun hu=>k230 p3 hu
   let p5:=fun hu=>k426 hu a1
   let p6:=fun hu=>k349 hu p4 p5
   let p7:=fun hu=>k216 p1 hu
   let p8:=fun hu=>k428 hu p6 p4 p7
   let p9:=fun hu=>k367 hu a1
   let p10:=nn (fun hu=>k30 p8 hu p9)
   let p11:=nn (fun hu=>k407 p10 hu)
   let p12:=fun hu=>k427 p11 hu a0 a1
   let p13:=nn (fun hu=>k52 hu p12 a0)
   let p14:=fun hu=>k155 hu p13
   let p15:=fun hu=>k240 hu p11
   let p16:=fun hu=>k226 p10 hu
   let p17:=fun hu=>k29 hu p1
   let p18:=fun hu=>k425 hu p15 p16 p17
   let p19:=fun hu=>k151 hu p1
   k14 p14 p18 p19
  have k430:c 43 = 0 → c 29 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k429 hu a1)
   let p1:=fun hu=>k256 hu p0
   let p2:=fun hu=>k288 hu
   let p3:=fun hu=>k229 hu a1
   let p4:=nn (fun hu=>k32 hu p2 p3)
   let p5:=fun hu=>k198 hu p4
   let p6:=nn (fun hu=>k337 a0 hu p1 p5)
   let p7:=fun hu=>k269 p6 hu
   let p8:=fun hu=>k98 hu a0
   let p9:=fun hu=>k280 hu
   let p10:=nn (fun hu=>k4 p8 p9 hu)
   let p11:=fun hu=>k97 p10 hu
   let p12:=fun hu=>k296 hu p11 p5
   let p13:=fun hu=>k137 hu p6
   let p14:=fun hu=>k426 hu a1
   let p15:=fun hu=>k380 hu p13 p14 a1
   k62 p7 p12 p15
  have k431:c 25 = 1 → c 24 ≠ 0 → c 38 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k407 a0 hu)
   let p1:=fun hu=>k240 hu p0
   let p2:=fun hu=>k226 a0 hu
   let p3:=fun hu=>k425 hu p1 p2 a1
   let p4:=fun hu=>k282 hu
   let p5:=fun hu=>k185 hu p0
   let p6:=nn (fun hu=>k19 hu p4 p5)
   let p7:=fun hu=>k167 hu p6
   k294 a2 p3 p7 p1
  have k432:c 44 ≠ 1 → c 44 ≠ 0 → c 24 ≠ 0 → c 38 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k65 a1 a0 hu)
   let p1:=fun hu=>k243 hu p0
   let p2:=fun hu=>k425 hu p1 a0 a2
   let p3:=nn (fun hu=>k294 a3 p2 hu p1)
   let p4:=fun hu=>k167 p3 hu
   let p5:=fun hu=>k282 hu
   let p6:=fun hu=>k157 hu a3
   let p7:=nn (fun hu=>k14 hu p2 p6)
   let p8:=fun hu=>k152 p7 hu
   let p9:=fun hu=>k216 hu p0
   let p10:=nn (fun hu=>k405 a1 p8 a0 p2 a3 p9 hu)
   let p11:=fun hu=>k185 hu p10
   k19 p4 p5 p11
  have k433:c 24 ≠ 0 → c 29 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k429 hu a1)
   let p1:=fun hu=>k431 hu a0 p0
   let p2:=fun hu=>k367 hu a1
   let p3:=nn (fun hu=>k30 hu p1 p2)
   let p4:=fun hu=>k290 hu
   let p5:=fun hu=>k225 p3 hu
   let p6:=nn (fun hu=>k432 hu p5 a0 p0)
   let p7:=fun hu=>k215 hu p6
   let p8:=nn (fun hu=>k28 a0 p7 hu)
   let p9:=fun hu=>k213 p8 hu
   let p10:=nn (fun hu=>k34 hu p4 p9)
   let p11:=fun hu=>k230 p10 hu
   let p12:=fun hu=>k426 hu a1
   let p13:=fun hu=>k349 hu p11 p12
   let p14:=fun hu=>k68 p6 hu
   k428 p3 p13 p11 p14
  have k434:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k430 hu a0
   let p1:=nn (fun hu=>k433 hu a0)
   let p2:=fun hu=>k149 hu p1
   let p3:=nn (fun hu=>k429 hu a0)
   let p4:=fun hu=>k157 hu p3
   let p5:=nn (fun hu=>k14 p2 hu p4)
   let p6:=fun hu=>k159 p5 hu
   let p7:=fun hu=>k217 p1 hu
   let p8:=fun hu=>k292 hu
   let p9:=nn (fun hu=>k70 p7 p8 hu)
   let p10:=fun hu=>k276 hu p9
   k64 p0 p6 p10
  have k435:c 16 = 1 → c 45 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=fun hu=>k434 hu
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k161 hu p2
   let p4:=fun hu=>k351 hu p3 p1
   let p5:=fun hu=>k399 hu a2 p4 a1
   let p6:=fun hu=>k277 hu
   let p7:=fun hu=>k207 hu p2
   let p8:=fun hu=>k285 hu
   let p9:=nn (fun hu=>k25 p7 p8 hu)
   let p10:=fun hu=>k95 hu p9
   let p11:=nn (fun hu=>k3 p6 hu p10)
   let p12:=fun hu=>k93 p11 hu
   let p13:=nn (fun hu=>k15 p3 p12 hu)
   let p14:=fun hu=>k166 p13 hu
   let p15:=nn (fun hu=>k47 p5 hu p14)
   let p16:=fun hu=>k107 hu a0
   let p17:=fun hu=>k102 hu p13
   let p18:=nn (fun hu=>k5 hu p16 p17)
   let p19:=fun hu=>k103 p18 hu
   k400 p15 p19 a1
  have k436:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k162 a0 hu
   let p1:=fun hu=>k434 hu
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k207 hu p2
   let p4:=fun hu=>k285 hu
   let p5:=fun hu=>k277 hu
   let p6:=fun hu=>k93 hu a0
   let p7:=nn (fun hu=>k3 p5 p6 hu)
   let p8:=fun hu=>k95 p7 hu
   k25 p3 p4 p8
  have k437:c 5 = 0 → c 45 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k100 a0 hu
   let p2:=fun hu=>k436 hu
   let p3:=nn (fun hu=>k15 p1 p2 hu)
   let p4:=fun hu=>k166 p3 hu
   let p5:=fun hu=>k326 hu p0 p4
   let p6:=fun hu=>k399 hu a2 p5 a1
   let p7:=fun hu=>k103 a0 hu
   let p8:=fun hu=>k400 hu p7 a1
   k47 p6 p8 p4
  have k438:c 8 = 0 → c 9 ≠ 2 → c 42 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k130 a0 hu
   let p1:=nn (fun hu=>k12 p0 hu a1)
   let p2:=fun hu=>k147 p1 hu
   let p3:=fun hu=>k137 a0 hu
   let p4:=nn (fun hu=>k55 p3 a3 hu)
   let p5:=fun hu=>k271 p4 hu
   k62 a2 p2 p5
  have k439:c 16 = 2 → c 5 ≠ 0 → c 42 ≠ 0 → c 39 ≠ 1 → c 45 ≠ 2 → c 24 ≠ 2 → c 44 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k142 hu a0
   let p1:=fun hu=>k438 hu p0 a2 a3
   let p2:=fun hu=>k191 a0 hu
   let p3:=fun hu=>k404 a0 hu p1 p2
   let p4:=fun hu=>k108 hu a0
   let p5:=nn (fun hu=>k5 a1 hu p4)
   let p6:=fun hu=>k104 p5 hu
   let p7:=nn (fun hu=>k18 p3 p6 hu)
   let p8:=nn (fun hu=>k402 hu a6 p1 a4 a0 a5)
   k183 p7 p8
  have k440:c 24 = 0 → c 38 = 2 → c 44 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k29 a0 hu
   let p1:=nn (fun hu=>k306 a2 hu p0)
   let p2:=fun hu=>k232 hu p1
   let p3:=fun hu=>k434 hu
   let p4:=fun hu=>k281 hu
   let p5:=fun hu=>k149 hu a0
   let p6:=fun hu=>k157 hu a1
   let p7:=nn (fun hu=>k14 p5 hu p6)
   let p8:=fun hu=>k159 p7 hu
   let p9:=fun hu=>k217 a0 hu
   let p10:=fun hu=>k292 hu
   let p11:=nn (fun hu=>k70 p9 p10 hu)
   let p12:=fun hu=>k276 hu p11
   let p13:=nn (fun hu=>k64 hu p8 p12)
   let p14:=fun hu=>k256 hu a1
   let p15:=fun hu=>k332 hu p11
   let p16:=fun hu=>k435 hu p15 p2
   let p17:=fun hu=>k437 hu p15 p2
   let p18:=fun hu=>k260 hu p13
   let p19:=nn (fun hu=>k44 p18 hu p14)
   let p20:=fun hu=>k252 p19 hu
   let p21:=fun hu=>k98 hu p13
   let p22:=fun hu=>k280 hu
   let p23:=nn (fun hu=>k4 p21 p22 hu)
   let p24:=fun hu=>k97 p23 hu
   let p25:=nn (fun hu=>k50 hu p20 p24)
   let p26:=fun hu=>k266 p25 hu
   let p27:=fun hu=>k258 p19 hu
   let p28:=fun hu=>k66 hu a2
   let p29:=fun hu=>k439 hu p17 p26 p27 p15 p0 p28
   let p30:=nn (fun hu=>k20 hu p16 p29)
   let p31:=fun hu=>k186 p30 hu
   let p32:=nn (fun hu=>k337 p13 hu p14 p31)
   let p33:=fun hu=>k137 hu p32
   let p34:=fun hu=>k140 hu p30
   let p35:=fun hu=>k296 hu p24 p31
   let p36:=nn (fun hu=>k62 p26 p35 hu)
   let p37:=fun hu=>k148 hu p36
   let p38:=nn (fun hu=>k12 p34 hu p37)
   let p39:=fun hu=>k131 hu p38
   let p40:=nn (fun hu=>k11 p33 p39 hu)
   let p41:=fun hu=>k436 hu
   let p42:=nn (fun hu=>k392 p40 hu p17 p41 p3)
   let p43:=fun hu=>k180 hu p42
   let p44:=nn (fun hu=>k17 hu p4 p43)
   let p45:=fun hu=>k177 p44 hu
   let p46:=nn (fun hu=>k343 p13 p14 hu p31 p29)
   let p47:=fun hu=>k104 p46 hu
   let p48:=nn (fun hu=>k18 p45 p47 hu)
   let p49:=fun hu=>k183 p48 hu
   let p50:=fun hu=>k326 hu p3 p49
   let p51:=fun hu=>k399 hu p2 p50 p15
   let p52:=fun hu=>k400 hu p45 p15
   k47 p51 p52 p49
  have k441:c 37 = 2 → c 42 ≠ 0 → c 6 ≠ 1 → c 35 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k268 a0 hu
   let p1:=fun hu=>k51 hu a0
   let p2:=fun hu=>k311 hu p0 p1
   let p3:=nn (fun hu=>k62 a1 hu p0)
   let p4:=fun hu=>k147 hu p3
   let p5:=fun hu=>k434 hu
   let p6:=fun hu=>k313 hu p2 p4 p0 p5
   let p7:=nn (fun hu=>k18 a4 hu p6)
   let p8:=fun hu=>k344 hu a2 a3
   let p9:=nn (fun hu=>k315 hu p2 p4 p0 p5)
   let p10:=fun hu=>k106 hu p9
   k317 p7 p8 p10 a3
  have k442:c 37 = 1 → c 42 ≠ 0 → c 39 ≠ 1 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k252 hu a0
   let p1:=nn (fun hu=>k44 hu p0 a3)
   let p2:=fun hu=>k257 p1 hu
   let p3:=fun hu=>k267 a0 hu
   let p4:=nn (fun hu=>k62 a1 p3 hu)
   let p5:=fun hu=>k271 hu p4
   k55 p2 a2 p5
  have k443:c 42 ≠ 0 → c 39 ≠ 1 → c 6 ≠ 1 → c 35 ≠ 2 → c 14 ≠ 0 → c 43 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k442 hu a0 a1 a6
   let p1:=fun hu=>k441 hu a0 a2 a3 a4
   let p2:=nn (fun hu=>k50 hu p0 p1)
   let p3:=fun hu=>k251 hu p2
   let p4:=nn (fun hu=>k44 p3 hu a6)
   let p5:=fun hu=>k357 hu p1 p3
   let p6:=nn (fun hu=>k64 a5 hu p5)
   k261 p4 p6
  have k444:c 8 ≠ 0 → c 35 ≠ 2 → c 25 = 2 → c 43 ≠ 0 → c 41 ≠ 0 → c 34 ≠ 2 → c 7 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k367 a2 hu
   let p1:=fun hu=>k309 hu a0 a6
   let p2:=fun hu=>k278 hu
   let p3:=fun hu=>k206 hu a2
   let p4:=nn (fun hu=>k24 p2 hu p3)
   let p5:=fun hu=>k112 hu p4
   let p6:=fun hu=>k406 a2 a4 hu
   let p7:=nn (fun hu=>k443 hu p1 p5 a1 p6 a3 a5)
   let p8:=fun hu=>k266 hu p7
   let p9:=fun hu=>k63 p7 hu
   let p10:=fun hu=>k269 hu p7
   let p11:=nn (fun hu=>k354 p0 p8 hu p9 p10 a4 a2 a6)
   let p12:=fun hu=>k131 hu p11
   let p13:=nn (fun hu=>k55 p10 p1 hu)
   let p14:=fun hu=>k139 hu p13
   k11 a0 p12 p14
  have k445:c 36 = 0 → c 35 ≠ 2 → c 14 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k436 hu
   let p1:=fun hu=>k109 hu a0
   let p2:=fun hu=>k317 hu p0 p1 a1
   let p3:=fun hu=>k179 hu a0
   let p4:=fun hu=>k281 hu
   let p5:=nn (fun hu=>k17 p3 p4 hu)
   let p6:=fun hu=>k178 p5 hu
   k18 a2 p2 p6
  have k446:c 45 ≠ 2 → c 38 = 2 → c 44 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k290 hu
   let p2:=fun hu=>k440 hu a1 a2
   let p3:=fun hu=>k215 hu a2
   let p4:=nn (fun hu=>k28 p2 p3 hu)
   let p5:=fun hu=>k213 p4 hu
   let p6:=nn (fun hu=>k34 hu p1 p5)
   let p7:=fun hu=>k230 p6 hu
   let p8:=fun hu=>k349 hu p7 a0
   let p9:=fun hu=>k68 a2 hu
   let p10:=fun hu=>k428 hu p8 p7 p9
   let p11:=fun hu=>k226 hu a2
   let p12:=nn (fun hu=>k30 p10 p11 hu)
   let p13:=nn (fun hu=>k355 a0 hu p7 p12)
   let p14:=fun hu=>k166 p13 hu
   let p15:=fun hu=>k292 hu
   let p16:=fun hu=>k218 p4 hu
   let p17:=nn (fun hu=>k70 hu p15 p16)
   let p18:=fun hu=>k275 hu p17
   let p19:=fun hu=>k256 hu a1
   let p20:=fun hu=>k126 hu a1
   let p21:=nn (fun hu=>k444 hu p14 p12 p18 p7 p19 p20)
   let p22:=fun hu=>k406 p12 p7 hu
   let p23:=fun hu=>k445 hu p14 p22
   let p24:=nn (fun hu=>k352 p21 p23 hu)
   let p25:=fun hu=>k13 hu p24
   let p26:=fun hu=>k148 p24 hu
   let p27:=fun hu=>k137 p21 hu
   let p28:=nn (fun hu=>k354 p0 hu p25 p26 p27 p7 p12 p20)
   let p29:=fun hu=>k251 hu p28
   let p30:=nn (fun hu=>k44 p29 hu p19)
   let p31:=fun hu=>k266 p28 hu
   let p32:=fun hu=>k278 hu
   let p33:=fun hu=>k206 hu p12
   let p34:=nn (fun hu=>k24 p32 hu p33)
   let p35:=fun hu=>k112 hu p34
   let p36:=nn (fun hu=>k443 p31 hu p35 p14 p22 p18 p19)
   k258 p30 p36
  have k447:c 37 = 0 → c 14 ≠ 0 → c 35 ≠ 2 → c 43 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k251 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a4)
   let p2:=fun hu=>k51 a0 hu
   let p3:=fun hu=>k357 hu p2 p0
   let p4:=nn (fun hu=>k64 a3 hu p3)
   k261 p1 p4
  have k448:c 38 = 2 → c 44 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k279 hu
   let p1:=nn (fun hu=>k446 hu a0 a1)
   let p2:=fun hu=>k77 hu p1
   let p3:=nn (fun hu=>k2 hu p0 p2)
   let p4:=fun hu=>k74 p3 hu
   let p5:=fun hu=>k265 hu p1
   let p6:=fun hu=>k292 hu
   let p7:=fun hu=>k440 hu a0 a1
   let p8:=fun hu=>k215 hu a1
   let p9:=nn (fun hu=>k28 p7 p8 hu)
   let p10:=fun hu=>k218 p9 hu
   let p11:=nn (fun hu=>k70 hu p6 p10)
   let p12:=fun hu=>k275 hu p11
   let p13:=fun hu=>k256 hu a0
   let p14:=fun hu=>k447 hu p4 p5 p12 p13
   let p15:=fun hu=>k126 hu a0
   let p16:=fun hu=>k434 hu
   let p17:=nn (fun hu=>k321 hu p14 p1 p15 p16)
   let p18:=fun hu=>k269 p17 hu
   let p19:=fun hu=>k56 p17 hu
   let p20:=fun hu=>k326 hu p16 p5
   k443 p18 p19 p20 p5 p4 p12 p13
  have k449:c 24 ≠ 2 → c 39 ≠ 2 → c 14 ≠ 0 → c 35 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k306 a4 hu a0)
   let p1:=fun hu=>k232 hu p0
   let p2:=fun hu=>k434 hu
   let p3:=fun hu=>k326 hu p2 a3
   let p4:=fun hu=>k448 hu a4
   let p5:=fun hu=>k68 a4 hu
   let p6:=fun hu=>k328 p2 a1 p4 p5 hu a0
   let p7:=fun hu=>k399 hu p1 p3 p6
   let p8:=fun hu=>k400 hu a2 p6
   k47 p7 p8 a3
  have k450:c 39 ≠ 1 → c 43 ≠ 0 → c 10 ≠ 2 → c 37 = 1 → c 42 ≠ 0 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k442 a3 a4 a0 hu)
   let p1:=fun hu=>k259 p0 hu
   let p2:=nn (fun hu=>k55 hu a0 p1)
   let p3:=fun hu=>k127 hu p2
   let p4:=fun hu=>k262 p0 hu
   let p5:=nn (fun hu=>k64 a1 hu p4)
   let p6:=fun hu=>k159 hu p5
   let p7:=nn (fun hu=>k14 hu p6 a2)
   let p8:=fun hu=>k155 p7 hu
   let p9:=fun hu=>k448 hu a5
   let p10:=nn (fun hu=>k52 p8 hu p9)
   let p11:=fun hu=>k125 hu p10
   let p12:=fun hu=>k152 p7 hu
   let p13:=fun hu=>k242 hu a5
   let p14:=nn (fun hu=>k38 p12 p13 hu)
   let p15:=fun hu=>k240 p14 hu
   let p16:=fun hu=>k353 hu p15 p6 p12
   k9 p3 p11 p16
  have k451:c 37 = 1 → c 42 ≠ 0 → c 14 ≠ 0 → c 35 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k292 hu
   let p1:=fun hu=>k267 a0 hu
   let p2:=nn (fun hu=>k62 a1 p1 hu)
   let p3:=fun hu=>k271 hu p2
   let p4:=nn (fun hu=>k449 hu p3 a2 a3 a4)
   let p5:=fun hu=>k218 p4 hu
   let p6:=nn (fun hu=>k70 hu p0 p5)
   let p7:=fun hu=>k275 hu p6
   let p8:=fun hu=>k448 hu a4
   let p9:=fun hu=>k151 hu p4
   let p10:=fun hu=>k242 hu a4
   let p11:=fun hu=>k445 hu a3 a2
   let p12:=fun hu=>k148 hu p2
   let p13:=fun hu=>k352 hu p11 p12
   let p14:=fun hu=>k422 hu p8 p9 p10 p3 p13 p7
   let p15:=fun hu=>k252 hu a0
   let p16:=nn (fun hu=>k44 p14 p15 hu)
   let p17:=fun hu=>k262 p16 hu
   let p18:=nn (fun hu=>k64 p7 hu p17)
   let p19:=fun hu=>k159 hu p18
   let p20:=nn (fun hu=>k14 hu p19 p9)
   let p21:=fun hu=>k152 p20 hu
   let p22:=nn (fun hu=>k38 p21 p10 hu)
   let p23:=fun hu=>k287 hu
   let p24:=nn (fun hu=>k450 hu p7 p9 a0 a1 a4)
   let p25:=nn (fun hu=>k309 p24 p13 hu)
   let p26:=fun hu=>k121 p25 hu
   let p27:=nn (fun hu=>k27 hu p23 p26)
   let p28:=fun hu=>k169 hu p27
   let p29:=nn (fun hu=>k327 p28 hu p8 p19 p21)
   k240 p22 p29
  have k452:c 24 = 2 → c 42 ≠ 0 → c 14 ≠ 0 → c 35 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k292 hu
   let p1:=fun hu=>k218 a0 hu
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k275 hu p2
   let p4:=fun hu=>k29 hu a0
   let p5:=fun hu=>k433 p4 hu
   let p6:=fun hu=>k326 hu p5 a3
   let p7:=fun hu=>k441 hu a1 p6 a3 a2
   let p8:=fun hu=>k451 hu a1 a2 a3 a4
   let p9:=nn (fun hu=>k50 hu p8 p7)
   let p10:=fun hu=>k251 hu p9
   let p11:=fun hu=>k357 hu p7 p10
   let p12:=nn (fun hu=>k64 p3 hu p11)
   let p13:=fun hu=>k159 hu p12
   let p14:=fun hu=>k151 hu a0
   let p15:=nn (fun hu=>k14 hu p13 p14)
   let p16:=fun hu=>k155 p15 hu
   let p17:=fun hu=>k448 hu a4
   let p18:=nn (fun hu=>k52 p16 hu p17)
   let p19:=fun hu=>k125 hu p18
   let p20:=fun hu=>k152 p15 hu
   let p21:=fun hu=>k242 hu a4
   let p22:=nn (fun hu=>k38 p20 p21 hu)
   let p23:=fun hu=>k240 p22 hu
   let p24:=fun hu=>k353 hu p23 p13 p20
   let p25:=nn (fun hu=>k9 hu p19 p24)
   let p26:=fun hu=>k127 p25 hu
   let p27:=nn (fun hu=>k447 p9 a2 a3 p3 hu)
   let p28:=fun hu=>k259 p27 hu
   let p29:=nn (fun hu=>k55 p26 hu p28)
   let p30:=nn (fun hu=>k309 p29 hu p24)
   let p31:=fun hu=>k445 hu a3 a2
   let p32:=nn (fun hu=>k352 p30 p31 hu)
   let p33:=fun hu=>k270 p29 hu
   let p34:=nn (fun hu=>k62 a1 p33 hu)
   k148 p32 p34
  have k453:c 24 ≠ 2 → c 14 ≠ 0 → c 35 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k306 a3 hu a0)
   let p1:=fun hu=>k232 hu p0
   let p2:=fun hu=>k434 hu
   let p3:=fun hu=>k326 hu p2 a2
   let p4:=fun hu=>k208 hu p0
   let p5:=fun hu=>k286 hu
   let p6:=nn (fun hu=>k26 p4 p5 hu)
   let p7:=fun hu=>k211 p6 hu
   let p8:=fun hu=>k399 hu p1 p3 p7
   let p9:=fun hu=>k400 hu a1 p7
   k47 p8 p9 a2
  have k454:c 39 = 2 → c 25 = 2 → c 43 ≠ 0 → c 41 ≠ 0 → c 39 ≠ 0 → c 37 ≠ 0 → c 42 ≠ 2 → c 36 ≠ 0 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k367 a1 hu
   let p1:=fun hu=>k129 hu a0
   let p2:=nn (fun hu=>k354 p0 a5 hu a6 a4 a3 a1 p1)
   let p3:=fun hu=>k259 hu a0
   let p4:=nn (fun hu=>k444 hu a8 a1 a2 a3 p3 p1)
   let p5:=nn (fun hu=>k352 p4 a7 hu)
   k13 p2 p5
  have k455:c 8 = 0 → c 39 ≠ 2 → c 25 = 2 → c 41 ≠ 0 → c 39 ≠ 0 → c 37 ≠ 0 → c 42 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k367 a2 hu
   let p1:=nn (fun hu=>k352 a0 a7 hu)
   let p2:=fun hu=>k13 hu p1
   let p3:=nn (fun hu=>k369 a0 hu a1)
   let p4:=fun hu=>k10 p3 hu
   k354 p0 a5 p2 a6 a4 a3 a2 p4
  have k456:c 25 = 2 → c 14 ≠ 0 → c 35 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k453 hu a1 a2 a3)
   let p1:=nn (fun hu=>k452 p0 hu a1 a2 a3)
   let p2:=fun hu=>k269 hu p1
   let p3:=fun hu=>k292 hu
   let p4:=fun hu=>k218 p0 hu
   let p5:=nn (fun hu=>k70 hu p3 p4)
   let p6:=fun hu=>k275 hu p5
   let p7:=fun hu=>k290 hu
   let p8:=fun hu=>k213 p0 hu
   let p9:=nn (fun hu=>k34 hu p7 p8)
   let p10:=fun hu=>k230 p9 hu
   let p11:=fun hu=>k266 hu p1
   let p12:=fun hu=>k63 p1 hu
   let p13:=fun hu=>k445 hu a2 a1
   let p14:=fun hu=>k454 hu a0 p6 p10 p2 p11 p12 p13 a2
   let p15:=nn (fun hu=>k55 p2 hu p14)
   let p16:=fun hu=>k455 hu p14 a0 p10 p2 p11 p12 p13
   let p17:=fun hu=>k224 a0 hu
   let p18:=nn (fun hu=>k356 p15 p16 p6 hu p17)
   let p19:=fun hu=>k152 hu p18
   let p20:=fun hu=>k151 hu p0
   let p21:=nn (fun hu=>k14 p19 hu p20)
   let p22:=fun hu=>k448 hu a3
   let p23:=fun hu=>k242 hu a3
   let p24:=fun hu=>k422 hu p22 p20 p23 p14 p16 p6
   let p25:=fun hu=>k258 hu p15
   let p26:=nn (fun hu=>k44 p24 p25 hu)
   let p27:=fun hu=>k262 p26 hu
   let p28:=nn (fun hu=>k64 p6 hu p27)
   k159 p21 p28
  have k457:c 14 ≠ 0 → c 35 ≠ 2 → c 44 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k292 hu
   let p1:=nn (fun hu=>k453 hu a0 a1 a2)
   let p2:=fun hu=>k218 p1 hu
   let p3:=nn (fun hu=>k70 hu p0 p2)
   let p4:=fun hu=>k275 hu p3
   let p5:=fun hu=>k448 hu a2
   let p6:=fun hu=>k151 hu p1
   let p7:=fun hu=>k242 hu a2
   let p8:=nn (fun hu=>k452 p1 hu a0 a1 a2)
   let p9:=fun hu=>k269 hu p8
   let p10:=fun hu=>k266 hu p8
   let p11:=fun hu=>k226 hu a2
   let p12:=fun hu=>k456 hu a0 a1 a2
   let p13:=nn (fun hu=>k30 hu p11 p12)
   let p14:=fun hu=>k290 hu
   let p15:=fun hu=>k213 p1 hu
   let p16:=nn (fun hu=>k34 hu p14 p15)
   let p17:=fun hu=>k230 p16 hu
   let p18:=fun hu=>k68 a2 hu
   let p19:=nn (fun hu=>k428 p13 hu p17 p18)
   let p20:=nn (fun hu=>k349 p19 p17 hu)
   let p21:=fun hu=>k434 hu
   let p22:=nn (fun hu=>k321 p9 p10 p20 hu p21)
   let p23:=fun hu=>k129 p22 hu
   let p24:=fun hu=>k10 hu p22
   let p25:=fun hu=>k369 hu p24 p23
   let p26:=fun hu=>k422 hu p5 p6 p7 p23 p25 p4
   let p27:=nn (fun hu=>k55 p9 hu p23)
   let p28:=fun hu=>k258 hu p27
   let p29:=nn (fun hu=>k44 p26 p28 hu)
   let p30:=fun hu=>k262 p29 hu
   let p31:=nn (fun hu=>k64 p4 hu p30)
   let p32:=fun hu=>k159 hu p31
   let p33:=nn (fun hu=>k14 hu p32 p6)
   let p34:=fun hu=>k152 p33 hu
   let p35:=nn (fun hu=>k38 p34 p7 hu)
   let p36:=fun hu=>k287 hu
   let p37:=fun hu=>k121 p22 hu
   let p38:=nn (fun hu=>k27 hu p36 p37)
   let p39:=fun hu=>k169 hu p38
   let p40:=nn (fun hu=>k327 p39 hu p5 p32 p34)
   k240 p35 p40
  have k458:c 38 = 1 → c 7 ≠ 0 → c 14 = 0 → c 16 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k54 a0 hu
   let p1:=fun hu=>k429 p0 hu
   let p2:=nn (fun hu=>k408 a0 hu a3 a4 p1 a2 a1)
   let p3:=fun hu=>k125 hu a0
   let p4:=nn (fun hu=>k9 a1 p3 hu)
   let p5:=fun hu=>k129 p4 hu
   let p6:=fun hu=>k369 hu a1 p5
   let p7:=fun hu=>k404 hu a2 p6 p1
   let p8:=nn (fun hu=>k20 hu a3 p7)
   k140 p2 p8
  have k459:c 35 ≠ 2 → c 44 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k457 hu a0 a1)
   let p1:=fun hu=>k74 hu p0
   let p2:=fun hu=>k279 hu
   let p3:=nn (fun hu=>k2 p1 p2 hu)
   let p4:=fun hu=>k77 p3 hu
   let p5:=fun hu=>k181 p0 hu
   let p6:=nn (fun hu=>k47 p5 hu a0)
   let p7:=fun hu=>k264 p6 hu
   let p8:=nn (fun hu=>k69 hu p7 p4)
   let p9:=fun hu=>k235 hu p8
   let p10:=fun hu=>k435 hu p4 p9
   let p11:=fun hu=>k177 hu p0
   let p12:=fun hu=>k281 hu
   let p13:=nn (fun hu=>k17 p11 p12 hu)
   let p14:=fun hu=>k180 p13 hu
   let p15:=fun hu=>k103 hu p0
   let p16:=fun hu=>k436 hu
   let p17:=fun hu=>k434 hu
   let p18:=fun hu=>k392 hu p14 p15 p16 p17
   let p19:=fun hu=>k66 hu a1
   let p20:=fun hu=>k242 hu a1
   let p21:=fun hu=>k448 hu a1
   let p22:=fun hu=>k273 hu a1
   let p23:=fun hu=>k210 hu p8
   let p24:=fun hu=>k286 hu
   let p25:=nn (fun hu=>k26 p23 p24 hu)
   let p26:=fun hu=>k209 p25 hu
   let p27:=nn (fun hu=>k61 hu p22 p26)
   let p28:=fun hu=>k230 hu p27
   let p29:=fun hu=>k290 hu
   let p30:=nn (fun hu=>k34 p28 p29 hu)
   let p31:=fun hu=>k213 hu p30
   let p32:=fun hu=>k334 hu p19 p20 p21 p31
   let p33:=fun hu=>k363 hu p32 p21
   let p34:=fun hu=>k458 hu p33 p0 p10 p18
   let p35:=nn (fun hu=>k52 hu p34 p21)
   let p36:=nn (fun hu=>k412 p10 p18 p33 p35 p31 hu p0 p17)
   let p37:=fun hu=>k215 hu a1
   let p38:=nn (fun hu=>k28 hu p37 p31)
   let p39:=fun hu=>k217 p38 hu
   let p40:=fun hu=>k292 hu
   let p41:=nn (fun hu=>k70 p39 p40 hu)
   k276 p36 p41
  have k460:c 24 ≠ 2 → c 7 ≠ 0 → c 14 = 0 → c 44 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k74 hu a2
   let p1:=fun hu=>k279 hu
   let p2:=nn (fun hu=>k2 p0 p1 hu)
   let p3:=fun hu=>k77 p2 hu
   let p4:=nn (fun hu=>k306 a3 hu a0)
   let p5:=fun hu=>k232 hu p4
   let p6:=fun hu=>k435 hu p3 p5
   let p7:=fun hu=>k177 hu a2
   let p8:=fun hu=>k281 hu
   let p9:=nn (fun hu=>k17 p7 p8 hu)
   let p10:=fun hu=>k180 p9 hu
   let p11:=fun hu=>k103 hu a2
   let p12:=fun hu=>k436 hu
   let p13:=fun hu=>k434 hu
   let p14:=fun hu=>k392 hu p10 p11 p12 p13
   let p15:=fun hu=>k458 hu a1 a2 p6 p14
   let p16:=fun hu=>k448 hu a3
   let p17:=nn (fun hu=>k52 hu p15 p16)
   let p18:=fun hu=>k215 hu a3
   let p19:=nn (fun hu=>k28 hu p18 a0)
   let p20:=fun hu=>k217 p19 hu
   let p21:=fun hu=>k292 hu
   let p22:=nn (fun hu=>k70 p20 p21 hu)
   let p23:=fun hu=>k276 hu p22
   k412 p6 p14 a1 p17 a0 p23 a2 p13
  have k461:c 41 ≠ 0 → c 14 = 0 → c 44 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k226 hu a2
   let p1:=fun hu=>k406 hu a0 a1
   let p2:=nn (fun hu=>k30 hu p0 p1)
   let p3:=fun hu=>k74 hu a1
   let p4:=fun hu=>k279 hu
   let p5:=nn (fun hu=>k2 p3 p4 hu)
   let p6:=fun hu=>k77 p5 hu
   let p7:=fun hu=>k349 hu a0 p6
   let p8:=fun hu=>k68 a2 hu
   k428 p2 p7 a0 p8
  have k462:c 14 = 0 → c 44 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k461 hu a0 a1)
   let p1:=fun hu=>k230 hu p0
   let p2:=fun hu=>k290 hu
   let p3:=nn (fun hu=>k34 p1 p2 hu)
   let p4:=fun hu=>k213 hu p3
   let p5:=fun hu=>k66 hu a1
   let p6:=fun hu=>k242 hu a1
   let p7:=fun hu=>k448 hu a1
   let p8:=fun hu=>k334 hu p5 p6 p7 p4
   let p9:=fun hu=>k363 hu p8 p7
   k460 p4 p9 a0 a1
  have k463:c 24 ≠ 2 → c 44 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k66 hu a1
   let p1:=fun hu=>k242 hu a1
   let p2:=fun hu=>k448 hu a1
   let p3:=fun hu=>k334 hu p0 p1 p2 a0
   let p4:=fun hu=>k363 hu p3 p2
   let p5:=fun hu=>k462 hu a1
   let p6:=nn (fun hu=>k459 hu a1)
   let p7:=fun hu=>k183 hu p6
   let p8:=nn (fun hu=>k18 p5 hu p7)
   let p9:=fun hu=>k104 hu p8
   let p10:=fun hu=>k265 p6 hu
   let p11:=nn (fun hu=>k306 a1 hu a0)
   let p12:=fun hu=>k232 hu p11
   let p13:=fun hu=>k435 hu p10 p12
   let p14:=fun hu=>k437 hu p10 p12
   let p15:=nn (fun hu=>k5 p14 p9 hu)
   let p16:=fun hu=>k108 p15 hu
   let p17:=nn (fun hu=>k20 hu p13 p16)
   let p18:=fun hu=>k186 p17 hu
   let p19:=fun hu=>k335 p4 hu p9 p18 p16
   let p20:=fun hu=>k343 hu p19 p9 p18 p16
   let p21:=fun hu=>k215 hu a1
   let p22:=nn (fun hu=>k28 hu p21 a0)
   let p23:=fun hu=>k217 p22 hu
   let p24:=fun hu=>k292 hu
   let p25:=nn (fun hu=>k70 p23 p24 hu)
   let p26:=fun hu=>k350 p18 p19 hu p16 p9 p25
   let p27:=fun hu=>k276 hu p25
   k64 p20 p26 p27
  have k464:c 44 = 1 → False :=fun a0=>
   let p0:=fun hu=>k290 hu
   let p1:=nn (fun hu=>k463 hu a0)
   let p2:=fun hu=>k213 p1 hu
   let p3:=nn (fun hu=>k34 hu p0 p2)
   let p4:=fun hu=>k230 p3 hu
   let p5:=nn (fun hu=>k459 hu a0)
   let p6:=fun hu=>k265 p5 hu
   let p7:=fun hu=>k349 hu p4 p6
   let p8:=fun hu=>k68 a0 hu
   let p9:=fun hu=>k428 hu p7 p4 p8
   let p10:=fun hu=>k226 hu a0
   let p11:=fun hu=>k166 hu p5
   let p12:=fun hu=>k355 p6 p11 p4 hu
   k30 p9 p10 p12
  have k465:c 5 = 1 → c 8 = 2 → c 6 ≠ 2 → c 30 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k281 hu
   let p2:=fun hu=>k6 hu a0
   let p3:=fun hu=>k101 a0 hu
   let p4:=nn (fun hu=>k392 a1 hu p2 p3 p0)
   let p5:=fun hu=>k180 hu p4
   let p6:=nn (fun hu=>k17 hu p1 p5)
   let p7:=fun hu=>k177 p6 hu
   let p8:=fun hu=>k104 a0 hu
   let p9:=nn (fun hu=>k18 p7 p8 hu)
   let p10:=fun hu=>k183 p9 hu
   let p11:=fun hu=>k326 hu p0 p10
   let p12:=nn (fun hu=>k7 hu p11 a2)
   let p13:=fun hu=>k117 p12 hu
   let p14:=nn (fun hu=>k47 p13 hu p10)
   let p15:=fun hu=>k114 p12 hu
   let p16:=nn (fun hu=>k36 p15 a3 hu)
   let p17:=fun hu=>k237 p16 hu
   k400 p14 p7 p17
  have k466:c 16 = 1 → c 30 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k190 a0 hu
   let p1:=fun hu=>k434 hu
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k161 hu p2
   let p4:=fun hu=>k351 hu p3 p1
   let p5:=fun hu=>k303 hu a2 p4
   let p6:=nn (fun hu=>k36 p5 a1 hu)
   let p7:=nn (fun hu=>k435 a0 hu p5)
   k237 p6 p7
  have k467:c 16 ≠ 2 → c 6 ≠ 2 → c 30 ≠ 1 → c 12 ≠ 0 → c 32 ≠ 2 → c 31 ≠ 2 → c 25 ≠ 2 → c 8 ≠ 0 → c 39 ≠ 2 → c 43 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k466 hu a2 a6
   let p1:=nn (fun hu=>k20 hu p0 a0)
   let p2:=fun hu=>k140 hu p1
   let p3:=fun hu=>k261 hu a9
   let p4:=fun hu=>k186 p1 hu
   let p5:=fun hu=>k368 hu p2 p3 a8 p4
   let p6:=nn (fun hu=>k299 a9 p4 a0 a3 hu a4 a5)
   let p7:=fun hu=>k465 p6 hu a1 a2 a6
   k11 a7 p5 p7
  have k468:c 35 ≠ 2 → c 14 ≠ 0 → c 6 ≠ 2 → c 30 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k434 hu
   let p1:=fun hu=>k326 hu p0 a0
   let p2:=nn (fun hu=>k7 hu p1 a2)
   let p3:=fun hu=>k117 p2 hu
   let p4:=nn (fun hu=>k47 p3 hu a0)
   let p5:=fun hu=>k114 p2 hu
   let p6:=nn (fun hu=>k36 p5 a3 hu)
   let p7:=fun hu=>k237 p6 hu
   k400 p4 a1 p7
  have k469:c 6 ≠ 2 → c 43 = 1 → c 30 ≠ 1 → c 12 ≠ 0 → c 32 ≠ 2 → c 31 ≠ 2 → c 25 ≠ 2 → c 8 ≠ 0 → c 39 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k436 hu
   let p1:=nn (fun hu=>k467 hu a0 a2 a3 a4 a5 a6 a7 a8 a1)
   let p2:=fun hu=>k159 hu a1
   let p3:=fun hu=>k294 hu p2 a3 a5
   let p4:=fun hu=>k429 p3 hu
   let p5:=fun hu=>k404 p1 hu a7 p4
   let p6:=nn (fun hu=>k468 hu p5 a0 a2 a6)
   let p7:=fun hu=>k166 hu p6
   let p8:=nn (fun hu=>k15 hu p0 p7)
   let p9:=fun hu=>k100 hu p8
   let p10:=fun hu=>k183 hu p6
   let p11:=nn (fun hu=>k18 p5 hu p10)
   let p12:=fun hu=>k104 hu p11
   let p13:=fun hu=>k108 hu p1
   k5 p9 p12 p13
  have k470:c 43 = 1 → c 38 ≠ 2 → c 24 = 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k216 a2 hu
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k159 hu a0
   let p5:=fun hu=>k151 hu a2
   let p6:=nn (fun hu=>k14 hu p4 p5)
   let p7:=fun hu=>k155 p6 hu
   let p8:=nn (fun hu=>k52 p7 hu a1)
   let p9:=fun hu=>k125 hu p8
   let p10:=nn (fun hu=>k9 a3 p9 hu)
   let p11:=fun hu=>k152 p6 hu
   let p12:=nn (fun hu=>k353 p10 hu p4 p11)
   let p13:=fun hu=>k224 hu p12
   let p14:=nn (fun hu=>k30 p3 hu p13)
   let p15:=fun hu=>k220 p14 hu
   let p16:=fun hu=>k287 hu
   let p17:=fun hu=>k121 p10 hu
   let p18:=nn (fun hu=>k27 hu p16 p17)
   let p19:=fun hu=>k169 hu p18
   let p20:=fun hu=>k245 hu p12
   let p21:=fun hu=>k240 hu p12
   let p22:=fun hu=>k129 p10 hu
   let p23:=fun hu=>k369 hu a3 p22
   let p24:=nn (fun hu=>k469 hu a0 p15 p19 p20 p21 p13 p23 p22)
   let p25:=fun hu=>k278 hu
   let p26:=fun hu=>k205 hu p14
   let p27:=nn (fun hu=>k24 p25 p26 hu)
   k113 p24 p27
  have k471:c 16 = 2 → c 5 ≠ 1 → c 8 ≠ 0 → c 6 ≠ 2 → c 30 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k108 hu a0
   let p1:=nn (fun hu=>k5 hu a1 p0)
   let p2:=fun hu=>k100 p1 hu
   let p3:=fun hu=>k436 hu
   let p4:=fun hu=>k191 a0 hu
   let p5:=fun hu=>k404 a0 hu a2 p4
   let p6:=nn (fun hu=>k468 hu p5 a3 a4 a5)
   let p7:=fun hu=>k166 hu p6
   k15 p2 p3 p7
  have k472:c 25 ≠ 2 → c 38 ≠ 2 → c 24 = 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k216 a2 hu
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k225 hu p2
   let p4:=nn (fun hu=>k30 p3 hu a0)
   let p5:=nn (fun hu=>k407 p4 hu)
   let p6:=fun hu=>k240 hu p5
   let p7:=fun hu=>k29 hu a2
   let p8:=fun hu=>k425 hu p6 p0 p7
   let p9:=fun hu=>k151 hu a2
   let p10:=nn (fun hu=>k14 hu p8 p9)
   let p11:=fun hu=>k155 p10 hu
   let p12:=nn (fun hu=>k52 p11 hu a1)
   let p13:=fun hu=>k125 hu p12
   let p14:=nn (fun hu=>k9 a3 p13 hu)
   let p15:=fun hu=>k129 p14 hu
   let p16:=fun hu=>k369 hu a3 p15
   let p17:=fun hu=>k255 hu p12
   let p18:=fun hu=>k292 hu
   let p19:=fun hu=>k218 a2 hu
   let p20:=nn (fun hu=>k70 hu p18 p19)
   let p21:=fun hu=>k275 hu p20
   let p22:=fun hu=>k470 hu a1 a2 a3
   let p23:=nn (fun hu=>k64 p21 p22 hu)
   let p24:=fun hu=>k262 hu p23
   let p25:=nn (fun hu=>k44 hu p17 p24)
   let p26:=fun hu=>k257 p25 hu
   let p27:=nn (fun hu=>k55 p26 hu p15)
   let p28:=fun hu=>k138 hu p27
   let p29:=nn (fun hu=>k11 p16 p28 hu)
   let p30:=fun hu=>k278 hu
   let p31:=fun hu=>k205 hu p4
   let p32:=nn (fun hu=>k24 p30 p31 hu)
   let p33:=fun hu=>k113 hu p32
   let p34:=fun hu=>k220 p4 hu
   let p35:=fun hu=>k465 hu p29 p33 p34 a0
   let p36:=fun hu=>k245 hu p5
   let p37:=fun hu=>k471 hu p35 p16 p33 p34 a0
   let p38:=fun hu=>k466 hu p34 a0
   let p39:=nn (fun hu=>k20 hu p38 p37)
   let p40:=fun hu=>k186 p39 hu
   let p41:=fun hu=>k270 p27 hu
   k389 p35 p36 a3 p37 p40 p41 p15
  have k473:c 8 ≠ 0 → c 35 ≠ 2 → c 25 = 2 → c 34 ≠ 2 → c 24 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k292 hu
   let p1:=fun hu=>k218 a4 hu
   let p2:=nn (fun hu=>k70 hu p0 p1)
   let p3:=fun hu=>k275 hu p2
   let p4:=fun hu=>k459 a1 hu
   let p5:=fun hu=>k216 a4 hu
   let p6:=nn (fun hu=>k65 hu p4 p5)
   let p7:=fun hu=>k241 hu p6
   let p8:=fun hu=>k224 a2 hu
   let p9:=fun hu=>k356 hu a0 p3 p7 p8
   let p10:=fun hu=>k278 hu
   let p11:=fun hu=>k206 hu a2
   let p12:=nn (fun hu=>k24 p10 hu p11)
   let p13:=fun hu=>k112 hu p12
   let p14:=fun hu=>k290 hu
   let p15:=fun hu=>k213 a4 hu
   let p16:=nn (fun hu=>k34 hu p14 p15)
   let p17:=fun hu=>k230 p16 hu
   let p18:=fun hu=>k406 a2 p17 hu
   let p19:=nn (fun hu=>k443 hu p9 p13 a1 p18 p3 a3)
   let p20:=fun hu=>k269 hu p19
   let p21:=nn (fun hu=>k444 a0 a1 a2 p3 p17 a3 hu)
   let p22:=fun hu=>k129 p21 hu
   k55 p20 p9 p22
  have k474:c 35 ≠ 2 → c 38 ≠ 2 → c 24 = 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k472 hu a1 a2 a3)
   let p1:=fun hu=>k292 hu
   let p2:=fun hu=>k218 a2 hu
   let p3:=nn (fun hu=>k70 hu p1 p2)
   let p4:=fun hu=>k275 hu p3
   let p5:=fun hu=>k470 hu a1 a2 a3
   let p6:=nn (fun hu=>k64 p4 p5 hu)
   let p7:=fun hu=>k262 hu p6
   let p8:=nn (fun hu=>k473 hu a0 p0 p7 a2)
   let p9:=fun hu=>k290 hu
   let p10:=fun hu=>k213 a2 hu
   let p11:=nn (fun hu=>k34 hu p9 p10)
   let p12:=fun hu=>k230 p11 hu
   let p13:=fun hu=>k406 p0 p12 hu
   let p14:=fun hu=>k445 hu a0 p13
   let p15:=nn (fun hu=>k352 p8 p14 hu)
   let p16:=nn (fun hu=>k369 p8 a3 hu)
   let p17:=fun hu=>k137 p8 hu
   let p18:=fun hu=>k447 hu p13 a0 p4 p7
   let p19:=nn (fun hu=>k454 p16 p0 p4 p12 p17 p18 hu p14 a0)
   k148 p15 p19
  have k475:c 38 ≠ 2 → c 24 = 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k474 hu a0 a1 a2)
   let p1:=fun hu=>k265 p0 hu
   let p2:=fun hu=>k166 hu p0
   let p3:=fun hu=>k290 hu
   let p4:=fun hu=>k213 a1 hu
   let p5:=nn (fun hu=>k34 hu p3 p4)
   let p6:=fun hu=>k230 p5 hu
   let p7:=nn (fun hu=>k472 hu a0 a1 a2)
   k355 p1 p2 p6 p7
  have k476:c 35 = 2 → c 25 = 2 → c 41 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k265 a0 hu
   let p1:=fun hu=>k166 hu a0
   k355 p0 p1 a2 a1
  have k477:c 24 = 2 → c 7 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k216 a0 hu
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k225 hu p2
   let p4:=fun hu=>k29 hu a0
   let p5:=nn (fun hu=>k475 hu a0 a1)
   let p6:=fun hu=>k431 hu p4 p5
   let p7:=nn (fun hu=>k30 p3 p6 hu)
   let p8:=fun hu=>k290 hu
   let p9:=fun hu=>k213 a0 hu
   let p10:=nn (fun hu=>k34 hu p8 p9)
   let p11:=fun hu=>k230 p10 hu
   let p12:=fun hu=>k476 hu p7 p11
   let p13:=fun hu=>k292 hu
   let p14:=fun hu=>k218 a0 hu
   let p15:=nn (fun hu=>k70 hu p13 p14)
   let p16:=fun hu=>k275 hu p15
   let p17:=fun hu=>k256 hu p5
   let p18:=fun hu=>k126 hu p5
   let p19:=nn (fun hu=>k444 hu p12 p7 p16 p11 p17 p18)
   let p20:=nn (fun hu=>k369 p19 a1 hu)
   let p21:=fun hu=>k137 p19 hu
   let p22:=fun hu=>k406 p7 p11 hu
   let p23:=fun hu=>k447 hu p22 p12 p16 p17
   let p24:=nn (fun hu=>k9 a1 hu p18)
   let p25:=fun hu=>k128 p24 hu
   let p26:=fun hu=>k278 hu
   let p27:=fun hu=>k206 hu p7
   let p28:=nn (fun hu=>k24 p26 hu p27)
   let p29:=fun hu=>k112 hu p28
   let p30:=nn (fun hu=>k443 hu p25 p29 p12 p22 p16 p17)
   let p31:=fun hu=>k63 p30 hu
   let p32:=fun hu=>k445 hu p12 p22
   k454 p20 p7 p16 p11 p21 p23 p31 p32 p12
  have k478:c 38 = 2 → c 25 = 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k448 a0 hu
   let p1:=fun hu=>k227 a1 hu
   let p2:=nn (fun hu=>k65 hu p0 p1)
   let p3:=fun hu=>k272 hu p2
   let p4:=fun hu=>k476 hu a1 p3
   let p5:=fun hu=>k214 hu p2
   let p6:=fun hu=>k477 hu a2
   let p7:=nn (fun hu=>k28 p5 hu p6)
   let p8:=fun hu=>k150 hu p7
   let p9:=fun hu=>k157 hu a0
   let p10:=nn (fun hu=>k14 hu p8 p9)
   let p11:=fun hu=>k158 p10 hu
   let p12:=fun hu=>k256 hu a0
   let p13:=fun hu=>k126 hu a0
   let p14:=nn (fun hu=>k444 hu p4 a1 p11 p3 p12 p13)
   let p15:=nn (fun hu=>k369 p14 a2 hu)
   let p16:=fun hu=>k137 p14 hu
   let p17:=fun hu=>k406 a1 p3 hu
   let p18:=fun hu=>k447 hu p17 p4 p11 p12
   let p19:=nn (fun hu=>k9 a2 hu p13)
   let p20:=fun hu=>k128 p19 hu
   let p21:=fun hu=>k278 hu
   let p22:=fun hu=>k206 hu a1
   let p23:=nn (fun hu=>k24 p21 hu p22)
   let p24:=fun hu=>k112 hu p23
   let p25:=nn (fun hu=>k443 hu p20 p24 p4 p17 p11 p12)
   let p26:=fun hu=>k63 p25 hu
   let p27:=fun hu=>k445 hu p4 p17
   k454 p15 a1 p11 p3 p16 p18 p26 p27 p4
  have k479:c 25 = 2 → c 7 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=fun hu=>k478 hu a0 a1
   let p2:=fun hu=>k464 hu
   let p3:=fun hu=>k227 a0 hu
   let p4:=nn (fun hu=>k65 hu p2 p3)
   let p5:=fun hu=>k214 hu p4
   let p6:=fun hu=>k477 hu a1
   let p7:=nn (fun hu=>k28 p5 hu p6)
   let p8:=fun hu=>k150 hu p7
   let p9:=fun hu=>k241 hu p4
   let p10:=nn (fun hu=>k327 hu p0 p1 p8 p9)
   let p11:=fun hu=>k174 p10 hu
   let p12:=fun hu=>k353 hu p0 p8 p9
   let p13:=nn (fun hu=>k9 a1 hu p12)
   let p14:=fun hu=>k125 p13 hu
   k52 p11 p14 p1
  have k480:c 14 = 0 → c 10 ≠ 1 → c 38 = 0 → c 38 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k416 a2 a1 a4 a3 hu a0)
   let p1:=fun hu=>k436 hu
   k411 p0 p1 a0 a4 a3 a1
  have k481:c 25 = 1 → c 14 ≠ 0 → c 38 = 0 → c 38 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k220 a0 hu
   let p1:=fun hu=>k31 a0 hu
   let p2:=fun hu=>k466 hu p0 p1
   let p3:=fun hu=>k223 a0 hu
   let p4:=fun hu=>k278 hu
   let p5:=fun hu=>k205 hu a0
   let p6:=nn (fun hu=>k24 p4 p5 hu)
   let p7:=fun hu=>k113 hu p6
   let p8:=nn (fun hu=>k468 hu a1 p7 p0 p1)
   let p9:=fun hu=>k265 p8 hu
   let p10:=fun hu=>k436 hu
   let p11:=fun hu=>k174 hu a2
   let p12:=fun hu=>k477 hu a4
   let p13:=fun hu=>k398 p3 a1 p9 p10 hu p11 p12 a3
   let p14:=nn (fun hu=>k20 hu p2 p13)
   let p15:=fun hu=>k186 p14 hu
   let p16:=fun hu=>k183 hu p8
   let p17:=nn (fun hu=>k18 a1 hu p16)
   let p18:=fun hu=>k104 hu p17
   let p19:=nn (fun hu=>k407 a0 hu)
   let p20:=fun hu=>k245 hu p19
   let p21:=fun hu=>k298 hu a4 p15 p13 p18 p20
   let p22:=fun hu=>k343 hu p21 p18 p15 p13
   k385 a2 p22 p21 p12
  have k482:c 5 ≠ 1 → c 5 ≠ 0 → c 16 ≠ 1 → c 38 = 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k5 a1 a0 hu)
   let p1:=fun hu=>k108 p0 hu
   let p2:=nn (fun hu=>k20 hu a2 p1)
   let p3:=fun hu=>k186 p2 hu
   let p4:=fun hu=>k335 a4 hu a0 p3 p1
   let p5:=fun hu=>k343 hu p4 a0 p3 p1
   let p6:=fun hu=>k477 hu a4
   k385 a3 p5 p4 p6
  have k483:c 10 ≠ 1 → c 38 = 0 → c 38 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k480 hu a0 a1 a2 a3
   let p1:=fun hu=>k481 hu p0 a1 a2 a3
   let p2:=fun hu=>k479 hu a3
   let p3:=nn (fun hu=>k30 hu p1 p2)
   let p4:=fun hu=>k219 p3 hu
   let p5:=fun hu=>k429 a2 hu
   let p6:=fun hu=>k225 p3 hu
   let p7:=fun hu=>k464 hu
   let p8:=nn (fun hu=>k65 p6 p7 hu)
   let p9:=fun hu=>k155 hu a1
   let p10:=nn (fun hu=>k14 p9 a0 hu)
   let p11:=fun hu=>k160 p10 hu
   let p12:=fun hu=>k301 p8 hu p11
   let p13:=fun hu=>k437 hu p12 p4
   let p14:=fun hu=>k435 hu p12 p4
   let p15:=nn (fun hu=>k482 hu p13 p14 a1 a3)
   let p16:=fun hu=>k104 p15 hu
   let p17:=nn (fun hu=>k18 p0 p16 hu)
   let p18:=fun hu=>k183 p17 hu
   let p19:=fun hu=>k326 hu p5 p18
   let p20:=fun hu=>k399 hu p4 p19 p12
   let p21:=fun hu=>k400 hu p0 p12
   k47 p20 p21 p18
  have k484:c 14 = 0 → c 5 = 1 → c 43 ≠ 2 → c 38 = 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k107 a1 hu
   let p1:=fun hu=>k177 hu a0
   let p2:=fun hu=>k281 hu
   let p3:=nn (fun hu=>k17 p1 p2 hu)
   let p4:=fun hu=>k180 p3 hu
   let p5:=fun hu=>k6 hu a1
   let p6:=fun hu=>k101 a1 hu
   let p7:=fun hu=>k53 a3 hu
   let p8:=fun hu=>k429 p7 hu
   let p9:=fun hu=>k392 hu p4 p5 p6 p8
   let p10:=fun hu=>k477 hu a4
   k412 p0 p9 a4 a3 p10 a2 a0 p8
  have k485:c 5 = 1 → c 38 = 0 → c 38 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k483 hu a1 a2 a3)
   let p1:=fun hu=>k150 p0 hu
   let p2:=fun hu=>k477 hu a3
   let p3:=nn (fun hu=>k28 hu p1 p2)
   let p4:=fun hu=>k217 p3 hu
   let p5:=fun hu=>k292 hu
   let p6:=nn (fun hu=>k70 p4 p5 hu)
   let p7:=fun hu=>k276 hu p6
   let p8:=fun hu=>k484 hu a0 p7 a1 a3
   let p9:=fun hu=>k214 p3 hu
   let p10:=fun hu=>k464 hu
   let p11:=nn (fun hu=>k65 p9 p10 hu)
   let p12:=fun hu=>k301 p11 hu p7
   let p13:=fun hu=>k400 hu p8 p12
   let p14:=fun hu=>k104 a0 hu
   let p15:=nn (fun hu=>k18 p8 p14 hu)
   let p16:=fun hu=>k183 p15 hu
   let p17:=nn (fun hu=>k47 hu p13 p16)
   let p18:=fun hu=>k429 a2 hu
   let p19:=fun hu=>k326 hu p18 p16
   let p20:=fun hu=>k401 hu p19 p9 p2
   k399 p17 p20 p19 p12
  have k486:c 30 ≠ 0 → c 5 ≠ 1 → c 45 ≠ 2 → c 38 = 0 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k437 hu a2 a0
   let p1:=fun hu=>k435 hu a2 a0
   k482 a1 p0 p1 a3 a4
  have k487:c 38 = 0 → c 38 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k485 hu a0 a1 a2
   let p1:=nn (fun hu=>k483 hu a0 a1 a2)
   let p2:=fun hu=>k150 p1 hu
   let p3:=fun hu=>k477 hu a2
   let p4:=nn (fun hu=>k28 hu p2 p3)
   let p5:=fun hu=>k214 p4 hu
   let p6:=fun hu=>k464 hu
   let p7:=nn (fun hu=>k65 p5 p6 hu)
   let p8:=fun hu=>k217 p4 hu
   let p9:=fun hu=>k292 hu
   let p10:=nn (fun hu=>k70 p8 p9 hu)
   let p11:=fun hu=>k276 hu p10
   let p12:=fun hu=>k301 p7 hu p11
   let p13:=nn (fun hu=>k486 hu p0 p12 a0 a2)
   let p14:=fun hu=>k37 p13 hu
   let p15:=fun hu=>k479 hu a2
   let p16:=fun hu=>k466 hu p14 p15
   let p17:=nn (fun hu=>k482 p0 hu p16 a0 a2)
   let p18:=nn (fun hu=>k303 p13 p15 hu)
   let p19:=fun hu=>k429 a1 hu
   let p20:=nn (fun hu=>k351 p18 hu p19)
   k100 p17 p20
  have k488:c 30 = 0 → c 5 ≠ 1 → c 8 ≠ 0 → c 39 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k37 a0 hu
   let p1:=fun hu=>k466 hu p0 a5
   let p2:=nn (fun hu=>k303 a0 a5 hu)
   let p3:=fun hu=>k8 p2 hu
   let p4:=fun hu=>k471 hu a1 a2 p3 p0 a5
   let p5:=nn (fun hu=>k20 hu p1 p4)
   let p6:=fun hu=>k140 hu p5
   let p7:=fun hu=>k186 p5 hu
   let p8:=fun hu=>k368 hu p6 a4 a3 p7
   let p9:=nn (fun hu=>k11 a2 p8 hu)
   let p10:=fun hu=>k434 hu
   let p11:=nn (fun hu=>k351 p2 hu p10)
   let p12:=fun hu=>k100 hu p11
   let p13:=nn (fun hu=>k5 p12 a1 hu)
   let p14:=fun hu=>k111 p13 hu
   let p15:=fun hu=>k436 hu
   k392 p9 p14 p12 p15 p10
  have k489:c 5 ≠ 1 → c 8 ≠ 0 → c 45 ≠ 2 → c 39 ≠ 2 → c 34 ≠ 1 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k488 hu a0 a1 a3 a4 a5
   let p1:=fun hu=>k437 hu a2 p0
   let p2:=nn (fun hu=>k5 p1 a0 hu)
   let p3:=fun hu=>k111 p2 hu
   let p4:=fun hu=>k436 hu
   let p5:=fun hu=>k434 hu
   let p6:=fun hu=>k392 hu p3 p1 p4 p5
   let p7:=nn (fun hu=>k11 a1 hu p6)
   let p8:=fun hu=>k435 hu a2 p0
   let p9:=fun hu=>k108 p2 hu
   let p10:=nn (fun hu=>k20 hu p8 p9)
   let p11:=fun hu=>k140 hu p10
   let p12:=fun hu=>k186 p10 hu
   k368 p7 p11 a4 a3 p12
  have k490:c 14 ≠ 0 → c 30 ≠ 0 → c 14 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k400 hu a0 a3
   let p1:=nn (fun hu=>k18 a0 a2 hu)
   let p2:=fun hu=>k183 p1 hu
   let p3:=nn (fun hu=>k47 hu p0 p2)
   let p4:=fun hu=>k434 hu
   let p5:=fun hu=>k326 hu p4 p2
   k399 p3 a1 p5 a3
  have k491:c 14 = 0 → c 38 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k487 hu a1 a2
   let p1:=nn (fun hu=>k52 p0 hu a1)
   let p2:=fun hu=>k177 hu a0
   let p3:=fun hu=>k281 hu
   let p4:=nn (fun hu=>k17 p2 p3 hu)
   let p5:=fun hu=>k180 p4 hu
   let p6:=fun hu=>k103 hu a0
   let p7:=fun hu=>k436 hu
   let p8:=fun hu=>k429 a1 hu
   let p9:=fun hu=>k392 hu p5 p6 p7 p8
   let p10:=nn (fun hu=>k458 p1 a2 a0 hu p9)
   let p11:=fun hu=>k74 hu a0
   let p12:=fun hu=>k279 hu
   let p13:=nn (fun hu=>k2 p11 p12 hu)
   let p14:=fun hu=>k77 p13 hu
   let p15:=fun hu=>k479 hu a2
   let p16:=nn (fun hu=>k466 p10 hu p15)
   let p17:=fun hu=>k37 hu p16
   k435 p10 p14 p17
  have k492:c 38 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k491 hu a0 a1
   let p1:=fun hu=>k487 hu a0 a1
   let p2:=nn (fun hu=>k52 p1 hu a0)
   let p3:=fun hu=>k125 hu p2
   let p4:=nn (fun hu=>k9 a1 p3 hu)
   let p5:=fun hu=>k129 p4 hu
   let p6:=fun hu=>k369 hu a1 p5
   let p7:=fun hu=>k429 a0 hu
   let p8:=fun hu=>k477 hu a1
   let p9:=fun hu=>k391 hu p7 p8 a0 p5
   let p10:=fun hu=>k255 hu p2
   let p11:=fun hu=>k479 hu a1
   let p12:=nn (fun hu=>k489 hu p6 p9 p5 p10 p11)
   let p13:=fun hu=>k104 p12 hu
   let p14:=nn (fun hu=>k490 p0 hu p13 p9)
   let p15:=nn (fun hu=>k303 p14 p11 hu)
   let p16:=nn (fun hu=>k18 p0 p13 hu)
   let p17:=fun hu=>k183 p16 hu
   k326 p15 p7 p17
  have k493:c 30 = 0 → c 7 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k219 hu a0
   let p1:=fun hu=>k479 hu a1
   let p2:=nn (fun hu=>k30 p0 hu p1)
   let p3:=nn (fun hu=>k492 hu a1)
   let p4:=nn (fun hu=>k431 p2 hu p3)
   let p5:=fun hu=>k149 hu p4
   let p6:=fun hu=>k157 hu p3
   let p7:=nn (fun hu=>k14 p5 hu p6)
   let p8:=fun hu=>k159 p7 hu
   let p9:=fun hu=>k217 p4 hu
   let p10:=fun hu=>k292 hu
   let p11:=nn (fun hu=>k70 p9 p10 hu)
   let p12:=fun hu=>k276 hu p11
   let p13:=nn (fun hu=>k64 hu p8 p12)
   let p14:=fun hu=>k256 hu p3
   let p15:=fun hu=>k37 a0 hu
   let p16:=fun hu=>k466 hu p15 p1
   let p17:=nn (fun hu=>k303 a0 p1 hu)
   let p18:=fun hu=>k434 hu
   let p19:=nn (fun hu=>k351 p17 hu p18)
   let p20:=fun hu=>k100 hu p19
   let p21:=fun hu=>k260 hu p13
   let p22:=nn (fun hu=>k44 p21 hu p14)
   let p23:=fun hu=>k252 p22 hu
   let p24:=fun hu=>k98 hu p13
   let p25:=fun hu=>k280 hu
   let p26:=nn (fun hu=>k4 p24 p25 hu)
   let p27:=fun hu=>k97 p26 hu
   let p28:=nn (fun hu=>k50 hu p23 p27)
   let p29:=fun hu=>k266 p28 hu
   let p30:=fun hu=>k126 hu p3
   let p31:=nn (fun hu=>k9 a1 hu p30)
   let p32:=fun hu=>k128 p31 hu
   let p33:=nn (fun hu=>k326 p17 p18 hu)
   let p34:=fun hu=>k265 p33 hu
   let p35:=fun hu=>k477 hu a1
   let p36:=fun hu=>k214 p4 hu
   let p37:=fun hu=>k439 hu p20 p29 p32 p34 p35 p36
   let p38:=nn (fun hu=>k20 hu p16 p37)
   let p39:=fun hu=>k186 p38 hu
   let p40:=nn (fun hu=>k337 p13 hu p14 p39)
   let p41:=fun hu=>k137 hu p40
   let p42:=nn (fun hu=>k343 p13 p14 hu p39 p37)
   let p43:=fun hu=>k8 p17 hu
   let p44:=fun hu=>k465 p42 hu p43 p15 p1
   let p45:=nn (fun hu=>k11 p41 hu p44)
   let p46:=fun hu=>k140 hu p38
   let p47:=fun hu=>k296 hu p27 p39
   let p48:=nn (fun hu=>k62 p29 p47 hu)
   let p49:=fun hu=>k148 hu p48
   let p50:=nn (fun hu=>k12 p46 hu p49)
   k131 p45 p50
  have k494:c 43 = 0 → c 42 ≠ 2 → c 18 ≠ 0 → c 34 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k337 a0 hu a3 a2)
   let p1:=fun hu=>k269 p0 hu
   let p2:=fun hu=>k98 hu a0
   let p3:=fun hu=>k280 hu
   let p4:=nn (fun hu=>k4 p2 p3 hu)
   let p5:=fun hu=>k97 p4 hu
   let p6:=fun hu=>k296 hu p5 a2
   k62 p1 p6 a1
  have k495:c 24 ≠ 0 → c 7 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k492 hu a1)
   let p1:=fun hu=>k431 hu a0 p0
   let p2:=fun hu=>k479 hu a1
   let p3:=nn (fun hu=>k30 hu p1 p2)
   let p4:=fun hu=>k464 hu
   let p5:=nn (fun hu=>k432 p4 hu a0 p0)
   k225 p3 p5
  have k496:c 5 = 1 → c 9 ≠ 2 → c 8 ≠ 0 → c 45 ≠ 2 → c 30 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k104 a0 hu
   let p1:=nn (fun hu=>k490 hu a4 p0 a3)
   let p2:=fun hu=>k177 hu p1
   let p3:=fun hu=>k281 hu
   let p4:=nn (fun hu=>k17 p2 p3 hu)
   let p5:=fun hu=>k180 p4 hu
   let p6:=fun hu=>k6 hu a0
   let p7:=fun hu=>k101 a0 hu
   let p8:=fun hu=>k434 hu
   let p9:=fun hu=>k392 hu p5 p6 p7 p8
   let p10:=nn (fun hu=>k11 a2 hu p9)
   let p11:=fun hu=>k107 a0 hu
   let p12:=fun hu=>k404 hu p1 a2 p8
   let p13:=nn (fun hu=>k20 hu p11 p12)
   let p14:=fun hu=>k140 hu p13
   let p15:=nn (fun hu=>k12 p14 hu a1)
   k131 p10 p15
  have k497:c 45 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k495 hu a1)
   let p1:=fun hu=>k149 hu p0
   let p2:=nn (fun hu=>k492 hu a1)
   let p3:=fun hu=>k157 hu p2
   let p4:=nn (fun hu=>k14 p1 hu p3)
   let p5:=fun hu=>k159 p4 hu
   let p6:=fun hu=>k217 p0 hu
   let p7:=fun hu=>k292 hu
   let p8:=nn (fun hu=>k70 p6 p7 hu)
   let p9:=fun hu=>k276 hu p8
   let p10:=nn (fun hu=>k64 hu p5 p9)
   let p11:=fun hu=>k256 hu p2
   let p12:=fun hu=>k493 hu a1
   let p13:=fun hu=>k435 hu a0 p12
   let p14:=fun hu=>k437 hu a0 p12
   let p15:=fun hu=>k260 hu p10
   let p16:=nn (fun hu=>k44 p15 hu p11)
   let p17:=fun hu=>k252 p16 hu
   let p18:=fun hu=>k98 hu p10
   let p19:=fun hu=>k280 hu
   let p20:=nn (fun hu=>k4 p18 p19 hu)
   let p21:=fun hu=>k97 p20 hu
   let p22:=nn (fun hu=>k50 hu p17 p21)
   let p23:=fun hu=>k266 p22 hu
   let p24:=fun hu=>k126 hu p2
   let p25:=nn (fun hu=>k9 a1 hu p24)
   let p26:=fun hu=>k128 p25 hu
   let p27:=fun hu=>k477 hu a1
   let p28:=fun hu=>k214 p0 hu
   let p29:=fun hu=>k439 hu p14 p23 p26 a0 p27 p28
   let p30:=nn (fun hu=>k20 hu p13 p29)
   let p31:=fun hu=>k186 p30 hu
   let p32:=nn (fun hu=>k343 p10 p11 hu p31 p29)
   let p33:=nn (fun hu=>k494 p10 hu p31 p11)
   let p34:=fun hu=>k148 hu p33
   let p35:=nn (fun hu=>k337 p10 hu p11 p31)
   let p36:=fun hu=>k137 hu p35
   k496 p32 p34 p36 a0 p12
  have k498:c 7 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k495 hu a0)
   let p1:=fun hu=>k217 p0 hu
   let p2:=fun hu=>k292 hu
   let p3:=nn (fun hu=>k497 hu a0)
   let p4:=fun hu=>k332 p3 hu
   k70 p1 p2 p4
  have k499:c 7 = 2 → False :=fun a0=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=fun hu=>k10 hu a0
   k492 p0 p1
  have k500:c 38 = 0 → False :=fun a0=>
   let p0:=fun hu=>k53 a0 hu
   let p1:=fun hu=>k124 hu a0
   k492 p0 p1
  have k501:c 39 = 0 → False :=fun a0=>
   let p0:=fun hu=>k127 hu a0
   k498 p0
  have k502:c 44 ≠ 0 → c 18 ≠ 0 → c 16 ≠ 2 → c 5 ≠ 1 → c 34 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k501 hu
   let p1:=nn (fun hu=>k498 hu)
   let p2:=fun hu=>k464 hu
   let p3:=nn (fun hu=>k65 a0 p2 hu)
   let p4:=fun hu=>k216 hu p3
   let p5:=nn (fun hu=>k403 p1 hu a0 p4)
   let p6:=fun hu=>k256 hu p5
   let p7:=fun hu=>k337 hu p0 p6 a1
   let p8:=nn (fun hu=>k432 p2 a0 hu p5)
   let p9:=fun hu=>k149 hu p8
   let p10:=fun hu=>k157 hu p5
   let p11:=nn (fun hu=>k14 p9 hu p10)
   let p12:=fun hu=>k159 p11 hu
   let p13:=fun hu=>k217 p8 hu
   let p14:=fun hu=>k292 hu
   let p15:=nn (fun hu=>k70 p13 p14 hu)
   let p16:=fun hu=>k276 hu p15
   k64 p7 p12 p16
  have k503:c 5 ≠ 1 → c 42 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k498 hu)
   let p1:=fun hu=>k500 hu
   let p2:=fun hu=>k501 hu
   let p3:=fun hu=>k271 hu a1
   let p4:=nn (fun hu=>k55 p2 hu p3)
   let p5:=fun hu=>k499 hu
   let p6:=nn (fun hu=>k309 p4 hu p5)
   let p7:=fun hu=>k130 p6 hu
   let p8:=fun hu=>k148 hu a1
   let p9:=nn (fun hu=>k12 p7 hu p8)
   let p10:=fun hu=>k141 p9 hu
   let p11:=nn (fun hu=>k352 p6 hu p8)
   let p12:=fun hu=>k109 hu p11
   let p13:=nn (fun hu=>k5 p12 a0 hu)
   let p14:=fun hu=>k108 p13 hu
   let p15:=nn (fun hu=>k20 hu p10 p14)
   let p16:=fun hu=>k186 p15 hu
   let p17:=fun hu=>k258 hu p4
   let p18:=nn (fun hu=>k502 hu p16 p14 a0 p17)
   let p19:=fun hu=>k225 hu p18
   let p20:=fun hu=>k49 p11 hu
   let p21:=fun hu=>k434 hu
   let p22:=fun hu=>k320 p12 p20 p21 hu
   let p23:=fun hu=>k102 p13 hu
   let p24:=fun hu=>k272 hu p18
   let p25:=fun hu=>k355 p22 p23 p24 hu
   let p26:=nn (fun hu=>k30 p19 hu p25)
   let p27:=fun hu=>k214 hu p18
   let p28:=fun hu=>k431 p26 p27 hu
   let p29:=nn (fun hu=>k52 p1 hu p28)
   let p30:=fun hu=>k156 hu p29
   let p31:=nn (fun hu=>k407 p26 hu)
   let p32:=fun hu=>k240 hu p31
   let p33:=nn (fun hu=>k293 p0 p30 hu p32)
   let p34:=fun hu=>k282 hu
   let p35:=fun hu=>k185 hu p31
   let p36:=nn (fun hu=>k19 hu p34 p35)
   k167 p33 p36
  have k504:c 44 = 0 → c 14 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k214 hu a0
   let p1:=nn (fun hu=>k495 p0 hu)
   let p2:=fun hu=>k500 hu
   let p3:=fun hu=>k225 hu a0
   let p4:=fun hu=>k272 hu a0
   let p5:=fun hu=>k406 hu p4 a1
   let p6:=nn (fun hu=>k30 p3 hu p5)
   let p7:=fun hu=>k431 p6 p0 hu
   let p8:=nn (fun hu=>k52 p2 hu p7)
   let p9:=fun hu=>k156 hu p8
   let p10:=nn (fun hu=>k407 p6 hu)
   let p11:=fun hu=>k240 hu p10
   let p12:=nn (fun hu=>k293 p1 p9 hu p11)
   let p13:=fun hu=>k282 hu
   let p14:=fun hu=>k185 hu p10
   let p15:=nn (fun hu=>k19 hu p13 p14)
   k167 p12 p15
  have k505:c 44 ≠ 0 → c 34 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k498 hu)
   let p1:=fun hu=>k464 hu
   let p2:=nn (fun hu=>k65 a0 p1 hu)
   let p3:=fun hu=>k216 hu p2
   let p4:=nn (fun hu=>k403 p0 hu a0 p3)
   let p5:=fun hu=>k256 hu p4
   let p6:=nn (fun hu=>k44 hu a1 p5)
   let p7:=fun hu=>k260 p6 hu
   let p8:=nn (fun hu=>k432 p1 a0 hu p4)
   let p9:=fun hu=>k149 hu p8
   let p10:=fun hu=>k157 hu p4
   let p11:=nn (fun hu=>k14 p9 hu p10)
   let p12:=fun hu=>k159 p11 hu
   let p13:=fun hu=>k217 p8 hu
   let p14:=fun hu=>k292 hu
   let p15:=nn (fun hu=>k70 p13 p14 hu)
   let p16:=fun hu=>k276 hu p15
   k64 p7 p12 p16
  have k506:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k501 hu
   let p1:=fun hu=>k271 hu a0
   let p2:=nn (fun hu=>k55 p0 hu p1)
   let p3:=fun hu=>k499 hu
   let p4:=nn (fun hu=>k309 p2 hu p3)
   let p5:=fun hu=>k148 hu a0
   let p6:=nn (fun hu=>k352 p4 hu p5)
   let p7:=fun hu=>k179 hu p6
   let p8:=fun hu=>k281 hu
   let p9:=nn (fun hu=>k17 p7 p8 hu)
   let p10:=fun hu=>k258 hu p2
   let p11:=nn (fun hu=>k505 hu p10)
   let p12:=fun hu=>k504 p11 hu
   let p13:=nn (fun hu=>k503 hu a0)
   let p14:=fun hu=>k104 p13 hu
   let p15:=nn (fun hu=>k18 p12 p14 hu)
   k178 p9 p15
  have k507:c 34 = 0 → c 36 ≠ 0 → c 25 = 2 → c 34 ≠ 2 → c 41 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k476 hu a2 a4
   let p1:=fun hu=>k260 a0 hu
   let p2:=fun hu=>k499 hu
   let p3:=nn (fun hu=>k444 hu p0 a2 p1 a4 a3 p2)
   let p4:=fun hu=>k257 a0 hu
   let p5:=fun hu=>k251 a0 hu
   let p6:=fun hu=>k506 hu
   let p7:=fun hu=>k454 hu a2 p1 a4 p4 p5 p6 a1 p0
   k455 p3 p7 a2 a4 p4 p5 p6 a1
  have k508:c 43 ≠ 0 → c 38 = 2 → c 44 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k225 hu a2
   let p1:=fun hu=>k214 hu a2
   let p2:=fun hu=>k431 hu p1 a1
   let p3:=nn (fun hu=>k30 p0 p2 hu)
   let p4:=fun hu=>k272 hu a2
   let p5:=fun hu=>k476 hu p3 p4
   let p6:=fun hu=>k256 hu a1
   let p7:=fun hu=>k126 hu a1
   let p8:=nn (fun hu=>k444 hu p5 p3 a0 p4 p6 p7)
   let p9:=fun hu=>k501 hu
   let p10:=fun hu=>k504 a2 hu
   let p11:=fun hu=>k447 hu p10 p5 a0 p6
   let p12:=fun hu=>k506 hu
   let p13:=fun hu=>k445 hu p5 p10
   let p14:=fun hu=>k454 hu p3 a0 p4 p9 p11 p12 p13 p5
   k455 p8 p14 p3 p4 p9 p11 p12 p13
  have k509:c 38 = 2 → c 44 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k214 hu a1
   let p1:=nn (fun hu=>k508 hu a0 a1)
   let p2:=fun hu=>k158 hu p1
   let p3:=fun hu=>k157 hu a0
   let p4:=nn (fun hu=>k14 p2 hu p3)
   let p5:=fun hu=>k150 p4 hu
   let p6:=fun hu=>k275 p1 hu
   let p7:=fun hu=>k292 hu
   let p8:=nn (fun hu=>k70 p6 p7 hu)
   let p9:=fun hu=>k218 hu p8
   k28 p0 p5 p9
  have k510:c 39 ≠ 2 → c 44 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k501 hu
   let p1:=nn (fun hu=>k55 p0 hu a0)
   let p2:=fun hu=>k499 hu
   let p3:=nn (fun hu=>k309 p1 hu p2)
   let p4:=fun hu=>k225 hu a1
   let p5:=fun hu=>k214 hu a1
   let p6:=nn (fun hu=>k495 p5 hu)
   let p7:=fun hu=>k509 hu a1
   let p8:=nn (fun hu=>k363 p6 hu p7)
   let p9:=fun hu=>k167 p8 hu
   let p10:=fun hu=>k282 hu
   let p11:=nn (fun hu=>k19 p9 p10 hu)
   let p12:=fun hu=>k185 p11 hu
   let p13:=fun hu=>k407 hu p12
   let p14:=nn (fun hu=>k30 p4 p13 hu)
   let p15:=fun hu=>k272 hu a1
   let p16:=fun hu=>k270 p1 hu
   let p17:=fun hu=>k506 hu
   let p18:=nn (fun hu=>k62 hu p16 p17)
   let p19:=fun hu=>k266 hu p18
   let p20:=nn (fun hu=>k455 p3 a0 p14 p15 p0 p19 p17 hu)
   let p21:=fun hu=>k476 hu p14 p15
   let p22:=fun hu=>k504 a1 hu
   k445 p20 p21 p22
  have k511:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k500 hu
   let p1:=fun hu=>k509 hu a0
   let p2:=nn (fun hu=>k52 p0 hu p1)
   let p3:=fun hu=>k255 hu p2
   let p4:=nn (fun hu=>k510 hu a0)
   let p5:=fun hu=>k259 hu p4
   let p6:=nn (fun hu=>k44 hu p3 p5)
   let p7:=fun hu=>k225 hu a0
   let p8:=fun hu=>k214 hu a0
   let p9:=nn (fun hu=>k495 p8 hu)
   let p10:=nn (fun hu=>k363 p9 hu p1)
   let p11:=fun hu=>k167 p10 hu
   let p12:=fun hu=>k282 hu
   let p13:=nn (fun hu=>k19 p11 p12 hu)
   let p14:=fun hu=>k185 p13 hu
   let p15:=fun hu=>k407 hu p14
   let p16:=nn (fun hu=>k30 p7 p15 hu)
   let p17:=fun hu=>k272 hu a0
   let p18:=nn (fun hu=>k507 p6 hu p16 p5 p17)
   let p19:=fun hu=>k476 hu p16 p17
   let p20:=fun hu=>k504 a0 hu
   k445 p18 p19 p20
  have k512:c 44 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k511 hu
   let p1:=fun hu=>k464 hu
   k65 p0 p1 a0
  have k513:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k216 a0 hu
   k512 p0
  have k514:c 34 = 2 → False :=fun a0=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=fun hu=>k46 hu a0
   let p2:=nn (fun hu=>k505 hu p1)
   k510 p0 p2
  have k515:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k255 hu a0
   let p1:=nn (fun hu=>k505 hu p0)
   k511 p1
  have k516:c 39 = 1 → False :=fun a0=>
   let p0:=fun hu=>k58 a0 hu
   let p1:=fun hu=>k258 hu a0
   let p2:=nn (fun hu=>k505 hu p1)
   k510 p0 p2
  have k517:c 43 = 1 → False :=fun a0=>
   let p0:=fun hu=>k261 hu a0
   let p1:=nn (fun hu=>k505 hu p0)
   k511 p1
  have k518:c 38 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k500 hu
   let p1:=fun hu=>k515 hu
   k52 p0 p1 a0
  have k519:c 24 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k464 hu
   let p1:=fun hu=>k511 hu
   let p2:=nn (fun hu=>k518 hu)
   k432 p0 p1 a0 p2
  have k520:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k217 hu a0
   k519 p0
  have k521:c 46 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k520 hu
   let p1:=fun hu=>k292 hu
   k70 p0 p1 a0
  have k522:c 43 = 2 → False :=fun a0=>
   let p0:=fun hu=>k276 a0 hu
   k521 p0
  have k523:c 45 = 2 → False :=fun a0=>
   let p0:=fun hu=>k332 a0 hu
   k521 p0
  have k524:c 43 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k517 hu
   let p1:=fun hu=>k522 hu
   k64 a0 p0 p1
  have k525:c 18 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k524 hu)
   let p1:=fun hu=>k501 hu
   let p2:=fun hu=>k514 hu
   k337 p0 p1 p2 a0
  have k526:c 16 = 0 → False :=fun a0=>
   let p0:=fun hu=>k186 a0 hu
   k525 p0
  have k527:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k200 hu a0
   k525 p0
  have k528:c 5 = 0 → False :=fun a0=>
   let p0:=fun hu=>k523 hu
   let p1:=fun hu=>k434 hu
   let p2:=fun hu=>k100 a0 hu
   let p3:=fun hu=>k436 hu
   let p4:=nn (fun hu=>k15 p2 p3 hu)
   let p5:=fun hu=>k166 p4 hu
   let p6:=fun hu=>k326 hu p1 p5
   let p7:=fun hu=>k511 hu
   let p8:=fun hu=>k513 hu
   let p9:=fun hu=>k401 hu p6 p7 p8
   k437 a0 p0 p9
  have k529:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k528 hu
   let p1:=fun hu=>k527 hu
   let p2:=fun hu=>k516 hu
   let p3:=fun hu=>k523 hu
   let p4:=fun hu=>k513 hu
   let p5:=fun hu=>k511 hu
   k439 a0 p0 p1 p2 p3 p4 p5
  have k530:c 16 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k526 hu
   let p1:=fun hu=>k529 hu
   k20 p0 a0 p1
  have k531:c 29 = 1 → False :=fun a0=>
   let p0:=fun hu=>k190 hu a0
   k530 p0
  have k532:c 30 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k530 hu)
   let p1:=fun hu=>k523 hu
   let p2:=fun hu=>k531 hu
   let p3:=fun hu=>k434 hu
   let p4:=nn (fun hu=>k35 hu p2 p3)
   let p5:=fun hu=>k161 hu p4
   let p6:=fun hu=>k351 hu p5 p3
   let p7:=fun hu=>k511 hu
   let p8:=fun hu=>k513 hu
   let p9:=fun hu=>k401 hu p6 p7 p8
   k435 p0 p1 p9
  have k533:c 30 ≠ 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k530 hu)
   let p1:=fun hu=>k523 hu
   k435 p0 p1 a0
  have k534:False :=
   let p0:=nn (fun hu=>k533 hu)
   let p1:=nn (fun hu=>k532 hu)
   k37 p0 p1
  exact k534
