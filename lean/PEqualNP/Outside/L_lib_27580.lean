import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27580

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

end PEqualNP.Outside.L_lib_27580

open PEqualNP.Outside.L_lib_27580 in
theorem PEqualNP.Outside.L_lib_27580 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 6), (0, 14), (0, 31), (1, 15), (1, 26), (1, 34), (2, 5), (2, 8), (2, 9), (2, 33), (3, 6), (3, 23), (3, 31), (3, 45), (4, 22), (4, 39), (5, 19), (5, 34), (6, 27), (6, 35), (7, 17), (7, 25), (7, 37), (7, 41), (8, 19), (8, 24), (8, 30), (9, 21), (9, 34), (10, 28), (10, 35), (10, 39), (11, 26), (11, 32), (11, 34), (12, 21), (12, 34), (12, 36), (13, 18), (13, 20), (13, 29), (13, 30), (14, 35), (14, 39), (15, 16), (15, 38), (15, 42), (16, 18), (16, 26), (16, 39), (17, 23), (17, 28), (17, 45), (18, 36), (18, 42), (19, 38), (19, 42), (20, 34), (20, 46), (21, 33), (21, 41), (22, 31), (22, 37), (22, 41), (23, 43), (23, 44), (24, 32), (24, 33), (24, 46), (25, 28), (25, 39), (26, 40), (27, 43), (27, 44), (27, 45), (28, 43), (29, 34), (29, 36), (30, 42), (30, 46), (31, 44), (32, 40), (32, 47), (33, 40), (34, 38), (34, 47), (35, 43), (36, 39), (37, 44), (37, 45), (39, 40), (46, 47)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 5) (col0 34) (col0 n)
  have h : ∀ e ∈ [(0, 4), (0, 6), (0, 14), (0, 31), (1, 15), (1, 26), (1, 34), (2, 5), (2, 8), (2, 9), (2, 33), (3, 6), (3, 23), (3, 31), (3, 45), (4, 22), (4, 39), (5, 19), (5, 34), (6, 27), (6, 35), (7, 17), (7, 25), (7, 37), (7, 41), (8, 19), (8, 24), (8, 30), (9, 21), (9, 34), (10, 28), (10, 35), (10, 39), (11, 26), (11, 32), (11, 34), (12, 21), (12, 34), (12, 36), (13, 18), (13, 20), (13, 29), (13, 30), (14, 35), (14, 39), (15, 16), (15, 38), (15, 42), (16, 18), (16, 26), (16, 39), (17, 23), (17, 28), (17, 45), (18, 36), (18, 42), (19, 38), (19, 42), (20, 34), (20, 46), (21, 33), (21, 41), (22, 31), (22, 37), (22, 41), (23, 43), (23, 44), (24, 32), (24, 33), (24, 46), (25, 28), (25, 39), (26, 40), (27, 43), (27, 44), (27, 45), (28, 43), (29, 34), (29, 36), (30, 42), (30, 46), (31, 44), (32, 40), (32, 47), (33, 40), (34, 38), (34, 47), (35, 43), (36, 39), (37, 44), (37, 45), (39, 40), (46, 47)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 5) (col0 34) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 5 = 0 := perm_left (col0 5) (col0 34)
  have cv0 : c 34 = 1 := perm_right (col0 5) (col0 34) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have k0 : c 5 ≠ 0 → False := fun h => h cu0
  have k1 : c 34 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 0 = 0 → c 0 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k4 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k5 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k6 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k7 : c 3 = 0 → c 3 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k8 : c 3 = 1 → c 3 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k9 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k10 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k11 : c 6 = 0 → c 6 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k12 : c 6 = 1 → c 6 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k13 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k14 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k16 : c 8 = 1 → c 8 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k17 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k18 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k19 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k20 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k21 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k22 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k23 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k24 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k25 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k26 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k27 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k28 : c 18 = 1 → c 18 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k29 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k30 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k31 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k32 : c 21 = 0 → c 21 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k33 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k34 : c 22 = 0 → c 22 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k35 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k36 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k37 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k38 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k39 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k40 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k41 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k42 : c 28 = 1 → c 28 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k43 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k44 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k45 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k46 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k47 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k48 : c 33 = 1 → c 33 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k49 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k50 : c 35 = 0 → c 35 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k51 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k52 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k53 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k54 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k55 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k56 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k57 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k58 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k59 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k60 : c 41 = 0 → c 41 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k61 : c 41 = 1 → c 41 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k63 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k64 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k65 : c 44 = 0 → c 44 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k66 : c 44 = 0 → c 44 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k67 : c 45 ≠ 0 → c 45 ≠ 1 → c 45 ≠ 2 → False := fun h0 h1 h2 => fc (c 45) h0 h1 h2
  have k68 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k69 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k70 : c 21 = 1 → c 41 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k71 : c 21 = 2 → c 41 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k72 : c 2 = 1 → c 33 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k73 : c 2 = 2 → c 33 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k74 : c 14 = 1 → c 39 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k75 : c 14 = 2 → c 39 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k76 : c 0 = 0 → c 6 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k77 : c 0 = 1 → c 6 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k78 : c 0 = 2 → c 6 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k79 : c 23 = 0 → c 44 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k80 : c 23 = 1 → c 44 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k81 : c 23 = 2 → c 44 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k82 : c 21 = 0 → c 33 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k83 : c 21 = 1 → c 33 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k84 : c 21 = 2 → c 33 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k85 : c 4 = 0 → c 22 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k86 : c 4 = 1 → c 22 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k87 : c 4 = 2 → c 22 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k88 : c 8 = 0 → c 24 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k89 : c 8 = 1 → c 24 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k90 : c 8 = 2 → c 24 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k91 : c 13 = 0 → c 30 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k92 : c 13 = 1 → c 30 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k93 : c 13 = 2 → c 30 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k94 : c 10 = 1 → c 39 = 1 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k95 : c 10 = 2 → c 39 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k96 : c 15 = 0 → c 42 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k97 : c 15 = 1 → c 42 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k98 : c 15 = 2 → c 42 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k99 : c 16 = 0 → c 39 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k100 : c 16 = 1 → c 39 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k101 : c 16 = 2 → c 39 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k102 : c 27 = 0 → c 43 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k103 : c 27 = 1 → c 43 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k104 : c 27 = 2 → c 43 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k105 : c 6 = 0 → c 27 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k106 : c 6 = 1 → c 27 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k107 : c 6 = 2 → c 27 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k108 : c 22 = 0 → c 31 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k109 : c 22 = 1 → c 31 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k110 : c 22 = 2 → c 31 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k111 : c 20 = 1 → c 34 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k112 : c 20 = 0 → c 46 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k113 : c 20 = 2 → c 46 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k114 : c 26 = 0 → c 40 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k115 : c 26 = 1 → c 40 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k116 : c 26 = 2 → c 40 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k117 : c 32 = 0 → c 40 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k118 : c 32 = 1 → c 40 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k119 : c 32 = 2 → c 40 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k120 : c 17 = 0 → c 23 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k121 : c 17 = 1 → c 23 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k122 : c 17 = 2 → c 23 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k123 : c 17 = 0 → c 28 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k124 : c 17 = 1 → c 28 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k125 : c 17 = 2 → c 28 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k126 : c 36 = 0 → c 39 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k127 : c 36 = 1 → c 39 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k128 : c 36 = 2 → c 39 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k129 : c 29 = 0 → c 36 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k130 : c 29 = 2 → c 36 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k131 : c 23 = 0 → c 43 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k132 : c 23 = 1 → c 43 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k133 : c 23 = 2 → c 43 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k134 : c 11 = 0 → c 26 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k135 : c 11 = 2 → c 26 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k136 : c 2 = 1 → c 8 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k137 : c 2 = 2 → c 8 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k138 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k139 : c 27 = 0 → c 44 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k140 : c 27 = 1 → c 44 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k141 : c 27 = 2 → c 44 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k142 : c 10 = 0 → c 28 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k143 : c 10 = 1 → c 28 = 1 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k144 : c 10 = 2 → c 28 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k145 : c 15 = 1 → c 16 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k146 : c 15 = 2 → c 16 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k147 : c 29 = 1 → c 34 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k148 : c 22 = 0 → c 37 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k149 : c 22 = 1 → c 37 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k150 : c 22 = 2 → c 37 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k151 : c 13 = 0 → c 29 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k152 : c 13 = 2 → c 29 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k153 : c 39 = 0 → c 40 = 0 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k154 : c 39 = 1 → c 40 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k155 : c 39 = 2 → c 40 = 2 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k156 : c 16 = 0 → c 26 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k157 : c 16 = 1 → c 26 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k158 : c 16 = 2 → c 26 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k159 : c 30 = 0 → c 46 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k160 : c 30 = 1 → c 46 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k161 : c 30 = 2 → c 46 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k162 : c 3 = 0 → c 23 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k163 : c 3 = 1 → c 23 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k164 : c 3 = 2 → c 23 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k165 : c 12 = 0 → c 21 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k166 : c 12 = 2 → c 21 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k167 : c 7 = 0 → c 37 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k168 : c 7 = 1 → c 37 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k169 : c 7 = 2 → c 37 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k170 : c 13 = 0 → c 18 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k171 : c 13 = 1 → c 18 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k172 : c 13 = 2 → c 18 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k173 : c 13 = 0 → c 20 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k174 : c 13 = 2 → c 20 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k175 : c 24 = 0 → c 32 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k176 : c 24 = 1 → c 32 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k177 : c 24 = 2 → c 32 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k178 : c 19 = 2 → c 38 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k179 : c 18 = 0 → c 42 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k180 : c 18 = 1 → c 42 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k181 : c 18 = 2 → c 42 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k182 : c 2 = 0 → c 5 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k183 : c 11 = 0 → c 32 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k184 : c 11 = 2 → c 32 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k185 : c 28 = 0 → c 43 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k186 : c 28 = 1 → c 43 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k187 : c 28 = 2 → c 43 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k188 : c 15 = 0 → c 38 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k189 : c 0 = 0 → c 14 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k190 : c 0 = 1 → c 14 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k191 : c 0 = 2 → c 14 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k192 : c 4 = 1 → c 39 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k193 : c 4 = 2 → c 39 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k194 : c 12 = 0 → c 36 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k195 : c 12 = 2 → c 36 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k196 : c 25 = 0 → c 28 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k197 : c 25 = 1 → c 28 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k198 : c 25 = 2 → c 28 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k199 : c 7 = 0 → c 25 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k200 : c 7 = 1 → c 25 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k201 : c 7 = 2 → c 25 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k202 : c 24 = 0 → c 33 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k203 : c 24 = 1 → c 33 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k204 : c 24 = 2 → c 33 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k205 : c 7 = 0 → c 41 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k206 : c 7 = 1 → c 41 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k207 : c 7 = 2 → c 41 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k208 : c 1 = 0 → c 26 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k209 : c 1 = 2 → c 26 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k210 : c 1 = 1 → c 34 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k211 : c 7 = 0 → c 17 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k212 : c 7 = 1 → c 17 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k213 : c 7 = 2 → c 17 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k214 : c 16 = 0 → c 18 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k215 : c 16 = 1 → c 18 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k216 : c 16 = 2 → c 18 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k217 : c 34 = 1 → c 38 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k218 : c 2 = 2 → c 9 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k219 : c 34 = 1 → c 47 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k220 : c 14 = 0 → c 35 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k221 : c 14 = 1 → c 35 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k222 : c 14 = 2 → c 35 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k223 : c 46 = 0 → c 47 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k224 : c 46 = 2 → c 47 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k225 : c 6 = 0 → c 35 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k226 : c 6 = 1 → c 35 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k227 : c 6 = 2 → c 35 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k228 : c 0 = 0 → c 4 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k229 : c 0 = 1 → c 4 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k230 : c 0 = 2 → c 4 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k231 : c 37 = 0 → c 44 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k232 : c 37 = 1 → c 44 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k233 : c 37 = 2 → c 44 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k234 : c 19 = 1 → c 42 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k235 : c 19 = 2 → c 42 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k236 : c 35 = 0 → c 43 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k237 : c 35 = 1 → c 43 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k238 : c 35 = 2 → c 43 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k239 : c 17 = 0 → c 45 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k240 : c 17 = 1 → c 45 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k241 : c 17 = 2 → c 45 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k242 : c 33 = 0 → c 40 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k243 : c 33 = 1 → c 40 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k244 : c 33 = 2 → c 40 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k245 : c 8 = 1 → c 19 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k246 : c 8 = 2 → c 19 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k247 : c 25 = 0 → c 39 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k248 : c 25 = 1 → c 39 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k249 : c 25 = 2 → c 39 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k250 : c 30 = 0 → c 42 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k251 : c 30 = 1 → c 42 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k252 : c 30 = 2 → c 42 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k253 : c 22 = 0 → c 41 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k254 : c 22 = 1 → c 41 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k255 : c 22 = 2 → c 41 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k256 : c 9 = 1 → c 34 = 1 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k257 : c 8 = 0 → c 30 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k258 : c 8 = 1 → c 30 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k259 : c 8 = 2 → c 30 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k260 : c 32 = 0 → c 47 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k261 : c 32 = 2 → c 47 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k262 : c 37 = 0 → c 45 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k263 : c 37 = 1 → c 45 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k264 : c 37 = 2 → c 45 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k265 : c 1 = 0 → c 15 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k266 : c 1 = 2 → c 15 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k267 : c 18 = 0 → c 36 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k268 : c 18 = 1 → c 36 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k269 : c 18 = 2 → c 36 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k270 : c 27 = 0 → c 45 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k271 : c 27 = 1 → c 45 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k272 : c 27 = 2 → c 45 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k273 : c 3 = 0 → c 6 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k274 : c 3 = 1 → c 6 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k275 : c 3 = 2 → c 6 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k276 : c 24 = 0 → c 46 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k277 : c 24 = 1 → c 46 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k278 : c 24 = 2 → c 46 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k279 : c 3 = 0 → c 31 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k280 : c 3 = 1 → c 31 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k281 : c 3 = 2 → c 31 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k282 : c 5 = 0 → c 19 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k283 : c 9 = 0 → c 21 = 0 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k284 : c 10 = 0 → c 35 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k285 : c 10 = 1 → c 35 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k286 : c 10 = 2 → c 35 = 2 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k287 : c 11 = 1 → c 34 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k288 : c 0 = 0 → c 31 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k289 : c 0 = 1 → c 31 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k290 : c 0 = 2 → c 31 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k291 : c 3 = 0 → c 45 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k292 : c 3 = 1 → c 45 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k293 : c 3 = 2 → c 45 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k294 : c 31 = 0 → c 44 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k295 : c 31 = 1 → c 44 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k296 : c 31 = 2 → c 44 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k297:c 20 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k111 a0 p0
  have k298:c 12 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k138 a0 p0
  have k299:c 29 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k147 a0 p0
  have k300:c 2 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k182 a0 p0
  have k301:c 1 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k210 a0 p0
  have k302:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k217 p0 a0
  have k303:c 47 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k219 p0 a0
  have k304:c 9 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k256 a0 p0
  have k305:c 19 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k282 p0 a0
  have k306:c 11 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k287 a0 p0
  have k307:c 37 = 1 → c 41 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k149 hu a0
   let p1:=fun hu=>k255 hu a1
   let p2:=nn (fun hu=>k33 hu p0 p1)
   let p3:=fun hu=>k108 p2 hu
   let p4:=fun hu=>k296 hu a2
   let p5:=nn (fun hu=>k45 p3 hu p4)
   let p6:=fun hu=>k280 hu p5
   let p7:=fun hu=>k293 hu a3
   let p8:=nn (fun hu=>k6 hu p6 p7)
   let p9:=fun hu=>k168 hu a0
   let p10:=fun hu=>k207 hu a1
   let p11:=nn (fun hu=>k13 hu p9 p10)
   let p12:=fun hu=>k211 p11 hu
   let p13:=fun hu=>k241 hu a3
   let p14:=nn (fun hu=>k25 p12 hu p13)
   let p15:=fun hu=>k121 p14 hu
   let p16:=fun hu=>k81 hu a2
   let p17:=nn (fun hu=>k35 hu p15 p16)
   k162 p8 p17
  have k308:c 41 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k307 hu a0 a1 a2
   let p1:=fun hu=>k233 hu a1
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k148 hu p2
   let p4:=fun hu=>k255 hu a0
   let p5:=nn (fun hu=>k33 p3 hu p4)
   let p6:=fun hu=>k109 p5 hu
   let p7:=fun hu=>k296 hu a1
   let p8:=nn (fun hu=>k45 hu p6 p7)
   let p9:=fun hu=>k279 hu p8
   let p10:=fun hu=>k293 hu a2
   let p11:=nn (fun hu=>k6 p9 hu p10)
   let p12:=fun hu=>k167 hu p2
   let p13:=fun hu=>k207 hu a0
   let p14:=nn (fun hu=>k13 p12 hu p13)
   let p15:=fun hu=>k212 p14 hu
   let p16:=fun hu=>k241 hu a2
   let p17:=nn (fun hu=>k25 hu p15 p16)
   let p18:=fun hu=>k120 p17 hu
   let p19:=fun hu=>k81 hu a1
   let p20:=nn (fun hu=>k35 p18 hu p19)
   k163 p11 p20
  have k309:c 31 = 0 → c 7 ≠ 0 → c 39 ≠ 0 → c 43 = 2 → c 23 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k288 hu a0
   let p1:=fun hu=>k279 hu a0
   let p2:=fun hu=>k293 hu a5
   let p3:=nn (fun hu=>k6 p1 hu p2)
   let p4:=fun hu=>k163 p3 hu
   let p5:=nn (fun hu=>k35 hu p4 a4)
   let p6:=fun hu=>k120 hu p5
   let p7:=fun hu=>k241 hu a5
   let p8:=nn (fun hu=>k25 p6 hu p7)
   let p9:=fun hu=>k124 p8 hu
   let p10:=fun hu=>k187 hu a3
   let p11:=nn (fun hu=>k41 hu p9 p10)
   let p12:=fun hu=>k142 hu p11
   let p13:=fun hu=>k196 hu p11
   let p14:=fun hu=>k212 hu p8
   let p15:=nn (fun hu=>k13 a1 p14 hu)
   let p16:=fun hu=>k201 p15 hu
   let p17:=nn (fun hu=>k38 p13 hu p16)
   let p18:=fun hu=>k248 p17 hu
   let p19:=nn (fun hu=>k55 a2 p18 hu)
   let p20:=fun hu=>k95 hu p19
   let p21:=nn (fun hu=>k18 p12 hu p20)
   let p22:=fun hu=>k285 p21 hu
   let p23:=fun hu=>k238 hu a3
   let p24:=nn (fun hu=>k49 hu p22 p23)
   let p25:=fun hu=>k220 hu p24
   let p26:=fun hu=>k75 hu p19
   let p27:=nn (fun hu=>k22 p25 hu p26)
   let p28:=fun hu=>k190 hu p27
   let p29:=fun hu=>k225 hu p24
   let p30:=fun hu=>k274 p3 hu
   let p31:=nn (fun hu=>k10 p29 p30 hu)
   let p32:=fun hu=>k78 hu p31
   k2 p0 p28 p32
  have k310:c 39 = 2 → c 10 ≠ 1 → c 6 ≠ 0 → c 0 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k95 hu a0
   let p1:=nn (fun hu=>k18 hu a1 p0)
   let p2:=fun hu=>k284 p1 hu
   let p3:=nn (fun hu=>k49 p2 hu a4)
   let p4:=fun hu=>k221 hu p3
   let p5:=fun hu=>k75 hu a0
   let p6:=nn (fun hu=>k22 hu p4 p5)
   let p7:=fun hu=>k189 hu p6
   let p8:=fun hu=>k226 hu p3
   let p9:=nn (fun hu=>k10 a2 p8 hu)
   let p10:=fun hu=>k78 hu p9
   k2 p7 a3 p10
  have k311:c 36 = 0 → c 13 ≠ 0 → c 18 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k267 hu a0
   let p1:=nn (fun hu=>k26 p0 hu a2)
   let p2:=fun hu=>k171 hu p1
   let p3:=fun hu=>k129 hu a0
   let p4:=fun hu=>k299 hu
   let p5:=nn (fun hu=>k43 p3 p4 hu)
   let p6:=fun hu=>k152 hu p5
   k21 a1 p2 p6
  have k312:c 31 = 1 → c 36 ≠ 0 → c 39 ≠ 0 → c 21 ≠ 2 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k280 hu a0
   let p1:=fun hu=>k293 hu a6
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k162 p2 hu
   let p4:=fun hu=>k81 hu a5
   let p5:=nn (fun hu=>k35 p3 hu p4)
   let p6:=fun hu=>k121 hu p5
   let p7:=fun hu=>k241 hu a6
   let p8:=nn (fun hu=>k25 hu p6 p7)
   let p9:=fun hu=>k123 p8 hu
   let p10:=fun hu=>k187 hu a4
   let p11:=nn (fun hu=>k41 p9 hu p10)
   let p12:=fun hu=>k143 hu p11
   let p13:=fun hu=>k273 p2 hu
   let p14:=fun hu=>k289 hu a0
   let p15:=fun hu=>k238 hu a4
   let p16:=fun hu=>k310 hu p12 p13 p14 p15
   let p17:=nn (fun hu=>k55 a2 hu p16)
   let p18:=fun hu=>k74 hu p17
   let p19:=fun hu=>k192 hu p17
   let p20:=fun hu=>k298 hu
   let p21:=fun hu=>k127 hu p17
   let p22:=nn (fun hu=>k51 a1 p21 hu)
   let p23:=fun hu=>k195 hu p22
   let p24:=nn (fun hu=>k20 hu p20 p23)
   let p25:=fun hu=>k165 p24 hu
   let p26:=nn (fun hu=>k31 p25 hu a3)
   let p27:=fun hu=>k70 p26 hu
   let p28:=fun hu=>k308 hu a5 a6
   let p29:=nn (fun hu=>k59 hu p27 p28)
   let p30:=fun hu=>k253 hu p29
   let p31:=fun hu=>k109 hu a0
   let p32:=nn (fun hu=>k33 p30 p31 hu)
   let p33:=fun hu=>k87 hu p32
   let p34:=nn (fun hu=>k9 hu p19 p33)
   let p35:=fun hu=>k228 hu p34
   let p36:=nn (fun hu=>k2 p35 p14 hu)
   let p37:=fun hu=>k191 p36 hu
   let p38:=nn (fun hu=>k22 hu p18 p37)
   let p39:=fun hu=>k220 p38 hu
   let p40:=fun hu=>k78 p36 hu
   let p41:=nn (fun hu=>k10 p13 hu p40)
   let p42:=fun hu=>k226 p41 hu
   k49 p39 p42 p15
  have k313:c 42 = 2 → c 43 = 2 → c 44 = 2 → c 45 = 2 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k160 hu a4
   let p1:=fun hu=>k252 hu a0
   let p2:=nn (fun hu=>k44 hu p0 p1)
   let p3:=fun hu=>k91 hu p2
   let p4:=fun hu=>k181 hu a0
   let p5:=fun hu=>k311 hu p3 p4
   let p6:=fun hu=>k277 hu a4
   let p7:=fun hu=>k257 hu p2
   let p8:=fun hu=>k305 hu
   let p9:=fun hu=>k235 hu a0
   let p10:=nn (fun hu=>k29 p8 hu p9)
   let p11:=fun hu=>k245 hu p10
   let p12:=nn (fun hu=>k15 p7 p11 hu)
   let p13:=fun hu=>k90 p12 hu
   let p14:=nn (fun hu=>k37 hu p6 p13)
   let p15:=fun hu=>k175 p14 hu
   let p16:=nn (fun hu=>k46 p15 hu a5)
   let p17:=fun hu=>k118 p16 hu
   let p18:=fun hu=>k202 p14 hu
   let p19:=fun hu=>k300 hu
   let p20:=fun hu=>k137 hu p12
   let p21:=nn (fun hu=>k5 p19 hu p20)
   let p22:=fun hu=>k72 p21 hu
   let p23:=nn (fun hu=>k47 p18 p22 hu)
   let p24:=fun hu=>k244 p23 hu
   let p25:=nn (fun hu=>k58 hu p17 p24)
   let p26:=fun hu=>k153 hu p25
   let p27:=fun hu=>k84 hu p23
   let p28:=fun hu=>k312 hu p5 p26 p27 a1 a2 a3
   let p29:=fun hu=>k296 hu a2
   let p30:=nn (fun hu=>k45 hu p28 p29)
   let p31:=fun hu=>k81 hu a2
   let p32:=nn (fun hu=>k309 p30 hu p26 a1 p31 a3)
   let p33:=fun hu=>k205 p32 hu
   let p34:=fun hu=>k308 hu a2 a3
   let p35:=nn (fun hu=>k59 p33 hu p34)
   let p36:=fun hu=>k70 hu p35
   let p37:=nn (fun hu=>k31 hu p36 p27)
   let p38:=fun hu=>k165 hu p37
   let p39:=fun hu=>k298 hu
   let p40:=nn (fun hu=>k20 p38 p39 hu)
   let p41:=fun hu=>k195 p40 hu
   let p42:=nn (fun hu=>k51 p5 hu p41)
   let p43:=fun hu=>k268 hu p42
   let p44:=nn (fun hu=>k26 hu p43 p4)
   let p45:=fun hu=>k214 hu p44
   let p46:=fun hu=>k127 p42 hu
   let p47:=nn (fun hu=>k55 p26 p46 hu)
   let p48:=fun hu=>k101 hu p47
   let p49:=nn (fun hu=>k24 p45 hu p48)
   let p50:=fun hu=>k145 hu p49
   let p51:=fun hu=>k98 hu a0
   let p52:=nn (fun hu=>k23 hu p50 p51)
   let p53:=fun hu=>k265 hu p52
   let p54:=fun hu=>k301 hu
   let p55:=fun hu=>k114 hu p25
   let p56:=fun hu=>k157 p49 hu
   let p57:=nn (fun hu=>k39 p55 p56 hu)
   let p58:=fun hu=>k209 hu p57
   k4 p53 p54 p58
  have k314:c 31 = 0 → c 25 ≠ 2 → c 10 ≠ 2 → c 14 ≠ 2 → c 39 ≠ 0 → c 43 = 2 → c 23 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k288 hu a0
   let p1:=nn (fun hu=>k309 a0 hu a4 a5 a6 a7)
   let p2:=fun hu=>k211 p1 hu
   let p3:=fun hu=>k241 hu a7
   let p4:=nn (fun hu=>k25 p2 hu p3)
   let p5:=fun hu=>k124 p4 hu
   let p6:=fun hu=>k187 hu a5
   let p7:=nn (fun hu=>k41 hu p5 p6)
   let p8:=fun hu=>k142 hu p7
   let p9:=nn (fun hu=>k18 p8 hu a2)
   let p10:=fun hu=>k285 p9 hu
   let p11:=fun hu=>k238 hu a5
   let p12:=nn (fun hu=>k49 hu p10 p11)
   let p13:=fun hu=>k220 hu p12
   let p14:=nn (fun hu=>k22 p13 hu a3)
   let p15:=fun hu=>k190 hu p14
   let p16:=fun hu=>k225 hu p12
   let p17:=fun hu=>k279 hu a0
   let p18:=fun hu=>k293 hu a7
   let p19:=nn (fun hu=>k6 p17 hu p18)
   let p20:=fun hu=>k274 p19 hu
   let p21:=nn (fun hu=>k10 p16 p20 hu)
   let p22:=fun hu=>k78 hu p21
   k2 p0 p15 p22
  have k315:c 39 ≠ 0 → c 39 ≠ 1 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k55 a0 a1 hu)
   let p1:=fun hu=>k249 hu p0
   let p2:=fun hu=>k95 hu p0
   let p3:=fun hu=>k75 hu p0
   let p4:=fun hu=>k81 hu a3
   let p5:=fun hu=>k314 hu p1 p2 p3 a0 a2 p4 a4
   let p6:=fun hu=>k296 hu a3
   let p7:=nn (fun hu=>k45 p5 hu p6)
   let p8:=fun hu=>k280 hu p7
   let p9:=fun hu=>k293 hu a4
   let p10:=nn (fun hu=>k6 hu p8 p9)
   let p11:=fun hu=>k162 p10 hu
   let p12:=nn (fun hu=>k35 p11 hu p4)
   let p13:=fun hu=>k121 hu p12
   let p14:=fun hu=>k241 hu a4
   let p15:=nn (fun hu=>k25 hu p13 p14)
   let p16:=fun hu=>k273 p10 hu
   let p17:=fun hu=>k289 hu p7
   let p18:=fun hu=>k238 hu a2
   let p19:=nn (fun hu=>k310 p0 hu p16 p17 p18)
   let p20:=fun hu=>k143 p19 hu
   let p21:=fun hu=>k187 hu a2
   let p22:=nn (fun hu=>k41 hu p20 p21)
   k123 p15 p22
  have k316:c 26 = 2 → c 40 ≠ 0 → c 32 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k135 hu a0
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k183 p2 hu
   let p4:=fun hu=>k116 a0 hu
   let p5:=nn (fun hu=>k58 a1 hu p4)
   let p6:=fun hu=>k118 hu p5
   k46 p3 p6 a2
  have k317:c 42 = 1 → c 15 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k97 hu a0
   let p1:=nn (fun hu=>k23 hu p0 a1)
   let p2:=fun hu=>k188 p1 hu
   let p3:=fun hu=>k302 hu
   let p4:=fun hu=>k305 hu
   let p5:=fun hu=>k234 hu a0
   let p6:=nn (fun hu=>k29 p4 p5 hu)
   let p7:=fun hu=>k178 p6 hu
   k54 p2 p3 p7
  have k318:c 15 ≠ 2 → c 16 ≠ 0 → c 18 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k317 hu a0
   let p1:=nn (fun hu=>k62 hu p0 a3)
   let p2:=fun hu=>k96 hu p1
   let p3:=nn (fun hu=>k23 p2 hu a0)
   let p4:=fun hu=>k145 p3 hu
   let p5:=fun hu=>k179 hu p1
   let p6:=nn (fun hu=>k26 p5 a2 hu)
   let p7:=fun hu=>k216 hu p6
   k24 a1 p4 p7
  have k319:c 36 = 1 → c 42 ≠ 2 → c 43 = 2 → c 44 = 2 → c 45 = 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k127 a0 hu
   let p2:=nn (fun hu=>k315 hu p1 a2 a3 a4)
   let p3:=fun hu=>k99 hu p2
   let p4:=fun hu=>k268 hu a0
   let p5:=nn (fun hu=>k318 hu p3 p4 a1)
   let p6:=fun hu=>k266 hu p5
   let p7:=nn (fun hu=>k4 hu p0 p6)
   let p8:=fun hu=>k208 p7 hu
   let p9:=fun hu=>k146 p5 hu
   let p10:=nn (fun hu=>k24 p3 hu p9)
   let p11:=fun hu=>k157 p10 hu
   let p12:=fun hu=>k153 p2 hu
   let p13:=fun hu=>k316 hu p12 a5
   k39 p8 p11 p13
  have k320:c 14 = 0 → c 6 ≠ 0 → c 0 ≠ 1 → c 35 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k220 a0 hu
   let p1:=nn (fun hu=>k49 p0 hu a3)
   let p2:=fun hu=>k226 hu p1
   let p3:=fun hu=>k189 hu a0
   let p4:=nn (fun hu=>k2 p3 a2 hu)
   let p5:=fun hu=>k78 p4 hu
   k10 a1 p2 p5
  have k321:c 21 = 0 → c 33 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k82 a0 hu
   let p2:=nn (fun hu=>k47 p1 hu a1)
   let p3:=fun hu=>k72 hu p2
   let p4:=fun hu=>k283 hu a0
   let p5:=fun hu=>k304 hu
   let p6:=nn (fun hu=>k17 p4 p5 hu)
   let p7:=fun hu=>k218 hu p6
   k5 p0 p3 p7
  have k322:c 41 = 0 → c 39 ≠ 0 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k315 a1 hu a2 a3 a4)
   let p1:=fun hu=>k192 hu p0
   let p2:=fun hu=>k253 hu a0
   let p3:=fun hu=>k205 hu a0
   let p4:=fun hu=>k81 hu a3
   let p5:=fun hu=>k309 hu p3 a1 a2 p4 a4
   let p6:=fun hu=>k296 hu a3
   let p7:=nn (fun hu=>k45 p5 hu p6)
   let p8:=fun hu=>k109 hu p7
   let p9:=nn (fun hu=>k33 p2 p8 hu)
   let p10:=fun hu=>k87 hu p9
   let p11:=nn (fun hu=>k9 hu p1 p10)
   let p12:=fun hu=>k228 hu p11
   let p13:=fun hu=>k289 hu p7
   let p14:=fun hu=>k280 hu p7
   let p15:=fun hu=>k293 hu a4
   let p16:=nn (fun hu=>k6 hu p14 p15)
   let p17:=fun hu=>k273 p16 hu
   let p18:=fun hu=>k238 hu a2
   let p19:=fun hu=>k320 hu p17 p13 p18
   let p20:=fun hu=>k74 hu p0
   let p21:=nn (fun hu=>k22 p19 p20 hu)
   let p22:=fun hu=>k191 hu p21
   k2 p12 p13 p22
  have k323:c 8 = 2 → c 42 ≠ 2 → c 30 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=nn (fun hu=>k44 hu a2 p0)
   let p2:=fun hu=>k250 p1 hu
   let p3:=fun hu=>k305 hu
   let p4:=fun hu=>k246 a0 hu
   let p5:=nn (fun hu=>k29 p3 hu p4)
   let p6:=fun hu=>k234 p5 hu
   k62 p2 p6 a1
  have k324:c 36 = 2 → c 13 ≠ 2 → c 18 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k299 hu
   let p1:=fun hu=>k130 hu a0
   let p2:=nn (fun hu=>k43 hu p0 p1)
   let p3:=fun hu=>k151 hu p2
   let p4:=fun hu=>k269 hu a0
   let p5:=nn (fun hu=>k26 a2 hu p4)
   let p6:=fun hu=>k171 hu p5
   k21 p3 p6 a1
  have k325:c 33 = 2 → c 8 ≠ 2 → c 24 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k204 hu a0
   let p1:=nn (fun hu=>k37 hu a2 p0)
   let p2:=fun hu=>k88 hu p1
   let p3:=fun hu=>k300 hu
   let p4:=fun hu=>k73 hu a0
   let p5:=nn (fun hu=>k5 p3 hu p4)
   let p6:=fun hu=>k136 p5 hu
   k15 p2 p6 a1
  have k326:c 36 = 0 → c 21 ≠ 0 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k126 a0 hu
   let p1:=fun hu=>k322 hu p0 a2 a3 a4
   let p2:=fun hu=>k308 hu a3 a4
   let p3:=nn (fun hu=>k59 p1 hu p2)
   let p4:=fun hu=>k70 hu p3
   let p5:=fun hu=>k194 hu a0
   let p6:=fun hu=>k298 hu
   let p7:=nn (fun hu=>k20 p5 p6 hu)
   let p8:=fun hu=>k166 p7 hu
   k31 a1 p4 p8
  have k327:c 18 = 0 → c 42 ≠ 2 → c 43 = 2 → c 44 = 2 → c 45 = 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k214 hu a0
   let p2:=fun hu=>k27 a0 hu
   let p3:=nn (fun hu=>k318 hu p1 p2 a1)
   let p4:=fun hu=>k266 hu p3
   let p5:=nn (fun hu=>k4 hu p0 p4)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k146 p3 hu
   let p8:=nn (fun hu=>k24 p1 hu p7)
   let p9:=fun hu=>k157 p8 hu
   let p10:=nn (fun hu=>k39 p6 p9 hu)
   let p11:=fun hu=>k100 p8 hu
   let p12:=nn (fun hu=>k315 hu p11 a2 a3 a4)
   let p13:=fun hu=>k153 p12 hu
   k316 p10 p13 a5
  have k328:c 43 = 2 → c 44 = 2 → c 45 = 2 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k160 hu a3
   let p1:=fun hu=>k313 hu a0 a1 a2 a3 a4
   let p2:=fun hu=>k323 hu p1 p0
   let p3:=fun hu=>k277 hu a3
   let p4:=fun hu=>k325 hu p2 p3
   let p5:=fun hu=>k321 hu p4
   let p6:=fun hu=>k326 hu p5 a0 a1 a2
   let p7:=fun hu=>k319 hu p1 a0 a1 a2 a4
   let p8:=nn (fun hu=>k51 p6 p7 hu)
   let p9:=fun hu=>k327 hu p1 a0 a1 a2 a4
   let p10:=nn (fun hu=>k324 p8 hu p9)
   let p11:=fun hu=>k93 p10 hu
   let p12:=nn (fun hu=>k44 hu p0 p11)
   let p13:=fun hu=>k269 hu p8
   let p14:=nn (fun hu=>k26 p9 hu p13)
   let p15:=fun hu=>k180 p14 hu
   let p16:=nn (fun hu=>k62 hu p15 p1)
   k250 p12 p16
  have k329:c 18 = 1 → c 42 ≠ 2 → c 36 = 2 → c 30 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a1)
   let p2:=fun hu=>k250 hu p1
   let p3:=fun hu=>k27 hu a0
   let p4:=nn (fun hu=>k324 a2 hu p3)
   let p5:=fun hu=>k93 p4 hu
   k44 p2 a3 p5
  have k330:c 42 ≠ 2 → c 36 = 2 → c 30 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k329 hu a0 a1 a2
   let p2:=fun hu=>k269 hu a1
   let p3:=nn (fun hu=>k26 hu p1 p2)
   let p4:=fun hu=>k214 hu p3
   let p5:=nn (fun hu=>k318 hu p4 p1 a0)
   let p6:=fun hu=>k266 hu p5
   let p7:=nn (fun hu=>k4 hu p0 p6)
   let p8:=fun hu=>k208 p7 hu
   let p9:=fun hu=>k146 p5 hu
   let p10:=nn (fun hu=>k24 p4 hu p9)
   let p11:=fun hu=>k157 p10 hu
   let p12:=nn (fun hu=>k39 p8 p11 hu)
   let p13:=fun hu=>k100 p10 hu
   let p14:=fun hu=>k128 a1 hu
   let p15:=nn (fun hu=>k55 hu p13 p14)
   let p16:=fun hu=>k153 p15 hu
   k316 p12 p16 a3
  have k331:c 31 = 1 → c 4 ≠ 1 → c 22 ≠ 0 → c 43 ≠ 2 → c 23 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k280 hu a0
   let p1:=fun hu=>k293 hu a5
   let p2:=nn (fun hu=>k6 hu p0 p1)
   let p3:=fun hu=>k273 p2 hu
   let p4:=fun hu=>k109 hu a0
   let p5:=nn (fun hu=>k33 a2 p4 hu)
   let p6:=fun hu=>k87 hu p5
   let p7:=nn (fun hu=>k9 hu a1 p6)
   let p8:=fun hu=>k228 hu p7
   let p9:=fun hu=>k289 hu a0
   let p10:=nn (fun hu=>k2 p8 p9 hu)
   let p11:=fun hu=>k78 p10 hu
   let p12:=nn (fun hu=>k10 p3 hu p11)
   let p13:=fun hu=>k162 p2 hu
   let p14:=nn (fun hu=>k35 p13 hu a4)
   let p15:=fun hu=>k132 p14 hu
   let p16:=nn (fun hu=>k63 hu p15 a3)
   let p17:=fun hu=>k102 hu p16
   let p18:=fun hu=>k272 hu a5
   let p19:=nn (fun hu=>k40 p17 hu p18)
   k106 p12 p19
  have k332:c 36 = 2 → c 44 = 2 → c 45 = 2 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k277 hu a3
   let p1:=fun hu=>k160 hu a3
   let p2:=nn (fun hu=>k330 hu a0 p1 a4)
   let p3:=fun hu=>k252 hu p2
   let p4:=nn (fun hu=>k44 hu p1 p3)
   let p5:=fun hu=>k257 hu p4
   let p6:=fun hu=>k305 hu
   let p7:=fun hu=>k235 hu p2
   let p8:=nn (fun hu=>k29 p6 hu p7)
   let p9:=fun hu=>k245 hu p8
   let p10:=nn (fun hu=>k15 p5 p9 hu)
   let p11:=fun hu=>k90 p10 hu
   let p12:=nn (fun hu=>k37 hu p0 p11)
   let p13:=fun hu=>k175 p12 hu
   let p14:=nn (fun hu=>k46 p13 hu a4)
   let p15:=fun hu=>k118 p14 hu
   let p16:=fun hu=>k202 p12 hu
   let p17:=fun hu=>k300 hu
   let p18:=fun hu=>k137 hu p10
   let p19:=nn (fun hu=>k5 p17 hu p18)
   let p20:=fun hu=>k72 p19 hu
   let p21:=nn (fun hu=>k47 p16 p20 hu)
   let p22:=fun hu=>k244 p21 hu
   let p23:=nn (fun hu=>k58 hu p15 p22)
   let p24:=fun hu=>k153 hu p23
   let p25:=fun hu=>k128 a0 hu
   let p26:=nn (fun hu=>k55 p24 hu p25)
   let p27:=fun hu=>k192 hu p26
   let p28:=fun hu=>k298 hu
   let p29:=fun hu=>k195 hu a0
   let p30:=nn (fun hu=>k20 hu p28 p29)
   let p31:=fun hu=>k165 p30 hu
   let p32:=fun hu=>k84 hu p21
   let p33:=nn (fun hu=>k31 p31 hu p32)
   let p34:=fun hu=>k70 p33 hu
   let p35:=fun hu=>k308 hu a1 a2
   let p36:=nn (fun hu=>k59 hu p34 p35)
   let p37:=fun hu=>k253 hu p36
   let p38:=fun hu=>k328 hu a1 a2 a3 a4
   let p39:=fun hu=>k81 hu a1
   let p40:=fun hu=>k331 hu p27 p37 p38 p39 a2
   let p41:=fun hu=>k296 hu a1
   let p42:=nn (fun hu=>k45 hu p40 p41)
   let p43:=fun hu=>k279 hu p42
   let p44:=fun hu=>k293 hu a2
   let p45:=nn (fun hu=>k6 p43 hu p44)
   let p46:=fun hu=>k163 p45 hu
   let p47:=nn (fun hu=>k35 hu p46 p39)
   let p48:=fun hu=>k131 p47 hu
   let p49:=nn (fun hu=>k63 p48 hu p38)
   let p50:=fun hu=>k237 hu p49
   let p51:=fun hu=>k103 hu p49
   let p52:=fun hu=>k141 hu a1
   let p53:=nn (fun hu=>k40 hu p51 p52)
   let p54:=fun hu=>k105 hu p53
   let p55:=fun hu=>k274 p45 hu
   let p56:=nn (fun hu=>k10 p54 p55 hu)
   let p57:=fun hu=>k227 p56 hu
   let p58:=nn (fun hu=>k49 hu p50 p57)
   let p59:=fun hu=>k284 hu p58
   let p60:=fun hu=>k94 hu p26
   let p61:=fun hu=>k248 hu p26
   let p62:=fun hu=>k205 hu p36
   let p63:=fun hu=>k120 hu p47
   let p64:=fun hu=>k241 hu a2
   let p65:=nn (fun hu=>k25 p63 hu p64)
   let p66:=fun hu=>k212 hu p65
   let p67:=nn (fun hu=>k13 p62 p66 hu)
   let p68:=fun hu=>k201 p67 hu
   let p69:=nn (fun hu=>k38 hu p61 p68)
   let p70:=fun hu=>k196 p69 hu
   let p71:=fun hu=>k124 p65 hu
   let p72:=nn (fun hu=>k41 p70 p71 hu)
   let p73:=fun hu=>k144 hu p72
   k18 p59 p60 p73
  have k333:c 41 = 0 → c 39 = 1 → c 43 ≠ 2 → c 31 ≠ 2 → c 23 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k192 hu a1
   let p1:=fun hu=>k253 hu a0
   let p2:=fun hu=>k331 hu p0 p1 a2 a4 a5
   let p3:=nn (fun hu=>k45 hu p2 a3)
   let p4:=fun hu=>k279 hu p3
   let p5:=fun hu=>k293 hu a5
   let p6:=nn (fun hu=>k6 p4 hu p5)
   let p7:=fun hu=>k163 p6 hu
   let p8:=nn (fun hu=>k35 hu p7 a4)
   let p9:=fun hu=>k131 p8 hu
   let p10:=nn (fun hu=>k63 p9 hu a2)
   let p11:=fun hu=>k237 hu p10
   let p12:=fun hu=>k103 hu p10
   let p13:=fun hu=>k272 hu a5
   let p14:=nn (fun hu=>k40 hu p12 p13)
   let p15:=fun hu=>k105 hu p14
   let p16:=fun hu=>k274 p6 hu
   let p17:=nn (fun hu=>k10 p15 p16 hu)
   let p18:=fun hu=>k227 p17 hu
   let p19:=nn (fun hu=>k49 hu p11 p18)
   let p20:=fun hu=>k284 hu p19
   let p21:=fun hu=>k94 hu a1
   let p22:=fun hu=>k248 hu a1
   let p23:=fun hu=>k205 hu a0
   let p24:=fun hu=>k120 hu p8
   let p25:=fun hu=>k241 hu a5
   let p26:=nn (fun hu=>k25 p24 hu p25)
   let p27:=fun hu=>k212 hu p26
   let p28:=nn (fun hu=>k13 p23 p27 hu)
   let p29:=fun hu=>k201 p28 hu
   let p30:=nn (fun hu=>k38 hu p22 p29)
   let p31:=fun hu=>k196 p30 hu
   let p32:=fun hu=>k124 p26 hu
   let p33:=nn (fun hu=>k41 p31 p32 hu)
   let p34:=fun hu=>k144 hu p33
   k18 p20 p21 p34
  have k334:c 39 = 1 → c 36 ≠ 2 → c 43 ≠ 2 → c 41 ≠ 2 → c 31 ≠ 2 → c 23 ≠ 2 → c 45 = 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k51 hu p0 a1)
   let p2:=fun hu=>k160 hu a7
   let p3:=fun hu=>k333 hu a0 a2 a4 a5 a6
   let p4:=nn (fun hu=>k59 p3 hu a3)
   let p5:=fun hu=>k70 hu p4
   let p6:=fun hu=>k194 hu p1
   let p7:=fun hu=>k298 hu
   let p8:=nn (fun hu=>k20 p6 p7 hu)
   let p9:=fun hu=>k166 p8 hu
   let p10:=nn (fun hu=>k31 hu p5 p9)
   let p11:=nn (fun hu=>k321 p10 hu)
   let p12:=fun hu=>k277 hu a7
   let p13:=nn (fun hu=>k325 p11 hu p12)
   let p14:=fun hu=>k259 p13 hu
   let p15:=nn (fun hu=>k44 hu p2 p14)
   let p16:=fun hu=>k91 hu p15
   let p17:=nn (fun hu=>k323 p13 hu p2)
   let p18:=fun hu=>k181 hu p17
   k311 p1 p16 p18
  have k335:c 42 = 2 → c 39 ≠ 1 → c 36 ≠ 2 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k160 hu a3
   let p1:=fun hu=>k252 hu a0
   let p2:=nn (fun hu=>k44 hu p0 p1)
   let p3:=fun hu=>k91 hu p2
   let p4:=fun hu=>k181 hu a0
   let p5:=fun hu=>k311 hu p3 p4
   let p6:=nn (fun hu=>k51 p5 hu a2)
   let p7:=fun hu=>k268 hu p6
   let p8:=nn (fun hu=>k26 hu p7 p4)
   let p9:=fun hu=>k214 hu p8
   let p10:=fun hu=>k277 hu a3
   let p11:=fun hu=>k257 hu p2
   let p12:=fun hu=>k305 hu
   let p13:=fun hu=>k235 hu a0
   let p14:=nn (fun hu=>k29 p12 hu p13)
   let p15:=fun hu=>k245 hu p14
   let p16:=nn (fun hu=>k15 p11 p15 hu)
   let p17:=fun hu=>k90 p16 hu
   let p18:=nn (fun hu=>k37 hu p10 p17)
   let p19:=fun hu=>k175 p18 hu
   let p20:=nn (fun hu=>k46 p19 hu a4)
   let p21:=fun hu=>k118 p20 hu
   let p22:=fun hu=>k202 p18 hu
   let p23:=fun hu=>k300 hu
   let p24:=fun hu=>k137 hu p16
   let p25:=nn (fun hu=>k5 p23 hu p24)
   let p26:=fun hu=>k72 p25 hu
   let p27:=nn (fun hu=>k47 p22 p26 hu)
   let p28:=fun hu=>k244 p27 hu
   let p29:=nn (fun hu=>k58 hu p21 p28)
   let p30:=fun hu=>k153 hu p29
   let p31:=nn (fun hu=>k55 p30 a1 hu)
   let p32:=fun hu=>k101 hu p31
   let p33:=nn (fun hu=>k24 p9 hu p32)
   let p34:=fun hu=>k145 hu p33
   let p35:=fun hu=>k98 hu a0
   let p36:=nn (fun hu=>k23 hu p34 p35)
   let p37:=fun hu=>k265 hu p36
   let p38:=fun hu=>k301 hu
   let p39:=fun hu=>k114 hu p29
   let p40:=fun hu=>k157 p33 hu
   let p41:=nn (fun hu=>k39 p39 p40 hu)
   let p42:=fun hu=>k209 hu p41
   k4 p37 p38 p42
  have k336:c 31 = 0 → c 14 ≠ 2 → c 43 ≠ 2 → c 23 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k279 hu a0
   let p1:=fun hu=>k293 hu a4
   let p2:=nn (fun hu=>k6 p0 hu p1)
   let p3:=fun hu=>k163 p2 hu
   let p4:=nn (fun hu=>k35 hu p3 a3)
   let p5:=fun hu=>k131 p4 hu
   let p6:=nn (fun hu=>k63 p5 hu a2)
   let p7:=fun hu=>k237 hu p6
   let p8:=fun hu=>k103 hu p6
   let p9:=fun hu=>k272 hu a4
   let p10:=nn (fun hu=>k40 hu p8 p9)
   let p11:=fun hu=>k105 hu p10
   let p12:=fun hu=>k274 p2 hu
   let p13:=nn (fun hu=>k10 p11 p12 hu)
   let p14:=fun hu=>k227 p13 hu
   let p15:=nn (fun hu=>k49 hu p7 p14)
   let p16:=fun hu=>k220 hu p15
   let p17:=fun hu=>k288 hu a0
   let p18:=fun hu=>k78 hu p13
   let p19:=nn (fun hu=>k2 p17 hu p18)
   let p20:=fun hu=>k190 p19 hu
   k22 p16 p20 a1
  have k337:c 39 = 2 → c 43 ≠ 2 → c 31 ≠ 2 → c 23 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k75 hu a0
   let p1:=fun hu=>k336 hu p0 a1 a3 a4
   let p2:=nn (fun hu=>k45 p1 hu a2)
   let p3:=fun hu=>k280 hu p2
   let p4:=fun hu=>k293 hu a4
   let p5:=nn (fun hu=>k6 hu p3 p4)
   let p6:=fun hu=>k273 p5 hu
   let p7:=fun hu=>k289 hu p2
   let p8:=fun hu=>k162 p5 hu
   let p9:=nn (fun hu=>k35 p8 hu a3)
   let p10:=fun hu=>k132 p9 hu
   let p11:=nn (fun hu=>k63 hu p10 a1)
   let p12:=fun hu=>k102 hu p11
   let p13:=fun hu=>k272 hu a4
   let p14:=nn (fun hu=>k40 p12 hu p13)
   let p15:=fun hu=>k106 hu p14
   let p16:=nn (fun hu=>k10 p6 p15 hu)
   let p17:=fun hu=>k227 p16 hu
   let p18:=fun hu=>k320 hu p6 p7 p17
   let p19:=nn (fun hu=>k22 p18 hu p0)
   let p20:=fun hu=>k236 hu p11
   let p21:=nn (fun hu=>k49 p20 hu p17)
   k221 p19 p21
  have k338:c 15 = 2 → c 26 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k266 hu a0
   let p2:=nn (fun hu=>k4 hu p0 p1)
   let p3:=fun hu=>k208 p2 hu
   let p4:=fun hu=>k146 a0 hu
   let p5:=nn (fun hu=>k24 a2 hu p4)
   let p6:=fun hu=>k157 p5 hu
   k39 p3 p6 a1
  have k339:c 44 = 2 → c 45 = 2 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k332 hu a0 a1 a2 a3
   let p1:=fun hu=>k328 hu a0 a1 a2 a3
   let p2:=fun hu=>k308 hu a0 a1
   let p3:=fun hu=>k296 hu a0
   let p4:=fun hu=>k81 hu a0
   let p5:=fun hu=>k334 hu p0 p1 p2 p3 p4 a1 a2
   let p6:=fun hu=>k337 hu p1 p3 p4 a1
   let p7:=nn (fun hu=>k55 hu p5 p6)
   let p8:=fun hu=>k153 p7 hu
   let p9:=fun hu=>k316 hu p8 a3
   let p10:=fun hu=>k99 hu p7
   let p11:=fun hu=>k338 hu p9 p10
   let p12:=fun hu=>k126 hu p7
   let p13:=nn (fun hu=>k51 p12 hu p0)
   let p14:=fun hu=>k268 hu p13
   let p15:=fun hu=>k335 hu p5 p0 a2 a3
   k318 p11 p10 p14 p15
  have k340:c 36 ≠ 2 → c 39 = 0 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k153 a1 hu
   let p1:=fun hu=>k316 hu p0 a3
   let p2:=fun hu=>k99 hu a1
   let p3:=fun hu=>k338 hu p1 p2
   let p4:=fun hu=>k126 hu a1
   let p5:=nn (fun hu=>k51 p4 hu a0)
   let p6:=fun hu=>k268 hu p5
   let p7:=fun hu=>k56 a1 hu
   let p8:=fun hu=>k335 hu p7 a0 a2 a3
   k318 p3 p2 p6 p8
  have k341:c 39 = 0 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=fun hu=>k277 hu a1
   let p2:=fun hu=>k160 hu a1
   let p3:=nn (fun hu=>k340 hu a0 a1 a2)
   let p4:=nn (fun hu=>k330 hu p3 p2 a2)
   let p5:=fun hu=>k252 hu p4
   let p6:=nn (fun hu=>k44 hu p2 p5)
   let p7:=fun hu=>k257 hu p6
   let p8:=fun hu=>k305 hu
   let p9:=fun hu=>k235 hu p4
   let p10:=nn (fun hu=>k29 p8 hu p9)
   let p11:=fun hu=>k245 hu p10
   let p12:=nn (fun hu=>k15 p7 p11 hu)
   let p13:=fun hu=>k90 p12 hu
   let p14:=nn (fun hu=>k37 hu p1 p13)
   let p15:=fun hu=>k175 p14 hu
   let p16:=nn (fun hu=>k46 p15 hu a2)
   let p17:=fun hu=>k118 p16 hu
   let p18:=fun hu=>k202 p14 hu
   let p19:=fun hu=>k300 hu
   let p20:=fun hu=>k137 hu p12
   let p21:=nn (fun hu=>k5 p19 hu p20)
   let p22:=fun hu=>k72 p21 hu
   let p23:=nn (fun hu=>k47 p18 p22 hu)
   let p24:=fun hu=>k244 p23 hu
   k58 p0 p17 p24
  have k342:c 31 = 1 → c 7 ≠ 2 → c 23 ≠ 2 → c 43 ≠ 2 → c 4 ≠ 1 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k331 a0 a4 hu a3 a2 a5)
   let p1:=fun hu=>k148 p0 hu
   let p2:=fun hu=>k264 hu a5
   let p3:=nn (fun hu=>k53 p1 hu p2)
   let p4:=fun hu=>k168 hu p3
   let p5:=nn (fun hu=>k13 hu p4 a1)
   let p6:=fun hu=>k280 hu a0
   let p7:=fun hu=>k293 hu a5
   let p8:=nn (fun hu=>k6 hu p6 p7)
   let p9:=fun hu=>k162 p8 hu
   let p10:=nn (fun hu=>k35 p9 hu a2)
   let p11:=fun hu=>k121 hu p10
   let p12:=fun hu=>k241 hu a5
   let p13:=nn (fun hu=>k25 hu p11 p12)
   k211 p5 p13
  have k343:c 31 ≠ 2 → c 23 ≠ 2 → c 43 ≠ 2 → c 41 ≠ 1 → c 39 = 1 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k333 hu a4 a2 a0 a1 a5
   let p1:=nn (fun hu=>k59 p0 a3 hu)
   let p2:=fun hu=>k207 hu p1
   let p3:=fun hu=>k192 hu a4
   let p4:=fun hu=>k342 hu p2 a1 a2 p3 a5
   let p5:=nn (fun hu=>k45 hu p4 a0)
   let p6:=fun hu=>k108 hu p5
   let p7:=fun hu=>k255 hu p1
   let p8:=nn (fun hu=>k33 p6 hu p7)
   let p9:=fun hu=>k149 p8 hu
   let p10:=fun hu=>k264 hu a5
   let p11:=nn (fun hu=>k53 hu p9 p10)
   let p12:=fun hu=>k167 hu p11
   let p13:=nn (fun hu=>k13 p12 hu p2)
   let p14:=fun hu=>k294 p5 hu
   let p15:=fun hu=>k308 p1 hu a5
   let p16:=nn (fun hu=>k64 p14 hu p15)
   let p17:=fun hu=>k80 hu p16
   let p18:=nn (fun hu=>k35 hu p17 a1)
   let p19:=fun hu=>k120 hu p18
   let p20:=fun hu=>k241 hu a5
   let p21:=nn (fun hu=>k25 p19 hu p20)
   k212 p13 p21
  have k344:c 23 = 0 → c 7 ≠ 2 → c 44 ≠ 2 → c 37 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k120 hu a0
   let p1:=nn (fun hu=>k25 p0 hu a4)
   let p2:=fun hu=>k212 hu p1
   let p3:=nn (fun hu=>k13 hu p2 a1)
   let p4:=fun hu=>k79 a0 hu
   let p5:=nn (fun hu=>k64 p4 hu a2)
   let p6:=fun hu=>k232 hu p5
   let p7:=nn (fun hu=>k53 hu p6 a3)
   k167 p3 p7
  have k345:c 7 ≠ 2 → c 23 ≠ 2 → c 44 ≠ 2 → c 37 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k344 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k35 p0 hu a1)
   let p2:=fun hu=>k121 hu p1
   let p3:=nn (fun hu=>k25 hu p2 a4)
   let p4:=fun hu=>k211 hu p3
   let p5:=nn (fun hu=>k13 p4 hu a0)
   let p6:=fun hu=>k80 p1 hu
   let p7:=nn (fun hu=>k64 hu p6 a2)
   let p8:=fun hu=>k231 hu p7
   let p9:=nn (fun hu=>k53 p8 hu a3)
   k168 p5 p9
  have k346:c 44 = 1 → c 35 ≠ 0 → c 43 ≠ 2 → c 14 ≠ 1 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k140 hu a0
   let p1:=fun hu=>k272 hu a4
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k105 hu p2
   let p4:=fun hu=>k102 p2 hu
   let p5:=nn (fun hu=>k63 p4 hu a2)
   let p6:=fun hu=>k237 hu p5
   let p7:=nn (fun hu=>k49 a1 p6 hu)
   let p8:=fun hu=>k227 hu p7
   let p9:=nn (fun hu=>k10 p3 hu p8)
   let p10:=fun hu=>k274 hu p9
   let p11:=fun hu=>k293 hu a4
   let p12:=nn (fun hu=>k6 hu p10 p11)
   let p13:=fun hu=>k279 p12 hu
   let p14:=fun hu=>k295 hu a0
   let p15:=fun hu=>k222 hu p7
   let p16:=nn (fun hu=>k22 hu a3 p15)
   let p17:=fun hu=>k189 hu p16
   let p18:=fun hu=>k77 hu p9
   let p19:=nn (fun hu=>k2 p17 p18 hu)
   let p20:=fun hu=>k290 p19 hu
   k45 p13 p14 p20
  have k347:c 44 = 0 → c 22 ≠ 0 → c 4 ≠ 1 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k294 hu a0
   let p1:=fun hu=>k231 hu a0
   let p2:=fun hu=>k264 hu a3
   let p3:=nn (fun hu=>k53 p1 hu p2)
   let p4:=fun hu=>k149 hu p3
   let p5:=nn (fun hu=>k33 a1 p4 hu)
   let p6:=fun hu=>k110 p5 hu
   let p7:=nn (fun hu=>k45 p0 hu p6)
   let p8:=fun hu=>k280 hu p7
   let p9:=fun hu=>k293 hu a3
   let p10:=nn (fun hu=>k6 hu p8 p9)
   let p11:=fun hu=>k273 p10 hu
   let p12:=fun hu=>k139 hu a0
   let p13:=fun hu=>k272 hu a3
   let p14:=nn (fun hu=>k40 p12 hu p13)
   let p15:=fun hu=>k106 hu p14
   let p16:=fun hu=>k87 hu p5
   let p17:=nn (fun hu=>k9 hu a2 p16)
   let p18:=fun hu=>k228 hu p17
   let p19:=fun hu=>k289 hu p7
   let p20:=nn (fun hu=>k2 p18 p19 hu)
   let p21:=fun hu=>k78 p20 hu
   k10 p11 p15 p21
  have k348:c 41 = 0 → c 43 ≠ 2 → c 39 = 1 → c 44 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k205 hu a0
   let p1:=fun hu=>k253 hu a0
   let p2:=fun hu=>k192 hu a2
   let p3:=fun hu=>k347 hu p1 p2 a4
   let p4:=nn (fun hu=>k64 p3 hu a3)
   let p5:=fun hu=>k140 hu p4
   let p6:=fun hu=>k272 hu a4
   let p7:=nn (fun hu=>k40 hu p5 p6)
   let p8:=fun hu=>k102 p7 hu
   let p9:=nn (fun hu=>k63 p8 hu a1)
   let p10:=fun hu=>k186 hu p9
   let p11:=fun hu=>k74 hu a2
   let p12:=nn (fun hu=>k346 p4 hu a1 p11 a4)
   let p13:=fun hu=>k284 hu p12
   let p14:=fun hu=>k94 hu a2
   let p15:=nn (fun hu=>k18 p13 p14 hu)
   let p16:=fun hu=>k144 p15 hu
   let p17:=nn (fun hu=>k41 hu p10 p16)
   let p18:=fun hu=>k123 hu p17
   let p19:=fun hu=>k241 hu a4
   let p20:=nn (fun hu=>k25 p18 hu p19)
   let p21:=fun hu=>k212 hu p20
   let p22:=fun hu=>k196 hu p17
   let p23:=fun hu=>k248 hu a2
   let p24:=nn (fun hu=>k38 p22 p23 hu)
   let p25:=fun hu=>k201 hu p24
   k13 p0 p21 p25
  have k349:c 44 = 1 → c 7 ≠ 2 → c 43 ≠ 2 → c 39 = 1 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k232 hu a0
   let p1:=fun hu=>k264 hu a4
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k167 hu p2
   let p4:=nn (fun hu=>k13 p3 hu a1)
   let p5:=fun hu=>k212 p4 hu
   let p6:=fun hu=>k241 hu a4
   let p7:=nn (fun hu=>k25 hu p5 p6)
   let p8:=fun hu=>k140 hu a0
   let p9:=fun hu=>k272 hu a4
   let p10:=nn (fun hu=>k40 hu p8 p9)
   let p11:=fun hu=>k102 p10 hu
   let p12:=nn (fun hu=>k63 p11 hu a2)
   let p13:=fun hu=>k186 hu p12
   let p14:=fun hu=>k74 hu a3
   let p15:=nn (fun hu=>k346 a0 hu a2 p14 a4)
   let p16:=fun hu=>k284 hu p15
   let p17:=fun hu=>k94 hu a3
   let p18:=nn (fun hu=>k18 p16 p17 hu)
   let p19:=fun hu=>k144 p18 hu
   let p20:=nn (fun hu=>k41 hu p13 p19)
   k123 p7 p20
  have k350:c 43 ≠ 2 → c 41 ≠ 1 → c 39 = 1 → c 44 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k348 hu a0 a2 a3 a4
   let p1:=nn (fun hu=>k59 p0 a1 hu)
   let p2:=fun hu=>k207 hu p1
   let p3:=fun hu=>k349 hu p2 a0 a2 a4
   let p4:=nn (fun hu=>k64 hu p3 a3)
   let p5:=fun hu=>k139 hu p4
   let p6:=fun hu=>k272 hu a4
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k103 p7 hu
   let p9:=nn (fun hu=>k63 hu p8 a0)
   let p10:=fun hu=>k185 hu p9
   let p11:=fun hu=>k231 hu p4
   let p12:=fun hu=>k264 hu a4
   let p13:=nn (fun hu=>k53 p11 hu p12)
   let p14:=fun hu=>k168 hu p13
   let p15:=nn (fun hu=>k13 hu p14 p2)
   let p16:=fun hu=>k211 p15 hu
   let p17:=fun hu=>k241 hu a4
   let p18:=nn (fun hu=>k25 p16 hu p17)
   let p19:=fun hu=>k124 p18 hu
   let p20:=fun hu=>k199 p15 hu
   let p21:=fun hu=>k248 hu a2
   let p22:=nn (fun hu=>k38 p20 p21 hu)
   let p23:=fun hu=>k198 p22 hu
   k41 p10 p19 p23
  have k351:c 36 = 2 → c 45 = 2 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k341 hu a2 a3
   let p1:=fun hu=>k128 a0 hu
   let p2:=nn (fun hu=>k55 p0 hu p1)
   let p3:=fun hu=>k248 hu p2
   let p4:=fun hu=>k298 hu
   let p5:=fun hu=>k195 hu a0
   let p6:=nn (fun hu=>k20 hu p4 p5)
   let p7:=fun hu=>k165 p6 hu
   let p8:=fun hu=>k277 hu a2
   let p9:=fun hu=>k160 hu a2
   let p10:=nn (fun hu=>k330 hu a0 p9 a3)
   let p11:=fun hu=>k252 hu p10
   let p12:=nn (fun hu=>k44 hu p9 p11)
   let p13:=fun hu=>k257 hu p12
   let p14:=fun hu=>k305 hu
   let p15:=fun hu=>k235 hu p10
   let p16:=nn (fun hu=>k29 p14 hu p15)
   let p17:=fun hu=>k245 hu p16
   let p18:=nn (fun hu=>k15 p13 p17 hu)
   let p19:=fun hu=>k90 p18 hu
   let p20:=nn (fun hu=>k37 hu p8 p19)
   let p21:=fun hu=>k202 p20 hu
   let p22:=fun hu=>k300 hu
   let p23:=fun hu=>k137 hu p18
   let p24:=nn (fun hu=>k5 p22 hu p23)
   let p25:=fun hu=>k72 p24 hu
   let p26:=nn (fun hu=>k47 p21 p25 hu)
   let p27:=fun hu=>k84 hu p26
   let p28:=nn (fun hu=>k31 p7 hu p27)
   let p29:=fun hu=>k70 p28 hu
   let p30:=fun hu=>k339 hu a1 a2 a3
   let p31:=nn (fun hu=>k350 hu p29 p2 p30 a1)
   let p32:=fun hu=>k133 hu p31
   let p33:=fun hu=>k264 hu a1
   let p34:=fun hu=>k241 hu a1
   let p35:=nn (fun hu=>k345 hu p32 p30 p33 p34)
   let p36:=fun hu=>k201 p35 hu
   let p37:=nn (fun hu=>k38 hu p3 p36)
   let p38:=fun hu=>k196 p37 hu
   let p39:=fun hu=>k187 hu p31
   let p40:=nn (fun hu=>k41 p38 hu p39)
   let p41:=fun hu=>k124 hu p40
   let p42:=nn (fun hu=>k25 hu p41 p34)
   let p43:=fun hu=>k207 p35 hu
   let p44:=nn (fun hu=>k59 hu p29 p43)
   let p45:=fun hu=>k253 hu p44
   let p46:=fun hu=>k192 hu p2
   let p47:=fun hu=>k347 hu p45 p46 a1
   let p48:=nn (fun hu=>k64 p47 hu p30)
   let p49:=fun hu=>k80 hu p48
   let p50:=nn (fun hu=>k35 hu p49 p32)
   k120 p42 p50
  have k352:c 43 = 2 → c 25 ≠ 1 → c 23 ≠ 1 → c 44 ≠ 2 → c 37 ≠ 2 → c 17 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k133 hu a0
   let p1:=nn (fun hu=>k345 hu p0 a3 a4 a5)
   let p2:=fun hu=>k201 p1 hu
   let p3:=nn (fun hu=>k38 hu a1 p2)
   let p4:=fun hu=>k196 p3 hu
   let p5:=nn (fun hu=>k35 hu a2 p0)
   let p6:=fun hu=>k120 hu p5
   let p7:=nn (fun hu=>k25 p6 hu a5)
   let p8:=fun hu=>k124 p7 hu
   let p9:=fun hu=>k187 hu a0
   k41 p4 p8 p9
  have k353:c 39 = 1 → c 44 = 1 → c 44 ≠ 2 → c 45 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k248 hu a0
   let p1:=fun hu=>k80 hu a1
   let p2:=fun hu=>k264 hu a3
   let p3:=fun hu=>k241 hu a3
   let p4:=fun hu=>k352 hu p0 p1 a2 p2 p3
   let p5:=nn (fun hu=>k349 a1 hu p4 a0 a3)
   let p6:=fun hu=>k201 p5 hu
   let p7:=nn (fun hu=>k38 hu p0 p6)
   let p8:=fun hu=>k196 p7 hu
   let p9:=fun hu=>k140 hu a1
   let p10:=fun hu=>k272 hu a3
   let p11:=nn (fun hu=>k40 hu p9 p10)
   let p12:=fun hu=>k102 p11 hu
   let p13:=nn (fun hu=>k63 p12 hu p4)
   let p14:=fun hu=>k186 hu p13
   let p15:=fun hu=>k74 hu a0
   let p16:=nn (fun hu=>k346 a1 hu p4 p15 a3)
   let p17:=fun hu=>k284 hu p16
   let p18:=fun hu=>k94 hu a0
   let p19:=nn (fun hu=>k18 p17 p18 hu)
   let p20:=fun hu=>k144 p19 hu
   k41 p8 p14 p20
  have k354:c 31 = 0 → c 0 ≠ 1 → c 6 ≠ 0 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k279 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a3)
   let p2:=fun hu=>k274 p1 hu
   let p3:=fun hu=>k288 hu a0
   let p4:=nn (fun hu=>k2 p3 a1 hu)
   let p5:=fun hu=>k78 p4 hu
   k10 a2 p2 p5
  have k355:c 0 ≠ 1 → c 4 ≠ 2 → c 22 ≠ 0 → c 6 ≠ 0 → c 31 ≠ 1 → c 3 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k354 hu a0 a3 a5
   let p1:=nn (fun hu=>k45 p0 a4 hu)
   let p2:=fun hu=>k290 hu p1
   let p3:=nn (fun hu=>k2 hu a0 p2)
   let p4:=fun hu=>k228 p3 hu
   let p5:=fun hu=>k110 hu p1
   let p6:=nn (fun hu=>k33 a2 hu p5)
   let p7:=fun hu=>k86 hu p6
   k9 p4 p7 a1
  have k356:c 44 = 1 → c 44 ≠ 2 → c 45 = 2 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k353 hu a0 a1 a2
   let p1:=nn (fun hu=>k55 a3 p0 hu)
   let p2:=fun hu=>k193 hu p1
   let p3:=fun hu=>k232 hu a0
   let p4:=fun hu=>k264 hu a2
   let p5:=nn (fun hu=>k53 hu p3 p4)
   let p6:=fun hu=>k148 hu p5
   let p7:=fun hu=>k140 hu a0
   let p8:=fun hu=>k272 hu a2
   let p9:=nn (fun hu=>k40 hu p7 p8)
   let p10:=fun hu=>k105 hu p9
   let p11:=fun hu=>k295 hu a0
   let p12:=fun hu=>k293 hu a2
   let p13:=nn (fun hu=>k355 hu p2 p6 p10 p11 p12)
   let p14:=fun hu=>k190 p13 hu
   let p15:=fun hu=>k75 hu p1
   let p16:=nn (fun hu=>k22 hu p14 p15)
   let p17:=fun hu=>k220 p16 hu
   let p18:=fun hu=>k77 p13 hu
   let p19:=nn (fun hu=>k10 p10 p18 hu)
   let p20:=fun hu=>k227 p19 hu
   let p21:=nn (fun hu=>k49 p17 hu p20)
   let p22:=fun hu=>k285 hu p21
   let p23:=fun hu=>k95 hu p1
   let p24:=nn (fun hu=>k18 hu p22 p23)
   let p25:=nn (fun hu=>k346 a0 p17 hu p14 a2)
   let p26:=fun hu=>k80 hu a0
   let p27:=fun hu=>k241 hu a2
   let p28:=nn (fun hu=>k352 p25 hu p26 a1 p4 p27)
   let p29:=fun hu=>k197 p28 hu
   let p30:=fun hu=>k187 hu p25
   let p31:=nn (fun hu=>k41 hu p29 p30)
   k142 p24 p31
  have k357:c 8 = 2 → c 36 = 0 → c 30 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k259 a0 hu
   let p1:=nn (fun hu=>k44 hu a2 p0)
   let p2:=fun hu=>k91 hu p1
   let p3:=nn (fun hu=>k323 a0 hu a2)
   let p4:=fun hu=>k181 hu p3
   k311 a1 p2 p4
  have k358:c 39 = 1 → c 41 ≠ 0 → c 36 ≠ 2 → c 44 ≠ 2 → c 45 = 2 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k51 hu p0 a2)
   let p2:=fun hu=>k160 hu a5
   let p3:=fun hu=>k357 hu p1 p2
   let p4:=fun hu=>k277 hu a5
   let p5:=fun hu=>k325 hu p3 p4
   let p6:=fun hu=>k321 hu p5
   let p7:=fun hu=>k194 hu p1
   let p8:=fun hu=>k298 hu
   let p9:=nn (fun hu=>k20 p7 p8 hu)
   let p10:=fun hu=>k166 p9 hu
   let p11:=nn (fun hu=>k31 p6 hu p10)
   let p12:=fun hu=>k70 p11 hu
   let p13:=nn (fun hu=>k59 a1 p12 hu)
   let p14:=fun hu=>k207 hu p13
   let p15:=nn (fun hu=>k350 hu p12 a0 a3 a4)
   let p16:=fun hu=>k248 hu a0
   let p17:=fun hu=>k264 hu a4
   let p18:=fun hu=>k241 hu a4
   let p19:=nn (fun hu=>k352 p15 p16 hu a3 p17 p18)
   let p20:=fun hu=>k36 p19 hu
   k345 p14 p20 a3 p17 p18
  have k359:c 22 = 0 → c 6 ≠ 0 → c 14 ≠ 1 → c 36 ≠ 2 → c 44 ≠ 2 → c 45 = 2 → c 39 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k253 a0 hu
   let p1:=fun hu=>k358 hu p0 a3 a4 a5 a7
   let p2:=nn (fun hu=>k55 a6 p1 hu)
   let p3:=fun hu=>k75 hu p2
   let p4:=nn (fun hu=>k22 hu a2 p3)
   let p5:=fun hu=>k189 hu p4
   let p6:=fun hu=>k85 hu a0
   let p7:=fun hu=>k193 hu p2
   let p8:=nn (fun hu=>k9 p6 hu p7)
   let p9:=fun hu=>k229 hu p8
   let p10:=nn (fun hu=>k2 p5 p9 hu)
   let p11:=fun hu=>k356 hu a4 a5 a6
   let p12:=nn (fun hu=>k64 hu p11 a4)
   let p13:=fun hu=>k139 hu p12
   let p14:=fun hu=>k272 hu a5
   let p15:=nn (fun hu=>k40 p13 hu p14)
   let p16:=fun hu=>k106 hu p15
   let p17:=nn (fun hu=>k10 a1 p16 hu)
   k78 p10 p17
  have k360:c 6 ≠ 0 → c 14 ≠ 1 → c 36 ≠ 2 → c 44 ≠ 2 → c 45 = 2 → c 39 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k356 hu a3 a4 a5
   let p1:=nn (fun hu=>k64 hu p0 a3)
   let p2:=fun hu=>k359 hu a0 a1 a2 a3 a4 a5 a6
   let p3:=nn (fun hu=>k347 p1 p2 hu a4)
   let p4:=fun hu=>k229 hu p3
   let p5:=fun hu=>k139 hu p1
   let p6:=fun hu=>k272 hu a4
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k106 hu p7
   let p9:=nn (fun hu=>k10 a0 p8 hu)
   let p10:=fun hu=>k227 p9 hu
   let p11:=fun hu=>k320 hu a0 p4 p10
   let p12:=fun hu=>k192 p3 hu
   let p13:=nn (fun hu=>k55 a5 p12 hu)
   let p14:=fun hu=>k75 hu p13
   k22 p11 a1 p14
  have k361:c 6 = 0 → c 36 ≠ 2 → c 44 ≠ 2 → c 45 = 2 → c 39 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k356 hu a2 a3 a4
   let p1:=nn (fun hu=>k64 hu p0 a2)
   let p2:=fun hu=>k231 hu p1
   let p3:=fun hu=>k264 hu a3
   let p4:=nn (fun hu=>k53 p2 hu p3)
   let p5:=fun hu=>k149 hu p4
   let p6:=fun hu=>k294 hu p1
   let p7:=fun hu=>k273 hu a0
   let p8:=fun hu=>k293 hu a3
   let p9:=nn (fun hu=>k6 p7 hu p8)
   let p10:=fun hu=>k280 p9 hu
   let p11:=nn (fun hu=>k45 p6 p10 hu)
   let p12:=fun hu=>k110 hu p11
   let p13:=nn (fun hu=>k33 hu p5 p12)
   let p14:=fun hu=>k85 hu p13
   let p15:=fun hu=>k76 hu a0
   let p16:=fun hu=>k290 hu p11
   let p17:=nn (fun hu=>k2 p15 hu p16)
   let p18:=fun hu=>k229 p17 hu
   let p19:=nn (fun hu=>k9 p14 p18 hu)
   let p20:=fun hu=>k253 p13 hu
   let p21:=fun hu=>k358 hu p20 a1 a2 a3 a5
   let p22:=nn (fun hu=>k55 a4 p21 hu)
   k193 p19 p22
  have k362:c 45 = 2 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k341 hu a1 a2
   let p1:=fun hu=>k351 hu a0 a1 a2
   let p2:=fun hu=>k339 hu a0 a1 a2
   let p3:=fun hu=>k361 hu p1 p2 a0 p0 a1
   let p4:=nn (fun hu=>k360 p3 hu p1 p2 a0 p0 a1)
   let p5:=fun hu=>k74 p4 hu
   let p6:=nn (fun hu=>k55 p0 p5 hu)
   let p7:=fun hu=>k190 hu p4
   let p8:=fun hu=>k356 hu p2 a0 p0
   let p9:=nn (fun hu=>k64 hu p8 p2)
   let p10:=fun hu=>k139 hu p9
   let p11:=fun hu=>k272 hu a0
   let p12:=nn (fun hu=>k40 p10 hu p11)
   let p13:=fun hu=>k106 hu p12
   let p14:=nn (fun hu=>k10 p3 p13 hu)
   let p15:=fun hu=>k227 p14 hu
   let p16:=nn (fun hu=>k310 p6 hu p3 p7 p15)
   let p17:=fun hu=>k143 p16 hu
   let p18:=fun hu=>k221 p4 hu
   let p19:=nn (fun hu=>k49 hu p18 p15)
   let p20:=fun hu=>k236 p19 hu
   let p21:=fun hu=>k103 p12 hu
   let p22:=nn (fun hu=>k63 p20 p21 hu)
   let p23:=fun hu=>k187 hu p22
   let p24:=nn (fun hu=>k41 hu p17 p23)
   let p25:=fun hu=>k123 hu p24
   let p26:=fun hu=>k79 hu p9
   let p27:=fun hu=>k133 hu p22
   let p28:=nn (fun hu=>k35 p26 hu p27)
   let p29:=fun hu=>k121 hu p28
   let p30:=fun hu=>k241 hu a0
   k25 p25 p29 p30
  have k363:c 44 = 0 → c 6 = 2 → c 43 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 hu a0
   let p1:=fun hu=>k107 a1 hu
   let p2:=nn (fun hu=>k40 p0 hu p1)
   let p3:=fun hu=>k271 p2 hu
   let p4:=nn (fun hu=>k67 hu p3 a3)
   let p5:=fun hu=>k291 hu p4
   let p6:=fun hu=>k275 hu a1
   let p7:=nn (fun hu=>k6 p5 hu p6)
   let p8:=fun hu=>k79 hu a0
   let p9:=fun hu=>k103 p2 hu
   let p10:=nn (fun hu=>k63 a2 p9 hu)
   let p11:=fun hu=>k133 hu p10
   let p12:=nn (fun hu=>k35 p8 hu p11)
   k163 p7 p12
  have k364:c 40 ≠ 0 → c 42 ≠ 2 → c 40 ≠ 2 → c 16 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k316 hu a0 a4
   let p1:=nn (fun hu=>k58 a0 hu a2)
   let p2:=fun hu=>k115 hu p1
   let p3:=nn (fun hu=>k39 hu p2 p0)
   let p4:=fun hu=>k156 hu p3
   let p5:=fun hu=>k338 hu p0 p4
   let p6:=nn (fun hu=>k24 p4 hu a3)
   let p7:=fun hu=>k215 p6 hu
   k318 p5 p4 p7 a1
  have k365:c 6 = 2 → c 43 ≠ 0 → c 6 ≠ 0 → c 0 ≠ 1 → c 44 ≠ 2 → c 41 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k363 hu a0 a1 a7
   let p1:=nn (fun hu=>k64 p0 hu a4)
   let p2:=fun hu=>k295 hu p1
   let p3:=fun hu=>k275 hu a0
   let p4:=nn (fun hu=>k355 a3 a6 hu a2 p2 p3)
   let p5:=fun hu=>k253 p4 hu
   let p6:=nn (fun hu=>k59 p5 hu a5)
   let p7:=fun hu=>k206 hu p6
   let p8:=fun hu=>k148 p4 hu
   let p9:=fun hu=>k232 hu p1
   let p10:=nn (fun hu=>k53 p8 p9 hu)
   let p11:=fun hu=>k169 hu p10
   let p12:=nn (fun hu=>k13 hu p7 p11)
   let p13:=fun hu=>k211 p12 hu
   let p14:=fun hu=>k140 hu p1
   let p15:=fun hu=>k107 a0 hu
   let p16:=nn (fun hu=>k40 hu p14 p15)
   let p17:=fun hu=>k270 p16 hu
   let p18:=nn (fun hu=>k67 p17 hu a7)
   let p19:=fun hu=>k240 hu p18
   let p20:=nn (fun hu=>k25 p13 p19 hu)
   let p21:=fun hu=>k292 hu p18
   let p22:=nn (fun hu=>k6 hu p21 p3)
   let p23:=fun hu=>k162 p22 hu
   let p24:=fun hu=>k80 hu p1
   let p25:=nn (fun hu=>k35 p23 p24 hu)
   k122 p20 p25
  have k366:c 23 = 2 → c 44 = 1 → c 3 ≠ 1 → c 6 ≠ 0 → c 0 ≠ 1 → c 41 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k295 hu a1
   let p1:=fun hu=>k164 hu a0
   let p2:=nn (fun hu=>k355 a4 a6 hu a3 p0 p1)
   let p3:=fun hu=>k253 p2 hu
   let p4:=nn (fun hu=>k59 p3 hu a5)
   let p5:=fun hu=>k206 hu p4
   let p6:=fun hu=>k148 p2 hu
   let p7:=fun hu=>k232 hu a1
   let p8:=nn (fun hu=>k53 p6 p7 hu)
   let p9:=fun hu=>k169 hu p8
   let p10:=nn (fun hu=>k13 hu p5 p9)
   let p11:=nn (fun hu=>k6 hu a2 p1)
   let p12:=fun hu=>k291 p11 hu
   let p13:=nn (fun hu=>k67 p12 hu a7)
   let p14:=fun hu=>k240 hu p13
   let p15:=fun hu=>k122 hu a0
   let p16:=nn (fun hu=>k25 hu p14 p15)
   k211 p10 p16
  have k367:c 7 = 0 → c 22 ≠ 0 → c 37 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k205 a0 hu
   let p1:=nn (fun hu=>k59 p0 hu a3)
   let p2:=fun hu=>k254 hu p1
   let p3:=fun hu=>k167 a0 hu
   let p4:=nn (fun hu=>k53 p3 a2 hu)
   let p5:=fun hu=>k150 hu p4
   k33 a1 p2 p5
  have k368:c 7 = 2 → c 17 ≠ 0 → c 37 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k169 a0 hu
   let p1:=nn (fun hu=>k53 hu a2 p0)
   let p2:=fun hu=>k262 p1 hu
   let p3:=fun hu=>k213 a0 hu
   let p4:=nn (fun hu=>k25 a1 hu p3)
   let p5:=fun hu=>k240 p4 hu
   k67 p2 p5 a3
  have k369:c 44 = 1 → c 3 ≠ 1 → c 28 ≠ 1 → c 6 ≠ 0 → c 0 ≠ 1 → c 41 ≠ 2 → c 25 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k295 hu a0
   let p1:=fun hu=>k80 hu a0
   let p2:=fun hu=>k366 hu a0 a1 a3 a4 a5 a7 a8
   let p3:=nn (fun hu=>k35 hu p1 p2)
   let p4:=fun hu=>k162 hu p3
   let p5:=nn (fun hu=>k6 p4 a1 hu)
   let p6:=fun hu=>k281 p5 hu
   let p7:=nn (fun hu=>k45 hu p0 p6)
   let p8:=fun hu=>k108 hu p7
   let p9:=fun hu=>k232 hu a0
   let p10:=fun hu=>k367 hu p8 p9 a5
   let p11:=fun hu=>k120 hu p3
   let p12:=fun hu=>k368 hu p11 p9 a8
   let p13:=nn (fun hu=>k13 p10 hu p12)
   let p14:=fun hu=>k200 p13 hu
   let p15:=nn (fun hu=>k38 hu p14 a6)
   let p16:=fun hu=>k196 p15 hu
   let p17:=fun hu=>k212 p13 hu
   let p18:=nn (fun hu=>k25 p11 p17 hu)
   let p19:=fun hu=>k125 p18 hu
   k41 p16 a2 p19
  have k370:c 35 ≠ 2 → c 6 ≠ 0 → c 14 = 1 → c 44 ≠ 2 → c 41 ≠ 2 → c 39 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k221 a2 hu
   let p1:=nn (fun hu=>k49 hu p0 a0)
   let p2:=fun hu=>k236 p1 hu
   let p3:=fun hu=>k190 hu a2
   let p4:=fun hu=>k193 hu a5
   let p5:=fun hu=>k365 hu p2 a1 p3 a3 a4 p4 a6
   let p6:=nn (fun hu=>k10 a1 hu p5)
   let p7:=fun hu=>k274 hu p6
   let p8:=nn (fun hu=>k310 a5 hu a1 p3 a0)
   let p9:=fun hu=>k143 p8 hu
   let p10:=fun hu=>k249 hu a5
   let p11:=fun hu=>k369 hu p7 p9 a1 p3 a4 p10 p4 a6
   let p12:=nn (fun hu=>k64 hu p11 a3)
   let p13:=fun hu=>k79 hu p12
   let p14:=fun hu=>k139 hu p12
   let p15:=fun hu=>k106 p6 hu
   let p16:=nn (fun hu=>k40 p14 p15 hu)
   let p17:=fun hu=>k104 p16 hu
   let p18:=nn (fun hu=>k63 p2 hu p17)
   let p19:=fun hu=>k132 hu p18
   let p20:=nn (fun hu=>k35 p13 p19 hu)
   let p21:=fun hu=>k164 hu p20
   let p22:=nn (fun hu=>k6 hu p7 p21)
   let p23:=fun hu=>k291 p22 hu
   let p24:=nn (fun hu=>k67 p23 hu a6)
   let p25:=fun hu=>k240 hu p24
   let p26:=fun hu=>k122 hu p20
   let p27:=nn (fun hu=>k25 hu p25 p26)
   let p28:=fun hu=>k211 hu p27
   let p29:=fun hu=>k231 hu p12
   let p30:=fun hu=>k263 hu p24
   let p31:=nn (fun hu=>k53 p29 p30 hu)
   let p32:=fun hu=>k169 hu p31
   let p33:=nn (fun hu=>k13 p28 hu p32)
   let p34:=fun hu=>k206 p33 hu
   let p35:=nn (fun hu=>k59 hu p34 a4)
   let p36:=fun hu=>k253 hu p35
   let p37:=fun hu=>k150 hu p31
   let p38:=nn (fun hu=>k33 p36 hu p37)
   let p39:=nn (fun hu=>k355 p3 p4 p36 a1 hu p21)
   k109 p38 p39
  have k371:c 22 ≠ 0 → c 22 ≠ 2 → c 31 ≠ 0 → c 6 ≠ 0 → c 0 ≠ 1 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k33 a0 hu a1)
   let p1:=fun hu=>k109 p0 hu
   let p2:=nn (fun hu=>k355 a4 a5 a0 a3 p1 hu)
   let p3:=nn (fun hu=>k45 a2 p1 hu)
   k281 p2 p3
  have k372:c 23 = 1 → c 28 ≠ 1 → c 17 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k132 a0 hu
   let p1:=nn (fun hu=>k63 hu p0 a3)
   let p2:=fun hu=>k185 hu p1
   let p3:=fun hu=>k121 hu a0
   let p4:=nn (fun hu=>k25 a2 p3 hu)
   let p5:=fun hu=>k125 p4 hu
   k41 p2 a1 p5
  have k373:c 7 = 0 → c 23 ≠ 0 → c 3 ≠ 1 → c 43 ≠ 2 → c 25 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k199 a0 hu
   let p1:=nn (fun hu=>k38 p0 hu a4)
   let p2:=fun hu=>k197 p1 hu
   let p3:=fun hu=>k211 a0 hu
   let p4:=fun hu=>k372 hu p2 p3 a3
   let p5:=nn (fun hu=>k35 a1 p4 hu)
   let p6:=fun hu=>k164 hu p5
   let p7:=nn (fun hu=>k6 hu a2 p6)
   let p8:=fun hu=>k291 p7 hu
   let p9:=fun hu=>k122 hu p5
   let p10:=nn (fun hu=>k25 p3 hu p9)
   let p11:=fun hu=>k240 p10 hu
   k67 p8 p11 a5
  have k374:c 7 = 1 → c 44 = 0 → c 6 ≠ 0 → c 0 ≠ 1 → c 41 ≠ 2 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k206 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a4)
   let p2:=fun hu=>k253 hu p1
   let p3:=fun hu=>k231 hu a1
   let p4:=fun hu=>k168 a0 hu
   let p5:=nn (fun hu=>k53 p3 p4 hu)
   let p6:=fun hu=>k150 hu p5
   let p7:=fun hu=>k294 hu a1
   k371 p2 p6 p7 a2 a3 a5
  have k375:c 44 = 0 → c 3 ≠ 1 → c 43 ≠ 2 → c 6 ≠ 0 → c 0 ≠ 1 → c 41 ≠ 2 → c 25 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k79 hu a0
   let p1:=fun hu=>k231 hu a0
   let p2:=fun hu=>k373 hu p0 a1 a2 a6 a8
   let p3:=fun hu=>k374 hu a0 a3 a4 a5 a7
   let p4:=nn (fun hu=>k13 p2 p3 hu)
   let p5:=fun hu=>k169 p4 hu
   let p6:=nn (fun hu=>k53 p1 hu p5)
   let p7:=fun hu=>k263 p6 hu
   let p8:=nn (fun hu=>k67 hu p7 a8)
   let p9:=fun hu=>k239 hu p8
   let p10:=fun hu=>k213 p4 hu
   let p11:=nn (fun hu=>k25 p9 hu p10)
   let p12:=fun hu=>k121 p11 hu
   let p13:=fun hu=>k291 hu p8
   let p14:=nn (fun hu=>k6 p13 a1 hu)
   let p15:=fun hu=>k164 p14 hu
   k35 p0 p12 p15
  have k376:c 6 ≠ 0 → c 14 = 1 → c 44 ≠ 2 → c 41 ≠ 2 → c 39 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k370 hu a0 a1 a2 a3 a4 a5)
   let p1:=fun hu=>k227 hu p0
   let p2:=nn (fun hu=>k10 a0 hu p1)
   let p3:=fun hu=>k274 hu p2
   let p4:=fun hu=>k238 p0 hu
   let p5:=fun hu=>k190 hu a1
   let p6:=fun hu=>k249 hu a4
   let p7:=fun hu=>k193 hu a4
   let p8:=fun hu=>k375 hu p3 p4 a0 p5 a3 p6 p7 a5
   let p9:=nn (fun hu=>k64 p8 hu a2)
   let p10:=fun hu=>k80 hu p9
   let p11:=fun hu=>k366 hu p9 p3 a0 p5 a3 p7 a5
   let p12:=nn (fun hu=>k35 hu p10 p11)
   let p13:=fun hu=>k131 p12 hu
   let p14:=nn (fun hu=>k369 p9 p3 hu a0 p5 a3 p6 p7 a5)
   let p15:=fun hu=>k186 p14 hu
   k63 p13 p15 p4
  have k377:c 23 = 0 → c 7 ≠ 0 → c 37 ≠ 1 → c 43 ≠ 2 → c 25 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k120 hu a0
   let p1:=fun hu=>k368 hu p0 a2 a5
   let p2:=nn (fun hu=>k13 a1 hu p1)
   let p3:=fun hu=>k200 p2 hu
   let p4:=nn (fun hu=>k38 hu p3 a4)
   let p5:=fun hu=>k196 p4 hu
   let p6:=fun hu=>k131 a0 hu
   let p7:=nn (fun hu=>k63 p6 hu a3)
   let p8:=fun hu=>k186 hu p7
   let p9:=fun hu=>k212 p2 hu
   let p10:=nn (fun hu=>k25 p0 p9 hu)
   let p11:=fun hu=>k125 p10 hu
   k41 p5 p8 p11
  have k378:c 44 = 1 → c 43 ≠ 2 → c 31 ≠ 2 → c 3 ≠ 0 → c 41 ≠ 2 → c 25 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k295 hu a0
   let p1:=nn (fun hu=>k45 hu p0 a2)
   let p2:=fun hu=>k108 hu p1
   let p3:=fun hu=>k232 hu a0
   let p4:=fun hu=>k367 hu p2 p3 a4
   let p5:=fun hu=>k377 hu p4 p3 a1 a5 a6
   let p6:=fun hu=>k80 hu a0
   let p7:=nn (fun hu=>k35 p5 p6 hu)
   let p8:=fun hu=>k164 hu p7
   let p9:=nn (fun hu=>k6 a3 hu p8)
   let p10:=fun hu=>k292 p9 hu
   let p11:=nn (fun hu=>k67 hu p10 a6)
   let p12:=fun hu=>k239 hu p11
   let p13:=fun hu=>k368 hu p12 p3 a6
   let p14:=nn (fun hu=>k13 p4 hu p13)
   let p15:=fun hu=>k122 hu p7
   let p16:=nn (fun hu=>k25 p12 hu p15)
   k212 p14 p16
  have k379:c 7 = 1 → c 22 ≠ 1 → c 37 ≠ 0 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k206 a0 hu
   let p1:=nn (fun hu=>k59 hu p0 a3)
   let p2:=fun hu=>k253 hu p1
   let p3:=fun hu=>k168 a0 hu
   let p4:=nn (fun hu=>k53 a2 p3 hu)
   let p5:=fun hu=>k150 hu p4
   k33 p2 a1 p5
  have k380:c 14 = 1 → c 44 ≠ 2 → c 41 ≠ 2 → c 39 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k376 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k225 p0 hu
   let p2:=fun hu=>k221 a0 hu
   let p3:=nn (fun hu=>k49 p1 p2 hu)
   let p4:=fun hu=>k238 p3 hu
   let p5:=fun hu=>k76 hu p0
   let p6:=fun hu=>k190 hu a0
   let p7:=nn (fun hu=>k2 p5 p6 hu)
   let p8:=fun hu=>k290 p7 hu
   let p9:=fun hu=>k273 hu p0
   let p10:=fun hu=>k249 hu a3
   let p11:=fun hu=>k378 hu p4 p8 p9 a2 p10 a4
   let p12:=nn (fun hu=>k64 hu p11 a1)
   let p13:=fun hu=>k79 hu p12
   let p14:=fun hu=>k294 hu p12
   let p15:=nn (fun hu=>k45 p14 hu p8)
   let p16:=fun hu=>k280 hu p15
   let p17:=nn (fun hu=>k6 p9 p16 hu)
   let p18:=fun hu=>k164 p17 hu
   let p19:=nn (fun hu=>k35 p13 hu p18)
   let p20:=fun hu=>k121 hu p19
   let p21:=fun hu=>k373 hu p13 p16 p4 p10 a4
   let p22:=fun hu=>k109 hu p15
   let p23:=fun hu=>k231 hu p12
   let p24:=fun hu=>k379 hu p22 p23 a2
   let p25:=nn (fun hu=>k13 p21 p24 hu)
   let p26:=fun hu=>k213 p25 hu
   let p27:=nn (fun hu=>k25 hu p20 p26)
   let p28:=fun hu=>k169 p25 hu
   let p29:=nn (fun hu=>k53 p23 hu p28)
   let p30:=fun hu=>k263 p29 hu
   let p31:=nn (fun hu=>k67 hu p30 a4)
   k239 p27 p31
  have k381:c 37 = 1 → c 17 ≠ 2 → c 0 ≠ 0 → c 44 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k149 hu a0
   let p1:=fun hu=>k232 a0 hu
   let p2:=nn (fun hu=>k64 hu p1 a3)
   let p3:=fun hu=>k294 hu p2
   let p4:=fun hu=>k263 a0 hu
   let p5:=nn (fun hu=>k67 hu p4 a5)
   let p6:=fun hu=>k291 hu p5
   let p7:=fun hu=>k79 hu p2
   let p8:=fun hu=>k239 hu p5
   let p9:=nn (fun hu=>k25 p8 hu a1)
   let p10:=fun hu=>k121 p9 hu
   let p11:=nn (fun hu=>k35 p7 p10 hu)
   let p12:=fun hu=>k164 hu p11
   let p13:=nn (fun hu=>k6 p6 hu p12)
   let p14:=fun hu=>k280 p13 hu
   let p15:=nn (fun hu=>k45 p3 p14 hu)
   let p16:=fun hu=>k110 hu p15
   let p17:=nn (fun hu=>k33 hu p0 p16)
   let p18:=fun hu=>k85 hu p17
   let p19:=fun hu=>k290 hu p15
   let p20:=nn (fun hu=>k2 a2 hu p19)
   let p21:=fun hu=>k229 p20 hu
   k9 p18 p21 a4
  have k382:c 7 = 2 → c 35 ≠ 0 → c 0 ≠ 0 → c 44 ≠ 2 → c 41 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k213 a0 hu
   let p1:=fun hu=>k381 hu p0 a2 a3 a5 a6
   let p2:=fun hu=>k169 a0 hu
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k231 p3 hu
   let p5:=nn (fun hu=>k64 p4 hu a3)
   let p6:=fun hu=>k140 hu p5
   let p7:=fun hu=>k262 p3 hu
   let p8:=nn (fun hu=>k67 p7 hu a6)
   let p9:=fun hu=>k292 hu p8
   let p10:=nn (fun hu=>k368 a0 hu p1 a6)
   let p11:=fun hu=>k120 p10 hu
   let p12:=fun hu=>k80 hu p5
   let p13:=nn (fun hu=>k35 p11 p12 hu)
   let p14:=fun hu=>k164 hu p13
   let p15:=nn (fun hu=>k6 hu p9 p14)
   let p16:=fun hu=>k273 p15 hu
   let p17:=fun hu=>k148 hu p3
   let p18:=fun hu=>k295 hu p5
   let p19:=nn (fun hu=>k355 hu a5 p17 p16 p18 p14)
   let p20:=fun hu=>k77 p19 hu
   let p21:=nn (fun hu=>k10 p16 p20 hu)
   let p22:=fun hu=>k107 p21 hu
   let p23:=nn (fun hu=>k40 hu p6 p22)
   let p24:=fun hu=>k102 p23 hu
   let p25:=fun hu=>k227 p21 hu
   let p26:=nn (fun hu=>k49 a1 hu p25)
   let p27:=fun hu=>k237 p26 hu
   let p28:=fun hu=>k133 p13 hu
   k63 p24 p27 p28
  have k383:c 23 = 2 → c 44 = 1 → c 17 ≠ 1 → c 35 ≠ 0 → c 41 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k140 hu a1
   let p1:=fun hu=>k122 hu a0
   let p2:=nn (fun hu=>k25 hu a2 p1)
   let p3:=fun hu=>k239 p2 hu
   let p4:=nn (fun hu=>k67 p3 hu a6)
   let p5:=fun hu=>k292 hu p4
   let p6:=fun hu=>k164 hu a0
   let p7:=nn (fun hu=>k6 hu p5 p6)
   let p8:=fun hu=>k273 p7 hu
   let p9:=nn (fun hu=>k366 a0 a1 p5 p8 hu a4 a5 a6)
   let p10:=fun hu=>k77 p9 hu
   let p11:=nn (fun hu=>k10 p8 p10 hu)
   let p12:=fun hu=>k107 p11 hu
   let p13:=nn (fun hu=>k40 hu p0 p12)
   let p14:=fun hu=>k102 p13 hu
   let p15:=fun hu=>k227 p11 hu
   let p16:=nn (fun hu=>k49 a3 hu p15)
   let p17:=fun hu=>k237 p16 hu
   let p18:=fun hu=>k133 a0 hu
   k63 p14 p17 p18
  have k384:c 44 = 1 → c 17 ≠ 1 → c 37 ≠ 1 → c 7 ≠ 0 → c 35 ≠ 0 → c 41 ≠ 2 → c 25 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k80 hu a0
   let p1:=fun hu=>k383 hu a0 a1 a4 a5 a7 a8
   let p2:=nn (fun hu=>k35 hu p0 p1)
   let p3:=fun hu=>k162 hu p2
   let p4:=fun hu=>k140 hu a0
   let p5:=nn (fun hu=>k377 p2 a3 a2 hu a6 a8)
   let p6:=fun hu=>k104 hu p5
   let p7:=nn (fun hu=>k40 hu p4 p6)
   let p8:=fun hu=>k270 p7 hu
   let p9:=nn (fun hu=>k67 p8 hu a8)
   let p10:=fun hu=>k292 hu p9
   let p11:=fun hu=>k105 hu p7
   let p12:=fun hu=>k238 hu p5
   let p13:=nn (fun hu=>k49 a4 hu p12)
   let p14:=fun hu=>k226 hu p13
   let p15:=nn (fun hu=>k10 p11 p14 hu)
   let p16:=fun hu=>k275 hu p15
   k6 p3 p10 p16
  have k385:c 3 = 0 → c 6 ≠ 1 → c 27 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k291 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a3)
   let p2:=fun hu=>k271 hu p1
   let p3:=fun hu=>k273 a0 hu
   let p4:=nn (fun hu=>k10 p3 a1 hu)
   let p5:=fun hu=>k107 p4 hu
   k40 a2 p2 p5
  have k386:c 7 ≠ 0 → c 35 ≠ 0 → c 0 ≠ 0 → c 44 ≠ 2 → c 41 ≠ 2 → c 25 ≠ 2 → c 4 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k382 hu a1 a2 a3 a4 a6 a7
   let p1:=nn (fun hu=>k13 a0 hu p0)
   let p2:=fun hu=>k212 p1 hu
   let p3:=fun hu=>k168 p1 hu
   let p4:=fun hu=>k384 hu p2 p3 a0 a1 a4 a5 a6 a7
   let p5:=nn (fun hu=>k64 hu p4 a3)
   let p6:=fun hu=>k294 hu p5
   let p7:=fun hu=>k231 hu p5
   let p8:=nn (fun hu=>k379 p1 hu p7 a4)
   let p9:=fun hu=>k109 p8 hu
   let p10:=nn (fun hu=>k45 p6 p9 hu)
   let p11:=fun hu=>k290 hu p10
   let p12:=nn (fun hu=>k2 a2 hu p11)
   let p13:=fun hu=>k77 p12 hu
   let p14:=fun hu=>k139 hu p5
   let p15:=fun hu=>k385 hu p13 p14 a7
   let p16:=fun hu=>k281 hu p10
   let p17:=nn (fun hu=>k6 p15 hu p16)
   let p18:=fun hu=>k292 p17 hu
   let p19:=nn (fun hu=>k67 hu p18 a7)
   let p20:=fun hu=>k239 hu p19
   let p21:=fun hu=>k79 hu p5
   let p22:=fun hu=>k163 p17 hu
   let p23:=nn (fun hu=>k35 p21 p22 hu)
   let p24:=fun hu=>k122 hu p23
   k25 p20 p2 p24
  have k387:c 31 = 2 → c 22 ≠ 1 → c 0 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k110 hu a0
   let p1:=nn (fun hu=>k33 hu a1 p0)
   let p2:=fun hu=>k85 hu p1
   let p3:=fun hu=>k290 hu a0
   let p4:=nn (fun hu=>k2 a2 hu p3)
   let p5:=fun hu=>k229 p4 hu
   k9 p2 p5 a3
  have k388:c 43 = 2 → c 28 ≠ 1 → c 35 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k187 hu a0
   let p1:=nn (fun hu=>k41 hu a1 p0)
   let p2:=fun hu=>k142 hu p1
   let p3:=fun hu=>k238 hu a0
   let p4:=nn (fun hu=>k49 a2 hu p3)
   let p5:=fun hu=>k285 hu p4
   k18 p2 p5 a3
  have k389:c 23 = 0 → c 43 ≠ 2 → c 31 ≠ 2 → c 44 ≠ 2 → c 41 ≠ 2 → c 25 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k79 a0 hu
   let p1:=fun hu=>k162 hu a0
   let p2:=fun hu=>k378 hu a1 a2 p1 a4 a5 a6
   k64 p0 p2 a3
  have k390:c 44 ≠ 2 → c 41 ≠ 2 → c 39 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k380 hu a0 a1 a2 a3
   let p1:=fun hu=>k75 hu a2
   let p2:=nn (fun hu=>k22 hu p0 p1)
   let p3:=fun hu=>k220 p2 hu
   let p4:=fun hu=>k189 hu p2
   let p5:=fun hu=>k249 hu a2
   let p6:=fun hu=>k193 hu a2
   let p7:=nn (fun hu=>k386 hu p3 p4 a0 a1 p5 p6 a3)
   let p8:=fun hu=>k199 p7 hu
   let p9:=nn (fun hu=>k38 p8 hu p5)
   let p10:=fun hu=>k197 p9 hu
   let p11:=fun hu=>k95 hu a2
   let p12:=fun hu=>k388 hu p10 p3 p11
   let p13:=fun hu=>k205 p7 hu
   let p14:=nn (fun hu=>k59 p13 hu a1)
   let p15:=fun hu=>k254 hu p14
   let p16:=fun hu=>k387 hu p15 p4 p6
   let p17:=fun hu=>k389 hu p12 p16 a0 a1 p5 a3
   let p18:=nn (fun hu=>k373 p7 p17 hu p12 p5 a3)
   let p19:=fun hu=>k280 p18 hu
   let p20:=nn (fun hu=>k45 hu p19 p16)
   let p21:=fun hu=>k7 hu p18
   let p22:=fun hu=>k378 hu p12 p16 p21 a1 p5 a3
   let p23:=nn (fun hu=>k64 hu p22 a0)
   k294 p20 p23
  have k391:c 28 = 1 → c 7 ≠ 1 → c 17 ≠ 0 → c 25 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k197 hu a0
   let p1:=nn (fun hu=>k38 hu p0 a3)
   let p2:=fun hu=>k199 hu p1
   let p3:=fun hu=>k124 hu a0
   let p4:=nn (fun hu=>k25 a2 p3 hu)
   let p5:=fun hu=>k213 hu p4
   k13 p2 a1 p5
  have k392:c 3 = 1 → c 31 ≠ 2 → c 37 ≠ 2 → c 27 ≠ 2 → c 23 ≠ 2 → c 25 ≠ 2 → c 4 ≠ 2 → c 10 ≠ 2 → c 14 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k280 a0 hu
   let p1:=nn (fun hu=>k45 hu p0 a1)
   let p2:=fun hu=>k163 a0 hu
   let p3:=nn (fun hu=>k35 hu p2 a4)
   let p4:=fun hu=>k131 p3 hu
   let p5:=fun hu=>k292 a0 hu
   let p6:=nn (fun hu=>k67 hu p5 a9)
   let p7:=fun hu=>k270 hu p6
   let p8:=nn (fun hu=>k40 p7 hu a3)
   let p9:=fun hu=>k103 p8 hu
   let p10:=nn (fun hu=>k63 p4 p9 hu)
   let p11:=fun hu=>k262 hu p6
   let p12:=nn (fun hu=>k53 p11 hu a2)
   let p13:=fun hu=>k168 hu p12
   let p14:=fun hu=>k120 hu p3
   let p15:=fun hu=>k391 hu p13 p14 a5
   let p16:=nn (fun hu=>k388 p10 p15 hu a7)
   let p17:=fun hu=>k225 hu p16
   let p18:=fun hu=>k8 a0 hu
   let p19:=nn (fun hu=>k354 p1 hu p17 p18)
   let p20:=fun hu=>k220 hu p16
   let p21:=nn (fun hu=>k22 p20 hu a8)
   k190 p19 p21
  have k393:c 35 = 0 → c 6 ≠ 2 → c 17 ≠ 0 → c 37 ≠ 2 → c 27 ≠ 2 → c 25 ≠ 2 → c 10 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k18 p0 hu a6)
   let p2:=fun hu=>k143 p1 hu
   let p3:=fun hu=>k225 hu a0
   let p4:=nn (fun hu=>k10 p3 hu a1)
   let p5:=fun hu=>k106 p4 hu
   let p6:=nn (fun hu=>k40 hu p5 a4)
   let p7:=fun hu=>k270 p6 hu
   let p8:=nn (fun hu=>k67 p7 hu a7)
   let p9:=fun hu=>k240 hu p8
   let p10:=nn (fun hu=>k25 a2 p9 hu)
   let p11:=fun hu=>k125 p10 hu
   let p12:=nn (fun hu=>k41 hu p2 p11)
   let p13:=fun hu=>k196 hu p12
   let p14:=fun hu=>k263 hu p8
   let p15:=nn (fun hu=>k53 hu p14 a3)
   let p16:=fun hu=>k167 hu p15
   let p17:=fun hu=>k368 hu a2 p14 a7
   let p18:=nn (fun hu=>k13 p16 hu p17)
   let p19:=fun hu=>k200 p18 hu
   k38 p13 p19 a5
  have k394:c 43 ≠ 2 → c 23 = 0 → c 37 ≠ 2 → c 27 ≠ 2 → c 25 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k131 a1 hu
   let p1:=nn (fun hu=>k63 p0 hu a0)
   let p2:=fun hu=>k103 hu p1
   let p3:=nn (fun hu=>k40 hu p2 a3)
   let p4:=fun hu=>k270 p3 hu
   let p5:=nn (fun hu=>k67 p4 hu a5)
   let p6:=fun hu=>k263 hu p5
   let p7:=nn (fun hu=>k377 a1 hu p6 a0 a4 a5)
   let p8:=nn (fun hu=>k53 hu p6 a2)
   k167 p7 p8
  have k395:c 23 = 0 → c 3 ≠ 1 → c 37 ≠ 2 → c 27 ≠ 2 → c 25 ≠ 2 → c 10 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k394 hu a0 a2 a3 a4 a6)
   let p1:=fun hu=>k162 hu a0
   let p2:=nn (fun hu=>k6 p1 a1 hu)
   let p3:=fun hu=>k275 p2 hu
   let p4:=fun hu=>k120 hu a0
   let p5:=fun hu=>k393 hu p3 p4 a2 a3 a4 a5 a6
   let p6:=nn (fun hu=>k388 p0 hu p5 a5)
   let p7:=nn (fun hu=>k391 p6 hu p4 a4)
   let p8:=fun hu=>k168 p7 hu
   let p9:=nn (fun hu=>k53 hu p8 a2)
   let p10:=fun hu=>k262 p9 hu
   let p11:=fun hu=>k238 hu p0
   let p12:=nn (fun hu=>k49 p5 hu p11)
   let p13:=fun hu=>k226 hu p12
   let p14:=nn (fun hu=>k10 hu p13 p3)
   let p15:=fun hu=>k105 p14 hu
   let p16:=nn (fun hu=>k40 p15 hu a3)
   let p17:=fun hu=>k271 p16 hu
   k67 p10 p17 a6
  have k396:c 27 = 0 → c 10 ≠ 1 → c 35 ≠ 0 → c 43 ≠ 1 → c 3 ≠ 1 → c 31 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k105 hu a0
   let p1:=fun hu=>k102 a0 hu
   let p2:=nn (fun hu=>k63 p1 a3 hu)
   let p3:=fun hu=>k238 hu p2
   let p4:=nn (fun hu=>k310 a6 a1 p0 hu p3)
   let p5:=fun hu=>k289 p4 hu
   let p6:=nn (fun hu=>k45 hu p5 a5)
   let p7:=fun hu=>k279 hu p6
   let p8:=fun hu=>k77 p4 hu
   let p9:=nn (fun hu=>k10 p0 p8 hu)
   let p10:=fun hu=>k275 hu p9
   k6 p7 a4 p10
  have k397:c 28 = 1 → c 35 ≠ 0 → c 43 ≠ 1 → c 3 ≠ 1 → c 31 ≠ 2 → c 37 ≠ 2 → c 27 ≠ 2 → c 39 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k143 hu a0
   let p1:=fun hu=>k396 hu p0 a1 a2 a3 a4 a7
   let p2:=nn (fun hu=>k40 p1 hu a6)
   let p3:=fun hu=>k271 p2 hu
   let p4:=nn (fun hu=>k67 hu p3 a8)
   let p5:=fun hu=>k239 hu p4
   let p6:=fun hu=>k249 hu a7
   let p7:=nn (fun hu=>k391 a0 hu p5 p6)
   let p8:=fun hu=>k262 hu p4
   let p9:=nn (fun hu=>k53 p8 hu a5)
   k168 p7 p9
  have k398:c 35 ≠ 0 → c 23 = 1 → c 3 ≠ 1 → c 31 ≠ 2 → c 37 ≠ 2 → c 27 ≠ 2 → c 39 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k132 a1 hu
   let p1:=fun hu=>k397 hu a0 p0 a2 a3 a4 a5 a6 a7
   let p2:=fun hu=>k95 hu a6
   let p3:=fun hu=>k388 hu p1 a0 p2
   let p4:=nn (fun hu=>k372 a1 p1 hu p3)
   let p5:=fun hu=>k239 p4 hu
   let p6:=nn (fun hu=>k63 hu p0 p3)
   let p7:=fun hu=>k102 hu p6
   let p8:=nn (fun hu=>k40 p7 hu a5)
   let p9:=fun hu=>k271 p8 hu
   k67 p5 p9 a7
  have k399:c 39 = 2 → c 36 ≠ 2 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k57 hu a0
   let p1:=fun hu=>k335 hu p0 a1 a2 a3
   let p2:=fun hu=>k160 hu a2
   let p3:=fun hu=>k323 hu p1 p2
   let p4:=fun hu=>k277 hu a2
   let p5:=fun hu=>k325 hu p3 p4
   let p6:=fun hu=>k321 hu p5
   let p7:=fun hu=>k155 a0 hu
   let p8:=fun hu=>k101 hu a0
   let p9:=nn (fun hu=>k364 hu p1 p7 p8 a3)
   let p10:=fun hu=>k242 hu p9
   let p11:=nn (fun hu=>k47 p10 hu p5)
   let p12:=fun hu=>k83 hu p11
   let p13:=nn (fun hu=>k31 p6 p12 hu)
   let p14:=fun hu=>k71 p13 hu
   let p15:=fun hu=>k362 hu a2 a3
   let p16:=nn (fun hu=>k390 hu p14 a0 p15)
   let p17:=fun hu=>k296 hu p16
   let p18:=fun hu=>k233 hu p16
   let p19:=fun hu=>k141 hu p16
   let p20:=fun hu=>k81 hu p16
   let p21:=fun hu=>k249 hu a0
   let p22:=fun hu=>k193 hu a0
   let p23:=fun hu=>k95 hu a0
   let p24:=fun hu=>k75 hu a0
   let p25:=fun hu=>k392 hu p17 p18 p19 p20 p21 p22 p23 p24 p15
   let p26:=fun hu=>k395 hu p25 p18 p19 p21 p23 p15
   let p27:=nn (fun hu=>k35 p26 hu p20)
   let p28:=nn (fun hu=>k398 hu p27 p25 p17 p18 p19 a0 p15)
   let p29:=fun hu=>k284 hu p28
   let p30:=nn (fun hu=>k18 p29 hu p23)
   let p31:=fun hu=>k143 p30 hu
   let p32:=fun hu=>k236 p28 hu
   let p33:=fun hu=>k132 p27 hu
   let p34:=nn (fun hu=>k63 p32 p33 hu)
   let p35:=fun hu=>k187 hu p34
   let p36:=nn (fun hu=>k41 hu p31 p35)
   let p37:=fun hu=>k196 hu p36
   let p38:=nn (fun hu=>k38 p37 hu p21)
   let p39:=fun hu=>k200 hu p38
   let p40:=fun hu=>k123 hu p36
   let p41:=fun hu=>k121 hu p27
   let p42:=nn (fun hu=>k25 p40 p41 hu)
   let p43:=fun hu=>k213 hu p42
   let p44:=nn (fun hu=>k13 hu p39 p43)
   let p45:=fun hu=>k167 p44 hu
   let p46:=nn (fun hu=>k53 p45 hu p18)
   let p47:=nn (fun hu=>k393 p28 hu p40 p18 p19 p21 p23 p15)
   let p48:=fun hu=>k275 hu p47
   let p49:=nn (fun hu=>k6 hu p25 p48)
   let p50:=fun hu=>k291 p49 hu
   let p51:=nn (fun hu=>k67 p50 hu p15)
   k263 p46 p51
  have k400:c 0 = 1 → c 3 ≠ 1 → c 31 ≠ 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k289 a0 hu
   let p1:=nn (fun hu=>k45 hu p0 a2)
   let p2:=fun hu=>k279 hu p1
   let p3:=fun hu=>k77 a0 hu
   let p4:=nn (fun hu=>k10 a3 p3 hu)
   let p5:=fun hu=>k275 hu p4
   k6 p2 a1 p5
  have k401:c 22 = 0 → c 37 ≠ 2 → c 7 ≠ 0 → c 41 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k148 a0 hu
   let p1:=nn (fun hu=>k53 p0 hu a1)
   let p2:=fun hu=>k168 hu p1
   let p3:=fun hu=>k253 a0 hu
   let p4:=nn (fun hu=>k59 p3 a3 hu)
   let p5:=fun hu=>k207 hu p4
   k13 a2 p2 p5
  have k402:c 37 = 1 → c 28 = 1 → c 25 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k168 hu a0
   let p1:=nn (fun hu=>k391 a1 p0 hu a2)
   let p2:=fun hu=>k263 a0 hu
   let p3:=nn (fun hu=>k67 hu p2 a3)
   k239 p1 p3
  have k403:c 44 = 2 → c 37 ≠ 1 → c 7 ≠ 0 → c 0 ≠ 2 → c 6 ≠ 0 → c 41 ≠ 1 → c 4 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k233 hu a0
   let p1:=fun hu=>k401 hu p0 a2 a5
   let p2:=nn (fun hu=>k53 hu a1 p0)
   let p3:=fun hu=>k262 p2 hu
   let p4:=nn (fun hu=>k67 p3 hu a7)
   let p5:=fun hu=>k292 hu p4
   let p6:=fun hu=>k296 hu a0
   let p7:=fun hu=>k400 hu p5 p6 a4
   let p8:=nn (fun hu=>k2 hu p7 a3)
   let p9:=fun hu=>k288 p8 hu
   let p10:=nn (fun hu=>k45 p9 hu p6)
   let p11:=fun hu=>k109 hu p10
   let p12:=fun hu=>k228 p8 hu
   let p13:=nn (fun hu=>k9 p12 a6 hu)
   let p14:=fun hu=>k87 p13 hu
   k33 p1 p11 p14
  have k404:c 45 = 1 → c 44 ≠ 2 → c 23 ≠ 2 → c 27 ≠ 2 → c 0 ≠ 2 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k292 hu a0
   let p1:=fun hu=>k271 hu a0
   let p2:=nn (fun hu=>k40 hu p1 a3)
   let p3:=fun hu=>k139 p2 hu
   let p4:=nn (fun hu=>k64 p3 hu a1)
   let p5:=fun hu=>k80 hu p4
   let p6:=nn (fun hu=>k35 hu p5 a2)
   let p7:=fun hu=>k162 hu p6
   let p8:=nn (fun hu=>k6 p7 p0 hu)
   let p9:=fun hu=>k281 p8 hu
   let p10:=fun hu=>k400 hu p0 p9 a5
   let p11:=nn (fun hu=>k2 hu p10 a4)
   let p12:=fun hu=>k295 hu p4
   let p13:=nn (fun hu=>k45 hu p12 p9)
   k288 p11 p13
  have k405:c 25 ≠ 2 → c 28 ≠ 2 → c 0 ≠ 2 → c 43 ≠ 0 → c 6 ≠ 0 → c 41 ≠ 1 → c 25 ≠ 1 → c 4 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k38 hu a6 a0)
   let p1:=fun hu=>k196 p0 hu
   let p2:=nn (fun hu=>k41 p1 hu a1)
   let p3:=fun hu=>k402 hu p2 a0 a8
   let p4:=fun hu=>k199 hu p0
   let p5:=fun hu=>k403 hu p3 p4 a2 a4 a5 a7 a8
   let p6:=fun hu=>k186 p2 hu
   let p7:=nn (fun hu=>k63 a3 p6 hu)
   let p8:=fun hu=>k133 hu p7
   let p9:=fun hu=>k104 hu p7
   let p10:=fun hu=>k404 hu p5 p8 p9 a2 a4
   let p11:=nn (fun hu=>k67 hu p10 a8)
   let p12:=fun hu=>k270 hu p11
   let p13:=nn (fun hu=>k40 p12 hu p9)
   let p14:=fun hu=>k140 p13 hu
   let p15:=nn (fun hu=>k64 hu p14 p5)
   let p16:=fun hu=>k106 hu p13
   let p17:=nn (fun hu=>k10 a4 p16 hu)
   k363 p15 p17 a3 a8
  have k406:c 27 = 1 → c 44 ≠ 2 → c 35 = 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k140 a0 hu
   let p1:=nn (fun hu=>k64 hu p0 a1)
   let p2:=fun hu=>k225 hu a2
   let p3:=fun hu=>k106 hu a0
   let p4:=nn (fun hu=>k10 p2 p3 hu)
   let p5:=fun hu=>k236 a2 hu
   k363 p1 p4 p5 a3
  have k407:c 45 = 0 → c 37 ≠ 1 → c 0 ≠ 2 → c 35 = 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k236 a3 hu
   let p1:=fun hu=>k270 hu a0
   let p2:=fun hu=>k262 hu a0
   let p3:=nn (fun hu=>k53 p2 a1 hu)
   let p4:=fun hu=>k233 p3 hu
   let p5:=fun hu=>k406 hu p4 a3 a4
   let p6:=nn (fun hu=>k40 p1 p5 hu)
   let p7:=fun hu=>k104 p6 hu
   let p8:=nn (fun hu=>k63 p0 hu p7)
   let p9:=fun hu=>k132 hu p8
   let p10:=fun hu=>k291 hu a0
   let p11:=fun hu=>k225 hu a3
   let p12:=fun hu=>k107 hu p6
   let p13:=nn (fun hu=>k10 p11 hu p12)
   let p14:=fun hu=>k274 hu p13
   let p15:=nn (fun hu=>k6 p10 p14 hu)
   let p16:=fun hu=>k164 p15 hu
   let p17:=nn (fun hu=>k35 hu p9 p16)
   let p18:=fun hu=>k79 p17 hu
   let p19:=fun hu=>k77 hu p13
   let p20:=nn (fun hu=>k2 hu p19 a2)
   let p21:=fun hu=>k288 p20 hu
   let p22:=fun hu=>k281 p15 hu
   let p23:=nn (fun hu=>k45 p21 hu p22)
   let p24:=fun hu=>k295 p23 hu
   k64 p18 p24 p4
  have k408:c 27 = 2 → c 44 ≠ 2 → c 45 = 1 → c 28 ≠ 2 → c 0 ≠ 2 → c 43 ≠ 0 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k10 a6 hu p0)
   let p2:=fun hu=>k77 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a4)
   let p4:=fun hu=>k288 p3 hu
   let p5:=fun hu=>k104 a0 hu
   let p6:=nn (fun hu=>k63 a5 hu p5)
   let p7:=fun hu=>k132 hu p6
   let p8:=fun hu=>k186 hu p6
   let p9:=nn (fun hu=>k41 hu p8 a3)
   let p10:=fun hu=>k123 hu p9
   let p11:=fun hu=>k240 hu a2
   let p12:=nn (fun hu=>k25 p10 p11 hu)
   let p13:=fun hu=>k122 p12 hu
   let p14:=nn (fun hu=>k35 hu p7 p13)
   let p15:=fun hu=>k79 p14 hu
   let p16:=nn (fun hu=>k64 p15 hu a1)
   let p17:=fun hu=>k295 hu p16
   let p18:=fun hu=>k162 hu p14
   let p19:=fun hu=>k292 hu a2
   let p20:=nn (fun hu=>k6 p18 p19 hu)
   let p21:=fun hu=>k281 p20 hu
   k45 p4 p17 p21
  have k409:c 23 = 2 → c 17 ≠ 1 → c 28 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k122 hu a0
   let p1:=nn (fun hu=>k25 hu a1 p0)
   let p2:=fun hu=>k123 p1 hu
   let p3:=fun hu=>k133 a0 hu
   let p4:=nn (fun hu=>k63 a3 hu p3)
   let p5:=fun hu=>k186 hu p4
   k41 p2 p5 a2
  have k410:c 44 ≠ 2 → c 45 = 1 → c 28 ≠ 2 → c 0 ≠ 2 → c 43 ≠ 0 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k240 hu a1
   let p1:=fun hu=>k409 hu p0 a2 a4
   let p2:=fun hu=>k408 hu a0 a1 a2 a3 a4 a5
   k404 a1 a0 p1 p2 a3 a5
  have k411:c 37 ≠ 1 → c 28 ≠ 2 → c 0 ≠ 2 → c 35 = 0 → c 41 ≠ 1 → c 4 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k407 hu a0 a2 a3 a6
   let p1:=nn (fun hu=>k67 p0 hu a6)
   let p2:=fun hu=>k236 a3 hu
   let p3:=fun hu=>k225 hu a3
   let p4:=nn (fun hu=>k410 hu p1 a1 a2 p2 p3)
   let p5:=nn (fun hu=>k403 p4 a0 hu a2 p3 a4 a5 a6)
   let p6:=fun hu=>k233 hu p4
   let p7:=nn (fun hu=>k53 hu a0 p6)
   k167 p5 p7
  have k412:c 44 = 2 → c 31 ≠ 0 → c 3 ≠ 0 → c 27 ≠ 0 → c 6 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k296 hu a0
   let p1:=nn (fun hu=>k45 a1 hu p0)
   let p2:=fun hu=>k280 hu p1
   let p3:=nn (fun hu=>k6 a2 p2 hu)
   let p4:=fun hu=>k141 hu a0
   let p5:=nn (fun hu=>k40 a3 hu p4)
   let p6:=fun hu=>k106 hu p5
   let p7:=nn (fun hu=>k10 a4 p6 hu)
   k275 p3 p7
  have k413:c 35 = 0 → c 41 ≠ 1 → c 25 ≠ 1 → c 4 ≠ 1 → c 10 ≠ 1 → c 14 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k284 hu a0
   let p1:=nn (fun hu=>k18 p0 a4 hu)
   let p2:=fun hu=>k144 p1 hu
   let p3:=fun hu=>k220 hu a0
   let p4:=nn (fun hu=>k22 p3 a5 hu)
   let p5:=fun hu=>k191 hu p4
   let p6:=nn (fun hu=>k411 hu p2 p5 a0 a1 a3 a6)
   let p7:=fun hu=>k232 p6 hu
   let p8:=fun hu=>k149 hu p6
   let p9:=fun hu=>k168 hu p6
   let p10:=fun hu=>k236 a0 hu
   let p11:=fun hu=>k225 hu a0
   let p12:=nn (fun hu=>k405 hu p2 p5 p10 p11 a1 a2 a3 a6)
   let p13:=fun hu=>k201 hu p12
   let p14:=nn (fun hu=>k13 hu p9 p13)
   let p15:=fun hu=>k205 p14 hu
   let p16:=nn (fun hu=>k59 p15 a1 hu)
   let p17:=fun hu=>k255 hu p16
   let p18:=nn (fun hu=>k33 hu p8 p17)
   let p19:=fun hu=>k108 p18 hu
   let p20:=fun hu=>k263 p6 hu
   let p21:=nn (fun hu=>k67 hu p20 a6)
   let p22:=fun hu=>k291 hu p21
   let p23:=fun hu=>k270 hu p21
   let p24:=fun hu=>k412 hu p19 p22 p23 p11
   let p25:=nn (fun hu=>k64 hu p7 p24)
   let p26:=fun hu=>k79 hu p25
   let p27:=fun hu=>k406 hu p24 a0 a6
   let p28:=nn (fun hu=>k40 p23 p27 hu)
   let p29:=fun hu=>k104 p28 hu
   let p30:=nn (fun hu=>k63 p10 hu p29)
   let p31:=fun hu=>k132 hu p30
   let p32:=fun hu=>k363 p25 hu p10 a6
   let p33:=nn (fun hu=>k10 p11 hu p32)
   let p34:=fun hu=>k274 hu p33
   let p35:=nn (fun hu=>k6 p22 p34 hu)
   let p36:=fun hu=>k164 p35 hu
   k35 p26 p31 p36
  have k414:c 31 ≠ 0 → c 22 ≠ 0 → c 0 ≠ 0 → c 31 ≠ 2 → c 0 ≠ 1 → c 37 ≠ 0 → c 6 ≠ 0 → c 44 ≠ 2 → c 35 ≠ 0 → c 41 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k45 a0 hu a3)
   let p1:=fun hu=>k295 p0 hu
   let p2:=nn (fun hu=>k64 hu p1 a7)
   let p3:=nn (fun hu=>k2 a2 a4 hu)
   let p4:=fun hu=>k230 p3 hu
   let p5:=nn (fun hu=>k371 a1 hu a0 a6 a4 p4)
   let p6:=fun hu=>k255 p5 hu
   let p7:=fun hu=>k374 hu p2 a6 a4 p6 p4
   let p8:=fun hu=>k382 hu a8 a2 a7 p6 p4 a10
   let p9:=nn (fun hu=>k13 hu p7 p8)
   let p10:=nn (fun hu=>k59 hu a9 p6)
   k205 p9 p10
  have k415:c 27 = 2 → c 45 = 0 → c 6 ≠ 0 → c 44 ≠ 2 → c 41 ≠ 1 → c 25 ≠ 1 → c 4 ≠ 1 → c 10 ≠ 1 → c 14 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k413 hu a4 a5 a6 a7 a8 a9
   let p1:=fun hu=>k107 hu a0
   let p2:=nn (fun hu=>k10 a2 hu p1)
   let p3:=fun hu=>k226 p2 hu
   let p4:=nn (fun hu=>k49 p0 p3 hu)
   let p5:=fun hu=>k222 hu p4
   let p6:=nn (fun hu=>k22 hu a8 p5)
   let p7:=fun hu=>k189 hu p6
   let p8:=fun hu=>k77 hu p2
   let p9:=nn (fun hu=>k2 p7 p8 hu)
   let p10:=fun hu=>k230 p9 hu
   let p11:=nn (fun hu=>k9 hu a6 p10)
   let p12:=fun hu=>k85 p11 hu
   let p13:=fun hu=>k291 hu a1
   let p14:=fun hu=>k274 hu p2
   let p15:=nn (fun hu=>k6 p13 p14 hu)
   let p16:=fun hu=>k281 p15 hu
   let p17:=fun hu=>k262 hu a1
   let p18:=nn (fun hu=>k414 hu p12 p7 p16 p8 p17 a2 a3 p0 a4 a9)
   let p19:=fun hu=>k294 p18 hu
   let p20:=nn (fun hu=>k64 p19 hu a3)
   let p21:=fun hu=>k80 hu p20
   let p22:=fun hu=>k164 p15 hu
   let p23:=nn (fun hu=>k35 hu p21 p22)
   let p24:=fun hu=>k232 hu p20
   let p25:=fun hu=>k104 a0 hu
   let p26:=fun hu=>k286 hu p4
   let p27:=nn (fun hu=>k18 hu a7 p26)
   let p28:=fun hu=>k142 p27 hu
   let p29:=fun hu=>k131 p23 hu
   let p30:=nn (fun hu=>k63 p29 hu p25)
   let p31:=fun hu=>k186 hu p30
   let p32:=nn (fun hu=>k41 p28 p31 hu)
   let p33:=fun hu=>k198 hu p32
   let p34:=nn (fun hu=>k377 p23 hu p24 p25 p33 a9)
   let p35:=nn (fun hu=>k38 hu a5 p33)
   k199 p34 p35
  have k416:c 45 = 0 → c 6 ≠ 0 → c 44 ≠ 2 → c 41 ≠ 1 → c 25 ≠ 1 → c 4 ≠ 1 → c 10 ≠ 1 → c 14 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k270 hu a0
   let p1:=fun hu=>k415 hu a0 a1 a2 a3 a4 a5 a6 a7 a8
   let p2:=nn (fun hu=>k40 p0 hu p1)
   let p3:=fun hu=>k140 p2 hu
   let p4:=nn (fun hu=>k64 hu p3 a2)
   let p5:=fun hu=>k106 hu p2
   let p6:=nn (fun hu=>k10 a1 p5 hu)
   let p7:=nn (fun hu=>k363 p4 p6 hu a8)
   let p8:=fun hu=>k185 hu p7
   let p9:=fun hu=>k239 hu a0
   let p10:=fun hu=>k79 hu p4
   let p11:=fun hu=>k291 hu a0
   let p12:=fun hu=>k275 hu p6
   let p13:=nn (fun hu=>k6 p11 hu p12)
   let p14:=fun hu=>k163 p13 hu
   let p15:=nn (fun hu=>k35 p10 p14 hu)
   let p16:=fun hu=>k122 hu p15
   let p17:=nn (fun hu=>k25 p9 hu p16)
   let p18:=fun hu=>k124 p17 hu
   let p19:=nn (fun hu=>k41 p8 p18 hu)
   let p20:=fun hu=>k198 hu p19
   let p21:=nn (fun hu=>k38 hu a4 p20)
   let p22:=fun hu=>k199 hu p21
   let p23:=fun hu=>k212 hu p17
   let p24:=nn (fun hu=>k13 p22 p23 hu)
   let p25:=fun hu=>k169 p24 hu
   let p26:=fun hu=>k401 hu p25 p22 a3
   let p27:=fun hu=>k294 hu p4
   let p28:=fun hu=>k280 p13 hu
   let p29:=nn (fun hu=>k45 p27 p28 hu)
   let p30:=fun hu=>k110 hu p29
   let p31:=nn (fun hu=>k33 p26 hu p30)
   let p32:=nn (fun hu=>k368 p24 p9 hu a8)
   k149 p31 p32
  have k417:c 6 = 2 → c 45 = 1 → c 6 ≠ 0 → c 44 ≠ 2 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k271 hu a1
   let p1:=fun hu=>k107 a0 hu
   let p2:=nn (fun hu=>k40 hu p0 p1)
   let p3:=fun hu=>k102 p2 hu
   let p4:=fun hu=>k227 a0 hu
   let p5:=nn (fun hu=>k49 a4 hu p4)
   let p6:=fun hu=>k237 p5 hu
   let p7:=fun hu=>k78 hu a0
   let p8:=nn (fun hu=>k404 a1 a3 hu p1 p7 a2)
   let p9:=fun hu=>k133 p8 hu
   k63 p3 p6 p9
  have k418:c 43 = 1 → c 22 ≠ 0 → c 28 ≠ 0 → c 0 ≠ 0 → c 0 ≠ 1 → c 17 ≠ 1 → c 6 ≠ 0 → c 44 ≠ 2 → c 35 ≠ 0 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k186 hu a0
   let p1:=nn (fun hu=>k41 a2 p0 hu)
   let p2:=fun hu=>k125 hu p1
   let p3:=nn (fun hu=>k25 hu a5 p2)
   let p4:=fun hu=>k211 hu p3
   let p5:=fun hu=>k198 hu p1
   let p6:=nn (fun hu=>k2 a3 a4 hu)
   let p7:=fun hu=>k230 p6 hu
   let p8:=nn (fun hu=>k386 p4 a8 a3 a7 hu p5 p7 a9)
   let p9:=fun hu=>k255 hu p8
   let p10:=fun hu=>k120 p3 hu
   let p11:=fun hu=>k132 hu a0
   let p12:=nn (fun hu=>k35 p10 p11 hu)
   let p13:=fun hu=>k164 hu p12
   let p14:=fun hu=>k354 hu a4 a6 p13
   k371 a1 p9 p14 a6 a4 p7
  have k419:c 3 ≠ 2 → c 22 ≠ 0 → c 0 ≠ 0 → c 0 ≠ 1 → c 6 ≠ 0 → c 44 ≠ 2 → c 35 ≠ 0 → c 41 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k354 hu a3 a4 a0
   let p1:=nn (fun hu=>k2 a2 a3 hu)
   let p2:=fun hu=>k290 p1 hu
   let p3:=nn (fun hu=>k414 p0 a1 a2 p2 a3 hu a4 a5 a6 a7 a8)
   let p4:=fun hu=>k231 p3 hu
   let p5:=fun hu=>k230 p1 hu
   let p6:=nn (fun hu=>k355 a3 p5 a1 a4 hu a0)
   let p7:=fun hu=>k295 p6 hu
   k64 p4 p7 a5
  have k420:c 6 ≠ 0 → c 44 ≠ 2 → c 41 ≠ 1 → c 25 ≠ 1 → c 4 ≠ 1 → c 10 ≠ 1 → c 14 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k413 hu a2 a3 a4 a5 a6 a7
   let p1:=fun hu=>k416 hu a0 a1 a2 a3 a4 a5 a6 a7
   let p2:=nn (fun hu=>k67 p1 hu a7)
   let p3:=fun hu=>k417 hu p2 a0 a1 p0
   let p4:=nn (fun hu=>k10 a0 hu p3)
   let p5:=fun hu=>k226 p4 hu
   let p6:=nn (fun hu=>k49 p0 p5 hu)
   let p7:=fun hu=>k222 hu p6
   let p8:=nn (fun hu=>k22 hu a6 p7)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k77 hu p4
   let p11:=nn (fun hu=>k2 p9 p10 hu)
   let p12:=fun hu=>k230 p11 hu
   let p13:=nn (fun hu=>k9 hu a4 p12)
   let p14:=fun hu=>k85 p13 hu
   let p15:=fun hu=>k286 hu p6
   let p16:=nn (fun hu=>k18 hu a5 p15)
   let p17:=fun hu=>k142 p16 hu
   let p18:=fun hu=>k240 hu p2
   let p19:=fun hu=>k418 hu p14 p17 p9 p10 p18 a0 a1 p0 a7
   let p20:=fun hu=>k238 p6 hu
   let p21:=nn (fun hu=>k63 hu p19 p20)
   let p22:=fun hu=>k131 hu p21
   let p23:=nn (fun hu=>k419 hu p14 p9 p10 a0 a1 p0 a2 a7)
   let p24:=fun hu=>k164 p23 hu
   let p25:=nn (fun hu=>k35 p22 hu p24)
   let p26:=fun hu=>k80 p25 hu
   let p27:=nn (fun hu=>k64 hu p26 a1)
   let p28:=fun hu=>k294 hu p27
   let p29:=fun hu=>k290 p11 hu
   let p30:=fun hu=>k231 hu p27
   k414 p28 p14 p9 p29 p10 p30 a0 a1 p0 a2 a7
  have k421:c 31 = 1 → c 4 ≠ 2 → c 22 ≠ 0 → c 0 ≠ 0 → c 44 ≠ 2 → c 35 ≠ 0 → c 41 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k109 hu a0
   let p1:=fun hu=>k295 a0 hu
   let p2:=nn (fun hu=>k64 hu p1 a4)
   let p3:=fun hu=>k231 hu p2
   let p4:=nn (fun hu=>k33 a2 p0 hu)
   let p5:=fun hu=>k255 p4 hu
   let p6:=fun hu=>k379 hu p0 p3 p5
   let p7:=fun hu=>k382 hu a5 a3 a4 p5 a1 a7
   let p8:=nn (fun hu=>k13 hu p6 p7)
   let p9:=nn (fun hu=>k59 hu a6 p5)
   k205 p8 p9
  have k422:c 44 = 1 → c 23 ≠ 2 → c 27 ≠ 0 → c 35 ≠ 0 → c 25 ≠ 1 → c 10 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k80 hu a0
   let p1:=nn (fun hu=>k35 hu p0 a1)
   let p2:=fun hu=>k232 hu a0
   let p3:=fun hu=>k140 hu a0
   let p4:=nn (fun hu=>k40 a2 p3 hu)
   let p5:=fun hu=>k104 p4 hu
   let p6:=fun hu=>k131 p1 hu
   let p7:=nn (fun hu=>k63 p6 hu p5)
   let p8:=fun hu=>k237 hu p7
   let p9:=nn (fun hu=>k49 a3 p8 hu)
   let p10:=fun hu=>k286 hu p9
   let p11:=nn (fun hu=>k18 hu a5 p10)
   let p12:=fun hu=>k142 p11 hu
   let p13:=fun hu=>k186 hu p7
   let p14:=nn (fun hu=>k41 p12 p13 hu)
   let p15:=fun hu=>k198 hu p14
   let p16:=nn (fun hu=>k377 p1 hu p2 p5 p15 a6)
   let p17:=nn (fun hu=>k38 hu a4 p15)
   k199 p16 p17
  have k423:c 31 = 1 → c 0 ≠ 0 → c 44 ≠ 2 → c 35 ≠ 0 → c 41 ≠ 1 → c 4 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k289 hu a0
   let p1:=nn (fun hu=>k2 a1 p0 hu)
   let p2:=fun hu=>k230 p1 hu
   let p3:=nn (fun hu=>k9 hu a5 p2)
   let p4:=nn (fun hu=>k421 a0 p2 hu a1 a2 a3 a4 a6)
   k85 p3 p4
  have k424:c 23 ≠ 2 → c 31 ≠ 1 → c 3 ≠ 0 → c 27 ≠ 0 → c 44 ≠ 2 → c 35 ≠ 0 → c 25 ≠ 1 → c 10 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k422 hu a0 a3 a5 a6 a7 a8
   let p1:=nn (fun hu=>k64 hu p0 a4)
   let p2:=fun hu=>k79 hu p1
   let p3:=nn (fun hu=>k35 p2 hu a0)
   let p4:=fun hu=>k163 hu p3
   let p5:=fun hu=>k294 hu p1
   let p6:=nn (fun hu=>k45 p5 a1 hu)
   let p7:=fun hu=>k281 hu p6
   k6 a2 p4 p7
  have k425:c 28 = 0 → c 43 ≠ 2 → c 35 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k63 p0 hu a1)
   let p2:=fun hu=>k237 hu p1
   let p3:=fun hu=>k142 hu a0
   let p4:=nn (fun hu=>k18 p3 a3 hu)
   let p5:=fun hu=>k286 p4 hu
   k49 a2 p2 p5
  have k426:c 44 ≠ 2 → c 41 ≠ 1 → c 25 ≠ 1 → c 4 ≠ 1 → c 10 ≠ 1 → c 14 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k420 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k76 hu p0
   let p2:=fun hu=>k413 hu a1 a2 a3 a4 a5 a6
   let p3:=fun hu=>k423 hu p1 a0 p2 a1 a3 a6
   let p4:=fun hu=>k273 hu p0
   let p5:=fun hu=>k105 p0 hu
   let p6:=nn (fun hu=>k424 hu p3 p4 p5 a0 p2 a2 a4 a6)
   let p7:=fun hu=>k133 p6 hu
   let p8:=fun hu=>k425 hu p7 p2 a4
   let p9:=fun hu=>k164 hu p6
   let p10:=nn (fun hu=>k6 p4 hu p9)
   let p11:=fun hu=>k292 p10 hu
   let p12:=nn (fun hu=>k67 hu p11 a6)
   let p13:=fun hu=>k239 hu p12
   let p14:=fun hu=>k122 hu p6
   let p15:=nn (fun hu=>k25 p13 hu p14)
   let p16:=fun hu=>k124 p15 hu
   let p17:=nn (fun hu=>k41 p8 p16 hu)
   let p18:=fun hu=>k198 hu p17
   let p19:=nn (fun hu=>k38 hu a2 p18)
   let p20:=fun hu=>k199 hu p19
   let p21:=fun hu=>k212 hu p15
   let p22:=nn (fun hu=>k13 p20 p21 hu)
   let p23:=fun hu=>k169 p22 hu
   let p24:=fun hu=>k401 hu p23 p20 a1
   let p25:=nn (fun hu=>k368 p22 p13 hu a6)
   let p26:=fun hu=>k149 hu p25
   let p27:=nn (fun hu=>k381 p25 p14 p1 a0 hu a6)
   let p28:=fun hu=>k87 p27 hu
   k33 p24 p26 p28
  have k427:c 28 = 2 → c 43 ≠ 2 → c 44 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k233 hu a2
   let p1:=fun hu=>k141 hu a2
   let p2:=fun hu=>k198 hu a0
   let p3:=fun hu=>k394 a1 hu p0 p1 p2 a3
   let p4:=fun hu=>k81 hu a2
   let p5:=nn (fun hu=>k35 p3 hu p4)
   let p6:=fun hu=>k132 p5 hu
   let p7:=nn (fun hu=>k63 hu p6 a1)
   let p8:=fun hu=>k102 hu p7
   let p9:=nn (fun hu=>k40 p8 hu p1)
   let p10:=fun hu=>k42 hu a0
   let p11:=nn (fun hu=>k372 p5 p10 hu a1)
   let p12:=fun hu=>k239 p11 hu
   let p13:=nn (fun hu=>k67 p12 hu a3)
   k271 p9 p13
  have k428:c 43 ≠ 2 → c 44 = 2 → c 35 ≠ 0 → c 41 ≠ 1 → c 4 ≠ 1 → c 10 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k425 hu a0 a2 a5
   let p1:=fun hu=>k427 hu a0 a1 a6
   let p2:=nn (fun hu=>k41 p0 hu p1)
   let p3:=fun hu=>k186 p2 hu
   let p4:=nn (fun hu=>k63 hu p3 a0)
   let p5:=fun hu=>k102 hu p4
   let p6:=fun hu=>k141 hu a1
   let p7:=nn (fun hu=>k40 p5 hu p6)
   let p8:=fun hu=>k106 hu p7
   let p9:=fun hu=>k385 hu p8 p5 a6
   let p10:=fun hu=>k131 hu p4
   let p11:=fun hu=>k81 hu a1
   let p12:=nn (fun hu=>k35 p10 hu p11)
   let p13:=fun hu=>k163 hu p12
   let p14:=nn (fun hu=>k6 p9 p13 hu)
   let p15:=fun hu=>k275 p14 hu
   let p16:=nn (fun hu=>k10 hu p8 p15)
   let p17:=fun hu=>k76 hu p16
   let p18:=fun hu=>k271 p7 hu
   let p19:=nn (fun hu=>k67 hu p18 a6)
   let p20:=fun hu=>k262 hu p19
   let p21:=fun hu=>k233 hu a1
   let p22:=nn (fun hu=>k53 p20 hu p21)
   let p23:=fun hu=>k149 hu p22
   let p24:=fun hu=>k168 hu p22
   let p25:=fun hu=>k239 hu p19
   let p26:=fun hu=>k124 hu p2
   let p27:=nn (fun hu=>k25 p25 p26 hu)
   let p28:=fun hu=>k213 hu p27
   let p29:=nn (fun hu=>k13 hu p24 p28)
   let p30:=fun hu=>k205 p29 hu
   let p31:=nn (fun hu=>k59 p30 a3 hu)
   let p32:=fun hu=>k255 hu p31
   let p33:=nn (fun hu=>k33 hu p23 p32)
   let p34:=fun hu=>k108 p33 hu
   let p35:=fun hu=>k296 hu a1
   let p36:=nn (fun hu=>k45 p34 hu p35)
   let p37:=fun hu=>k289 hu p36
   let p38:=fun hu=>k85 hu p33
   let p39:=nn (fun hu=>k9 p38 a4 hu)
   let p40:=fun hu=>k230 hu p39
   k2 p17 p37 p40
  have k429:c 27 ≠ 0 → c 17 ≠ 1 → c 6 ≠ 1 → c 44 = 2 → c 41 ≠ 1 → c 4 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k141 hu a3
   let p1:=nn (fun hu=>k40 a0 hu p0)
   let p2:=fun hu=>k271 p1 hu
   let p3:=nn (fun hu=>k67 hu p2 a6)
   let p4:=fun hu=>k262 hu p3
   let p5:=fun hu=>k233 hu a3
   let p6:=nn (fun hu=>k53 p4 hu p5)
   let p7:=fun hu=>k149 hu p6
   let p8:=fun hu=>k168 hu p6
   let p9:=fun hu=>k239 hu p3
   let p10:=nn (fun hu=>k25 p9 a1 hu)
   let p11:=fun hu=>k213 hu p10
   let p12:=nn (fun hu=>k13 hu p8 p11)
   let p13:=fun hu=>k205 p12 hu
   let p14:=nn (fun hu=>k59 p13 a4 hu)
   let p15:=fun hu=>k255 hu p14
   let p16:=nn (fun hu=>k33 hu p7 p15)
   let p17:=fun hu=>k108 p16 hu
   let p18:=fun hu=>k385 hu a2 a0 a6
   let p19:=nn (fun hu=>k412 a3 p17 p18 a0 hu)
   let p20:=fun hu=>k76 hu p19
   let p21:=fun hu=>k296 hu a3
   let p22:=nn (fun hu=>k45 p17 hu p21)
   let p23:=fun hu=>k289 hu p22
   let p24:=fun hu=>k85 hu p16
   let p25:=nn (fun hu=>k9 p24 a5 hu)
   let p26:=fun hu=>k230 hu p25
   k2 p20 p23 p26
  have k430:c 27 = 0 → c 6 ≠ 1 → c 44 = 2 → c 41 ≠ 1 → c 4 ≠ 1 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k270 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a5)
   let p2:=fun hu=>k263 hu p1
   let p3:=fun hu=>k105 hu a0
   let p4:=nn (fun hu=>k10 p3 a1 hu)
   let p5:=fun hu=>k78 hu p4
   let p6:=nn (fun hu=>k403 a2 p2 hu p5 p3 a3 a4 a5)
   let p7:=fun hu=>k233 hu a2
   let p8:=nn (fun hu=>k53 hu p2 p7)
   k167 p6 p8
  have k431:c 41 ≠ 1 → c 25 ≠ 1 → c 45 ≠ 2 → c 4 ≠ 1 → c 10 ≠ 1 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k426 hu a0 a1 a3 a4 a5 a2)
   let p1:=fun hu=>k413 hu a0 a1 a3 a4 a5 a2
   let p2:=nn (fun hu=>k428 hu p0 p1 a0 a3 a4 a2)
   let p3:=fun hu=>k238 hu p2
   let p4:=nn (fun hu=>k49 p1 hu p3)
   let p5:=fun hu=>k226 hu p4
   let p6:=fun hu=>k430 hu p5 p0 a0 a3 a2
   let p7:=fun hu=>k104 hu p2
   let p8:=nn (fun hu=>k40 p6 hu p7)
   let p9:=fun hu=>k271 p8 hu
   let p10:=nn (fun hu=>k67 hu p9 a2)
   let p11:=fun hu=>k262 hu p10
   let p12:=fun hu=>k233 hu p0
   let p13:=nn (fun hu=>k53 p11 hu p12)
   let p14:=fun hu=>k149 hu p13
   let p15:=nn (fun hu=>k429 p6 hu p5 p0 a0 a3 a2)
   let p16:=fun hu=>k212 hu p15
   let p17:=fun hu=>k124 p15 hu
   let p18:=fun hu=>k187 hu p2
   let p19:=nn (fun hu=>k41 hu p17 p18)
   let p20:=fun hu=>k196 hu p19
   let p21:=nn (fun hu=>k38 p20 a1 hu)
   let p22:=fun hu=>k201 hu p21
   let p23:=nn (fun hu=>k13 hu p16 p22)
   let p24:=fun hu=>k205 p23 hu
   let p25:=nn (fun hu=>k59 p24 a0 hu)
   let p26:=fun hu=>k255 hu p25
   let p27:=nn (fun hu=>k33 hu p14 p26)
   let p28:=fun hu=>k108 p27 hu
   let p29:=fun hu=>k385 hu p5 p6 a2
   let p30:=nn (fun hu=>k412 p0 p28 p29 p6 hu)
   let p31:=fun hu=>k76 hu p30
   let p32:=fun hu=>k296 hu p0
   let p33:=nn (fun hu=>k45 p28 hu p32)
   let p34:=fun hu=>k289 hu p33
   let p35:=fun hu=>k85 hu p27
   let p36:=nn (fun hu=>k9 p35 a3 hu)
   let p37:=fun hu=>k230 hu p36
   k2 p31 p34 p37
  have k432:c 36 ≠ 2 → c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k341 hu a1 a2
   let p1:=fun hu=>k399 hu a0 a1 a2
   let p2:=nn (fun hu=>k55 p0 hu p1)
   let p3:=fun hu=>k248 hu p2
   let p4:=fun hu=>k362 hu a1 a2
   let p5:=fun hu=>k192 hu p2
   let p6:=fun hu=>k94 hu p2
   let p7:=fun hu=>k74 hu p2
   let p8:=nn (fun hu=>k431 hu p3 p4 p5 p6 p7)
   let p9:=fun hu=>k70 hu p8
   let p10:=fun hu=>k127 hu p2
   let p11:=nn (fun hu=>k51 hu p10 a0)
   let p12:=fun hu=>k194 hu p11
   let p13:=fun hu=>k298 hu
   let p14:=nn (fun hu=>k20 p12 p13 hu)
   let p15:=fun hu=>k166 p14 hu
   let p16:=nn (fun hu=>k31 hu p9 p15)
   let p17:=fun hu=>k160 hu a1
   let p18:=fun hu=>k357 hu p11 p17
   let p19:=fun hu=>k277 hu a1
   let p20:=fun hu=>k325 hu p18 p19
   k321 p16 p20
  have k433:c 46 = 1 → c 32 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k277 hu a0
   let p1:=fun hu=>k160 hu a0
   let p2:=nn (fun hu=>k432 hu a0 a1)
   let p3:=nn (fun hu=>k330 hu p2 p1 a1)
   let p4:=fun hu=>k252 hu p3
   let p5:=nn (fun hu=>k44 hu p1 p4)
   let p6:=fun hu=>k257 hu p5
   let p7:=fun hu=>k305 hu
   let p8:=fun hu=>k235 hu p3
   let p9:=nn (fun hu=>k29 p7 hu p8)
   let p10:=fun hu=>k245 hu p9
   let p11:=nn (fun hu=>k15 p6 p10 hu)
   let p12:=fun hu=>k90 p11 hu
   let p13:=nn (fun hu=>k37 hu p0 p12)
   let p14:=fun hu=>k202 p13 hu
   let p15:=fun hu=>k300 hu
   let p16:=fun hu=>k137 hu p11
   let p17:=nn (fun hu=>k5 p15 hu p16)
   let p18:=fun hu=>k72 p17 hu
   let p19:=fun hu=>k298 hu
   let p20:=fun hu=>k195 hu p2
   let p21:=nn (fun hu=>k20 hu p19 p20)
   let p22:=fun hu=>k165 p21 hu
   let p23:=fun hu=>k341 hu a0 a1
   let p24:=fun hu=>k128 p2 hu
   let p25:=nn (fun hu=>k55 p23 hu p24)
   let p26:=fun hu=>k248 hu p25
   let p27:=fun hu=>k362 hu a0 a1
   let p28:=fun hu=>k192 hu p25
   let p29:=fun hu=>k94 hu p25
   let p30:=fun hu=>k74 hu p25
   let p31:=nn (fun hu=>k431 hu p26 p27 p28 p29 p30)
   let p32:=fun hu=>k70 hu p31
   let p33:=nn (fun hu=>k31 p22 p32 hu)
   let p34:=fun hu=>k84 p33 hu
   k47 p14 p18 p34
  have k434:c 36 = 2 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k261 hu a1
   let p1:=fun hu=>k433 hu p0
   let p2:=fun hu=>k224 hu a1
   let p3:=nn (fun hu=>k68 hu p1 p2)
   let p4:=fun hu=>k159 hu p3
   let p5:=fun hu=>k299 hu
   let p6:=fun hu=>k130 hu a0
   let p7:=nn (fun hu=>k43 hu p5 p6)
   let p8:=fun hu=>k151 hu p7
   let p9:=fun hu=>k112 hu p3
   let p10:=fun hu=>k297 hu
   let p11:=nn (fun hu=>k30 p9 p10 hu)
   let p12:=fun hu=>k174 hu p11
   let p13:=nn (fun hu=>k21 p8 hu p12)
   let p14:=fun hu=>k92 p13 hu
   let p15:=nn (fun hu=>k44 p4 p14 hu)
   let p16:=nn (fun hu=>k330 hu a0 p14 p0)
   k252 p15 p16
  have k435:c 39 = 1 → c 21 ≠ 1 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=fun hu=>k127 hu a0
   let p2:=fun hu=>k434 hu a2
   let p3:=nn (fun hu=>k51 hu p1 p2)
   let p4:=fun hu=>k194 hu p3
   let p5:=fun hu=>k298 hu
   let p6:=nn (fun hu=>k20 p4 p5 hu)
   let p7:=fun hu=>k166 p6 hu
   let p8:=nn (fun hu=>k31 hu a1 p7)
   let p9:=nn (fun hu=>k321 p8 hu)
   let p10:=fun hu=>k244 p9 hu
   let p11:=nn (fun hu=>k58 hu p0 p10)
   let p12:=fun hu=>k117 hu p11
   let p13:=fun hu=>k261 hu a2
   let p14:=fun hu=>k433 hu p13
   let p15:=fun hu=>k224 hu a2
   let p16:=nn (fun hu=>k68 hu p14 p15)
   let p17:=fun hu=>k276 hu p16
   let p18:=fun hu=>k204 hu p9
   let p19:=nn (fun hu=>k37 p17 hu p18)
   let p20:=fun hu=>k176 p19 hu
   k46 p12 p20 p13
  have k436:c 39 = 2 → c 14 ≠ 1 → c 41 ≠ 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k390 hu a2 a0 a3)
   let p1:=fun hu=>k296 hu p0
   let p2:=fun hu=>k233 hu p0
   let p3:=fun hu=>k141 hu p0
   let p4:=fun hu=>k81 hu p0
   let p5:=fun hu=>k249 hu a0
   let p6:=fun hu=>k193 hu a0
   let p7:=fun hu=>k95 hu a0
   let p8:=fun hu=>k75 hu a0
   let p9:=fun hu=>k392 hu p1 p2 p3 p4 p5 p6 p7 p8 a3
   let p10:=fun hu=>k395 hu p9 p2 p3 p5 p7 a3
   let p11:=nn (fun hu=>k22 hu a1 p8)
   let p12:=fun hu=>k220 p11 hu
   let p13:=fun hu=>k398 p12 hu p9 p1 p2 p3 a0 a3
   k35 p10 p13 p4
  have k437:c 39 = 0 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k126 hu a0
   let p1:=fun hu=>k434 hu a1
   let p2:=nn (fun hu=>k51 p0 hu p1)
   let p3:=fun hu=>k268 hu p2
   let p4:=fun hu=>k153 a0 hu
   let p5:=fun hu=>k261 hu a1
   let p6:=fun hu=>k316 hu p4 p5
   let p7:=fun hu=>k99 hu a0
   let p8:=fun hu=>k338 hu p6 p7
   let p9:=nn (fun hu=>k318 p8 p7 p3 hu)
   let p10:=fun hu=>k181 hu p9
   let p11:=nn (fun hu=>k26 hu p3 p10)
   let p12:=fun hu=>k170 hu p11
   let p13:=fun hu=>k341 a0 hu p5
   let p14:=fun hu=>k224 hu a1
   let p15:=nn (fun hu=>k68 hu p13 p14)
   let p16:=fun hu=>k159 hu p15
   let p17:=fun hu=>k252 hu p9
   let p18:=nn (fun hu=>k44 p16 hu p17)
   let p19:=fun hu=>k92 hu p18
   let p20:=fun hu=>k112 hu p15
   let p21:=fun hu=>k297 hu
   let p22:=nn (fun hu=>k30 p20 p21 hu)
   let p23:=fun hu=>k174 hu p22
   k21 p12 p19 p23
  have k438:c 41 = 1 → c 45 ≠ 2 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k206 hu a0
   let p1:=fun hu=>k437 hu a2
   let p2:=fun hu=>k70 hu a0
   let p3:=fun hu=>k435 hu p2 a2
   let p4:=nn (fun hu=>k55 p1 p3 hu)
   let p5:=fun hu=>k61 a0 hu
   let p6:=nn (fun hu=>k390 hu p5 p4 a1)
   let p7:=fun hu=>k296 hu p6
   let p8:=fun hu=>k233 hu p6
   let p9:=fun hu=>k141 hu p6
   let p10:=fun hu=>k81 hu p6
   let p11:=fun hu=>k249 hu p4
   let p12:=fun hu=>k193 hu p4
   let p13:=fun hu=>k95 hu p4
   let p14:=fun hu=>k75 hu p4
   let p15:=fun hu=>k392 hu p7 p8 p9 p10 p11 p12 p13 p14 a1
   let p16:=fun hu=>k395 hu p15 p8 p9 p11 p13 a1
   let p17:=nn (fun hu=>k35 p16 hu p10)
   let p18:=nn (fun hu=>k398 hu p17 p15 p7 p8 p9 p4 a1)
   let p19:=fun hu=>k225 hu p18
   let p20:=nn (fun hu=>k436 p4 hu p5 a1)
   let p21:=fun hu=>k190 hu p20
   let p22:=fun hu=>k50 p18 hu
   let p23:=nn (fun hu=>k310 p4 hu p19 p21 p22)
   let p24:=fun hu=>k143 p23 hu
   let p25:=fun hu=>k236 p18 hu
   let p26:=fun hu=>k132 p17 hu
   let p27:=nn (fun hu=>k63 p25 p26 hu)
   let p28:=fun hu=>k187 hu p27
   let p29:=nn (fun hu=>k41 hu p24 p28)
   let p30:=fun hu=>k123 hu p29
   let p31:=fun hu=>k121 hu p17
   let p32:=nn (fun hu=>k25 p30 p31 hu)
   let p33:=fun hu=>k213 hu p32
   let p34:=nn (fun hu=>k13 hu p0 p33)
   let p35:=fun hu=>k167 p34 hu
   let p36:=nn (fun hu=>k53 p35 hu p8)
   let p37:=nn (fun hu=>k393 p18 hu p30 p8 p9 p11 p13 a1)
   let p38:=fun hu=>k275 hu p37
   let p39:=nn (fun hu=>k6 hu p15 p38)
   let p40:=fun hu=>k291 p39 hu
   let p41:=nn (fun hu=>k67 p40 hu a1)
   k263 p36 p41
  have k439:c 44 = 2 → c 0 ≠ 1 → c 39 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k296 hu a0
   let p1:=fun hu=>k233 hu a0
   let p2:=fun hu=>k141 hu a0
   let p3:=fun hu=>k81 hu a0
   let p4:=fun hu=>k249 hu a2
   let p5:=fun hu=>k193 hu a2
   let p6:=fun hu=>k95 hu a2
   let p7:=fun hu=>k75 hu a2
   let p8:=fun hu=>k392 hu p0 p1 p2 p3 p4 p5 p6 p7 a3
   let p9:=fun hu=>k395 hu p8 p1 p2 p4 p6 a3
   let p10:=nn (fun hu=>k35 p9 hu p3)
   let p11:=nn (fun hu=>k398 hu p10 p8 p0 p1 p2 a2 a3)
   let p12:=fun hu=>k225 hu p11
   let p13:=fun hu=>k50 p11 hu
   let p14:=nn (fun hu=>k310 a2 hu p12 a1 p13)
   let p15:=fun hu=>k143 p14 hu
   let p16:=fun hu=>k236 p11 hu
   let p17:=fun hu=>k132 p10 hu
   let p18:=nn (fun hu=>k63 p16 p17 hu)
   let p19:=fun hu=>k187 hu p18
   let p20:=nn (fun hu=>k41 hu p15 p19)
   let p21:=fun hu=>k196 hu p20
   let p22:=nn (fun hu=>k38 p21 hu p4)
   let p23:=fun hu=>k200 hu p22
   let p24:=fun hu=>k123 hu p20
   let p25:=fun hu=>k121 hu p10
   let p26:=nn (fun hu=>k25 p24 p25 hu)
   let p27:=fun hu=>k213 hu p26
   let p28:=nn (fun hu=>k13 hu p23 p27)
   let p29:=fun hu=>k167 p28 hu
   let p30:=nn (fun hu=>k53 p29 hu p1)
   let p31:=nn (fun hu=>k393 p11 hu p24 p1 p2 p4 p6 a3)
   let p32:=fun hu=>k275 hu p31
   let p33:=nn (fun hu=>k6 hu p8 p32)
   let p34:=fun hu=>k291 p33 hu
   let p35:=nn (fun hu=>k67 p34 hu a3)
   k263 p30 p35
  have k440:c 40 ≠ 0 → c 39 = 2 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k128 hu a1
   let p1:=fun hu=>k261 hu a2
   let p2:=fun hu=>k399 a1 p0 hu p1
   let p3:=fun hu=>k224 hu a2
   let p4:=nn (fun hu=>k68 hu p2 p3)
   let p5:=fun hu=>k159 hu p4
   let p6:=fun hu=>k155 a1 hu
   let p7:=fun hu=>k101 hu a1
   let p8:=nn (fun hu=>k364 a0 hu p6 p7 p1)
   let p9:=fun hu=>k252 hu p8
   let p10:=nn (fun hu=>k44 p5 hu p9)
   let p11:=fun hu=>k92 hu p10
   let p12:=fun hu=>k112 hu p4
   let p13:=fun hu=>k297 hu
   let p14:=nn (fun hu=>k30 p12 p13 hu)
   let p15:=fun hu=>k174 hu p14
   let p16:=nn (fun hu=>k21 hu p11 p15)
   let p17:=fun hu=>k170 p16 hu
   let p18:=nn (fun hu=>k58 a0 hu p6)
   let p19:=fun hu=>k115 hu p18
   let p20:=fun hu=>k316 hu a0 p1
   let p21:=nn (fun hu=>k39 hu p19 p20)
   let p22:=fun hu=>k156 hu p21
   let p23:=nn (fun hu=>k24 p22 hu p7)
   let p24:=fun hu=>k215 p23 hu
   let p25:=fun hu=>k181 hu p8
   k26 p17 p24 p25
  have k441:c 41 ≠ 2 → c 39 = 2 → c 45 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k390 hu a0 a1 a2)
   let p1:=nn (fun hu=>k439 p0 hu a1 a2)
   let p2:=nn (fun hu=>k436 a1 hu a0 a2)
   k190 p1 p2
  have k442:c 39 = 2 → c 45 ≠ 2 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k128 hu a0
   let p1:=fun hu=>k261 hu a2
   let p2:=fun hu=>k399 a0 p0 hu p1
   let p3:=fun hu=>k224 hu a2
   let p4:=nn (fun hu=>k68 hu p2 p3)
   let p5:=fun hu=>k276 hu p4
   let p6:=nn (fun hu=>k440 hu a0 a2)
   let p7:=fun hu=>k117 hu p6
   let p8:=nn (fun hu=>k46 p7 hu p1)
   let p9:=fun hu=>k176 hu p8
   let p10:=nn (fun hu=>k37 p5 p9 hu)
   let p11:=fun hu=>k204 p10 hu
   let p12:=fun hu=>k321 hu p11
   let p13:=nn (fun hu=>k441 hu a0 a1)
   let p14:=fun hu=>k71 hu p13
   let p15:=nn (fun hu=>k31 p12 hu p14)
   let p16:=fun hu=>k242 hu p6
   let p17:=nn (fun hu=>k47 p16 hu p11)
   k83 p15 p17
  have k443:c 45 ≠ 2 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k438 hu a0 a1
   let p1:=fun hu=>k437 hu a1
   let p2:=fun hu=>k442 hu a0 a1
   let p3:=nn (fun hu=>k55 p1 hu p2)
   let p4:=fun hu=>k248 hu p3
   let p5:=fun hu=>k192 hu p3
   let p6:=fun hu=>k94 hu p3
   let p7:=fun hu=>k74 hu p3
   k431 p0 p4 a0 p5 p6 p7
  have k444:c 44 = 2 → c 41 ≠ 1 → c 21 ≠ 0 → c 36 = 0 → c 39 = 1 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k296 hu a0
   let p1:=fun hu=>k81 hu a0
   let p2:=fun hu=>k326 a3 a2 hu a0 a5
   k343 p0 p1 p2 a1 a4 a5
  have k445:c 39 = 1 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k435 a0 hu a1)
   let p1:=fun hu=>k70 p0 hu
   let p2:=fun hu=>k32 hu p0
   let p3:=fun hu=>k127 hu a0
   let p4:=fun hu=>k434 hu a1
   let p5:=nn (fun hu=>k51 hu p3 p4)
   let p6:=nn (fun hu=>k443 hu a1)
   let p7:=fun hu=>k444 hu p1 p2 p5 a0 p6
   let p8:=fun hu=>k353 a0 hu p7 p6
   let p9:=nn (fun hu=>k64 hu p8 p7)
   let p10:=fun hu=>k192 hu a0
   let p11:=nn (fun hu=>k347 p9 hu p10 p6)
   let p12:=fun hu=>k264 hu p6
   let p13:=nn (fun hu=>k401 p11 p12 hu p1)
   let p14:=nn (fun hu=>k350 hu p1 a0 p7 p6)
   let p15:=fun hu=>k248 hu a0
   let p16:=fun hu=>k241 hu p6
   let p17:=nn (fun hu=>k352 p14 p15 hu p7 p12 p16)
   let p18:=fun hu=>k36 p17 hu
   let p19:=nn (fun hu=>k345 hu p18 p7 p12 p16)
   k14 p13 p19
  have k446:c 44 = 0 → c 22 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k437 hu a2
   let p1:=fun hu=>k445 hu a2
   let p2:=nn (fun hu=>k55 p0 p1 hu)
   let p3:=fun hu=>k294 hu a0
   let p4:=nn (fun hu=>k443 hu a2)
   let p5:=nn (fun hu=>k347 a0 a1 hu p4)
   let p6:=fun hu=>k86 p5 hu
   let p7:=nn (fun hu=>k33 a1 p6 hu)
   let p8:=fun hu=>k110 p7 hu
   let p9:=nn (fun hu=>k45 p3 hu p8)
   let p10:=fun hu=>k280 hu p9
   let p11:=fun hu=>k293 hu p4
   let p12:=nn (fun hu=>k6 hu p10 p11)
   let p13:=fun hu=>k273 p12 hu
   let p14:=fun hu=>k229 hu p5
   let p15:=fun hu=>k139 hu a0
   let p16:=fun hu=>k272 hu p4
   let p17:=nn (fun hu=>k40 p15 hu p16)
   let p18:=fun hu=>k106 hu p17
   let p19:=nn (fun hu=>k10 p13 p18 hu)
   let p20:=fun hu=>k227 p19 hu
   let p21:=nn (fun hu=>k310 p2 hu p13 p14 p20)
   let p22:=fun hu=>k143 p21 hu
   let p23:=fun hu=>k320 hu p13 p14 p20
   let p24:=fun hu=>k75 hu p2
   let p25:=nn (fun hu=>k22 p23 hu p24)
   let p26:=fun hu=>k221 p25 hu
   let p27:=nn (fun hu=>k49 hu p26 p20)
   let p28:=fun hu=>k236 p27 hu
   let p29:=fun hu=>k103 p17 hu
   let p30:=nn (fun hu=>k63 p28 p29 hu)
   let p31:=fun hu=>k187 hu p30
   let p32:=nn (fun hu=>k41 hu p22 p31)
   let p33:=fun hu=>k123 hu p32
   let p34:=fun hu=>k79 hu a0
   let p35:=fun hu=>k133 hu p30
   let p36:=nn (fun hu=>k35 p34 hu p35)
   let p37:=fun hu=>k121 hu p36
   let p38:=fun hu=>k241 hu p4
   k25 p33 p37 p38
  have k447:c 44 ≠ 2 → c 44 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k64 a1 hu a0)
   let p1:=nn (fun hu=>k443 hu a2)
   let p2:=fun hu=>k437 hu a2
   k356 p0 a0 p1 p2
  have k448:c 44 = 2 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k437 hu a1
   let p1:=fun hu=>k445 hu a1
   let p2:=nn (fun hu=>k55 p0 p1 hu)
   let p3:=nn (fun hu=>k443 hu a1)
   let p4:=fun hu=>k315 p0 p1 hu a0 p3
   let p5:=fun hu=>k296 hu a0
   let p6:=fun hu=>k81 hu a0
   k337 p2 p4 p5 p6 p3
  have k449:c 0 = 0 → c 35 ≠ 0 → c 47 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k76 a0 hu
   let p1:=fun hu=>k448 hu a2
   let p2:=nn (fun hu=>k447 p1 hu a2)
   let p3:=fun hu=>k139 hu p2
   let p4:=nn (fun hu=>k443 hu a2)
   let p5:=fun hu=>k272 hu p4
   let p6:=nn (fun hu=>k40 p3 hu p5)
   let p7:=fun hu=>k106 hu p6
   let p8:=fun hu=>k189 a0 hu
   let p9:=fun hu=>k437 hu a2
   let p10:=fun hu=>k445 hu a2
   let p11:=nn (fun hu=>k55 p9 p10 hu)
   let p12:=fun hu=>k75 hu p11
   let p13:=nn (fun hu=>k22 p8 hu p12)
   let p14:=fun hu=>k221 p13 hu
   let p15:=nn (fun hu=>k49 a1 p14 hu)
   let p16:=fun hu=>k227 hu p15
   k10 p0 p7 p16
  have k450:c 0 ≠ 0 → c 47 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k448 hu a1
   let p1:=nn (fun hu=>k447 p0 hu a1)
   let p2:=fun hu=>k294 hu p1
   let p3:=nn (fun hu=>k446 p1 hu a1)
   let p4:=fun hu=>k34 p3 hu
   let p5:=fun hu=>k437 hu a1
   let p6:=fun hu=>k445 hu a1
   let p7:=nn (fun hu=>k55 p5 p6 hu)
   let p8:=fun hu=>k193 hu p7
   let p9:=fun hu=>k387 hu p4 a0 p8
   let p10:=nn (fun hu=>k45 p2 hu p9)
   let p11:=fun hu=>k280 hu p10
   let p12:=nn (fun hu=>k443 hu a1)
   let p13:=fun hu=>k293 hu p12
   let p14:=nn (fun hu=>k6 hu p11 p13)
   let p15:=fun hu=>k273 p14 hu
   let p16:=fun hu=>k139 hu p1
   let p17:=fun hu=>k272 hu p12
   let p18:=nn (fun hu=>k40 p16 hu p17)
   let p19:=fun hu=>k106 hu p18
   let p20:=fun hu=>k85 hu p3
   let p21:=nn (fun hu=>k9 p20 hu p8)
   let p22:=fun hu=>k229 hu p21
   let p23:=nn (fun hu=>k2 a0 p22 hu)
   let p24:=fun hu=>k78 p23 hu
   k10 p15 p19 p24
  have k451:c 47 = 2 → False :=fun a0=>
   let p0:=fun hu=>k437 hu a0
   let p1:=fun hu=>k445 hu a0
   let p2:=nn (fun hu=>k55 p0 p1 hu)
   let p3:=nn (fun hu=>k450 hu a0)
   let p4:=fun hu=>k76 p3 hu
   let p5:=fun hu=>k3 p3 hu
   let p6:=nn (fun hu=>k449 p3 hu a0)
   let p7:=fun hu=>k50 p6 hu
   let p8:=nn (fun hu=>k310 p2 hu p4 p5 p7)
   let p9:=fun hu=>k143 p8 hu
   let p10:=fun hu=>k236 p6 hu
   let p11:=fun hu=>k448 hu a0
   let p12:=nn (fun hu=>k447 p11 hu a0)
   let p13:=fun hu=>k139 hu p12
   let p14:=nn (fun hu=>k443 hu a0)
   let p15:=fun hu=>k272 hu p14
   let p16:=nn (fun hu=>k40 p13 hu p15)
   let p17:=fun hu=>k103 p16 hu
   let p18:=nn (fun hu=>k63 p10 p17 hu)
   let p19:=fun hu=>k187 hu p18
   let p20:=nn (fun hu=>k41 hu p9 p19)
   let p21:=fun hu=>k123 hu p20
   let p22:=fun hu=>k79 hu p12
   let p23:=fun hu=>k133 hu p18
   let p24:=nn (fun hu=>k35 p22 hu p23)
   let p25:=fun hu=>k121 hu p24
   let p26:=fun hu=>k241 hu p14
   k25 p21 p25 p26
  have k452:c 47 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k303 hu
   let p1:=fun hu=>k451 hu
   k69 a0 p0 p1
  have k453:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k223 a0 hu
   k452 p0
  have k454:c 32 = 0 → False :=fun a0=>
   let p0:=fun hu=>k260 a0 hu
   k452 p0
  have k455:c 44 ≠ 2 → c 45 = 2 → c 23 ≠ 0 → c 44 ≠ 1 → c 39 ≠ 1 → c 0 ≠ 1 → c 43 ≠ 0 → c 6 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k64 hu a3 a0)
   let p1:=fun hu=>k139 hu p0
   let p2:=fun hu=>k107 a7 hu
   let p3:=nn (fun hu=>k40 p1 hu p2)
   let p4:=fun hu=>k103 p3 hu
   let p5:=nn (fun hu=>k63 a6 p4 hu)
   let p6:=fun hu=>k133 hu p5
   let p7:=nn (fun hu=>k35 a2 hu p6)
   let p8:=fun hu=>k121 hu p7
   let p9:=fun hu=>k241 hu a1
   let p10:=nn (fun hu=>k25 hu p8 p9)
   let p11:=fun hu=>k123 p10 hu
   let p12:=fun hu=>k187 hu p5
   let p13:=nn (fun hu=>k41 p11 hu p12)
   let p14:=fun hu=>k197 hu p13
   let p15:=fun hu=>k264 hu a1
   let p16:=nn (fun hu=>k345 hu p6 a0 p15 p9)
   let p17:=fun hu=>k201 p16 hu
   let p18:=nn (fun hu=>k38 hu p14 p17)
   let p19:=fun hu=>k143 hu p13
   let p20:=fun hu=>k11 hu a7
   let p21:=fun hu=>k227 a7 hu
   let p22:=fun hu=>k310 hu p19 p20 a5 p21
   let p23:=nn (fun hu=>k55 hu a4 p22)
   k247 p18 p23
  have k456:c 32 ≠ 2 → c 36 = 1 → c 33 ≠ 2 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k454 hu
   let p2:=nn (fun hu=>k46 p1 hu a0)
   let p3:=fun hu=>k176 hu p2
   let p4:=fun hu=>k453 hu
   let p5:=nn (fun hu=>k319 a1 hu a3 a4 a5 a0)
   let p6:=fun hu=>k127 a1 hu
   let p7:=fun hu=>k52 a1 hu
   let p8:=fun hu=>k335 p5 p6 p7 hu a0
   let p9:=nn (fun hu=>k68 p4 p8 hu)
   let p10:=fun hu=>k278 hu p9
   let p11:=nn (fun hu=>k37 hu p3 p10)
   let p12:=fun hu=>k202 p11 hu
   let p13:=nn (fun hu=>k47 p12 hu a2)
   let p14:=fun hu=>k72 hu p13
   let p15:=fun hu=>k88 hu p11
   let p16:=fun hu=>k305 hu
   let p17:=fun hu=>k235 hu p5
   let p18:=nn (fun hu=>k29 p16 hu p17)
   let p19:=fun hu=>k245 hu p18
   let p20:=nn (fun hu=>k15 p15 p19 hu)
   let p21:=fun hu=>k137 hu p20
   k5 p0 p14 p21
  have k457:c 30 = 1 → c 13 ≠ 0 → c 42 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k251 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a2)
   let p2:=fun hu=>k179 hu p1
   let p3:=fun hu=>k92 hu a0
   let p4:=nn (fun hu=>k21 a1 p3 hu)
   let p5:=fun hu=>k172 p4 hu
   k26 p2 a3 p5
  have k458:c 36 = 1 → c 33 ≠ 2 → c 40 ≠ 0 → c 16 ≠ 0 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k297 hu
   let p1:=fun hu=>k453 hu
   let p2:=nn (fun hu=>k456 hu a0 a1 a4 a5 a6)
   let p3:=fun hu=>k119 p2 hu
   let p4:=nn (fun hu=>k58 a2 hu p3)
   let p5:=fun hu=>k243 hu p4
   let p6:=nn (fun hu=>k47 hu p5 a1)
   let p7:=fun hu=>k202 hu p6
   let p8:=fun hu=>k177 hu p2
   let p9:=nn (fun hu=>k37 p7 hu p8)
   let p10:=fun hu=>k277 p9 hu
   let p11:=nn (fun hu=>k68 p1 p10 hu)
   let p12:=fun hu=>k113 hu p11
   let p13:=nn (fun hu=>k30 hu p0 p12)
   let p14:=fun hu=>k173 hu p13
   let p15:=fun hu=>k301 hu
   let p16:=fun hu=>k306 hu
   let p17:=fun hu=>k184 hu p2
   let p18:=nn (fun hu=>k19 hu p16 p17)
   let p19:=fun hu=>k134 p18 hu
   let p20:=fun hu=>k115 hu p4
   let p21:=nn (fun hu=>k39 p19 p20 hu)
   let p22:=fun hu=>k209 hu p21
   let p23:=nn (fun hu=>k4 hu p15 p22)
   let p24:=fun hu=>k265 p23 hu
   let p25:=fun hu=>k158 hu p21
   let p26:=nn (fun hu=>k24 a3 hu p25)
   let p27:=fun hu=>k145 hu p26
   let p28:=nn (fun hu=>k23 p24 p27 hu)
   let p29:=fun hu=>k98 p28 hu
   let p30:=fun hu=>k268 hu a0
   let p31:=fun hu=>k457 hu p14 p29 p30
   let p32:=fun hu=>k161 hu p11
   let p33:=nn (fun hu=>k44 hu p31 p32)
   let p34:=fun hu=>k257 hu p33
   let p35:=fun hu=>k89 hu p9
   let p36:=fun hu=>k323 hu p29 p31
   k15 p34 p35 p36
  have k459:c 30 ≠ 1 → c 8 ≠ 2 → c 42 ≠ 2 → c 36 = 2 → c 33 ≠ 2 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k330 a2 a3 a0 hu)
   let p1:=fun hu=>k119 p0 hu
   let p2:=nn (fun hu=>k58 a5 hu p1)
   let p3:=fun hu=>k243 hu p2
   let p4:=nn (fun hu=>k47 hu p3 a4)
   let p5:=fun hu=>k202 hu p4
   let p6:=fun hu=>k177 hu p0
   let p7:=nn (fun hu=>k37 p5 hu p6)
   let p8:=fun hu=>k89 hu p7
   let p9:=nn (fun hu=>k15 hu p8 a1)
   let p10:=fun hu=>k257 p9 hu
   let p11:=fun hu=>k453 hu
   let p12:=fun hu=>k277 p7 hu
   let p13:=nn (fun hu=>k68 p11 p12 hu)
   let p14:=fun hu=>k161 hu p13
   k44 p10 a0 p14
  have k460:c 8 ≠ 2 → c 42 ≠ 2 → c 36 = 2 → c 33 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k454 hu
   let p2:=fun hu=>k153 a4 hu
   let p3:=nn (fun hu=>k459 hu a0 a1 a2 a3 p2)
   let p4:=fun hu=>k258 hu p3
   let p5:=nn (fun hu=>k15 hu p4 a0)
   let p6:=fun hu=>k88 p5 hu
   let p7:=fun hu=>k453 hu
   let p8:=fun hu=>k160 p3 hu
   let p9:=nn (fun hu=>k68 p7 p8 hu)
   let p10:=fun hu=>k278 hu p9
   let p11:=nn (fun hu=>k37 p6 hu p10)
   let p12:=fun hu=>k176 p11 hu
   let p13:=nn (fun hu=>k46 p1 p12 hu)
   let p14:=fun hu=>k184 hu p13
   let p15:=nn (fun hu=>k19 hu p0 p14)
   let p16:=fun hu=>k134 p15 hu
   let p17:=fun hu=>k119 p13 hu
   let p18:=nn (fun hu=>k58 p2 hu p17)
   let p19:=fun hu=>k115 hu p18
   let p20:=fun hu=>k99 hu a4
   let p21:=fun hu=>k299 hu
   let p22:=fun hu=>k130 hu a2
   let p23:=nn (fun hu=>k43 hu p21 p22)
   let p24:=fun hu=>k151 hu p23
   let p25:=nn (fun hu=>k457 p3 p24 a1 hu)
   let p26:=fun hu=>k215 hu p25
   let p27:=nn (fun hu=>k24 p20 p26 hu)
   let p28:=fun hu=>k158 p27 hu
   k39 p16 p19 p28
  have k461:c 42 ≠ 2 → c 36 = 2 → c 33 ≠ 2 → c 39 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k454 hu
   let p2:=fun hu=>k300 hu
   let p3:=nn (fun hu=>k460 hu a0 a1 a2 a3)
   let p4:=fun hu=>k137 hu p3
   let p5:=nn (fun hu=>k5 p2 hu p4)
   let p6:=fun hu=>k72 p5 hu
   let p7:=nn (fun hu=>k47 hu p6 a2)
   let p8:=fun hu=>k202 hu p7
   let p9:=fun hu=>k90 p3 hu
   let p10:=nn (fun hu=>k37 p8 hu p9)
   let p11:=fun hu=>k176 p10 hu
   let p12:=nn (fun hu=>k46 p1 p11 hu)
   let p13:=fun hu=>k184 hu p12
   let p14:=nn (fun hu=>k19 hu p0 p13)
   let p15:=fun hu=>k134 p14 hu
   let p16:=fun hu=>k153 a3 hu
   let p17:=fun hu=>k119 p12 hu
   let p18:=nn (fun hu=>k58 p16 hu p17)
   let p19:=fun hu=>k115 hu p18
   let p20:=fun hu=>k99 hu a3
   let p21:=nn (fun hu=>k323 p3 a0 hu)
   let p22:=fun hu=>k299 hu
   let p23:=fun hu=>k130 hu a1
   let p24:=nn (fun hu=>k43 hu p22 p23)
   let p25:=fun hu=>k151 hu p24
   let p26:=nn (fun hu=>k457 p21 p25 a0 hu)
   let p27:=fun hu=>k215 hu p26
   let p28:=nn (fun hu=>k24 p20 p27 hu)
   let p29:=fun hu=>k158 p28 hu
   k39 p15 p19 p29
  have k462:c 26 = 2 → c 15 ≠ 2 → c 16 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k209 hu a0
   let p2:=nn (fun hu=>k4 hu p0 p1)
   let p3:=fun hu=>k265 p2 hu
   let p4:=fun hu=>k158 hu a0
   let p5:=nn (fun hu=>k24 a2 hu p4)
   let p6:=fun hu=>k145 hu p5
   k23 p3 p6 a1
  have k463:c 24 = 0 → c 8 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k300 hu
   let p1:=fun hu=>k202 a0 hu
   let p2:=nn (fun hu=>k47 p1 hu a2)
   let p3:=fun hu=>k72 hu p2
   let p4:=fun hu=>k88 hu a0
   let p5:=nn (fun hu=>k15 p4 a1 hu)
   let p6:=fun hu=>k137 hu p5
   k5 p0 p3 p6
  have k464:c 32 = 2 → c 26 ≠ 2 → c 40 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k306 hu
   let p1:=fun hu=>k184 hu a0
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k134 p2 hu
   let p4:=fun hu=>k119 a0 hu
   let p5:=nn (fun hu=>k58 a2 hu p4)
   let p6:=fun hu=>k115 hu p5
   k39 p3 p6 a1
  have k465:c 33 ≠ 2 → c 39 = 0 → c 43 = 2 → c 44 = 2 → c 45 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k305 hu
   let p1:=fun hu=>k126 hu a1
   let p2:=fun hu=>k153 a1 hu
   let p3:=fun hu=>k99 hu a1
   let p4:=fun hu=>k458 hu a0 p2 p3 a2 a3 a4
   let p5:=nn (fun hu=>k51 p1 p4 hu)
   let p6:=nn (fun hu=>k461 hu p5 a0 a1)
   let p7:=fun hu=>k235 hu p6
   let p8:=nn (fun hu=>k29 p0 hu p7)
   let p9:=fun hu=>k245 hu p8
   let p10:=fun hu=>k463 hu p9 a0
   let p11:=fun hu=>k454 hu
   let p12:=fun hu=>k98 hu p6
   let p13:=fun hu=>k462 hu p12 p3
   let p14:=fun hu=>k464 hu p13 p2
   let p15:=nn (fun hu=>k46 p11 hu p14)
   let p16:=fun hu=>k176 hu p15
   let p17:=nn (fun hu=>k37 p10 p16 hu)
   let p18:=fun hu=>k453 hu
   let p19:=fun hu=>k339 a3 a4 hu p14
   let p20:=nn (fun hu=>k68 p18 p19 hu)
   k278 p17 p20
  have k466:c 30 = 1 → c 18 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k457 a0 hu a2 a1)
   let p1:=fun hu=>k173 p0 hu
   let p2:=fun hu=>k297 hu
   let p3:=fun hu=>k453 hu
   let p4:=fun hu=>k160 a0 hu
   let p5:=nn (fun hu=>k68 p3 p4 hu)
   let p6:=fun hu=>k113 hu p5
   k30 p1 p2 p6
  have k467:c 43 = 2 → c 45 = 2 → c 44 = 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k300 hu
   let p1:=nn (fun hu=>k315 hu a3 a0 a2 a1)
   let p2:=nn (fun hu=>k465 hu p1 a0 a2 a1)
   let p3:=fun hu=>k73 hu p2
   let p4:=nn (fun hu=>k5 p0 hu p3)
   let p5:=fun hu=>k136 p4 hu
   let p6:=fun hu=>k454 hu
   let p7:=fun hu=>k153 p1 hu
   let p8:=fun hu=>k244 p2 hu
   let p9:=nn (fun hu=>k58 p7 hu p8)
   let p10:=fun hu=>k118 hu p9
   let p11:=nn (fun hu=>k46 p6 p10 hu)
   let p12:=nn (fun hu=>k464 p11 hu p7)
   let p13:=fun hu=>k99 hu p1
   let p14:=nn (fun hu=>k462 p12 hu p13)
   let p15:=fun hu=>k98 p14 hu
   let p16:=fun hu=>k158 hu p12
   let p17:=nn (fun hu=>k24 p13 hu p16)
   let p18:=fun hu=>k215 p17 hu
   let p19:=fun hu=>k466 hu p18 p15
   let p20:=fun hu=>k323 hu p15 p19
   let p21:=nn (fun hu=>k15 hu p5 p20)
   let p22:=fun hu=>k257 p21 hu
   let p23:=nn (fun hu=>k44 p22 p19 hu)
   let p24:=fun hu=>k453 hu
   let p25:=nn (fun hu=>k325 p2 p20 hu)
   let p26:=fun hu=>k277 p25 hu
   let p27:=nn (fun hu=>k68 p24 p26 hu)
   k161 p23 p27
  have k468:c 45 = 2 → c 23 ≠ 0 → c 6 = 2 → c 44 ≠ 1 → c 39 ≠ 1 → c 0 ≠ 1 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k455 hu a0 a1 a3 a4 a5 a6 a2)
   let p1:=fun hu=>k467 hu a0 p0 a4
   let p2:=nn (fun hu=>k63 a6 hu p1)
   let p3:=fun hu=>k132 hu p2
   let p4:=fun hu=>k81 hu p0
   k35 a1 p3 p4
  have k469:c 24 ≠ 1 → c 8 ≠ 2 → c 33 ≠ 1 → c 24 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k37 hu a0 a3)
   let p1:=fun hu=>k202 p0 hu
   let p2:=fun hu=>k325 hu a1 a0
   k47 p1 a2 p2
  have k470:c 15 = 2 → c 39 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k98 a0 hu
   let p1:=fun hu=>k99 hu a1
   let p2:=fun hu=>k146 a0 hu
   let p3:=nn (fun hu=>k24 p1 hu p2)
   let p4:=fun hu=>k215 p3 hu
   let p5:=fun hu=>k466 hu p4 p0
   let p6:=fun hu=>k323 hu p0 p5
   let p7:=fun hu=>k153 a1 hu
   let p8:=nn (fun hu=>k338 a0 hu p1)
   let p9:=fun hu=>k116 p8 hu
   let p10:=nn (fun hu=>k58 p7 hu p9)
   let p11:=fun hu=>k243 hu p10
   let p12:=nn (fun hu=>k316 p8 p7 hu)
   let p13:=fun hu=>k177 hu p12
   let p14:=nn (fun hu=>k469 hu p6 p11 p13)
   let p15:=fun hu=>k89 hu p14
   let p16:=nn (fun hu=>k15 hu p15 p6)
   let p17:=fun hu=>k257 p16 hu
   let p18:=fun hu=>k453 hu
   let p19:=fun hu=>k277 p14 hu
   let p20:=nn (fun hu=>k68 p18 p19 hu)
   let p21:=fun hu=>k161 hu p20
   k44 p17 p5 p21
  have k471:c 39 = 0 → False :=fun a0=>
   let p0:=fun hu=>k454 hu
   let p1:=fun hu=>k470 hu a0
   let p2:=fun hu=>k99 hu a0
   let p3:=fun hu=>k462 hu p1 p2
   let p4:=fun hu=>k153 a0 hu
   let p5:=fun hu=>k464 hu p3 p4
   let p6:=nn (fun hu=>k46 p0 hu p5)
   let p7:=fun hu=>k176 hu p6
   let p8:=fun hu=>k453 hu
   let p9:=fun hu=>k341 a0 hu p5
   let p10:=nn (fun hu=>k68 p8 p9 hu)
   let p11:=fun hu=>k278 hu p10
   let p12:=nn (fun hu=>k37 hu p7 p11)
   let p13:=fun hu=>k118 p6 hu
   let p14:=nn (fun hu=>k58 p4 p13 hu)
   let p15:=fun hu=>k244 hu p14
   let p16:=nn (fun hu=>k463 p12 hu p15)
   let p17:=fun hu=>k258 p16 hu
   let p18:=fun hu=>k161 hu p10
   let p19:=nn (fun hu=>k44 hu p17 p18)
   let p20:=fun hu=>k250 p19 hu
   let p21:=fun hu=>k317 hu p1
   let p22:=fun hu=>k305 hu
   let p23:=fun hu=>k245 p16 hu
   let p24:=nn (fun hu=>k29 p22 p23 hu)
   let p25:=fun hu=>k235 p24 hu
   k62 p20 p21 p25
  have k472:c 32 ≠ 2 → c 30 ≠ 1 → c 8 ≠ 2 → c 42 ≠ 2 → c 35 = 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k220 hu a4
   let p1:=fun hu=>k471 hu
   let p2:=fun hu=>k298 hu
   let p3:=fun hu=>k454 hu
   let p4:=nn (fun hu=>k46 p3 hu a0)
   let p5:=fun hu=>k176 hu p4
   let p6:=fun hu=>k325 hu a2 p5
   let p7:=fun hu=>k321 hu p6
   let p8:=fun hu=>k453 hu
   let p9:=fun hu=>k433 hu a0
   let p10:=nn (fun hu=>k68 p8 p9 hu)
   let p11:=fun hu=>k278 hu p10
   let p12:=nn (fun hu=>k469 p5 a2 hu p11)
   let p13:=fun hu=>k83 hu p12
   let p14:=nn (fun hu=>k31 p7 p13 hu)
   let p15:=fun hu=>k166 hu p14
   let p16:=nn (fun hu=>k20 hu p2 p15)
   let p17:=fun hu=>k194 p16 hu
   let p18:=fun hu=>k330 a3 hu a1 a0
   let p19:=nn (fun hu=>k51 p17 hu p18)
   let p20:=fun hu=>k127 p19 hu
   let p21:=nn (fun hu=>k55 p1 p20 hu)
   let p22:=fun hu=>k75 hu p21
   let p23:=nn (fun hu=>k22 p0 hu p22)
   let p24:=fun hu=>k190 hu p23
   let p25:=fun hu=>k11 hu a5
   let p26:=fun hu=>k275 hu a5
   let p27:=fun hu=>k354 hu p24 p25 p26
   let p28:=nn (fun hu=>k45 p27 hu a6)
   let p29:=fun hu=>k280 hu p28
   let p30:=nn (fun hu=>k6 hu p29 p26)
   let p31:=fun hu=>k71 p14 hu
   let p32:=nn (fun hu=>k441 p31 p21 hu)
   let p33:=fun hu=>k295 p28 hu
   let p34:=fun hu=>k236 a4 hu
   let p35:=nn (fun hu=>k468 p32 hu a5 p33 p20 p24 p34)
   k162 p30 p35
  have k473:c 39 ≠ 1 → c 41 ≠ 2 → c 35 = 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k220 hu a2
   let p1:=fun hu=>k471 hu
   let p2:=nn (fun hu=>k55 p1 a0 hu)
   let p3:=fun hu=>k75 hu p2
   let p4:=nn (fun hu=>k22 p0 hu p3)
   let p5:=fun hu=>k190 hu p4
   let p6:=fun hu=>k11 hu a3
   let p7:=fun hu=>k275 hu a3
   let p8:=fun hu=>k354 hu p5 p6 p7
   let p9:=nn (fun hu=>k45 p8 hu a4)
   let p10:=fun hu=>k280 hu p9
   let p11:=nn (fun hu=>k6 hu p10 p7)
   let p12:=nn (fun hu=>k441 a1 p2 hu)
   let p13:=fun hu=>k295 p9 hu
   let p14:=fun hu=>k236 a2 hu
   let p15:=nn (fun hu=>k468 p12 hu a3 p13 a0 p5 p14)
   k162 p11 p15
  have k474:c 21 = 2 → c 30 ≠ 1 → c 42 ≠ 2 → c 35 = 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k298 hu
   let p1:=fun hu=>k166 hu a0
   let p2:=nn (fun hu=>k20 hu p0 p1)
   let p3:=fun hu=>k194 p2 hu
   let p4:=fun hu=>k71 a0 hu
   let p5:=nn (fun hu=>k473 hu p4 a3 a4 a5)
   let p6:=fun hu=>k127 hu p5
   let p7:=nn (fun hu=>k51 p3 p6 hu)
   let p8:=fun hu=>k329 hu a2 p7 a1
   let p9:=fun hu=>k269 hu p7
   let p10:=nn (fun hu=>k26 hu p8 p9)
   let p11:=fun hu=>k214 hu p10
   let p12:=nn (fun hu=>k318 hu p11 p8 a2)
   let p13:=fun hu=>k100 hu p5
   let p14:=nn (fun hu=>k24 p11 p13 hu)
   k146 p12 p14
  have k475:c 36 = 2 → c 16 ≠ 1 → c 30 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a3 a0 a2
   let p1:=fun hu=>k269 hu a0
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k214 hu p2
   let p4:=nn (fun hu=>k318 hu p3 p0 a3)
   let p5:=nn (fun hu=>k24 p3 a1 hu)
   k146 p4 p5
  have k476:c 24 = 1 → c 30 ≠ 1 → c 8 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k89 hu a0
   let p1:=nn (fun hu=>k15 hu p0 a2)
   let p2:=fun hu=>k257 p1 hu
   let p3:=fun hu=>k453 hu
   let p4:=fun hu=>k277 a0 hu
   let p5:=nn (fun hu=>k68 p3 p4 hu)
   let p6:=fun hu=>k161 hu p5
   k44 p2 a1 p6
  have k477:c 30 ≠ 1 → c 8 ≠ 2 → c 31 ≠ 2 → c 42 ≠ 2 → c 35 = 0 → c 6 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k476 hu a0 a1
   let p1:=fun hu=>k325 hu a1 p0
   let p2:=fun hu=>k321 hu p1
   let p3:=nn (fun hu=>k472 hu a0 a1 a3 a4 a5 a2)
   let p4:=fun hu=>k177 hu p3
   let p5:=nn (fun hu=>k469 p0 a1 hu p4)
   let p6:=fun hu=>k83 hu p5
   let p7:=fun hu=>k474 hu a0 a3 a4 a5 a2
   k31 p2 p6 p7
  have k478:c 44 = 2 → c 41 = 0 → c 41 ≠ 1 → c 39 = 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k56 hu a3
   let p1:=fun hu=>k248 hu a3
   let p2:=fun hu=>k192 hu a3
   let p3:=fun hu=>k94 hu a3
   let p4:=fun hu=>k74 hu a3
   let p5:=nn (fun hu=>k431 a2 p1 hu p2 p3 p4)
   let p6:=fun hu=>k322 a1 p0 hu a0 p5
   let p7:=fun hu=>k81 hu a0
   k333 a1 a3 p6 a4 p7 p5
  have k479:c 8 ≠ 2 → c 42 ≠ 2 → c 4 ≠ 2 → c 22 ≠ 1 → c 35 = 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k298 hu
   let p1:=fun hu=>k297 hu
   let p2:=fun hu=>k453 hu
   let p3:=nn (fun hu=>k477 hu a0 a6 a1 a4 a5)
   let p4:=fun hu=>k160 p3 hu
   let p5:=nn (fun hu=>k68 p2 p4 hu)
   let p6:=fun hu=>k113 hu p5
   let p7:=nn (fun hu=>k30 hu p1 p6)
   let p8:=fun hu=>k173 hu p7
   let p9:=nn (fun hu=>k466 p3 hu a1)
   let p10:=fun hu=>k28 p9 hu
   let p11:=fun hu=>k311 hu p8 p10
   let p12:=fun hu=>k268 p9 hu
   let p13:=nn (fun hu=>k51 p11 p12 hu)
   let p14:=fun hu=>k195 hu p13
   let p15:=nn (fun hu=>k20 hu p0 p14)
   let p16:=fun hu=>k165 p15 hu
   let p17:=fun hu=>k471 hu
   let p18:=fun hu=>k128 p13 hu
   let p19:=nn (fun hu=>k55 p17 hu p18)
   let p20:=fun hu=>k154 p19 hu
   let p21:=fun hu=>k454 hu
   let p22:=fun hu=>k258 hu p3
   let p23:=nn (fun hu=>k15 hu p22 a0)
   let p24:=fun hu=>k88 p23 hu
   let p25:=fun hu=>k278 hu p5
   let p26:=nn (fun hu=>k37 p24 hu p25)
   let p27:=fun hu=>k176 p26 hu
   let p28:=nn (fun hu=>k46 p21 p27 hu)
   let p29:=fun hu=>k119 p28 hu
   let p30:=nn (fun hu=>k58 hu p20 p29)
   let p31:=fun hu=>k242 hu p30
   let p32:=fun hu=>k203 p26 hu
   let p33:=nn (fun hu=>k47 p31 p32 hu)
   let p34:=fun hu=>k84 hu p33
   let p35:=nn (fun hu=>k31 p16 hu p34)
   let p36:=fun hu=>k70 p35 hu
   let p37:=fun hu=>k192 hu p19
   let p38:=nn (fun hu=>k9 hu p37 a2)
   let p39:=fun hu=>k85 p38 hu
   let p40:=nn (fun hu=>k33 p39 a3 hu)
   let p41:=fun hu=>k255 p40 hu
   let p42:=nn (fun hu=>k59 hu p36 p41)
   let p43:=fun hu=>k478 hu p42 p36 p19 a6
   let p44:=fun hu=>k248 hu p19
   let p45:=fun hu=>k94 hu p19
   let p46:=fun hu=>k74 hu p19
   let p47:=nn (fun hu=>k431 p36 p44 hu p37 p45 p46)
   let p48:=nn (fun hu=>k348 p42 hu p19 p43 p47)
   let p49:=fun hu=>k228 hu p38
   let p50:=fun hu=>k78 hu a5
   let p51:=nn (fun hu=>k2 p49 hu p50)
   let p52:=fun hu=>k11 hu a5
   let p53:=nn (fun hu=>k400 p51 hu a6 p52)
   let p54:=fun hu=>k163 p53 hu
   let p55:=fun hu=>k150 p40 hu
   let p56:=fun hu=>k241 hu p47
   k352 p48 p44 p54 p43 p55 p56
  have k480:c 41 ≠ 1 → c 44 ≠ 0 → c 41 ≠ 2 → c 39 = 1 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k59 hu a0 a2)
   let p1:=fun hu=>k478 hu p0 a0 a3 a4
   let p2:=fun hu=>k248 hu a3
   let p3:=fun hu=>k192 hu a3
   let p4:=fun hu=>k94 hu a3
   let p5:=fun hu=>k74 hu a3
   let p6:=nn (fun hu=>k431 a0 p2 hu p3 p4 p5)
   let p7:=nn (fun hu=>k348 p0 hu a3 p1 p6)
   let p8:=nn (fun hu=>k64 a1 hu p1)
   let p9:=fun hu=>k80 hu p8
   let p10:=fun hu=>k264 hu p6
   let p11:=fun hu=>k241 hu p6
   k352 p7 p2 p9 p1 p10 p11
  have k481:c 42 ≠ 2 → c 4 ≠ 2 → c 22 ≠ 1 → c 35 = 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k454 hu
   let p1:=nn (fun hu=>k479 hu a0 a1 a2 a3 a4 a5)
   let p2:=fun hu=>k16 hu p1
   let p3:=fun hu=>k298 hu
   let p4:=fun hu=>k297 hu
   let p5:=fun hu=>k453 hu
   let p6:=nn (fun hu=>k323 p1 a0 hu)
   let p7:=fun hu=>k160 p6 hu
   let p8:=nn (fun hu=>k68 p5 p7 hu)
   let p9:=fun hu=>k113 hu p8
   let p10:=nn (fun hu=>k30 hu p4 p9)
   let p11:=fun hu=>k173 hu p10
   let p12:=nn (fun hu=>k466 p6 hu a0)
   let p13:=fun hu=>k28 p12 hu
   let p14:=fun hu=>k311 hu p11 p13
   let p15:=fun hu=>k268 p12 hu
   let p16:=nn (fun hu=>k51 p14 p15 hu)
   let p17:=fun hu=>k195 hu p16
   let p18:=nn (fun hu=>k20 hu p3 p17)
   let p19:=fun hu=>k165 p18 hu
   let p20:=fun hu=>k471 hu
   let p21:=fun hu=>k128 p16 hu
   let p22:=nn (fun hu=>k55 p20 hu p21)
   let p23:=fun hu=>k192 hu p22
   let p24:=nn (fun hu=>k9 hu p23 a1)
   let p25:=fun hu=>k228 hu p24
   let p26:=fun hu=>k78 hu a4
   let p27:=nn (fun hu=>k2 p25 hu p26)
   let p28:=fun hu=>k289 p27 hu
   let p29:=nn (fun hu=>k45 hu p28 a5)
   let p30:=fun hu=>k294 p29 hu
   let p31:=fun hu=>k85 p24 hu
   let p32:=nn (fun hu=>k33 p31 a2 hu)
   let p33:=fun hu=>k255 p32 hu
   let p34:=nn (fun hu=>k480 hu p30 p33 p22 a5)
   let p35:=fun hu=>k70 hu p34
   let p36:=nn (fun hu=>k31 p19 p35 hu)
   let p37:=fun hu=>k84 p36 hu
   let p38:=fun hu=>k463 hu p2 p37
   let p39:=fun hu=>k90 p1 hu
   let p40:=nn (fun hu=>k37 p38 hu p39)
   let p41:=fun hu=>k176 p40 hu
   let p42:=nn (fun hu=>k46 p0 p41 hu)
   let p43:=fun hu=>k300 hu
   let p44:=fun hu=>k137 hu p1
   let p45:=nn (fun hu=>k5 p43 hu p44)
   let p46:=fun hu=>k72 p45 hu
   let p47:=nn (fun hu=>k47 hu p46 p37)
   let p48:=fun hu=>k242 p47 hu
   let p49:=fun hu=>k154 p22 hu
   let p50:=nn (fun hu=>k58 p48 p49 hu)
   k119 p42 p50
  have k482:c 46 = 2 → c 39 = 1 → c 21 ≠ 1 → c 42 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k305 hu
   let p1:=fun hu=>k235 hu a3
   let p2:=nn (fun hu=>k29 p0 hu p1)
   let p3:=fun hu=>k245 hu p2
   let p4:=fun hu=>k298 hu
   let p5:=fun hu=>k297 hu
   let p6:=fun hu=>k113 hu a0
   let p7:=nn (fun hu=>k30 hu p5 p6)
   let p8:=fun hu=>k173 hu p7
   let p9:=fun hu=>k181 hu a3
   let p10:=fun hu=>k311 hu p8 p9
   let p11:=fun hu=>k127 hu a1
   let p12:=nn (fun hu=>k51 p10 p11 hu)
   let p13:=fun hu=>k195 hu p12
   let p14:=nn (fun hu=>k20 hu p4 p13)
   let p15:=fun hu=>k165 p14 hu
   let p16:=nn (fun hu=>k31 p15 a2 hu)
   let p17:=fun hu=>k84 p16 hu
   let p18:=fun hu=>k463 hu p3 p17
   let p19:=fun hu=>k278 hu a0
   let p20:=nn (fun hu=>k37 p18 hu p19)
   let p21:=fun hu=>k203 p20 hu
   let p22:=nn (fun hu=>k47 hu p21 p17)
   let p23:=fun hu=>k242 p22 hu
   let p24:=fun hu=>k154 a1 hu
   let p25:=fun hu=>k454 hu
   let p26:=fun hu=>k176 p20 hu
   let p27:=nn (fun hu=>k46 p25 p26 hu)
   let p28:=fun hu=>k119 p27 hu
   k58 p23 p24 p28
  have k483:c 39 = 1 → c 21 ≠ 1 → c 42 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k298 hu
   let p1:=fun hu=>k453 hu
   let p2:=fun hu=>k482 hu a0 a1 a2
   let p3:=nn (fun hu=>k68 p1 hu p2)
   let p4:=fun hu=>k160 hu p3
   let p5:=fun hu=>k252 hu a2
   let p6:=nn (fun hu=>k44 hu p4 p5)
   let p7:=fun hu=>k91 hu p6
   let p8:=fun hu=>k181 hu a2
   let p9:=fun hu=>k311 hu p7 p8
   let p10:=fun hu=>k127 hu a0
   let p11:=nn (fun hu=>k51 p9 p10 hu)
   let p12:=fun hu=>k195 hu p11
   let p13:=nn (fun hu=>k20 hu p0 p12)
   let p14:=fun hu=>k165 p13 hu
   let p15:=fun hu=>k277 hu p3
   let p16:=nn (fun hu=>k433 p3 hu)
   let p17:=fun hu=>k177 hu p16
   let p18:=nn (fun hu=>k37 hu p15 p17)
   let p19:=fun hu=>k305 hu
   let p20:=fun hu=>k235 hu a2
   let p21:=nn (fun hu=>k29 p19 hu p20)
   let p22:=fun hu=>k245 hu p21
   let p23:=nn (fun hu=>k463 p18 p22 hu)
   let p24:=fun hu=>k84 hu p23
   k31 p14 a1 p24
  have k484:c 39 ≠ 1 → c 22 ≠ 1 → c 35 = 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k236 a2 hu
   let p1:=nn (fun hu=>k473 a0 hu a2 a3 a4)
   let p2:=fun hu=>k255 hu p1
   let p3:=nn (fun hu=>k33 hu a1 p2)
   let p4:=fun hu=>k108 p3 hu
   let p5:=nn (fun hu=>k45 p4 hu a4)
   let p6:=fun hu=>k280 hu p5
   let p7:=fun hu=>k275 hu a3
   let p8:=nn (fun hu=>k6 hu p6 p7)
   let p9:=fun hu=>k162 p8 hu
   let p10:=fun hu=>k295 p5 hu
   let p11:=fun hu=>k220 hu a2
   let p12:=fun hu=>k471 hu
   let p13:=nn (fun hu=>k55 p12 a0 hu)
   let p14:=fun hu=>k75 hu p13
   let p15:=nn (fun hu=>k22 p11 hu p14)
   let p16:=fun hu=>k190 hu p15
   let p17:=fun hu=>k468 hu p9 a3 p10 a0 p16 p0
   let p18:=fun hu=>k363 hu a3 p0 p17
   let p19:=fun hu=>k439 hu p16 p13 p17
   k64 p18 p10 p19
  have k485:c 4 ≠ 2 → c 22 ≠ 1 → c 35 = 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k484 hu a1 a2 a3 a4)
   let p1:=nn (fun hu=>k481 hu a0 a1 a2 a3 a4)
   let p2:=nn (fun hu=>k483 p0 hu p1)
   let p3:=fun hu=>k70 p2 hu
   let p4:=fun hu=>k192 hu p0
   let p5:=nn (fun hu=>k9 hu p4 a0)
   let p6:=fun hu=>k85 p5 hu
   let p7:=fun hu=>k248 hu p0
   let p8:=fun hu=>k94 hu p0
   let p9:=fun hu=>k74 hu p0
   let p10:=nn (fun hu=>k431 p3 p7 hu p4 p8 p9)
   let p11:=fun hu=>k347 hu p6 p4 p10
   let p12:=nn (fun hu=>k33 p6 a1 hu)
   let p13:=fun hu=>k255 p12 hu
   k480 p3 p11 p13 p0 a4
  have k486:c 41 ≠ 1 → c 41 ≠ 0 → c 39 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k59 a1 a0 hu)
   let p1:=fun hu=>k248 hu a2
   let p2:=fun hu=>k192 hu a2
   let p3:=fun hu=>k94 hu a2
   let p4:=fun hu=>k74 hu a2
   let p5:=nn (fun hu=>k431 a0 p1 hu p2 p3 p4)
   let p6:=fun hu=>k308 p0 hu p5
   let p7:=nn (fun hu=>k350 hu a0 a2 p6 p5)
   let p8:=fun hu=>k264 hu p5
   let p9:=fun hu=>k241 hu p5
   let p10:=nn (fun hu=>k352 p7 p1 hu p6 p8 p9)
   let p11:=fun hu=>k207 hu p0
   let p12:=nn (fun hu=>k345 p11 hu p6 p8 p9)
   k36 p10 p12
  have k487:c 33 = 2 → c 24 ≠ 1 → c 42 ≠ 2 → c 21 ≠ 1 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k84 hu a0
   let p1:=nn (fun hu=>k31 hu a3 p0)
   let p2:=fun hu=>k165 hu p1
   let p3:=fun hu=>k298 hu
   let p4:=nn (fun hu=>k20 p2 p3 hu)
   let p5:=fun hu=>k195 p4 hu
   let p6:=nn (fun hu=>k51 hu a4 p5)
   let p7:=nn (fun hu=>k325 a0 hu a1)
   let p8:=nn (fun hu=>k323 p7 a2 hu)
   let p9:=nn (fun hu=>k466 p8 hu a2)
   let p10:=fun hu=>k28 p9 hu
   let p11:=nn (fun hu=>k311 p6 hu p10)
   let p12:=fun hu=>k297 hu
   let p13:=fun hu=>k453 hu
   let p14:=fun hu=>k160 p8 hu
   let p15:=nn (fun hu=>k68 p13 p14 hu)
   let p16:=fun hu=>k113 hu p15
   let p17:=nn (fun hu=>k30 hu p12 p16)
   k173 p11 p17
  have k488:c 24 ≠ 1 → c 22 ≠ 1 → c 35 = 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k484 hu a1 a2 a3 a4)
   let p1:=nn (fun hu=>k485 hu a1 a2 a3 a4)
   let p2:=fun hu=>k87 p1 hu
   let p3:=nn (fun hu=>k33 hu a1 p2)
   let p4:=fun hu=>k253 p3 hu
   let p5:=nn (fun hu=>k486 hu p4 p0)
   let p6:=fun hu=>k70 hu p5
   let p7:=fun hu=>k483 p0 p6 hu
   let p8:=fun hu=>k127 hu p0
   let p9:=fun hu=>k487 hu a0 p7 p6 p8
   let p10:=fun hu=>k321 hu p9
   let p11:=nn (fun hu=>k31 p10 p6 hu)
   let p12:=nn (fun hu=>k474 p11 hu p7 a2 a3 a4)
   let p13:=fun hu=>k258 hu p12
   let p14:=fun hu=>k463 hu p13 p9
   let p15:=nn (fun hu=>k37 p14 a0 hu)
   let p16:=fun hu=>k453 hu
   let p17:=fun hu=>k160 p12 hu
   let p18:=nn (fun hu=>k68 p16 p17 hu)
   k278 p15 p18
  have k489:c 22 ≠ 1 → c 35 = 0 → c 31 ≠ 2 → c 6 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k488 hu a0 a1 a3 a2)
   let p1:=nn (fun hu=>k484 hu a0 a1 a3 a2)
   let p2:=fun hu=>k127 hu p1
   let p3:=nn (fun hu=>k485 hu a0 a1 a3 a2)
   let p4:=fun hu=>k87 p3 hu
   let p5:=nn (fun hu=>k33 hu a0 p4)
   let p6:=fun hu=>k253 p5 hu
   let p7:=nn (fun hu=>k486 hu p6 p1)
   let p8:=fun hu=>k70 hu p7
   let p9:=fun hu=>k154 p1 hu
   let p10:=fun hu=>k454 hu
   let p11:=fun hu=>k176 p0 hu
   let p12:=nn (fun hu=>k46 p10 p11 hu)
   let p13:=fun hu=>k119 p12 hu
   let p14:=nn (fun hu=>k58 hu p9 p13)
   let p15:=fun hu=>k242 hu p14
   let p16:=fun hu=>k203 p0 hu
   let p17:=nn (fun hu=>k47 p15 p16 hu)
   let p18:=fun hu=>k84 hu p17
   let p19:=nn (fun hu=>k31 hu p8 p18)
   let p20:=fun hu=>k165 hu p19
   let p21:=fun hu=>k298 hu
   let p22:=nn (fun hu=>k20 p20 p21 hu)
   let p23:=fun hu=>k195 p22 hu
   let p24:=nn (fun hu=>k51 hu p2 p23)
   let p25:=fun hu=>k297 hu
   let p26:=fun hu=>k453 hu
   let p27:=fun hu=>k277 p0 hu
   let p28:=nn (fun hu=>k68 p26 p27 hu)
   let p29:=fun hu=>k113 hu p28
   let p30:=nn (fun hu=>k30 hu p25 p29)
   let p31:=fun hu=>k173 hu p30
   let p32:=nn (fun hu=>k311 p24 p31 hu)
   let p33:=fun hu=>k28 hu p32
   let p34:=fun hu=>k483 p1 p8 hu
   let p35:=fun hu=>k466 hu p33 p34
   let p36:=nn (fun hu=>k476 p0 p35 hu)
   k323 p36 p34 p35
  have k490:c 35 = 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k489 hu a0 a2 a1)
   let p1:=fun hu=>k254 p0 hu
   let p2:=fun hu=>k471 hu
   let p3:=fun hu=>k220 hu a0
   let p4:=fun hu=>k109 p0 hu
   let p5:=nn (fun hu=>k45 hu p4 a2)
   let p6:=fun hu=>k11 hu a1
   let p7:=fun hu=>k275 hu a1
   let p8:=nn (fun hu=>k354 p5 hu p6 p7)
   let p9:=fun hu=>k190 p8 hu
   let p10:=nn (fun hu=>k22 p3 p9 hu)
   let p11:=fun hu=>k75 p10 hu
   let p12:=nn (fun hu=>k55 p2 hu p11)
   let p13:=nn (fun hu=>k486 p1 hu p12)
   let p14:=fun hu=>k294 p5 hu
   let p15:=nn (fun hu=>k480 p1 p14 hu p12 a2)
   k60 p13 p15
  have k491:c 39 = 1 → c 22 = 1 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k254 a1 hu
   let p1:=fun hu=>k109 a1 hu
   let p2:=nn (fun hu=>k45 hu p1 a2)
   let p3:=fun hu=>k294 p2 hu
   let p4:=nn (fun hu=>k486 p0 hu a0)
   let p5:=fun hu=>k60 p4 hu
   k480 p0 p3 p5 a0 a2
  have k492:c 44 ≠ 2 → c 45 = 2 → c 44 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k64 a2 hu a0)
   let p1:=nn (fun hu=>k356 p0 a0 a1 hu)
   k471 p1
  have k493:c 45 = 2 → c 39 ≠ 1 → c 31 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k471 hu
   let p1:=nn (fun hu=>k55 p0 a1 hu)
   let p2:=fun hu=>k75 hu p1
   let p3:=fun hu=>k249 hu p1
   let p4:=fun hu=>k95 hu p1
   let p5:=fun hu=>k294 a2 hu
   let p6:=nn (fun hu=>k492 hu a0 p5)
   let p7:=fun hu=>k81 hu p6
   let p8:=fun hu=>k314 a2 p3 p4 p2 p0 hu p7 a0
   k336 a2 p2 p8 p7 a0
  have k494:c 22 = 1 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k491 hu a0 a2
   let p2:=nn (fun hu=>k55 p0 p1 hu)
   let p3:=fun hu=>k490 hu a1 a2
   let p4:=fun hu=>k227 a1 hu
   let p5:=nn (fun hu=>k49 p3 hu p4)
   let p6:=fun hu=>k285 hu p5
   let p7:=fun hu=>k11 hu a1
   let p8:=nn (fun hu=>k310 p2 p6 p7 hu p4)
   let p9:=nn (fun hu=>k400 p8 hu a2 p7)
   let p10:=fun hu=>k292 p9 hu
   let p11:=fun hu=>k109 a0 hu
   let p12:=nn (fun hu=>k45 hu p11 a2)
   let p13:=fun hu=>k493 hu p1 p12
   let p14:=nn (fun hu=>k67 hu p10 p13)
   let p15:=fun hu=>k270 hu p14
   let p16:=fun hu=>k107 a1 hu
   let p17:=nn (fun hu=>k40 p15 hu p16)
   let p18:=fun hu=>k294 p12 hu
   let p19:=fun hu=>k254 a0 hu
   let p20:=fun hu=>k86 hu a0
   let p21:=fun hu=>k221 hu p5
   let p22:=nn (fun hu=>k431 p19 hu p13 p20 p6 p21)
   let p23:=fun hu=>k197 p22 hu
   let p24:=fun hu=>k95 hu p2
   let p25:=fun hu=>k388 hu p23 p3 p24
   let p26:=fun hu=>k428 p25 hu p3 p19 p20 p6 p13
   let p27:=nn (fun hu=>k64 p18 hu p26)
   k140 p17 p27
  have k495:c 24 ≠ 1 → c 42 ≠ 2 → c 21 ≠ 1 → c 36 ≠ 1 → c 16 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k298 hu
   let p1:=fun hu=>k487 hu a0 a1 a2 a3
   let p2:=fun hu=>k321 hu p1
   let p3:=nn (fun hu=>k31 p2 a2 hu)
   let p4:=fun hu=>k166 hu p3
   let p5:=nn (fun hu=>k20 hu p0 p4)
   let p6:=fun hu=>k194 p5 hu
   let p7:=nn (fun hu=>k51 p6 a3 hu)
   let p8:=nn (fun hu=>k475 p7 a4 hu a1)
   let p9:=fun hu=>k258 hu p8
   let p10:=fun hu=>k463 hu p9 p1
   let p11:=nn (fun hu=>k37 p10 a0 hu)
   let p12:=fun hu=>k453 hu
   let p13:=fun hu=>k160 p8 hu
   let p14:=nn (fun hu=>k68 p12 p13 hu)
   k278 p11 p14
  have k496:c 39 = 1 → c 41 ≠ 2 → c 44 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k480 hu a2 a1 a0 a3)
   let p1:=fun hu=>k70 hu p0
   let p2:=fun hu=>k483 a0 p1 hu
   let p3:=fun hu=>k127 hu a0
   let p4:=fun hu=>k100 hu a0
   let p5:=nn (fun hu=>k495 hu p2 p1 p3 p4)
   let p6:=fun hu=>k154 a0 hu
   let p7:=fun hu=>k454 hu
   let p8:=fun hu=>k176 p5 hu
   let p9:=nn (fun hu=>k46 p7 p8 hu)
   let p10:=fun hu=>k119 p9 hu
   let p11:=nn (fun hu=>k58 hu p6 p10)
   let p12:=fun hu=>k242 hu p11
   let p13:=fun hu=>k203 p5 hu
   let p14:=nn (fun hu=>k47 p12 p13 hu)
   let p15:=fun hu=>k84 hu p14
   let p16:=nn (fun hu=>k31 hu p1 p15)
   let p17:=fun hu=>k165 hu p16
   let p18:=fun hu=>k298 hu
   let p19:=nn (fun hu=>k20 p17 p18 hu)
   let p20:=fun hu=>k195 p19 hu
   let p21:=nn (fun hu=>k51 hu p3 p20)
   let p22:=fun hu=>k297 hu
   let p23:=fun hu=>k453 hu
   let p24:=fun hu=>k277 p5 hu
   let p25:=nn (fun hu=>k68 p23 p24 hu)
   let p26:=fun hu=>k113 hu p25
   let p27:=nn (fun hu=>k30 hu p22 p26)
   let p28:=fun hu=>k173 hu p27
   let p29:=nn (fun hu=>k311 p21 p28 hu)
   let p30:=fun hu=>k28 hu p29
   let p31:=fun hu=>k466 hu p30 p2
   let p32:=nn (fun hu=>k476 p5 p31 hu)
   k323 p32 p2 p31
  have k497:c 31 = 0 → c 44 ≠ 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k108 hu a0
   let p2:=fun hu=>k494 hu a2 a3
   let p3:=nn (fun hu=>k33 p1 p2 hu)
   let p4:=fun hu=>k255 p3 hu
   let p5:=fun hu=>k496 hu p4 a1 a3
   let p6:=nn (fun hu=>k55 p0 p5 hu)
   let p7:=fun hu=>k11 hu a2
   let p8:=fun hu=>k275 hu a2
   let p9:=nn (fun hu=>k354 a0 hu p7 p8)
   let p10:=fun hu=>k190 p9 hu
   let p11:=nn (fun hu=>k436 p6 p10 p4 hu)
   k493 p11 p5 a0
  have k498:c 39 = 1 → c 44 ≠ 0 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k496 a0 hu a1 a2)
   let p1:=fun hu=>k61 hu p0
   let p2:=fun hu=>k60 hu p0
   k486 p1 p2 a0
  have k499:c 44 ≠ 0 → c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k498 hu a0 a2
   let p2:=nn (fun hu=>k55 p0 p1 hu)
   let p3:=fun hu=>k490 hu a1 a2
   let p4:=fun hu=>k227 a1 hu
   let p5:=nn (fun hu=>k49 p3 hu p4)
   let p6:=fun hu=>k285 hu p5
   let p7:=fun hu=>k11 hu a1
   let p8:=fun hu=>k497 hu a0 a1 a2
   let p9:=nn (fun hu=>k45 p8 hu a2)
   let p10:=fun hu=>k289 hu p9
   k310 p2 p6 p7 p10 p4
  have k500:c 6 = 2 → c 31 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k490 hu a0 a1
   let p2:=fun hu=>k227 a0 hu
   let p3:=nn (fun hu=>k49 p1 hu p2)
   let p4:=fun hu=>k285 hu p3
   let p5:=fun hu=>k11 hu a0
   let p6:=nn (fun hu=>k499 hu a0 a1)
   let p7:=fun hu=>k294 hu p6
   let p8:=nn (fun hu=>k45 p7 hu a1)
   let p9:=fun hu=>k289 hu p8
   let p10:=fun hu=>k310 hu p4 p5 p9 p2
   let p11:=nn (fun hu=>k55 p0 hu p10)
   let p12:=fun hu=>k192 hu p11
   let p13:=fun hu=>k280 hu p8
   let p14:=fun hu=>k275 hu a0
   let p15:=nn (fun hu=>k6 hu p13 p14)
   let p16:=fun hu=>k12 hu a0
   let p17:=fun hu=>k139 hu p6
   let p18:=nn (fun hu=>k385 p15 p16 p17 hu)
   let p19:=nn (fun hu=>k347 p6 hu p12 p18)
   let p20:=fun hu=>k253 p19 hu
   let p21:=nn (fun hu=>k486 hu p20 p11)
   let p22:=fun hu=>k70 hu p21
   let p23:=fun hu=>k483 p11 p22 hu
   let p24:=fun hu=>k127 hu p11
   let p25:=fun hu=>k100 hu p11
   let p26:=nn (fun hu=>k495 hu p23 p22 p24 p25)
   let p27:=fun hu=>k154 p11 hu
   let p28:=fun hu=>k454 hu
   let p29:=fun hu=>k176 p26 hu
   let p30:=nn (fun hu=>k46 p28 p29 hu)
   let p31:=fun hu=>k119 p30 hu
   let p32:=nn (fun hu=>k58 hu p27 p31)
   let p33:=fun hu=>k242 hu p32
   let p34:=fun hu=>k203 p26 hu
   let p35:=nn (fun hu=>k47 p33 p34 hu)
   let p36:=fun hu=>k84 hu p35
   let p37:=nn (fun hu=>k31 hu p22 p36)
   let p38:=fun hu=>k165 hu p37
   let p39:=fun hu=>k298 hu
   let p40:=nn (fun hu=>k20 p38 p39 hu)
   let p41:=fun hu=>k195 p40 hu
   let p42:=nn (fun hu=>k51 hu p24 p41)
   let p43:=fun hu=>k297 hu
   let p44:=fun hu=>k453 hu
   let p45:=fun hu=>k277 p26 hu
   let p46:=nn (fun hu=>k68 p44 p45 hu)
   let p47:=fun hu=>k113 hu p46
   let p48:=nn (fun hu=>k30 hu p43 p47)
   let p49:=fun hu=>k173 hu p48
   let p50:=nn (fun hu=>k311 p42 p49 hu)
   let p51:=fun hu=>k28 hu p50
   let p52:=fun hu=>k466 hu p51 p23
   let p53:=nn (fun hu=>k476 p26 p52 hu)
   k323 p53 p23 p52
  have k501:c 21 ≠ 1 → c 39 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k483 a1 a0 hu
   let p1:=fun hu=>k127 hu a1
   let p2:=fun hu=>k100 hu a1
   let p3:=nn (fun hu=>k495 hu p0 a0 p1 p2)
   let p4:=fun hu=>k154 a1 hu
   let p5:=fun hu=>k454 hu
   let p6:=fun hu=>k176 p3 hu
   let p7:=nn (fun hu=>k46 p5 p6 hu)
   let p8:=fun hu=>k119 p7 hu
   let p9:=nn (fun hu=>k58 hu p4 p8)
   let p10:=fun hu=>k242 hu p9
   let p11:=fun hu=>k203 p3 hu
   let p12:=nn (fun hu=>k47 p10 p11 hu)
   let p13:=fun hu=>k84 hu p12
   let p14:=nn (fun hu=>k31 hu a0 p13)
   let p15:=fun hu=>k165 hu p14
   let p16:=fun hu=>k298 hu
   let p17:=nn (fun hu=>k20 p15 p16 hu)
   let p18:=fun hu=>k195 p17 hu
   let p19:=nn (fun hu=>k51 hu p1 p18)
   let p20:=fun hu=>k297 hu
   let p21:=fun hu=>k453 hu
   let p22:=fun hu=>k277 p3 hu
   let p23:=nn (fun hu=>k68 p21 p22 hu)
   let p24:=fun hu=>k113 hu p23
   let p25:=nn (fun hu=>k30 hu p20 p24)
   let p26:=fun hu=>k173 hu p25
   let p27:=nn (fun hu=>k311 p19 p26 hu)
   let p28:=fun hu=>k28 hu p27
   let p29:=fun hu=>k466 hu p28 p0
   let p30:=nn (fun hu=>k476 p3 p29 hu)
   k323 p30 p0 p29
  have k502:c 39 = 1 → c 31 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k498 a0 hu a1)
   let p1:=nn (fun hu=>k501 hu a0)
   let p2:=fun hu=>k70 p1 hu
   let p3:=nn (fun hu=>k486 p2 hu a0)
   let p4:=fun hu=>k253 hu p3
   let p5:=fun hu=>k192 hu a0
   let p6:=fun hu=>k66 p0 hu
   let p7:=fun hu=>k248 hu a0
   let p8:=fun hu=>k94 hu a0
   let p9:=fun hu=>k74 hu a0
   let p10:=nn (fun hu=>k426 p6 p2 p7 p5 p8 p9 hu)
   k347 p0 p4 p5 p10
  have k503:c 45 = 2 → c 3 ≠ 1 → c 27 ≠ 0 → c 6 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k293 hu a0
   let p1:=nn (fun hu=>k6 hu a1 p0)
   let p2:=fun hu=>k273 p1 hu
   let p3:=fun hu=>k272 hu a0
   let p4:=nn (fun hu=>k40 a2 hu p3)
   let p5:=fun hu=>k106 hu p4
   k10 p2 p5 a3
  have k504:c 30 ≠ 1 → c 24 = 1 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k323 hu a2 a0
   k476 a1 a0 p0
  have k505:c 24 = 1 → c 42 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k297 hu
   let p1:=fun hu=>k453 hu
   let p2:=fun hu=>k277 a0 hu
   let p3:=nn (fun hu=>k68 p1 p2 hu)
   let p4:=fun hu=>k113 hu p3
   let p5:=nn (fun hu=>k30 hu p0 p4)
   let p6:=fun hu=>k173 hu p5
   let p7:=nn (fun hu=>k504 hu a0 a1)
   let p8:=nn (fun hu=>k466 p7 hu a1)
   let p9:=fun hu=>k28 p8 hu
   let p10:=fun hu=>k311 hu p6 p9
   let p11:=fun hu=>k268 p8 hu
   k51 p10 p11 a2
  have k506:c 30 = 1 → c 42 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k466 a0 hu a1)
   let p1:=fun hu=>k268 p0 hu
   let p2:=nn (fun hu=>k51 hu p1 a2)
   let p3:=fun hu=>k297 hu
   let p4:=fun hu=>k453 hu
   let p5:=fun hu=>k160 a0 hu
   let p6:=nn (fun hu=>k68 p4 p5 hu)
   let p7:=fun hu=>k113 hu p6
   let p8:=nn (fun hu=>k30 hu p3 p7)
   let p9:=fun hu=>k173 hu p8
   let p10:=fun hu=>k28 p0 hu
   k311 p2 p9 p10
  have k507:c 42 ≠ 2 → c 33 ≠ 1 → c 39 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k128 hu a2
   let p1:=fun hu=>k506 hu a0 p0
   let p2:=fun hu=>k323 hu a0 p1
   let p3:=fun hu=>k505 hu a0 p0
   let p4:=fun hu=>k325 hu p2 p3
   let p5:=nn (fun hu=>k47 hu a1 p4)
   let p6:=fun hu=>k242 p5 hu
   let p7:=fun hu=>k155 a2 hu
   let p8:=fun hu=>k101 hu a2
   let p9:=nn (fun hu=>k469 p3 p2 a1 hu)
   let p10:=fun hu=>k177 p9 hu
   k364 p6 a0 p7 p8 p10
  have k508:c 16 ≠ 0 → c 15 ≠ 2 → c 39 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k454 hu
   let p1:=fun hu=>k462 hu a1 a0
   let p2:=fun hu=>k101 hu a2
   let p3:=nn (fun hu=>k24 a0 hu p2)
   let p4:=fun hu=>k157 p3 hu
   let p5:=nn (fun hu=>k39 hu p4 p1)
   let p6:=fun hu=>k114 p5 hu
   let p7:=fun hu=>k464 hu p1 p6
   let p8:=nn (fun hu=>k46 p0 hu p7)
   let p9:=fun hu=>k155 a2 hu
   let p10:=nn (fun hu=>k58 p6 hu p9)
   k118 p8 p10
  have k509:c 42 = 2 → c 39 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k453 hu
   let p1:=fun hu=>k98 hu a0
   let p2:=nn (fun hu=>k508 hu p1 a1)
   let p3:=fun hu=>k214 p2 hu
   let p4:=fun hu=>k181 hu a0
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k268 p5 hu
   let p7:=fun hu=>k128 hu a1
   let p8:=nn (fun hu=>k51 hu p6 p7)
   let p9:=nn (fun hu=>k311 p8 hu p4)
   let p10:=fun hu=>k91 p9 hu
   let p11:=fun hu=>k252 hu a0
   let p12:=nn (fun hu=>k44 p10 hu p11)
   let p13:=fun hu=>k160 p12 hu
   let p14:=fun hu=>k173 p9 hu
   let p15:=fun hu=>k297 hu
   let p16:=nn (fun hu=>k30 p14 p15 hu)
   let p17:=fun hu=>k113 p16 hu
   k68 p0 p13 p17
  have k510:c 31 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k502 hu a0
   let p2:=nn (fun hu=>k55 p0 p1 hu)
   let p3:=fun hu=>k509 hu p2
   let p4:=nn (fun hu=>k507 p3 hu p2)
   let p5:=fun hu=>k48 p4 hu
   let p6:=fun hu=>k321 hu p5
   let p7:=fun hu=>k83 hu p4
   let p8:=nn (fun hu=>k31 p6 p7 hu)
   let p9:=fun hu=>k71 p8 hu
   let p10:=nn (fun hu=>k441 p9 p2 hu)
   let p11:=fun hu=>k493 p10 p1 hu
   let p12:=nn (fun hu=>k45 p11 hu a0)
   let p13:=fun hu=>k280 hu p12
   let p14:=fun hu=>k500 hu a0
   let p15:=nn (fun hu=>k503 p10 p13 hu p14)
   let p16:=fun hu=>k139 p15 hu
   let p17:=nn (fun hu=>k492 hu p10 p16)
   let p18:=fun hu=>k81 hu p17
   let p19:=nn (fun hu=>k337 p2 hu a0 p18 p10)
   k467 p19 p10 p17 p1
  have k511:c 44 = 2 → False :=fun a0=>
   let p0:=fun hu=>k296 hu a0
   k510 p0
  have k512:c 39 = 2 → c 42 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k510 hu)
   let p1:=fun hu=>k511 hu
   let p2:=nn (fun hu=>k507 a1 hu a0)
   let p3:=fun hu=>k48 p2 hu
   let p4:=fun hu=>k321 hu p3
   let p5:=fun hu=>k83 hu p2
   let p6:=nn (fun hu=>k31 p4 p5 hu)
   let p7:=fun hu=>k71 p6 hu
   let p8:=nn (fun hu=>k441 p7 a0 hu)
   let p9:=nn (fun hu=>k492 p1 p8 hu)
   let p10:=fun hu=>k231 hu p9
   let p11:=fun hu=>k264 hu p8
   let p12:=nn (fun hu=>k53 p10 hu p11)
   let p13:=fun hu=>k149 hu p12
   let p14:=fun hu=>k193 hu a0
   let p15:=nn (fun hu=>k387 p0 p13 hu p14)
   let p16:=fun hu=>k189 p15 hu
   let p17:=fun hu=>k75 hu a0
   let p18:=nn (fun hu=>k22 p16 hu p17)
   let p19:=fun hu=>k221 p18 hu
   let p20:=fun hu=>k76 p15 hu
   let p21:=fun hu=>k139 hu p9
   let p22:=fun hu=>k272 hu p8
   let p23:=nn (fun hu=>k40 p21 hu p22)
   let p24:=fun hu=>k106 hu p23
   let p25:=nn (fun hu=>k10 p20 p24 hu)
   let p26:=fun hu=>k227 p25 hu
   let p27:=nn (fun hu=>k49 hu p19 p26)
   let p28:=fun hu=>k79 hu p9
   let p29:=fun hu=>k65 p9 hu
   let p30:=fun hu=>k57 hu a0
   let p31:=fun hu=>k3 p15 hu
   let p32:=nn (fun hu=>k468 p8 p28 p25 p29 p30 p31 hu)
   k236 p27 p32
  have k513:c 39 = 1 → False :=fun a0=>
   let p0:=fun hu=>k511 hu
   let p1:=nn (fun hu=>k501 hu a0)
   let p2:=fun hu=>k70 p1 hu
   let p3:=fun hu=>k248 hu a0
   let p4:=fun hu=>k192 hu a0
   let p5:=fun hu=>k94 hu a0
   let p6:=fun hu=>k74 hu a0
   let p7:=nn (fun hu=>k426 p0 p2 p3 p4 p5 p6 hu)
   let p8:=nn (fun hu=>k492 p0 p7 hu)
   let p9:=nn (fun hu=>k486 p2 hu a0)
   let p10:=fun hu=>k253 hu p9
   k347 p8 p10 p4 p7
  have k514:c 39 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k471 hu
   let p1:=fun hu=>k513 hu
   k55 p0 p1 a0
  have k515:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k509 a0 hu
   k514 p0
  have k516:False :=
   let p0:=nn (fun hu=>k514 hu)
   let p1:=fun hu=>k515 hu
   k512 p0 p1
  exact k516
