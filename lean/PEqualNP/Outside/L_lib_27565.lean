import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27565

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

end PEqualNP.Outside.L_lib_27565

open PEqualNP.Outside.L_lib_27565 in
theorem PEqualNP.Outside.L_lib_27565 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 9), (0, 39), (0, 41), (1, 4), (1, 5), (1, 36), (2, 12), (2, 19), (2, 26), (2, 42), (3, 15), (3, 18), (3, 38), (4, 14), (4, 23), (4, 34), (5, 14), (5, 17), (5, 19), (5, 20), (5, 21), (5, 22), (5, 24), (5, 37), (5, 39), (5, 41), (5, 42), (5, 46), (6, 7), (6, 28), (6, 38), (6, 43), (6, 45), (7, 16), (7, 31), (8, 9), (8, 16), (8, 30), (8, 32), (9, 38), (9, 40), (10, 23), (10, 26), (10, 27), (10, 29), (11, 15), (11, 24), (11, 35), (11, 37), (12, 13), (12, 30), (12, 32), (13, 26), (13, 29), (13, 44), (14, 18), (15, 25), (15, 34), (16, 17), (16, 46), (17, 32), (18, 34), (18, 39), (19, 32), (20, 29), (20, 44), (21, 27), (21, 29), (22, 40), (22, 44), (23, 35), (23, 36), (24, 27), (25, 37), (25, 38), (25, 46), (26, 36), (27, 35), (28, 33), (28, 38), (30, 40), (30, 44), (31, 33), (31, 38), (33, 43), (34, 35), (36, 42), (38, 45), (40, 41), (43, 45)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 6) (col0 45) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 9), (0, 39), (0, 41), (1, 4), (1, 5), (1, 36), (2, 12), (2, 19), (2, 26), (2, 42), (3, 15), (3, 18), (3, 38), (4, 14), (4, 23), (4, 34), (5, 14), (5, 17), (5, 19), (5, 20), (5, 21), (5, 22), (5, 24), (5, 37), (5, 39), (5, 41), (5, 42), (5, 46), (6, 7), (6, 28), (6, 38), (6, 43), (6, 45), (7, 16), (7, 31), (8, 9), (8, 16), (8, 30), (8, 32), (9, 38), (9, 40), (10, 23), (10, 26), (10, 27), (10, 29), (11, 15), (11, 24), (11, 35), (11, 37), (12, 13), (12, 30), (12, 32), (13, 26), (13, 29), (13, 44), (14, 18), (15, 25), (15, 34), (16, 17), (16, 46), (17, 32), (18, 34), (18, 39), (19, 32), (20, 29), (20, 44), (21, 27), (21, 29), (22, 40), (22, 44), (23, 35), (23, 36), (24, 27), (25, 37), (25, 38), (25, 46), (26, 36), (27, 35), (28, 33), (28, 38), (30, 40), (30, 44), (31, 33), (31, 38), (33, 43), (34, 35), (36, 42), (38, 45), (40, 41), (43, 45)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 6) (col0 45) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 6 = 0 := perm_left (col0 6) (col0 45)
  have cv0 : c 45 = 1 := perm_right (col0 6) (col0 45) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have e90 := (peel h).1
  have k0 : c 6 ≠ 0 → False := fun h => h cu0
  have k1 : c 45 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k6 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k7 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k8 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k9 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k10 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k11 : c 8 = 0 → c 8 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k12 : c 9 ≠ 0 → c 9 ≠ 1 → c 9 ≠ 2 → False := fun h0 h1 h2 => fc (c 9) h0 h1 h2
  have k13 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k14 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k15 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k16 : c 12 = 0 → c 12 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k17 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k18 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k19 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k20 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k21 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k22 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k23 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k24 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k25 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k26 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k27 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k28 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k29 : c 23 = 0 → c 23 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k30 : c 23 = 0 → c 23 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k31 : c 23 = 1 → c 23 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k32 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k33 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k34 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k35 : c 26 = 0 → c 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k36 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k37 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k38 : c 27 = 1 → c 27 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k39 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k40 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k41 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k42 : c 30 = 0 → c 30 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 30 = 0 → c 30 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 30 = 1 → c 30 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k45 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k46 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k47 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k48 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k49 : c 34 = 0 → c 34 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k50 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k51 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k52 : c 36 = 0 → c 36 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k53 : c 36 = 0 → c 36 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k54 : c 36 = 1 → c 36 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k55 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k56 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k57 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k58 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k59 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k60 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k61 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k62 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k63 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k64 : c 15 = 0 → c 34 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k65 : c 15 = 1 → c 34 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k66 : c 15 = 2 → c 34 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k67 : c 2 = 0 → c 42 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k68 : c 2 = 1 → c 42 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k69 : c 2 = 2 → c 42 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k70 : c 10 = 0 → c 23 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k71 : c 10 = 1 → c 23 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k72 : c 10 = 2 → c 23 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k73 : c 0 = 0 → c 9 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k74 : c 0 = 1 → c 9 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k75 : c 24 = 0 → c 27 = 0 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k76 : c 24 = 1 → c 27 = 1 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k77 : c 24 = 2 → c 27 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k78 : c 20 = 0 → c 44 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k79 : c 20 = 1 → c 44 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k80 : c 20 = 2 → c 44 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k81 : c 4 = 0 → c 23 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k82 : c 4 = 1 → c 23 = 1 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k83 : c 4 = 2 → c 23 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k84 : c 5 = 0 → c 41 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k85 : c 5 = 1 → c 41 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k86 : c 9 = 2 → c 38 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k87 : c 6 = 0 → c 43 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k88 : c 10 = 0 → c 29 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k89 : c 10 = 1 → c 29 = 1 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k90 : c 10 = 2 → c 29 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k91 : c 11 = 0 → c 24 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k92 : c 11 = 1 → c 24 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k93 : c 11 = 2 → c 24 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k94 : c 21 = 0 → c 27 = 0 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k95 : c 21 = 1 → c 27 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k96 : c 21 = 2 → c 27 = 2 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k97 : c 5 = 0 → c 19 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k98 : c 5 = 1 → c 19 = 1 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k99 : c 5 = 2 → c 19 = 2 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k100 : c 16 = 0 → c 17 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k101 : c 16 = 1 → c 17 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k102 : c 13 = 0 → c 44 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k103 : c 13 = 1 → c 44 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k104 : c 13 = 2 → c 44 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k105 : c 18 = 0 → c 34 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k106 : c 18 = 1 → c 34 = 1 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k107 : c 18 = 2 → c 34 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k108 : c 22 = 0 → c 44 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k109 : c 22 = 1 → c 44 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k110 : c 22 = 2 → c 44 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k111 : c 12 = 0 → c 30 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k112 : c 12 = 1 → c 30 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k113 : c 12 = 2 → c 30 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k114 : c 14 = 0 → c 18 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k115 : c 14 = 1 → c 18 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k116 : c 14 = 2 → c 18 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k117 : c 11 = 0 → c 37 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k118 : c 11 = 1 → c 37 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k119 : c 11 = 2 → c 37 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k120 : c 34 = 0 → c 35 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k121 : c 34 = 1 → c 35 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k122 : c 34 = 2 → c 35 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k123 : c 25 = 0 → c 46 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k124 : c 25 = 1 → c 46 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k125 : c 18 = 0 → c 39 = 0 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k126 : c 18 = 1 → c 39 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k127 : c 18 = 2 → c 39 = 2 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k128 : c 2 = 0 → c 19 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k129 : c 2 = 1 → c 19 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k130 : c 2 = 2 → c 19 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k131 : c 8 = 0 → c 16 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k132 : c 8 = 1 → c 16 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k133 : c 23 = 0 → c 36 = 0 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k134 : c 23 = 1 → c 36 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k135 : c 23 = 2 → c 36 = 2 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k136 : c 6 = 0 → c 28 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k137 : c 10 = 0 → c 26 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k138 : c 10 = 1 → c 26 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k139 : c 10 = 2 → c 26 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k140 : c 17 = 0 → c 32 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k141 : c 17 = 1 → c 32 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k142 : c 17 = 2 → c 32 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k143 : c 9 = 0 → c 40 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k144 : c 9 = 1 → c 40 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k145 : c 8 = 0 → c 32 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k146 : c 8 = 1 → c 32 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k147 : c 8 = 2 → c 32 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k148 : c 40 = 0 → c 41 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k149 : c 40 = 1 → c 41 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k150 : c 40 = 2 → c 41 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k151 : c 11 = 0 → c 15 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k152 : c 11 = 1 → c 15 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k153 : c 11 = 2 → c 15 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k154 : c 27 = 0 → c 35 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k155 : c 27 = 1 → c 35 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k156 : c 27 = 2 → c 35 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k157 : c 3 = 0 → c 18 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k158 : c 3 = 1 → c 18 = 1 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k159 : c 8 = 0 → c 9 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k160 : c 8 = 1 → c 9 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k161 : c 5 = 0 → c 24 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k162 : c 5 = 1 → c 24 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k163 : c 5 = 2 → c 24 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k164 : c 5 = 0 → c 17 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k165 : c 5 = 1 → c 17 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k166 : c 5 = 2 → c 17 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k167 : c 20 = 0 → c 29 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k168 : c 20 = 1 → c 29 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k169 : c 20 = 2 → c 29 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k170 : c 21 = 0 → c 29 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k171 : c 21 = 1 → c 29 = 1 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k172 : c 21 = 2 → c 29 = 2 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k173 : c 12 = 0 → c 32 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k174 : c 12 = 1 → c 32 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k175 : c 12 = 2 → c 32 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k176 : c 2 = 0 → c 12 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k177 : c 2 = 1 → c 12 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k178 : c 2 = 2 → c 12 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k179 : c 7 = 2 → c 16 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k180 : c 25 = 0 → c 37 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k181 : c 25 = 1 → c 37 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k182 : c 0 = 0 → c 39 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k183 : c 0 = 1 → c 39 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k184 : c 0 = 2 → c 39 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k185 : c 4 = 0 → c 34 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k186 : c 4 = 1 → c 34 = 1 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k187 : c 4 = 2 → c 34 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k188 : c 8 = 0 → c 30 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k189 : c 8 = 1 → c 30 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k190 : c 8 = 2 → c 30 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k191 : c 12 = 0 → c 13 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k192 : c 12 = 1 → c 13 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k193 : c 12 = 2 → c 13 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k194 : c 5 = 0 → c 22 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k195 : c 5 = 1 → c 22 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k196 : c 5 = 2 → c 22 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k197 : c 28 = 1 → c 33 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k198 : c 5 = 0 → c 37 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k199 : c 5 = 1 → c 37 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k200 : c 5 = 2 → c 37 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k201 : c 1 = 0 → c 5 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k202 : c 1 = 1 → c 5 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k203 : c 1 = 2 → c 5 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k204 : c 1 = 0 → c 36 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k205 : c 1 = 1 → c 36 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k206 : c 1 = 2 → c 36 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k207 : c 16 = 0 → c 46 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k208 : c 16 = 1 → c 46 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k209 : c 11 = 0 → c 35 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k210 : c 11 = 1 → c 35 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k211 : c 11 = 2 → c 35 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k212 : c 31 = 0 → c 33 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k213 : c 2 = 0 → c 26 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k214 : c 2 = 1 → c 26 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k215 : c 2 = 2 → c 26 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k216 : c 31 = 2 → c 38 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k217 : c 5 = 0 → c 21 = 0 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k218 : c 5 = 1 → c 21 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k219 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k220 : c 28 = 2 → c 38 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k221 : c 10 = 0 → c 27 = 0 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k222 : c 10 = 1 → c 27 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k223 : c 10 = 2 → c 27 = 2 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k224 : c 5 = 0 → c 20 = 0 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k225 : c 5 = 1 → c 20 = 1 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k226 : c 5 = 2 → c 20 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k227 : c 0 = 0 → c 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k228 : c 0 = 1 → c 3 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k229 : c 36 = 0 → c 42 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k230 : c 36 = 1 → c 42 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k231 : c 36 = 2 → c 42 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k232 : c 15 = 0 → c 25 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k233 : c 15 = 1 → c 25 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k234 : c 33 = 2 → c 43 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k235 : c 13 = 0 → c 26 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k236 : c 13 = 1 → c 26 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k237 : c 13 = 2 → c 26 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k238 : c 30 = 0 → c 44 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k239 : c 30 = 1 → c 44 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k240 : c 30 = 2 → c 44 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k241 : c 5 = 0 → c 39 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k242 : c 5 = 1 → c 39 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k243 : c 23 = 0 → c 35 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k244 : c 23 = 1 → c 35 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k245 : c 23 = 2 → c 35 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k246 : c 26 = 0 → c 36 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k247 : c 26 = 1 → c 36 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k248 : c 26 = 2 → c 36 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k249 : c 19 = 0 → c 32 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k250 : c 19 = 1 → c 32 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k251 : c 19 = 2 → c 32 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k252 : c 6 = 0 → c 7 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k253 : c 5 = 0 → c 42 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k254 : c 5 = 1 → c 42 = 1 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k255 : c 5 = 2 → c 42 = 2 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k256 : c 43 = 1 → c 45 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k257 : c 38 = 1 → c 45 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k258 : c 1 = 0 → c 4 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k259 : c 1 = 1 → c 4 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k260 : c 1 = 2 → c 4 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k261 : c 13 = 0 → c 29 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k262 : c 13 = 1 → c 29 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k263 : c 13 = 2 → c 29 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k264 : c 25 = 2 → c 38 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k265 : c 3 = 0 → c 15 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k266 : c 3 = 1 → c 15 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k267 : c 22 = 0 → c 40 = 0 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k268 : c 22 = 1 → c 40 = 1 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k269 : c 22 = 2 → c 40 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k270 : c 3 = 2 → c 38 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k271 : c 5 = 0 → c 14 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k272 : c 5 = 1 → c 14 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k273 : c 5 = 2 → c 14 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k274 : c 5 = 2 → c 46 = 2 → False := fun hu hv => e28 (hu.trans hv.symm)
  have k275 : c 6 = 0 → c 38 = 0 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k276 : c 7 = 1 → c 31 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k277 : c 0 = 0 → c 41 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k278 : c 0 = 1 → c 41 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k279 : c 0 = 2 → c 41 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k280 : c 4 = 0 → c 14 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k281 : c 4 = 1 → c 14 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k282 : c 4 = 2 → c 14 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k283 : c 30 = 0 → c 40 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k284 : c 30 = 1 → c 40 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k285 : c 30 = 2 → c 40 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k286:c 43 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k87 p0 a0
  have k287:c 28 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k136 p0 a0
  have k288:c 7 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k252 p0 a0
  have k289:c 43 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k256 a0 p0
  have k290:c 43 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k286 hu
   let p1:=fun hu=>k289 hu
   k61 p0 p1 a0
  have k291:c 33 = 2 → False :=fun a0=>
   let p0:=fun hu=>k234 a0 hu
   k290 p0
  have k292:c 38 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k257 a0 p0
  have k293:c 38 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k275 p0 a0
  have k294:c 38 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k293 hu
   let p1:=fun hu=>k292 hu
   k56 p0 p1 a0
  have k295:c 9 = 2 → False :=fun a0=>
   let p0:=fun hu=>k86 a0 hu
   k294 p0
  have k296:c 31 = 2 → False :=fun a0=>
   let p0:=fun hu=>k216 a0 hu
   k294 p0
  have k297:c 28 = 2 → False :=fun a0=>
   let p0:=fun hu=>k220 a0 hu
   k294 p0
  have k298:c 25 = 2 → False :=fun a0=>
   let p0:=fun hu=>k264 a0 hu
   k294 p0
  have k299:c 3 = 2 → False :=fun a0=>
   let p0:=fun hu=>k270 a0 hu
   k294 p0
  have k300:c 28 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k287 hu
   let p1:=fun hu=>k297 hu
   k39 p0 a0 p1
  have k301:c 33 = 1 → False :=fun a0=>
   let p0:=fun hu=>k197 hu a0
   k300 p0
  have k302:c 33 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k301 hu
   let p1:=fun hu=>k291 hu
   k47 a0 p0 p1
  have k303:c 31 = 0 → False :=fun a0=>
   let p0:=fun hu=>k212 a0 hu
   k302 p0
  have k304:c 31 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k303 hu
   let p1:=fun hu=>k296 hu
   k45 p0 a0 p1
  have k305:c 7 = 1 → False :=fun a0=>
   let p0:=fun hu=>k276 a0 hu
   k304 p0
  have k306:c 7 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k288 hu
   let p1:=fun hu=>k305 hu
   k9 p0 p1 a0
  have k307:c 16 = 2 → False :=fun a0=>
   let p0:=fun hu=>k179 hu a0
   k306 p0
  have k308:c 32 = 2 → c 17 ≠ 1 → c 8 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k142 hu a0
   let p1:=nn (fun hu=>k21 hu a1 p0)
   let p2:=fun hu=>k100 hu p1
   let p3:=fun hu=>k147 hu a0
   let p4:=nn (fun hu=>k10 a2 hu p3)
   let p5:=fun hu=>k132 p4 hu
   let p6:=fun hu=>k307 hu
   k20 p2 p5 p6
  have k309:c 29 = 2 → c 10 ≠ 0 → c 27 ≠ 2 → c 21 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k172 hu a0
   let p1:=nn (fun hu=>k26 hu a3 p0)
   let p2:=fun hu=>k94 p1 hu
   let p3:=fun hu=>k90 hu a0
   let p4:=nn (fun hu=>k13 a1 hu p3)
   let p5:=fun hu=>k222 p4 hu
   k37 p2 p5 a2
  have k310:c 35 = 2 → c 36 = 1 → c 29 ≠ 0 → c 21 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k134 hu a1
   let p1:=fun hu=>k245 hu a0
   let p2:=nn (fun hu=>k28 hu p0 p1)
   let p3:=fun hu=>k70 hu p2
   let p4:=fun hu=>k156 hu a0
   let p5:=fun hu=>k309 hu p3 p4 a3
   let p6:=nn (fun hu=>k40 a2 hu p5)
   let p7:=fun hu=>k262 hu p6
   let p8:=nn (fun hu=>k17 hu p7 a4)
   let p9:=fun hu=>k235 p8 hu
   let p10:=fun hu=>k247 hu a1
   let p11:=fun hu=>k89 hu p6
   let p12:=nn (fun hu=>k13 p3 p11 hu)
   let p13:=fun hu=>k139 p12 hu
   k34 p9 p10 p13
  have k311:c 35 = 0 → c 11 ≠ 2 → c 34 ≠ 1 → c 15 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k209 hu a0
   let p1:=nn (fun hu=>k14 p0 hu a1)
   let p2:=fun hu=>k152 p1 hu
   let p3:=fun hu=>k120 hu a0
   let p4:=nn (fun hu=>k48 p3 a2 hu)
   let p5:=fun hu=>k66 hu p4
   k19 a3 p2 p5
  have k312:c 36 = 1 → c 35 ≠ 0 → c 11 ≠ 2 → c 29 ≠ 0 → c 21 ≠ 1 → c 24 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k310 hu a0 a3 a4 a6
   let p1:=nn (fun hu=>k50 a1 hu p0)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k210 hu p1
   let p4:=nn (fun hu=>k14 hu p3 a2)
   let p5:=fun hu=>k91 p4 hu
   let p6:=nn (fun hu=>k32 p5 a5 hu)
   let p7:=fun hu=>k77 p6 hu
   let p8:=nn (fun hu=>k37 hu p2 p7)
   let p9:=fun hu=>k221 hu p8
   let p10:=fun hu=>k309 hu p9 p7 a4
   let p11:=nn (fun hu=>k40 a3 hu p10)
   let p12:=fun hu=>k262 hu p11
   let p13:=nn (fun hu=>k17 hu p12 a6)
   let p14:=fun hu=>k235 p13 hu
   let p15:=fun hu=>k247 hu a0
   let p16:=fun hu=>k89 hu p11
   let p17:=nn (fun hu=>k13 p9 p16 hu)
   let p18:=fun hu=>k139 p17 hu
   k34 p14 p15 p18
  have k313:c 35 = 1 → c 23 ≠ 0 → c 11 ≠ 2 → c 29 ≠ 0 → c 21 ≠ 1 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k155 hu a0
   let p1:=fun hu=>k210 hu a0
   let p2:=nn (fun hu=>k14 hu p1 a2)
   let p3:=fun hu=>k91 p2 hu
   let p4:=nn (fun hu=>k32 p3 a5 hu)
   let p5:=fun hu=>k77 p4 hu
   let p6:=nn (fun hu=>k37 hu p0 p5)
   let p7:=fun hu=>k221 hu p6
   let p8:=fun hu=>k244 hu a0
   let p9:=nn (fun hu=>k28 a1 p8 hu)
   let p10:=fun hu=>k72 hu p9
   let p11:=nn (fun hu=>k13 p7 hu p10)
   let p12:=fun hu=>k309 hu p7 p5 a4
   let p13:=nn (fun hu=>k40 a3 hu p12)
   k89 p11 p13
  have k314:c 11 ≠ 2 → c 34 ≠ 1 → c 29 ≠ 0 → c 15 ≠ 0 → c 21 ≠ 1 → c 1 ≠ 1 → c 24 ≠ 1 → c 36 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k311 hu a0 a1 a3
   let p1:=fun hu=>k312 hu p0 a0 a2 a4 a6 a8
   let p2:=nn (fun hu=>k51 hu p1 a7)
   let p3:=fun hu=>k133 hu p2
   let p4:=fun hu=>k313 hu p3 a0 a2 a4 a6
   let p5:=nn (fun hu=>k50 p0 p4 hu)
   let p6:=fun hu=>k122 hu p5
   let p7:=nn (fun hu=>k48 hu a1 p6)
   let p8:=fun hu=>k185 hu p7
   let p9:=fun hu=>k245 hu p5
   let p10:=nn (fun hu=>k28 p3 hu p9)
   let p11:=fun hu=>k82 hu p10
   let p12:=fun hu=>k204 hu p2
   let p13:=nn (fun hu=>k3 p12 a5 hu)
   let p14:=fun hu=>k260 p13 hu
   k6 p8 p11 p14
  have k315:c 11 = 2 → c 15 ≠ 0 → c 37 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k119 a0 hu
   let p1:=nn (fun hu=>k55 hu a2 p0)
   let p2:=fun hu=>k180 hu p1
   let p3:=fun hu=>k153 a0 hu
   let p4:=nn (fun hu=>k19 a1 hu p3)
   let p5:=fun hu=>k233 p4 hu
   let p6:=fun hu=>k298 hu
   k33 p2 p5 p6
  have k316:c 40 = 1 → c 0 ≠ 2 → c 36 ≠ 2 → c 44 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k268 hu a0
   let p1:=fun hu=>k110 hu a3
   let p2:=nn (fun hu=>k27 hu p0 p1)
   let p3:=fun hu=>k194 hu p2
   let p4:=nn (fun hu=>k8 p3 hu a4)
   let p5:=fun hu=>k202 hu p4
   let p6:=fun hu=>k272 p4 hu
   let p7:=fun hu=>k144 hu a0
   let p8:=fun hu=>k295 hu
   let p9:=nn (fun hu=>k12 hu p7 p8)
   let p10:=fun hu=>k73 hu p9
   let p11:=nn (fun hu=>k2 p10 hu a1)
   let p12:=fun hu=>k228 p11 hu
   let p13:=fun hu=>k299 hu
   let p14:=nn (fun hu=>k5 hu p12 p13)
   let p15:=fun hu=>k157 p14 hu
   let p16:=fun hu=>k265 p14 hu
   let p17:=fun hu=>k199 p4 hu
   let p18:=fun hu=>k315 hu p16 p17
   let p19:=fun hu=>k225 p4 hu
   let p20:=fun hu=>k80 hu a3
   let p21:=nn (fun hu=>k25 hu p19 p20)
   let p22:=fun hu=>k167 p21 hu
   let p23:=fun hu=>k218 p4 hu
   let p24:=fun hu=>k162 p4 hu
   let p25:=fun hu=>k104 hu a3
   let p26:=nn (fun hu=>k314 p18 hu p22 p16 p23 p5 p24 a2 p25)
   let p27:=fun hu=>k106 hu p26
   let p28:=nn (fun hu=>k23 p15 p27 hu)
   let p29:=fun hu=>k116 hu p28
   let p30:=nn (fun hu=>k18 hu p6 p29)
   let p31:=fun hu=>k280 hu p30
   let p32:=fun hu=>k186 hu p26
   let p33:=nn (fun hu=>k6 p31 p32 hu)
   let p34:=fun hu=>k260 hu p33
   let p35:=nn (fun hu=>k3 hu p5 p34)
   let p36:=fun hu=>k204 p35 hu
   let p37:=nn (fun hu=>k51 p36 hu a2)
   let p38:=fun hu=>k134 hu p37
   let p39:=fun hu=>k83 p33 hu
   let p40:=nn (fun hu=>k28 hu p38 p39)
   let p41:=nn (fun hu=>k312 p37 hu p18 p22 p23 p24 p25)
   k243 p40 p41
  have k317:c 10 = 2 → c 23 ≠ 0 → c 26 ≠ 1 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k139 a0 hu
   let p1:=nn (fun hu=>k34 hu a2 p0)
   let p2:=fun hu=>k246 p1 hu
   let p3:=fun hu=>k72 a0 hu
   let p4:=nn (fun hu=>k28 a1 hu p3)
   let p5:=fun hu=>k134 p4 hu
   k51 p2 p5 a3
  have k318:c 23 ≠ 0 → c 35 ≠ 1 → c 26 ≠ 1 → c 10 ≠ 0 → c 27 ≠ 2 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k317 hu a0 a2 a5
   let p1:=nn (fun hu=>k13 a3 hu p0)
   let p2:=fun hu=>k222 p1 hu
   let p3:=nn (fun hu=>k37 hu p2 a4)
   let p4:=fun hu=>k154 p3 hu
   let p5:=fun hu=>k71 p1 hu
   let p6:=nn (fun hu=>k28 a0 p5 hu)
   let p7:=fun hu=>k245 p6 hu
   k50 p4 a1 p7
  have k319:c 34 = 1 → c 26 ≠ 1 → c 10 ≠ 0 → c 27 ≠ 2 → c 1 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=nn (fun hu=>k318 hu p0 a1 a2 a3 a5)
   let p2:=fun hu=>k133 p1 hu
   let p3:=nn (fun hu=>k51 p2 hu a5)
   let p4:=fun hu=>k205 hu p3
   let p5:=fun hu=>k81 hu p1
   let p6:=fun hu=>k186 hu a0
   let p7:=nn (fun hu=>k6 p5 p6 hu)
   let p8:=fun hu=>k260 hu p7
   k3 a4 p4 p8
  have k320:c 23 = 0 → c 34 ≠ 1 → c 11 ≠ 2 → c 15 ≠ 1 → c 18 ≠ 1 → c 14 ≠ 0 → c 1 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k81 hu a0
   let p1:=fun hu=>k133 a0 hu
   let p2:=nn (fun hu=>k51 p1 hu a7)
   let p3:=fun hu=>k205 hu p2
   let p4:=nn (fun hu=>k3 a6 p3 hu)
   let p5:=fun hu=>k260 p4 hu
   let p6:=nn (fun hu=>k6 p0 hu p5)
   let p7:=fun hu=>k281 p6 hu
   let p8:=nn (fun hu=>k18 a5 p7 hu)
   let p9:=fun hu=>k116 p8 hu
   let p10:=nn (fun hu=>k23 hu a4 p9)
   let p11:=fun hu=>k105 p10 hu
   let p12:=nn (fun hu=>k48 p11 a1 hu)
   let p13:=fun hu=>k66 hu p12
   let p14:=nn (fun hu=>k19 hu a3 p13)
   let p15:=fun hu=>k151 hu p14
   let p16:=fun hu=>k243 a0 hu
   let p17:=fun hu=>k122 p12 hu
   let p18:=nn (fun hu=>k50 p16 hu p17)
   let p19:=fun hu=>k210 hu p18
   k14 p15 p19 a2
  have k321:c 21 = 2 → c 11 ≠ 2 → c 29 ≠ 1 → c 15 ≠ 1 → c 18 ≠ 1 → c 14 ≠ 0 → c 1 ≠ 0 → c 36 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k172 a0 hu
   let p1:=nn (fun hu=>k40 hu a2 p0)
   let p2:=fun hu=>k261 hu p1
   let p3:=nn (fun hu=>k17 p2 hu a8)
   let p4:=fun hu=>k236 p3 hu
   let p5:=fun hu=>k88 hu p1
   let p6:=fun hu=>k96 a0 hu
   let p7:=fun hu=>k319 hu p4 p5 p6 a6 a7
   let p8:=fun hu=>k320 hu p7 a1 a3 a4 a5 a6 a7
   let p9:=nn (fun hu=>k318 p8 hu p4 p5 p6 a7)
   let p10:=fun hu=>k210 hu p9
   let p11:=nn (fun hu=>k14 hu p10 a1)
   let p12:=fun hu=>k151 p11 hu
   let p13:=nn (fun hu=>k19 p12 a3 hu)
   let p14:=fun hu=>k66 p13 hu
   let p15:=nn (fun hu=>k48 hu p7 p14)
   let p16:=fun hu=>k185 hu p15
   let p17:=fun hu=>k317 hu p8 p4 a7
   let p18:=nn (fun hu=>k13 p5 hu p17)
   let p19:=fun hu=>k71 p18 hu
   let p20:=nn (fun hu=>k28 p8 p19 hu)
   let p21:=fun hu=>k83 hu p20
   let p22:=nn (fun hu=>k6 p16 hu p21)
   let p23:=fun hu=>k281 p22 hu
   let p24:=fun hu=>k105 hu p15
   let p25:=nn (fun hu=>k23 p24 a4 hu)
   let p26:=fun hu=>k116 hu p25
   k18 a5 p23 p26
  have k322:c 26 ≠ 1 → c 10 ≠ 0 → c 4 ≠ 0 → c 23 ≠ 0 → c 11 ≠ 2 → c 15 ≠ 1 → c 18 ≠ 1 → c 14 ≠ 0 → c 24 ≠ 0 → c 36 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k317 hu a3 a0 a9
   let p1:=nn (fun hu=>k13 a1 hu p0)
   let p2:=fun hu=>k71 p1 hu
   let p3:=nn (fun hu=>k28 a3 p2 hu)
   let p4:=fun hu=>k83 hu p3
   let p5:=nn (fun hu=>k6 a2 hu p4)
   let p6:=fun hu=>k281 p5 hu
   let p7:=nn (fun hu=>k18 a7 p6 hu)
   let p8:=fun hu=>k116 p7 hu
   let p9:=nn (fun hu=>k23 hu a6 p8)
   let p10:=fun hu=>k105 p9 hu
   let p11:=fun hu=>k186 p5 hu
   let p12:=nn (fun hu=>k48 p10 p11 hu)
   let p13:=fun hu=>k66 hu p12
   let p14:=nn (fun hu=>k19 hu a5 p13)
   let p15:=fun hu=>k151 hu p14
   let p16:=nn (fun hu=>k14 p15 hu a4)
   let p17:=fun hu=>k92 p16 hu
   let p18:=nn (fun hu=>k32 a8 p17 hu)
   let p19:=fun hu=>k210 p16 hu
   let p20:=nn (fun hu=>k318 a3 p19 a0 a1 hu a9)
   k77 p18 p20
  have k323:c 10 ≠ 0 → c 4 ≠ 0 → c 23 ≠ 0 → c 11 ≠ 2 → c 29 ≠ 1 → c 15 ≠ 1 → c 18 ≠ 1 → c 14 ≠ 0 → c 24 ≠ 0 → c 36 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k322 hu a0 a1 a2 a3 a5 a6 a7 a8 a9)
   let p1:=fun hu=>k236 hu p0
   let p2:=nn (fun hu=>k17 hu p1 a10)
   let p3:=fun hu=>k261 p2 hu
   let p4:=fun hu=>k138 hu p0
   let p5:=nn (fun hu=>k13 a0 p4 hu)
   let p6:=fun hu=>k90 p5 hu
   k40 p3 a4 p6
  have k324:c 4 ≠ 0 → c 23 ≠ 0 → c 27 ≠ 1 → c 11 ≠ 2 → c 29 ≠ 1 → c 15 ≠ 1 → c 18 ≠ 1 → c 14 ≠ 0 → c 24 ≠ 0 → c 36 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k323 hu a0 a1 a3 a4 a5 a6 a7 a8 a9 a10)
   let p1:=fun hu=>k221 p0 hu
   let p2:=nn (fun hu=>k37 p1 a2 hu)
   let p3:=fun hu=>k77 hu p2
   let p4:=nn (fun hu=>k32 a8 hu p3)
   let p5:=fun hu=>k92 hu p4
   let p6:=nn (fun hu=>k14 hu p5 a3)
   let p7:=fun hu=>k209 p6 hu
   let p8:=fun hu=>k156 p2 hu
   let p9:=nn (fun hu=>k50 p7 hu p8)
   let p10:=fun hu=>k244 hu p9
   let p11:=nn (fun hu=>k28 a1 p10 hu)
   let p12:=fun hu=>k83 hu p11
   let p13:=nn (fun hu=>k6 a0 hu p12)
   let p14:=fun hu=>k281 p13 hu
   let p15:=fun hu=>k121 hu p9
   let p16:=fun hu=>k151 p6 hu
   let p17:=nn (fun hu=>k19 p16 a5 hu)
   let p18:=fun hu=>k66 p17 hu
   let p19:=nn (fun hu=>k48 hu p15 p18)
   let p20:=fun hu=>k105 hu p19
   let p21:=nn (fun hu=>k23 p20 a6 hu)
   let p22:=fun hu=>k116 hu p21
   k18 a7 p14 p22
  have k325:c 27 = 2 → c 34 ≠ 0 → c 11 ≠ 2 → c 15 ≠ 1 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k77 hu a0
   let p1:=nn (fun hu=>k32 a4 hu p0)
   let p2:=fun hu=>k92 hu p1
   let p3:=nn (fun hu=>k14 hu p2 a2)
   let p4:=fun hu=>k209 p3 hu
   let p5:=fun hu=>k156 a0 hu
   let p6:=nn (fun hu=>k50 p4 hu p5)
   let p7:=fun hu=>k121 hu p6
   let p8:=fun hu=>k151 p3 hu
   let p9:=nn (fun hu=>k19 p8 a3 hu)
   let p10:=fun hu=>k66 p9 hu
   k48 a1 p7 p10
  have k326:c 34 = 2 → c 35 ≠ 0 → c 11 ≠ 2 → c 15 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k66 hu a0
   let p1:=nn (fun hu=>k19 hu a3 p0)
   let p2:=fun hu=>k151 hu p1
   let p3:=fun hu=>k122 a0 hu
   let p4:=nn (fun hu=>k50 a1 hu p3)
   let p5:=fun hu=>k210 hu p4
   k14 p2 p5 a2
  have k327:c 34 ≠ 0 → c 27 ≠ 1 → c 11 ≠ 2 → c 29 ≠ 1 → c 15 ≠ 1 → c 1 ≠ 0 → c 24 ≠ 0 → c 36 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k325 hu a0 a2 a4 a6
   let p1:=nn (fun hu=>k37 hu a1 p0)
   let p2:=fun hu=>k154 p1 hu
   let p3:=fun hu=>k326 hu p2 a2 a4
   let p4:=nn (fun hu=>k48 a0 hu p3)
   let p5:=fun hu=>k221 hu p1
   let p6:=nn (fun hu=>k319 p4 hu p5 p0 a5 a7)
   let p7:=fun hu=>k236 hu p6
   let p8:=nn (fun hu=>k17 hu p7 a8)
   let p9:=fun hu=>k261 p8 hu
   let p10:=fun hu=>k138 hu p6
   let p11:=nn (fun hu=>k13 p5 p10 hu)
   let p12:=fun hu=>k90 p11 hu
   k40 p9 a3 p12
  have k328:c 11 ≠ 2 → c 29 ≠ 1 → c 15 ≠ 1 → c 18 ≠ 1 → c 14 ≠ 0 → c 21 ≠ 0 → c 1 ≠ 0 → c 24 ≠ 0 → c 36 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k321 hu a0 a1 a2 a3 a4 a6 a8 a9
   let p1:=nn (fun hu=>k26 a5 hu p0)
   let p2:=fun hu=>k95 p1 hu
   let p3:=nn (fun hu=>k327 hu p2 a0 a1 a2 a6 a7 a8 a9)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k49 p3 hu
   let p6:=fun hu=>k320 hu p5 a0 a2 a3 a4 a6 a8
   k324 p4 p6 p2 a0 a1 a2 a3 a4 a7 a8 a9
  have k329:c 41 = 2 → c 36 ≠ 2 → c 44 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k279 hu a0
   let p1:=fun hu=>k316 hu p0 a1 a2 a3
   let p2:=fun hu=>k150 hu a0
   let p3:=nn (fun hu=>k58 hu p1 p2)
   let p4:=fun hu=>k143 hu p3
   let p5:=fun hu=>k295 hu
   let p6:=nn (fun hu=>k12 p4 hu p5)
   let p7:=fun hu=>k74 hu p6
   let p8:=nn (fun hu=>k2 hu p7 p0)
   let p9:=fun hu=>k227 p8 hu
   let p10:=fun hu=>k299 hu
   let p11:=nn (fun hu=>k5 p9 hu p10)
   let p12:=fun hu=>k266 p11 hu
   let p13:=fun hu=>k267 hu p3
   let p14:=fun hu=>k110 hu a2
   let p15:=nn (fun hu=>k27 p13 hu p14)
   let p16:=fun hu=>k195 hu p15
   let p17:=nn (fun hu=>k8 hu p16 a3)
   let p18:=fun hu=>k224 p17 hu
   let p19:=fun hu=>k80 hu a2
   let p20:=nn (fun hu=>k25 p18 hu p19)
   let p21:=fun hu=>k168 p20 hu
   let p22:=fun hu=>k158 p11 hu
   let p23:=fun hu=>k271 p17 hu
   let p24:=fun hu=>k217 p17 hu
   let p25:=fun hu=>k201 hu p17
   let p26:=fun hu=>k161 p17 hu
   let p27:=fun hu=>k104 hu a2
   let p28:=nn (fun hu=>k328 hu p21 p12 p22 p23 p24 p25 p26 a1 p27)
   let p29:=fun hu=>k153 p28 hu
   let p30:=nn (fun hu=>k19 hu p12 p29)
   let p31:=fun hu=>k232 p30 hu
   let p32:=fun hu=>k198 p17 hu
   let p33:=fun hu=>k119 p28 hu
   let p34:=nn (fun hu=>k55 p32 hu p33)
   let p35:=fun hu=>k181 hu p34
   let p36:=fun hu=>k298 hu
   k33 p31 p35 p36
  have k330:c 3 = 1 → c 11 = 2 → c 41 ≠ 2 → c 36 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=fun hu=>k153 a1 hu
   let p2:=nn (fun hu=>k19 hu p0 p1)
   let p3:=fun hu=>k232 p2 hu
   let p4:=fun hu=>k298 hu
   let p5:=nn (fun hu=>k33 p3 hu p4)
   let p6:=fun hu=>k181 p5 hu
   let p7:=fun hu=>k119 a1 hu
   let p8:=nn (fun hu=>k55 hu p6 p7)
   let p9:=fun hu=>k198 hu p8
   let p10:=nn (fun hu=>k8 p9 hu a4)
   let p11:=fun hu=>k202 hu p10
   let p12:=fun hu=>k272 p10 hu
   let p13:=fun hu=>k242 p10 hu
   let p14:=fun hu=>k85 p10 hu
   let p15:=nn (fun hu=>k59 hu p14 a2)
   let p16:=fun hu=>k277 hu p15
   let p17:=fun hu=>k228 hu a0
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k184 p18 hu
   let p20:=nn (fun hu=>k57 hu p13 p19)
   let p21:=fun hu=>k125 hu p20
   let p22:=fun hu=>k158 a0 hu
   let p23:=nn (fun hu=>k23 p21 p22 hu)
   let p24:=fun hu=>k116 hu p23
   let p25:=nn (fun hu=>k18 hu p12 p24)
   let p26:=fun hu=>k280 hu p25
   let p27:=fun hu=>k64 p2 hu
   let p28:=fun hu=>k107 p23 hu
   let p29:=nn (fun hu=>k48 p27 hu p28)
   let p30:=fun hu=>k186 hu p29
   let p31:=nn (fun hu=>k6 p26 p30 hu)
   let p32:=fun hu=>k260 hu p31
   let p33:=nn (fun hu=>k3 hu p11 p32)
   let p34:=fun hu=>k204 p33 hu
   let p35:=fun hu=>k121 p29 hu
   let p36:=fun hu=>k211 a1 hu
   let p37:=nn (fun hu=>k50 hu p35 p36)
   let p38:=fun hu=>k243 hu p37
   let p39:=fun hu=>k83 p31 hu
   let p40:=nn (fun hu=>k28 p38 hu p39)
   let p41:=fun hu=>k134 p40 hu
   k51 p34 p41 a3
  have k331:c 11 = 2 → c 41 ≠ 2 → c 36 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k330 hu a0 a1 a2 a3
   let p1:=fun hu=>k299 hu
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k265 p2 hu
   let p4:=fun hu=>k153 a0 hu
   let p5:=nn (fun hu=>k19 p3 hu p4)
   let p6:=fun hu=>k65 p5 hu
   let p7:=fun hu=>k157 p2 hu
   let p8:=nn (fun hu=>k315 a0 p3 hu)
   let p9:=fun hu=>k199 hu p8
   let p10:=nn (fun hu=>k8 hu p9 a3)
   let p11:=fun hu=>k241 p10 hu
   let p12:=fun hu=>k227 hu p2
   let p13:=fun hu=>k84 p10 hu
   let p14:=nn (fun hu=>k59 p13 hu a1)
   let p15:=fun hu=>k278 hu p14
   let p16:=nn (fun hu=>k2 p12 p15 hu)
   let p17:=fun hu=>k184 p16 hu
   let p18:=nn (fun hu=>k57 p11 hu p17)
   let p19:=fun hu=>k126 hu p18
   let p20:=nn (fun hu=>k23 p7 p19 hu)
   let p21:=fun hu=>k107 p20 hu
   let p22:=nn (fun hu=>k48 hu p6 p21)
   let p23:=fun hu=>k120 p22 hu
   let p24:=fun hu=>k211 a0 hu
   let p25:=nn (fun hu=>k50 p23 hu p24)
   let p26:=fun hu=>k244 hu p25
   let p27:=fun hu=>k185 hu p22
   let p28:=fun hu=>k271 p10 hu
   let p29:=fun hu=>k116 hu p20
   let p30:=nn (fun hu=>k18 p28 hu p29)
   let p31:=fun hu=>k281 hu p30
   let p32:=nn (fun hu=>k6 p27 p31 hu)
   let p33:=fun hu=>k83 p32 hu
   let p34:=nn (fun hu=>k28 hu p26 p33)
   let p35:=fun hu=>k133 p34 hu
   let p36:=fun hu=>k201 hu p10
   let p37:=fun hu=>k260 hu p32
   let p38:=nn (fun hu=>k3 p36 hu p37)
   let p39:=fun hu=>k205 p38 hu
   k51 p35 p39 a2
  have k332:c 10 ≠ 0 → c 27 ≠ 2 → c 35 ≠ 1 → c 10 ≠ 1 → c 23 ≠ 0 → c 29 ≠ 1 → c 36 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k13 a0 a3 hu)
   let p1:=fun hu=>k90 p0 hu
   let p2:=nn (fun hu=>k40 hu a5 p1)
   let p3:=fun hu=>k261 hu p2
   let p4:=nn (fun hu=>k317 p0 a4 hu a6)
   let p5:=fun hu=>k236 hu p4
   k17 p3 p5 a7
  have k333:c 5 = 0 → c 35 ≠ 0 → c 34 ≠ 1 → c 3 = 0 → c 41 ≠ 2 → c 36 ≠ 2 → c 44 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k217 a0 hu
   let p1:=fun hu=>k201 hu a0
   let p2:=fun hu=>k157 a3 hu
   let p3:=fun hu=>k241 a0 hu
   let p4:=fun hu=>k227 hu a3
   let p5:=fun hu=>k84 a0 hu
   let p6:=nn (fun hu=>k59 p5 hu a4)
   let p7:=fun hu=>k278 hu p6
   let p8:=nn (fun hu=>k2 p4 p7 hu)
   let p9:=fun hu=>k184 p8 hu
   let p10:=nn (fun hu=>k57 p3 hu p9)
   let p11:=fun hu=>k126 hu p10
   let p12:=nn (fun hu=>k23 p2 p11 hu)
   let p13:=fun hu=>k107 p12 hu
   let p14:=nn (fun hu=>k48 hu a2 p13)
   let p15:=fun hu=>k185 hu p14
   let p16:=fun hu=>k271 a0 hu
   let p17:=fun hu=>k116 hu p12
   let p18:=nn (fun hu=>k18 p16 hu p17)
   let p19:=fun hu=>k281 hu p18
   let p20:=nn (fun hu=>k6 p15 p19 hu)
   let p21:=fun hu=>k260 hu p20
   let p22:=nn (fun hu=>k3 p1 hu p21)
   let p23:=fun hu=>k205 p22 hu
   let p24:=nn (fun hu=>k51 hu p23 a5)
   let p25:=fun hu=>k133 hu p24
   let p26:=fun hu=>k83 p20 hu
   let p27:=nn (fun hu=>k28 p25 hu p26)
   let p28:=fun hu=>k244 p27 hu
   let p29:=nn (fun hu=>k50 a1 p28 hu)
   let p30:=fun hu=>k156 hu p29
   let p31:=fun hu=>k71 hu p27
   let p32:=fun hu=>k224 a0 hu
   let p33:=fun hu=>k80 hu a6
   let p34:=nn (fun hu=>k25 p32 hu p33)
   let p35:=fun hu=>k168 p34 hu
   let p36:=fun hu=>k104 hu a6
   let p37:=nn (fun hu=>k332 hu p30 p28 p31 p25 p35 a5 p36)
   let p38:=fun hu=>k221 p37 hu
   let p39:=nn (fun hu=>k37 p38 hu p30)
   let p40:=fun hu=>k95 hu p39
   let p41:=fun hu=>k88 p37 hu
   let p42:=nn (fun hu=>k40 p41 p35 hu)
   let p43:=fun hu=>k172 hu p42
   k26 p0 p40 p43
  have k334:c 34 ≠ 1 → c 3 = 0 → c 36 ≠ 2 → c 44 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k329 hu a2 a3 a4
   let p1:=fun hu=>k331 hu p0 a2 a4
   let p2:=fun hu=>k265 a1 hu
   let p3:=fun hu=>k311 hu p1 a0 p2
   let p4:=fun hu=>k333 hu p3 a0 a1 p0 a2 a3
   let p5:=nn (fun hu=>k8 p4 hu a4)
   let p6:=fun hu=>k225 p5 hu
   let p7:=fun hu=>k80 hu a3
   let p8:=nn (fun hu=>k25 hu p6 p7)
   let p9:=fun hu=>k218 p5 hu
   let p10:=fun hu=>k202 hu p5
   let p11:=fun hu=>k162 p5 hu
   let p12:=fun hu=>k104 hu a3
   let p13:=nn (fun hu=>k314 p1 a0 hu p2 p9 p10 p11 a2 p12)
   k167 p8 p13
  have k335:c 20 = 0 → c 14 ≠ 2 → c 4 ≠ 1 → c 11 ≠ 2 → c 36 ≠ 2 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k224 hu a0
   let p1:=nn (fun hu=>k8 p0 hu a6)
   let p2:=fun hu=>k202 hu p1
   let p3:=fun hu=>k272 p1 hu
   let p4:=nn (fun hu=>k18 hu p3 a1)
   let p5:=fun hu=>k280 hu p4
   let p6:=nn (fun hu=>k6 p5 a2 hu)
   let p7:=fun hu=>k260 hu p6
   let p8:=nn (fun hu=>k3 hu p2 p7)
   let p9:=fun hu=>k204 p8 hu
   let p10:=nn (fun hu=>k51 p9 hu a4)
   let p11:=fun hu=>k134 hu p10
   let p12:=fun hu=>k83 p6 hu
   let p13:=nn (fun hu=>k28 hu p11 p12)
   let p14:=fun hu=>k167 a0 hu
   let p15:=fun hu=>k218 p1 hu
   let p16:=fun hu=>k162 p1 hu
   let p17:=nn (fun hu=>k312 p10 hu a3 p14 p15 p16 a5)
   k243 p13 p17
  have k336:c 3 = 0 → c 36 ≠ 2 → c 44 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k329 hu a1 a2 a3
   let p1:=fun hu=>k331 hu p0 a1 a3
   let p2:=fun hu=>k157 a0 hu
   let p3:=nn (fun hu=>k334 hu a0 a1 a2 a3)
   let p4:=fun hu=>k106 hu p3
   let p5:=nn (fun hu=>k23 p2 p4 hu)
   let p6:=fun hu=>k116 hu p5
   let p7:=fun hu=>k186 hu p3
   let p8:=fun hu=>k104 hu a2
   let p9:=fun hu=>k335 hu p6 p7 p1 a1 p8 a3
   let p10:=fun hu=>k80 hu a2
   let p11:=nn (fun hu=>k25 p9 hu p10)
   let p12:=fun hu=>k168 p11 hu
   let p13:=fun hu=>k65 hu p3
   let p14:=fun hu=>k225 hu p11
   let p15:=nn (fun hu=>k8 hu p14 a3)
   let p16:=fun hu=>k271 p15 hu
   let p17:=fun hu=>k217 p15 hu
   let p18:=fun hu=>k201 hu p15
   let p19:=fun hu=>k161 p15 hu
   k328 p1 p12 p13 p4 p16 p17 p18 p19 a1 p8
  have k337:c 20 = 1 → c 15 ≠ 1 → c 18 ≠ 1 → c 11 ≠ 2 → c 36 ≠ 2 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k168 a0 hu
   let p1:=fun hu=>k225 hu a0
   let p2:=nn (fun hu=>k8 hu p1 a6)
   let p3:=fun hu=>k271 p2 hu
   let p4:=fun hu=>k217 p2 hu
   let p5:=fun hu=>k201 hu p2
   let p6:=fun hu=>k161 p2 hu
   k328 a3 p0 a1 a2 p3 p4 p5 p6 a4 a5
  have k338:c 36 ≠ 2 → c 44 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k329 hu a0 a1 a2
   let p1:=fun hu=>k331 hu p0 a0 a2
   let p2:=fun hu=>k336 hu a0 a1 a2
   let p3:=fun hu=>k299 hu
   let p4:=nn (fun hu=>k5 p2 hu p3)
   let p5:=fun hu=>k266 p4 hu
   let p6:=fun hu=>k158 p4 hu
   let p7:=fun hu=>k104 hu a1
   let p8:=fun hu=>k337 hu p5 p6 p1 a0 p7 a2
   let p9:=fun hu=>k80 hu a1
   let p10:=nn (fun hu=>k25 hu p8 p9)
   let p11:=fun hu=>k224 hu p10
   let p12:=nn (fun hu=>k8 p11 hu a2)
   let p13:=fun hu=>k242 p12 hu
   let p14:=fun hu=>k85 p12 hu
   let p15:=nn (fun hu=>k59 hu p14 p0)
   let p16:=fun hu=>k277 hu p15
   let p17:=fun hu=>k228 hu p4
   let p18:=nn (fun hu=>k2 p16 p17 hu)
   let p19:=fun hu=>k184 p18 hu
   let p20:=nn (fun hu=>k57 hu p13 p19)
   let p21:=fun hu=>k125 hu p20
   let p22:=nn (fun hu=>k23 p21 p6 hu)
   let p23:=fun hu=>k116 hu p22
   let p24:=nn (fun hu=>k335 p10 p23 hu p1 a0 p7 a2)
   let p25:=fun hu=>k186 p24 hu
   let p26:=fun hu=>k167 p10 hu
   let p27:=fun hu=>k218 p12 hu
   let p28:=fun hu=>k202 hu p12
   let p29:=fun hu=>k162 p12 hu
   let p30:=nn (fun hu=>k314 p1 p25 p26 hu p27 p28 p29 a0 p7)
   let p31:=fun hu=>k107 p22 hu
   let p32:=nn (fun hu=>k48 hu p25 p31)
   k64 p30 p32
  have k339:c 27 = 2 → c 35 ≠ 0 → c 11 ≠ 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k77 hu a0
   let p1:=nn (fun hu=>k32 hu a3 p0)
   let p2:=fun hu=>k91 hu p1
   let p3:=fun hu=>k156 a0 hu
   let p4:=nn (fun hu=>k50 a1 hu p3)
   let p5:=fun hu=>k210 hu p4
   k14 p2 p5 a2
  have k340:c 13 = 0 → c 2 ≠ 0 → c 17 ≠ 1 → c 19 ≠ 1 → c 26 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k235 a0 hu
   let p1:=nn (fun hu=>k34 p0 hu a4)
   let p2:=fun hu=>k214 hu p1
   let p3:=nn (fun hu=>k4 a1 p2 hu)
   let p4:=fun hu=>k130 p3 hu
   let p5:=nn (fun hu=>k24 hu a3 p4)
   let p6:=fun hu=>k249 p5 hu
   let p7:=fun hu=>k191 hu a0
   let p8:=fun hu=>k178 p3 hu
   let p9:=nn (fun hu=>k15 p7 hu p8)
   let p10:=fun hu=>k174 p9 hu
   let p11:=nn (fun hu=>k46 p6 p10 hu)
   let p12:=fun hu=>k112 p9 hu
   let p13:=nn (fun hu=>k41 hu p12 a5)
   let p14:=fun hu=>k188 hu p13
   k308 p11 a2 p14
  have k341:c 20 = 0 → c 44 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k224 hu a0
   let p1:=nn (fun hu=>k8 p0 hu a2)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k110 hu a1
   let p4:=nn (fun hu=>k27 hu p2 p3)
   let p5:=fun hu=>k267 p4 hu
   let p6:=fun hu=>k167 a0 hu
   let p7:=fun hu=>k254 p1 hu
   let p8:=nn (fun hu=>k338 hu a1 a2)
   let p9:=fun hu=>k231 p8 hu
   let p10:=nn (fun hu=>k60 hu p7 p9)
   let p11:=fun hu=>k67 hu p10
   let p12:=fun hu=>k165 p1 hu
   let p13:=fun hu=>k98 p1 hu
   let p14:=fun hu=>k248 hu p8
   let p15:=fun hu=>k240 hu a1
   let p16:=fun hu=>k340 hu p11 p12 p13 p14 p15
   let p17:=fun hu=>k104 hu a1
   let p18:=nn (fun hu=>k17 p16 hu p17)
   let p19:=fun hu=>k262 p18 hu
   let p20:=nn (fun hu=>k40 p6 p19 hu)
   let p21:=fun hu=>k236 p18 hu
   let p22:=nn (fun hu=>k34 hu p21 p14)
   let p23:=fun hu=>k137 hu p22
   let p24:=fun hu=>k218 p1 hu
   let p25:=nn (fun hu=>k309 p20 p23 hu p24)
   let p26:=fun hu=>k90 hu p20
   let p27:=nn (fun hu=>k13 p23 hu p26)
   let p28:=fun hu=>k71 p27 hu
   let p29:=fun hu=>k135 hu p8
   let p30:=nn (fun hu=>k28 hu p28 p29)
   let p31:=fun hu=>k243 p30 hu
   let p32:=fun hu=>k162 p1 hu
   let p33:=nn (fun hu=>k339 p25 p31 hu p32)
   let p34:=fun hu=>k199 p1 hu
   let p35:=nn (fun hu=>k315 p33 hu p34)
   let p36:=fun hu=>k265 hu p35
   let p37:=fun hu=>k299 hu
   let p38:=nn (fun hu=>k5 p36 hu p37)
   let p39:=fun hu=>k228 hu p38
   let p40:=fun hu=>k158 p38 hu
   let p41:=fun hu=>k64 p35 hu
   let p42:=fun hu=>k156 p25 hu
   let p43:=nn (fun hu=>k50 p31 hu p42)
   let p44:=fun hu=>k121 hu p43
   let p45:=nn (fun hu=>k48 p41 p44 hu)
   let p46:=fun hu=>k107 hu p45
   let p47:=nn (fun hu=>k23 hu p40 p46)
   let p48:=fun hu=>k125 p47 hu
   let p49:=fun hu=>k242 p1 hu
   let p50:=nn (fun hu=>k57 p48 p49 hu)
   let p51:=fun hu=>k184 hu p50
   let p52:=nn (fun hu=>k2 hu p39 p51)
   let p53:=fun hu=>k73 p52 hu
   let p54:=fun hu=>k295 hu
   let p55:=nn (fun hu=>k12 p53 hu p54)
   let p56:=fun hu=>k144 p55 hu
   let p57:=fun hu=>k277 p52 hu
   let p58:=fun hu=>k85 p1 hu
   let p59:=nn (fun hu=>k59 p57 p58 hu)
   let p60:=fun hu=>k150 hu p59
   k58 p5 p56 p60
  have k342:c 26 = 0 → c 2 ≠ 1 → c 17 ≠ 0 → c 19 ≠ 0 → c 30 ≠ 2 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k235 hu a0
   let p1:=nn (fun hu=>k17 p0 hu a5)
   let p2:=fun hu=>k192 hu p1
   let p3:=fun hu=>k213 hu a0
   let p4:=nn (fun hu=>k4 p3 a1 hu)
   let p5:=fun hu=>k178 p4 hu
   let p6:=nn (fun hu=>k15 hu p2 p5)
   let p7:=fun hu=>k111 p6 hu
   let p8:=nn (fun hu=>k41 p7 hu a4)
   let p9:=fun hu=>k189 hu p8
   let p10:=fun hu=>k173 p6 hu
   let p11:=fun hu=>k130 p4 hu
   let p12:=nn (fun hu=>k24 a3 hu p11)
   let p13:=fun hu=>k250 p12 hu
   let p14:=nn (fun hu=>k46 p10 p13 hu)
   let p15:=fun hu=>k147 hu p14
   let p16:=nn (fun hu=>k10 hu p9 p15)
   let p17:=fun hu=>k131 p16 hu
   let p18:=fun hu=>k142 hu p14
   let p19:=nn (fun hu=>k21 a2 hu p18)
   let p20:=fun hu=>k101 hu p19
   let p21:=fun hu=>k307 hu
   k20 p17 p20 p21
  have k343:c 44 = 2 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k341 hu a0 a1
   let p1:=fun hu=>k80 hu a0
   let p2:=nn (fun hu=>k25 p0 hu p1)
   let p3:=fun hu=>k225 hu p2
   let p4:=nn (fun hu=>k8 hu p3 a1)
   let p5:=fun hu=>k198 p4 hu
   let p6:=fun hu=>k253 p4 hu
   let p7:=nn (fun hu=>k338 hu a0 a1)
   let p8:=fun hu=>k231 p7 hu
   let p9:=nn (fun hu=>k60 p6 hu p8)
   let p10:=fun hu=>k68 hu p9
   let p11:=fun hu=>k164 p4 hu
   let p12:=fun hu=>k97 p4 hu
   let p13:=fun hu=>k240 hu a0
   let p14:=fun hu=>k104 hu a0
   let p15:=fun hu=>k342 hu p10 p11 p12 p13 p14
   let p16:=fun hu=>k248 hu p7
   let p17:=nn (fun hu=>k34 p15 hu p16)
   let p18:=fun hu=>k138 hu p17
   let p19:=fun hu=>k236 hu p17
   let p20:=nn (fun hu=>k17 hu p19 p14)
   let p21:=fun hu=>k261 p20 hu
   let p22:=fun hu=>k168 p2 hu
   let p23:=nn (fun hu=>k40 p21 p22 hu)
   let p24:=fun hu=>k90 hu p23
   let p25:=nn (fun hu=>k13 hu p18 p24)
   let p26:=fun hu=>k70 p25 hu
   let p27:=fun hu=>k135 hu p7
   let p28:=nn (fun hu=>k28 p26 hu p27)
   let p29:=fun hu=>k244 p28 hu
   let p30:=fun hu=>k221 p25 hu
   let p31:=fun hu=>k217 p4 hu
   let p32:=fun hu=>k172 hu p23
   let p33:=nn (fun hu=>k26 p31 hu p32)
   let p34:=fun hu=>k95 p33 hu
   let p35:=nn (fun hu=>k37 p30 p34 hu)
   let p36:=fun hu=>k156 p35 hu
   let p37:=nn (fun hu=>k50 hu p29 p36)
   let p38:=fun hu=>k209 hu p37
   let p39:=fun hu=>k161 p4 hu
   let p40:=fun hu=>k77 hu p35
   let p41:=nn (fun hu=>k32 p39 hu p40)
   let p42:=fun hu=>k92 hu p41
   let p43:=nn (fun hu=>k14 p38 p42 hu)
   let p44:=fun hu=>k119 p43 hu
   let p45:=nn (fun hu=>k55 p5 hu p44)
   let p46:=fun hu=>k181 hu p45
   let p47:=fun hu=>k298 hu
   let p48:=nn (fun hu=>k33 hu p46 p47)
   let p49:=fun hu=>k232 hu p48
   let p50:=fun hu=>k153 p43 hu
   let p51:=nn (fun hu=>k19 p49 hu p50)
   let p52:=fun hu=>k266 hu p51
   let p53:=fun hu=>k299 hu
   let p54:=nn (fun hu=>k5 hu p52 p53)
   let p55:=fun hu=>k227 hu p54
   let p56:=fun hu=>k241 p4 hu
   let p57:=fun hu=>k157 p54 hu
   let p58:=fun hu=>k120 hu p37
   let p59:=fun hu=>k65 p51 hu
   let p60:=nn (fun hu=>k48 p58 p59 hu)
   let p61:=fun hu=>k107 hu p60
   let p62:=nn (fun hu=>k23 p57 hu p61)
   let p63:=fun hu=>k126 p62 hu
   let p64:=nn (fun hu=>k57 p56 p63 hu)
   let p65:=fun hu=>k184 hu p64
   let p66:=nn (fun hu=>k2 p55 hu p65)
   let p67:=fun hu=>k74 p66 hu
   let p68:=fun hu=>k295 hu
   let p69:=nn (fun hu=>k12 hu p67 p68)
   let p70:=fun hu=>k143 p69 hu
   let p71:=fun hu=>k194 p4 hu
   let p72:=fun hu=>k110 hu a0
   let p73:=nn (fun hu=>k27 p71 hu p72)
   let p74:=fun hu=>k268 p73 hu
   let p75:=fun hu=>k84 p4 hu
   let p76:=fun hu=>k278 p66 hu
   let p77:=nn (fun hu=>k59 p75 p76 hu)
   let p78:=fun hu=>k150 hu p77
   k58 p70 p74 p78
  have k344:c 23 = 0 → c 4 ≠ 2 → c 1 ≠ 0 → c 36 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k81 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a1)
   let p2:=fun hu=>k259 hu p1
   let p3:=fun hu=>k133 a0 hu
   let p4:=nn (fun hu=>k51 p3 a3 hu)
   let p5:=fun hu=>k206 hu p4
   k3 a2 p2 p5
  have k345:c 23 = 2 → c 34 ≠ 1 → c 15 ≠ 0 → c 27 ≠ 2 → c 24 ≠ 0 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k72 hu a0
   let p1:=nn (fun hu=>k13 hu a5 p0)
   let p2:=fun hu=>k221 p1 hu
   let p3:=nn (fun hu=>k37 p2 hu a3)
   let p4:=fun hu=>k155 p3 hu
   let p5:=fun hu=>k245 a0 hu
   let p6:=nn (fun hu=>k50 hu p4 p5)
   let p7:=fun hu=>k76 hu p3
   let p8:=nn (fun hu=>k32 a4 p7 hu)
   let p9:=fun hu=>k93 hu p8
   k311 p6 p9 a1 a2
  have k346:c 5 = 0 → c 40 ≠ 0 → c 22 ≠ 1 → c 20 ≠ 1 → c 29 ≠ 0 → c 36 ≠ 1 → c 10 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k161 a0 hu
   let p1:=fun hu=>k271 a0 hu
   let p2:=fun hu=>k194 a0 hu
   let p3:=nn (fun hu=>k27 p2 a2 hu)
   let p4:=fun hu=>k269 p3 hu
   let p5:=nn (fun hu=>k58 a1 hu p4)
   let p6:=fun hu=>k144 hu p5
   let p7:=fun hu=>k295 hu
   let p8:=nn (fun hu=>k12 hu p6 p7)
   let p9:=fun hu=>k73 hu p8
   let p10:=fun hu=>k84 a0 hu
   let p11:=fun hu=>k149 p5 hu
   let p12:=nn (fun hu=>k59 p10 p11 hu)
   let p13:=fun hu=>k279 hu p12
   let p14:=nn (fun hu=>k2 p9 hu p13)
   let p15:=fun hu=>k228 p14 hu
   let p16:=fun hu=>k299 hu
   let p17:=nn (fun hu=>k5 hu p15 p16)
   let p18:=fun hu=>k157 p17 hu
   let p19:=fun hu=>k241 a0 hu
   let p20:=fun hu=>k183 p14 hu
   let p21:=nn (fun hu=>k57 p19 p20 hu)
   let p22:=fun hu=>k127 hu p21
   let p23:=nn (fun hu=>k23 p18 hu p22)
   let p24:=fun hu=>k115 hu p23
   let p25:=nn (fun hu=>k18 p1 p24 hu)
   let p26:=fun hu=>k282 hu p25
   let p27:=fun hu=>k201 hu a0
   let p28:=fun hu=>k344 hu p26 p27 a5
   let p29:=fun hu=>k106 p23 hu
   let p30:=fun hu=>k265 p17 hu
   let p31:=fun hu=>k217 a0 hu
   let p32:=fun hu=>k224 a0 hu
   let p33:=nn (fun hu=>k25 p32 a3 hu)
   let p34:=fun hu=>k169 p33 hu
   let p35:=nn (fun hu=>k40 a4 hu p34)
   let p36:=fun hu=>k171 hu p35
   let p37:=nn (fun hu=>k26 p31 p36 hu)
   let p38:=fun hu=>k96 p37 hu
   let p39:=fun hu=>k345 hu p29 p30 p38 p0 a6
   let p40:=nn (fun hu=>k28 p28 hu p39)
   let p41:=fun hu=>k244 p40 hu
   let p42:=fun hu=>k82 hu p40
   let p43:=nn (fun hu=>k6 hu p42 p26)
   let p44:=fun hu=>k185 p43 hu
   let p45:=nn (fun hu=>k48 p44 p29 hu)
   let p46:=fun hu=>k122 p45 hu
   let p47:=nn (fun hu=>k50 hu p41 p46)
   let p48:=fun hu=>k154 hu p47
   let p49:=nn (fun hu=>k37 p48 hu p38)
   let p50:=fun hu=>k76 hu p49
   let p51:=nn (fun hu=>k311 p47 hu p29 p30)
   let p52:=fun hu=>k93 p51 hu
   k32 p0 p50 p52
  have k347:c 11 = 2 → c 36 ≠ 2 → c 37 ≠ 1 → c 40 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k315 a0 hu a2)
   let p1:=fun hu=>k265 hu p0
   let p2:=fun hu=>k299 hu
   let p3:=nn (fun hu=>k5 p1 hu p2)
   let p4:=fun hu=>k228 hu p3
   let p5:=nn (fun hu=>k331 a0 hu a1 a4)
   let p6:=fun hu=>k279 hu p5
   let p7:=nn (fun hu=>k2 hu p4 p6)
   let p8:=fun hu=>k150 hu p5
   let p9:=nn (fun hu=>k58 a3 hu p8)
   let p10:=fun hu=>k144 hu p9
   let p11:=fun hu=>k295 hu
   let p12:=nn (fun hu=>k12 hu p10 p11)
   k73 p7 p12
  have k348:c 0 = 0 → c 41 ≠ 1 → c 40 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k73 a0 hu
   let p1:=fun hu=>k295 hu
   let p2:=nn (fun hu=>k12 p0 hu p1)
   let p3:=fun hu=>k144 p2 hu
   let p4:=fun hu=>k277 a0 hu
   let p5:=nn (fun hu=>k59 p4 a1 hu)
   let p6:=fun hu=>k150 hu p5
   k58 a2 p3 p6
  have k349:c 3 = 0 → c 18 ≠ 2 → c 11 ≠ 2 → c 36 ≠ 2 → c 21 ≠ 1 → c 1 ≠ 1 → c 24 ≠ 1 → c 29 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k23 p0 hu a1)
   let p2:=fun hu=>k265 a0 hu
   let p3:=nn (fun hu=>k314 a2 hu a7 p2 a4 a5 a6 a3 a8)
   k106 p1 p3
  have k350:c 18 ≠ 2 → c 0 ≠ 0 → c 11 ≠ 2 → c 36 ≠ 2 → c 39 ≠ 1 → c 21 ≠ 1 → c 1 ≠ 1 → c 24 ≠ 1 → c 29 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k349 hu a0 a2 a3 a5 a6 a7 a8 a9
   let p1:=fun hu=>k299 hu
   let p2:=nn (fun hu=>k5 p0 hu p1)
   let p3:=fun hu=>k158 p2 hu
   let p4:=nn (fun hu=>k23 hu p3 a0)
   let p5:=fun hu=>k125 p4 hu
   let p6:=fun hu=>k228 hu p2
   let p7:=nn (fun hu=>k2 a1 p6 hu)
   let p8:=fun hu=>k184 p7 hu
   k57 p5 a4 p8
  have k351:c 30 ≠ 2 → c 26 = 1 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k236 hu a1
   let p1:=nn (fun hu=>k17 hu p0 a2)
   let p2:=fun hu=>k102 p1 hu
   let p3:=fun hu=>k343 hu a3
   let p4:=nn (fun hu=>k62 p2 hu p3)
   let p5:=fun hu=>k239 hu p4
   let p6:=nn (fun hu=>k41 hu p5 a0)
   let p7:=fun hu=>k283 p6 hu
   let p8:=fun hu=>k109 hu p4
   let p9:=fun hu=>k79 hu p4
   let p10:=fun hu=>k261 p1 hu
   let p11:=fun hu=>k247 a1 hu
   let p12:=fun hu=>k138 hu a1
   let p13:=fun hu=>k346 hu p7 p8 p9 p10 p11 p12
   let p14:=nn (fun hu=>k8 p13 hu a3)
   let p15:=fun hu=>k165 p14 hu
   let p16:=fun hu=>k98 p14 hu
   let p17:=fun hu=>k36 a1 hu
   let p18:=nn (fun hu=>k340 p1 hu p15 p16 p17 a0)
   let p19:=fun hu=>k67 p18 hu
   let p20:=fun hu=>k254 p14 hu
   let p21:=nn (fun hu=>k60 p19 p20 hu)
   let p22:=fun hu=>k231 hu p21
   let p23:=fun hu=>k199 p14 hu
   let p24:=fun hu=>k347 hu p22 p23 p7 a3
   let p25:=fun hu=>k272 p14 hu
   let p26:=fun hu=>k85 p14 hu
   let p27:=fun hu=>k348 hu p26 p7
   let p28:=fun hu=>k242 p14 hu
   let p29:=fun hu=>k218 p14 hu
   let p30:=fun hu=>k202 hu p14
   let p31:=fun hu=>k162 p14 hu
   let p32:=nn (fun hu=>k350 hu p27 p24 p22 p28 p29 p30 p31 p10 a2)
   let p33:=fun hu=>k116 hu p32
   let p34:=nn (fun hu=>k18 hu p25 p33)
   let p35:=fun hu=>k280 hu p34
   let p36:=nn (fun hu=>k51 hu p11 p22)
   let p37:=fun hu=>k204 hu p36
   let p38:=nn (fun hu=>k3 p37 p30 hu)
   let p39:=fun hu=>k260 p38 hu
   let p40:=nn (fun hu=>k6 p35 hu p39)
   let p41:=fun hu=>k186 p40 hu
   let p42:=nn (fun hu=>k314 p24 p41 p10 hu p29 p30 p31 p22 a2)
   let p43:=fun hu=>k107 p32 hu
   let p44:=nn (fun hu=>k48 hu p41 p43)
   k64 p42 p44
  have k352:c 40 ≠ 0 → c 26 = 1 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k214 hu a1
   let p1:=fun hu=>k236 hu a1
   let p2:=nn (fun hu=>k17 hu p1 a2)
   let p3:=fun hu=>k191 hu p2
   let p4:=nn (fun hu=>k351 hu a1 a2 a3)
   let p5:=fun hu=>k113 hu p4
   let p6:=nn (fun hu=>k15 p3 hu p5)
   let p7:=fun hu=>k174 p6 hu
   let p8:=fun hu=>k102 p2 hu
   let p9:=fun hu=>k343 hu a3
   let p10:=nn (fun hu=>k62 p8 hu p9)
   let p11:=fun hu=>k109 hu p10
   let p12:=fun hu=>k79 hu p10
   let p13:=fun hu=>k261 p2 hu
   let p14:=fun hu=>k247 a1 hu
   let p15:=fun hu=>k138 hu a1
   let p16:=fun hu=>k346 hu a0 p11 p12 p13 p14 p15
   let p17:=nn (fun hu=>k8 p16 hu a3)
   let p18:=fun hu=>k165 p17 hu
   let p19:=fun hu=>k285 p4 hu
   let p20:=nn (fun hu=>k58 a0 hu p19)
   let p21:=fun hu=>k144 hu p20
   let p22:=fun hu=>k295 hu
   let p23:=nn (fun hu=>k12 hu p21 p22)
   let p24:=fun hu=>k159 hu p23
   let p25:=fun hu=>k308 hu p18 p24
   let p26:=nn (fun hu=>k46 hu p7 p25)
   let p27:=fun hu=>k249 hu p26
   let p28:=fun hu=>k98 p17 hu
   let p29:=nn (fun hu=>k24 p27 p28 hu)
   let p30:=fun hu=>k130 hu p29
   let p31:=nn (fun hu=>k4 hu p0 p30)
   let p32:=fun hu=>k67 p31 hu
   let p33:=fun hu=>k254 p17 hu
   let p34:=nn (fun hu=>k60 p32 p33 hu)
   let p35:=fun hu=>k231 hu p34
   let p36:=fun hu=>k199 p17 hu
   let p37:=fun hu=>k347 hu p35 p36 a0 a3
   let p38:=fun hu=>k272 p17 hu
   let p39:=fun hu=>k149 p20 hu
   let p40:=fun hu=>k348 hu p39 a0
   let p41:=fun hu=>k242 p17 hu
   let p42:=fun hu=>k218 p17 hu
   let p43:=fun hu=>k202 hu p17
   let p44:=fun hu=>k162 p17 hu
   let p45:=nn (fun hu=>k350 hu p40 p37 p35 p41 p42 p43 p44 p13 a2)
   let p46:=fun hu=>k116 hu p45
   let p47:=nn (fun hu=>k18 hu p38 p46)
   let p48:=fun hu=>k280 hu p47
   let p49:=nn (fun hu=>k51 hu p14 p35)
   let p50:=fun hu=>k204 hu p49
   let p51:=nn (fun hu=>k3 p50 p43 hu)
   let p52:=fun hu=>k260 p51 hu
   let p53:=nn (fun hu=>k6 p48 hu p52)
   let p54:=fun hu=>k186 p53 hu
   let p55:=nn (fun hu=>k314 p37 p54 p13 hu p42 p43 p44 p35 a2)
   let p56:=fun hu=>k107 p45 hu
   let p57:=nn (fun hu=>k48 hu p54 p56)
   k64 p55 p57
  have k353:c 26 = 1 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k352 hu a0 a1 a2)
   let p1:=fun hu=>k143 hu p0
   let p2:=fun hu=>k295 hu
   let p3:=nn (fun hu=>k12 p1 hu p2)
   let p4:=fun hu=>k160 hu p3
   let p5:=nn (fun hu=>k351 hu a0 a1 a2)
   let p6:=fun hu=>k190 hu p5
   let p7:=nn (fun hu=>k10 hu p4 p6)
   let p8:=fun hu=>k131 p7 hu
   let p9:=fun hu=>k307 hu
   let p10:=nn (fun hu=>k20 p8 hu p9)
   let p11:=fun hu=>k101 p10 hu
   let p12:=fun hu=>k145 p7 hu
   let p13:=fun hu=>k236 hu a0
   let p14:=nn (fun hu=>k17 hu p13 a1)
   let p15:=fun hu=>k191 hu p14
   let p16:=fun hu=>k113 hu p5
   let p17:=nn (fun hu=>k15 p15 hu p16)
   let p18:=fun hu=>k174 p17 hu
   let p19:=nn (fun hu=>k46 p12 p18 hu)
   let p20:=fun hu=>k142 hu p19
   let p21:=nn (fun hu=>k21 hu p11 p20)
   let p22:=fun hu=>k164 hu p21
   let p23:=nn (fun hu=>k8 p22 hu a2)
   let p24:=fun hu=>k162 p23 hu
   let p25:=fun hu=>k74 hu p3
   let p26:=fun hu=>k148 p0 hu
   let p27:=fun hu=>k85 p23 hu
   let p28:=nn (fun hu=>k59 p26 p27 hu)
   let p29:=fun hu=>k279 hu p28
   let p30:=nn (fun hu=>k2 hu p25 p29)
   let p31:=fun hu=>k227 p30 hu
   let p32:=fun hu=>k299 hu
   let p33:=nn (fun hu=>k5 p31 hu p32)
   let p34:=fun hu=>k158 p33 hu
   let p35:=fun hu=>k182 p30 hu
   let p36:=fun hu=>k242 p23 hu
   let p37:=nn (fun hu=>k57 p35 p36 hu)
   let p38:=fun hu=>k127 hu p37
   let p39:=nn (fun hu=>k23 hu p34 p38)
   let p40:=fun hu=>k105 p39 hu
   let p41:=fun hu=>k202 hu p23
   let p42:=fun hu=>k254 p23 hu
   let p43:=fun hu=>k98 p23 hu
   let p44:=fun hu=>k251 hu p19
   let p45:=nn (fun hu=>k24 hu p43 p44)
   let p46:=fun hu=>k128 hu p45
   let p47:=fun hu=>k214 hu a0
   let p48:=nn (fun hu=>k4 p46 p47 hu)
   let p49:=fun hu=>k69 p48 hu
   let p50:=nn (fun hu=>k60 hu p42 p49)
   let p51:=fun hu=>k229 hu p50
   let p52:=fun hu=>k247 a0 hu
   let p53:=nn (fun hu=>k51 p51 p52 hu)
   let p54:=fun hu=>k206 hu p53
   let p55:=nn (fun hu=>k3 hu p41 p54)
   let p56:=fun hu=>k258 p55 hu
   let p57:=fun hu=>k114 hu p39
   let p58:=fun hu=>k272 p23 hu
   let p59:=nn (fun hu=>k18 p57 p58 hu)
   let p60:=fun hu=>k282 hu p59
   let p61:=nn (fun hu=>k6 p56 hu p60)
   let p62:=fun hu=>k186 p61 hu
   let p63:=nn (fun hu=>k48 p40 p62 hu)
   let p64:=fun hu=>k82 p61 hu
   let p65:=fun hu=>k135 hu p53
   let p66:=nn (fun hu=>k28 hu p64 p65)
   let p67:=fun hu=>k243 p66 hu
   let p68:=fun hu=>k266 p33 hu
   let p69:=nn (fun hu=>k326 p63 p67 hu p68)
   let p70:=fun hu=>k93 p69 hu
   let p71:=nn (fun hu=>k32 hu p24 p70)
   let p72:=fun hu=>k122 p63 hu
   let p73:=nn (fun hu=>k50 p67 hu p72)
   let p74:=fun hu=>k155 hu p73
   let p75:=fun hu=>k70 hu p66
   let p76:=fun hu=>k138 hu a0
   let p77:=nn (fun hu=>k13 p75 p76 hu)
   let p78:=fun hu=>k223 p77 hu
   let p79:=nn (fun hu=>k37 hu p74 p78)
   k75 p71 p79
  have k354:c 36 = 2 → c 27 ≠ 0 → c 35 ≠ 2 → c 4 ≠ 2 → c 20 ≠ 1 → c 21 ≠ 1 → c 1 ≠ 1 → c 26 ≠ 1 → c 13 ≠ 2 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k248 hu a0
   let p1:=nn (fun hu=>k34 hu a7 p0)
   let p2:=fun hu=>k235 hu p1
   let p3:=nn (fun hu=>k17 p2 hu a8)
   let p4:=fun hu=>k262 p3 hu
   let p5:=fun hu=>k103 p3 hu
   let p6:=nn (fun hu=>k62 hu p5 a9)
   let p7:=fun hu=>k78 hu p6
   let p8:=nn (fun hu=>k25 p7 a4 hu)
   let p9:=fun hu=>k169 p8 hu
   let p10:=nn (fun hu=>k40 hu p4 p9)
   let p11:=fun hu=>k170 hu p10
   let p12:=fun hu=>k206 hu a0
   let p13:=nn (fun hu=>k3 hu a6 p12)
   let p14:=fun hu=>k258 p13 hu
   let p15:=nn (fun hu=>k6 p14 hu a3)
   let p16:=fun hu=>k82 p15 hu
   let p17:=fun hu=>k135 hu a0
   let p18:=nn (fun hu=>k28 hu p16 p17)
   let p19:=fun hu=>k243 p18 hu
   let p20:=nn (fun hu=>k50 p19 hu a2)
   let p21:=fun hu=>k155 hu p20
   let p22:=nn (fun hu=>k37 a1 p21 hu)
   let p23:=fun hu=>k96 hu p22
   k26 p11 a5 p23
  have k355:c 29 = 0 → c 36 ≠ 2 → c 27 ≠ 0 → c 35 ≠ 2 → c 21 ≠ 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k170 hu a0
   let p1:=nn (fun hu=>k26 p0 a4 hu)
   let p2:=fun hu=>k96 p1 hu
   let p3:=nn (fun hu=>k37 a2 hu p2)
   let p4:=fun hu=>k155 p3 hu
   let p5:=fun hu=>k88 hu a0
   let p6:=nn (fun hu=>k318 hu p4 a5 p5 p2 a1)
   let p7:=nn (fun hu=>k50 hu p4 a3)
   k243 p6 p7
  have k356:c 44 = 1 → c 19 ≠ 1 → c 40 = 0 → c 26 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k103 hu a0
   let p1:=nn (fun hu=>k17 hu p0 a4)
   let p2:=fun hu=>k191 hu p1
   let p3:=fun hu=>k283 hu a2
   let p4:=fun hu=>k239 hu a0
   let p5:=nn (fun hu=>k41 p3 p4 hu)
   let p6:=fun hu=>k113 hu p5
   let p7:=nn (fun hu=>k15 p2 hu p6)
   let p8:=fun hu=>k177 hu p7
   let p9:=fun hu=>k235 p1 hu
   let p10:=nn (fun hu=>k34 p9 a3 hu)
   let p11:=fun hu=>k215 hu p10
   let p12:=nn (fun hu=>k4 hu p8 p11)
   let p13:=fun hu=>k128 p12 hu
   let p14:=fun hu=>k143 hu a2
   let p15:=fun hu=>k295 hu
   let p16:=nn (fun hu=>k12 p14 hu p15)
   let p17:=fun hu=>k160 hu p16
   let p18:=fun hu=>k190 hu p5
   let p19:=nn (fun hu=>k10 hu p17 p18)
   let p20:=fun hu=>k145 p19 hu
   let p21:=fun hu=>k174 p7 hu
   let p22:=nn (fun hu=>k46 p20 p21 hu)
   let p23:=fun hu=>k251 hu p22
   k24 p13 a1 p23
  have k357:c 36 ≠ 2 → c 11 ≠ 2 → c 29 = 0 → c 29 ≠ 1 → c 4 ≠ 2 → c 14 ≠ 0 → c 34 ≠ 0 → c 15 ≠ 1 → c 18 ≠ 1 → c 21 ≠ 1 → c 26 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k170 hu a2
   let p1:=nn (fun hu=>k26 p0 a9 hu)
   let p2:=nn (fun hu=>k321 p1 a1 a3 a7 a8 a5 hu a0 a11)
   let p3:=fun hu=>k258 p2 hu
   let p4:=nn (fun hu=>k6 p3 hu a4)
   let p5:=fun hu=>k186 p4 hu
   let p6:=nn (fun hu=>k48 a6 p5 hu)
   let p7:=fun hu=>k122 p6 hu
   let p8:=nn (fun hu=>k355 a2 a0 hu p7 a9 a10)
   let p9:=nn (fun hu=>k326 p6 hu a1 a7)
   k154 p8 p9
  have k358:c 11 ≠ 2 → c 29 = 0 → c 29 ≠ 1 → c 4 ≠ 2 → c 14 ≠ 0 → c 34 ≠ 0 → c 15 ≠ 1 → c 18 ≠ 1 → c 21 ≠ 1 → c 1 ≠ 1 → c 26 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k357 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a10 a11)
   let p1:=fun hu=>k206 hu p0
   let p2:=nn (fun hu=>k3 hu a9 p1)
   let p3:=fun hu=>k258 p2 hu
   let p4:=nn (fun hu=>k6 p3 hu a3)
   let p5:=fun hu=>k186 p4 hu
   let p6:=nn (fun hu=>k48 a5 p5 hu)
   let p7:=fun hu=>k82 p4 hu
   let p8:=fun hu=>k135 hu p0
   let p9:=nn (fun hu=>k28 hu p7 p8)
   let p10:=fun hu=>k243 p9 hu
   k326 p6 p10 a0 a6
  have k359:c 5 = 1 → c 40 = 0 → c 26 ≠ 1 → c 13 ≠ 2 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k98 a0 hu
   let p1:=fun hu=>k356 hu p0 a1 a2 a3
   let p2:=nn (fun hu=>k62 hu p1 a4)
   let p3:=fun hu=>k102 hu p2
   let p4:=nn (fun hu=>k17 p3 hu a3)
   let p5:=fun hu=>k262 p4 hu
   let p6:=fun hu=>k78 hu p2
   let p7:=fun hu=>k225 a0 hu
   let p8:=nn (fun hu=>k25 p6 p7 hu)
   let p9:=fun hu=>k169 p8 hu
   let p10:=nn (fun hu=>k40 hu p5 p9)
   let p11:=fun hu=>k162 a0 hu
   let p12:=fun hu=>k143 hu a1
   let p13:=fun hu=>k295 hu
   let p14:=nn (fun hu=>k12 p12 hu p13)
   let p15:=fun hu=>k74 hu p14
   let p16:=fun hu=>k148 a1 hu
   let p17:=fun hu=>k85 a0 hu
   let p18:=nn (fun hu=>k59 p16 p17 hu)
   let p19:=fun hu=>k279 hu p18
   let p20:=nn (fun hu=>k2 hu p15 p19)
   let p21:=fun hu=>k227 p20 hu
   let p22:=fun hu=>k299 hu
   let p23:=nn (fun hu=>k5 p21 hu p22)
   let p24:=fun hu=>k158 p23 hu
   let p25:=fun hu=>k182 p20 hu
   let p26:=fun hu=>k242 a0 hu
   let p27:=nn (fun hu=>k57 p25 p26 hu)
   let p28:=fun hu=>k127 hu p27
   let p29:=nn (fun hu=>k23 hu p24 p28)
   let p30:=fun hu=>k114 hu p29
   let p31:=fun hu=>k272 a0 hu
   let p32:=nn (fun hu=>k18 p30 p31 hu)
   let p33:=fun hu=>k282 hu p32
   let p34:=fun hu=>k105 p29 hu
   let p35:=fun hu=>k266 p23 hu
   let p36:=fun hu=>k218 a0 hu
   let p37:=fun hu=>k202 hu a0
   let p38:=nn (fun hu=>k358 hu p10 p5 p33 p30 p34 p35 p24 p36 p37 a2 a3)
   let p39:=fun hu=>k93 p38 hu
   let p40:=nn (fun hu=>k32 hu p11 p39)
   let p41:=fun hu=>k75 p40 hu
   let p42:=fun hu=>k211 p38 hu
   let p43:=fun hu=>k354 hu p41 p42 p33 p7 p36 p37 a2 a3 a4
   k355 p10 p43 p41 p42 p36 a2
  have k360:c 36 = 2 → c 12 ≠ 1 → c 42 ≠ 0 → c 17 ≠ 0 → c 19 ≠ 0 → c 8 ≠ 1 → c 26 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k248 hu a0
   let p1:=nn (fun hu=>k34 hu a6 p0)
   let p2:=fun hu=>k231 a0 hu
   let p3:=nn (fun hu=>k60 a2 hu p2)
   let p4:=fun hu=>k68 hu p3
   let p5:=nn (fun hu=>k342 p1 p4 a3 a4 hu a7)
   let p6:=fun hu=>k190 hu p5
   let p7:=nn (fun hu=>k10 hu a5 p6)
   let p8:=fun hu=>k131 p7 hu
   let p9:=fun hu=>k307 hu
   let p10:=nn (fun hu=>k20 p8 hu p9)
   let p11:=fun hu=>k101 p10 hu
   let p12:=fun hu=>k145 p7 hu
   let p13:=fun hu=>k213 hu p1
   let p14:=nn (fun hu=>k4 p13 p4 hu)
   let p15:=fun hu=>k130 p14 hu
   let p16:=nn (fun hu=>k24 a4 hu p15)
   let p17:=fun hu=>k250 p16 hu
   let p18:=nn (fun hu=>k46 p12 p17 hu)
   let p19:=fun hu=>k142 hu p18
   k21 a3 p11 p19
  have k361:c 11 = 2 → c 36 ≠ 2 → c 37 ≠ 0 → c 0 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k331 a0 hu a1 a4)
   let p1:=fun hu=>k279 hu p0
   let p2:=nn (fun hu=>k2 hu a3 p1)
   let p3:=fun hu=>k227 p2 hu
   let p4:=fun hu=>k299 hu
   let p5:=nn (fun hu=>k5 p3 hu p4)
   let p6:=fun hu=>k119 a0 hu
   let p7:=nn (fun hu=>k55 a2 hu p6)
   let p8:=fun hu=>k181 hu p7
   let p9:=fun hu=>k298 hu
   let p10:=nn (fun hu=>k33 hu p8 p9)
   let p11:=fun hu=>k232 hu p10
   let p12:=fun hu=>k153 a0 hu
   let p13:=nn (fun hu=>k19 p11 hu p12)
   k266 p5 p13
  have k362:c 3 = 1 → c 11 ≠ 2 → c 36 ≠ 2 → c 29 ≠ 1 → c 5 = 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k266 a0 hu
   let p1:=fun hu=>k158 a0 hu
   let p2:=fun hu=>k271 a4 hu
   let p3:=fun hu=>k217 a4 hu
   let p4:=fun hu=>k201 hu a4
   let p5:=fun hu=>k161 a4 hu
   k328 a1 a3 p0 p1 p2 p3 p4 p5 a2 a5
  have k363:c 13 = 1 → c 40 = 0 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k236 a0 hu
   let p1:=fun hu=>k343 hu a3
   let p2:=fun hu=>k359 hu a1 p0 a2 p1
   let p3:=nn (fun hu=>k8 hu p2 a3)
   let p4:=fun hu=>k217 p3 hu
   let p5:=fun hu=>k201 hu p3
   let p6:=fun hu=>k192 hu a0
   let p7:=fun hu=>k253 p3 hu
   let p8:=fun hu=>k164 p3 hu
   let p9:=fun hu=>k97 p3 hu
   let p10:=fun hu=>k143 hu a1
   let p11:=fun hu=>k295 hu
   let p12:=nn (fun hu=>k12 p10 hu p11)
   let p13:=fun hu=>k160 hu p12
   let p14:=fun hu=>k360 hu p6 p7 p8 p9 p13 p0 a2
   let p15:=fun hu=>k198 p3 hu
   let p16:=fun hu=>k74 hu p12
   let p17:=fun hu=>k361 hu p14 p15 p16 a3
   let p18:=fun hu=>k262 a0 hu
   let p19:=fun hu=>k241 p3 hu
   let p20:=fun hu=>k362 hu p17 p14 p18 p3 a2
   let p21:=fun hu=>k299 hu
   let p22:=nn (fun hu=>k5 hu p20 p21)
   let p23:=fun hu=>k227 hu p22
   let p24:=nn (fun hu=>k2 p23 p16 hu)
   let p25:=fun hu=>k184 p24 hu
   let p26:=nn (fun hu=>k57 p19 hu p25)
   let p27:=fun hu=>k126 hu p26
   let p28:=fun hu=>k271 p3 hu
   let p29:=fun hu=>k161 p3 hu
   let p30:=nn (fun hu=>k328 p17 p18 hu p27 p28 p4 p5 p29 p14 a2)
   let p31:=fun hu=>k65 p30 hu
   let p32:=fun hu=>k157 p22 hu
   let p33:=nn (fun hu=>k23 p32 p27 hu)
   let p34:=fun hu=>k107 p33 hu
   let p35:=nn (fun hu=>k48 hu p31 p34)
   let p36:=fun hu=>k185 hu p35
   let p37:=fun hu=>k116 hu p33
   let p38:=nn (fun hu=>k18 p28 hu p37)
   let p39:=fun hu=>k281 hu p38
   let p40:=nn (fun hu=>k6 p36 p39 hu)
   let p41:=fun hu=>k260 hu p40
   let p42:=nn (fun hu=>k3 p5 hu p41)
   let p43:=fun hu=>k205 p42 hu
   let p44:=nn (fun hu=>k51 hu p43 p14)
   let p45:=fun hu=>k133 hu p44
   let p46:=fun hu=>k83 p40 hu
   let p47:=nn (fun hu=>k28 p45 hu p46)
   let p48:=fun hu=>k71 hu p47
   let p49:=fun hu=>k317 hu p45 p0 p14
   let p50:=nn (fun hu=>k13 hu p48 p49)
   let p51:=fun hu=>k221 p50 hu
   let p52:=fun hu=>k265 p22 hu
   let p53:=fun hu=>k311 hu p17 p31 p52
   let p54:=fun hu=>k244 p47 hu
   let p55:=nn (fun hu=>k50 p53 p54 hu)
   let p56:=fun hu=>k156 hu p55
   let p57:=nn (fun hu=>k37 p51 hu p56)
   let p58:=fun hu=>k95 hu p57
   let p59:=fun hu=>k88 p50 hu
   let p60:=nn (fun hu=>k40 p59 p18 hu)
   let p61:=fun hu=>k172 hu p60
   k26 p4 p58 p61
  have k364:c 40 = 0 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k353 hu a1 a2
   let p1:=fun hu=>k343 hu a2
   let p2:=fun hu=>k359 hu a0 p0 a1 p1
   let p3:=nn (fun hu=>k8 hu p2 a2)
   let p4:=fun hu=>k164 p3 hu
   let p5:=fun hu=>k143 hu a0
   let p6:=fun hu=>k295 hu
   let p7:=nn (fun hu=>k12 p5 hu p6)
   let p8:=fun hu=>k160 hu p7
   let p9:=fun hu=>k283 hu a0
   let p10:=fun hu=>k363 hu a0 a1 a2
   let p11:=nn (fun hu=>k17 hu p10 a1)
   let p12:=fun hu=>k102 p11 hu
   let p13:=nn (fun hu=>k62 p12 hu p1)
   let p14:=fun hu=>k239 hu p13
   let p15:=nn (fun hu=>k41 p9 p14 hu)
   let p16:=fun hu=>k190 hu p15
   let p17:=nn (fun hu=>k10 hu p8 p16)
   let p18:=fun hu=>k131 p17 hu
   let p19:=fun hu=>k307 hu
   let p20:=nn (fun hu=>k20 p18 hu p19)
   let p21:=fun hu=>k101 p20 hu
   let p22:=fun hu=>k145 p17 hu
   let p23:=nn (fun hu=>k356 p13 hu a0 p0 a1)
   let p24:=fun hu=>k250 p23 hu
   let p25:=nn (fun hu=>k46 p22 p24 hu)
   let p26:=fun hu=>k142 hu p25
   k21 p4 p21 p26
  have k365:c 13 = 0 → c 5 = 0 → c 40 ≠ 0 → c 26 ≠ 1 → c 13 ≠ 2 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k194 a1 hu
   let p1:=fun hu=>k102 a0 hu
   let p2:=nn (fun hu=>k62 p1 hu a5)
   let p3:=fun hu=>k109 hu p2
   let p4:=nn (fun hu=>k27 p0 p3 hu)
   let p5:=fun hu=>k269 p4 hu
   let p6:=nn (fun hu=>k58 a2 hu p5)
   let p7:=fun hu=>k149 p6 hu
   let p8:=fun hu=>k348 hu p7 a2
   let p9:=fun hu=>k84 a1 hu
   let p10:=nn (fun hu=>k59 p9 p7 hu)
   let p11:=fun hu=>k279 hu p10
   let p12:=nn (fun hu=>k2 p8 hu p11)
   let p13:=fun hu=>k228 p12 hu
   let p14:=fun hu=>k299 hu
   let p15:=nn (fun hu=>k5 hu p13 p14)
   let p16:=fun hu=>k241 a1 hu
   let p17:=fun hu=>k183 p12 hu
   let p18:=nn (fun hu=>k57 p16 p17 hu)
   let p19:=fun hu=>k127 hu p18
   let p20:=fun hu=>k161 a1 hu
   let p21:=fun hu=>k261 a0 hu
   let p22:=fun hu=>k224 a1 hu
   let p23:=fun hu=>k79 hu p2
   let p24:=nn (fun hu=>k25 p22 p23 hu)
   let p25:=fun hu=>k169 p24 hu
   let p26:=nn (fun hu=>k40 p21 hu p25)
   let p27:=fun hu=>k89 hu p26
   let p28:=fun hu=>k235 a0 hu
   let p29:=nn (fun hu=>k34 p28 a3 hu)
   let p30:=fun hu=>k139 hu p29
   let p31:=nn (fun hu=>k13 hu p27 p30)
   let p32:=fun hu=>k221 p31 hu
   let p33:=fun hu=>k217 a1 hu
   let p34:=fun hu=>k171 hu p26
   let p35:=nn (fun hu=>k26 p33 p34 hu)
   let p36:=fun hu=>k96 p35 hu
   let p37:=nn (fun hu=>k37 p32 hu p36)
   let p38:=fun hu=>k76 hu p37
   let p39:=nn (fun hu=>k32 p20 p38 hu)
   let p40:=fun hu=>k93 hu p39
   let p41:=fun hu=>k248 p29 hu
   let p42:=nn (fun hu=>k346 a1 a2 p3 p23 p21 hu p27)
   let p43:=fun hu=>k205 hu p42
   k349 p15 p19 p40 p41 p34 p43 p38 p21 a4
  have k366:c 0 = 1 → c 30 ≠ 0 → c 41 ≠ 0 → c 8 ≠ 1 → c 40 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k278 a0 hu
   let p1:=nn (fun hu=>k59 a2 p0 hu)
   let p2:=fun hu=>k150 hu p1
   let p3:=nn (fun hu=>k58 a4 hu p2)
   let p4:=fun hu=>k284 hu p3
   let p5:=fun hu=>k74 a0 hu
   let p6:=fun hu=>k295 hu
   let p7:=nn (fun hu=>k12 hu p5 p6)
   let p8:=fun hu=>k159 hu p7
   let p9:=nn (fun hu=>k10 p8 a3 hu)
   let p10:=fun hu=>k190 p9 hu
   k41 a1 p4 p10
  have k367:c 11 ≠ 2 → c 0 ≠ 1 → c 36 ≠ 2 → c 29 ≠ 1 → c 5 = 0 → c 26 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k217 a4 hu
   let p1:=fun hu=>k201 hu a4
   let p2:=fun hu=>k241 a4 hu
   let p3:=fun hu=>k362 hu a0 a2 a3 a4 a6
   let p4:=fun hu=>k299 hu
   let p5:=nn (fun hu=>k5 hu p3 p4)
   let p6:=fun hu=>k227 hu p5
   let p7:=nn (fun hu=>k2 p6 a1 hu)
   let p8:=fun hu=>k184 p7 hu
   let p9:=nn (fun hu=>k57 p2 hu p8)
   let p10:=fun hu=>k126 hu p9
   let p11:=fun hu=>k271 a4 hu
   let p12:=fun hu=>k161 a4 hu
   let p13:=nn (fun hu=>k328 a0 a3 hu p10 p11 p0 p1 p12 a2 a6)
   let p14:=fun hu=>k65 p13 hu
   let p15:=fun hu=>k157 p5 hu
   let p16:=nn (fun hu=>k23 p15 p10 hu)
   let p17:=fun hu=>k107 p16 hu
   let p18:=nn (fun hu=>k48 hu p14 p17)
   let p19:=fun hu=>k185 hu p18
   let p20:=fun hu=>k116 hu p16
   let p21:=nn (fun hu=>k18 p11 hu p20)
   let p22:=fun hu=>k281 hu p21
   let p23:=nn (fun hu=>k6 p19 p22 hu)
   let p24:=fun hu=>k260 hu p23
   let p25:=nn (fun hu=>k3 p1 hu p24)
   let p26:=fun hu=>k205 p25 hu
   let p27:=nn (fun hu=>k51 hu p26 a2)
   let p28:=fun hu=>k133 hu p27
   let p29:=fun hu=>k83 p23 hu
   let p30:=nn (fun hu=>k28 p28 hu p29)
   let p31:=fun hu=>k71 hu p30
   let p32:=fun hu=>k317 hu p28 a5 a2
   let p33:=nn (fun hu=>k13 hu p31 p32)
   let p34:=fun hu=>k221 p33 hu
   let p35:=fun hu=>k265 p5 hu
   let p36:=fun hu=>k311 hu a0 p14 p35
   let p37:=fun hu=>k244 p30 hu
   let p38:=nn (fun hu=>k50 p36 p37 hu)
   let p39:=fun hu=>k156 hu p38
   let p40:=nn (fun hu=>k37 p34 hu p39)
   let p41:=fun hu=>k95 hu p40
   let p42:=fun hu=>k88 p33 hu
   let p43:=nn (fun hu=>k40 p42 a3 hu)
   let p44:=fun hu=>k172 hu p43
   k26 p0 p41 p44
  have k368:c 5 = 0 → c 8 ≠ 1 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k364 hu a2 a3
   let p1:=fun hu=>k353 hu a2 a3
   let p2:=fun hu=>k343 hu a3
   let p3:=fun hu=>k365 hu a0 p0 p1 a2 p2
   let p4:=nn (fun hu=>k17 p3 hu a2)
   let p5:=fun hu=>k103 p4 hu
   let p6:=nn (fun hu=>k62 hu p5 p2)
   let p7:=fun hu=>k238 hu p6
   let p8:=fun hu=>k84 a0 hu
   let p9:=fun hu=>k366 hu p7 p8 a1 p0
   let p10:=fun hu=>k192 hu p4
   let p11:=fun hu=>k253 a0 hu
   let p12:=fun hu=>k164 a0 hu
   let p13:=fun hu=>k97 a0 hu
   let p14:=fun hu=>k360 hu p10 p11 p12 p13 a1 p1 a2
   let p15:=fun hu=>k262 p4 hu
   let p16:=nn (fun hu=>k367 hu p9 p14 p15 a0 p1 a2)
   let p17:=fun hu=>k198 a0 hu
   k361 p16 p14 p17 p9 a3
  have k369:c 40 = 1 → c 30 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k144 hu a0
   let p1:=fun hu=>k295 hu
   let p2:=nn (fun hu=>k12 hu p0 p1)
   let p3:=fun hu=>k159 hu p2
   let p4:=fun hu=>k284 hu a0
   let p5:=nn (fun hu=>k41 a1 p4 hu)
   let p6:=fun hu=>k190 hu p5
   k10 p3 a2 p6
  have k370:c 30 ≠ 0 → c 22 ≠ 1 → c 8 ≠ 1 → c 40 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k369 hu a0 a2
   let p1:=nn (fun hu=>k58 a3 p0 hu)
   let p2:=fun hu=>k269 hu p1
   let p3:=nn (fun hu=>k27 hu a1 p2)
   let p4:=fun hu=>k108 p3 hu
   let p5:=fun hu=>k285 hu p1
   let p6:=nn (fun hu=>k41 a0 hu p5)
   let p7:=fun hu=>k239 p6 hu
   k62 p4 p7 a4
  have k371:c 34 ≠ 1 → c 34 ≠ 2 → c 11 ≠ 2 → c 36 ≠ 2 → c 29 ≠ 0 → c 21 ≠ 1 → c 1 ≠ 1 → c 24 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k48 hu a0 a1)
   let p1:=fun hu=>k64 hu p0
   k314 a2 a0 a4 p1 a5 a6 a7 a3 a8
  have k372:c 8 ≠ 1 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k368 hu a0 a1 a2
   let p1:=nn (fun hu=>k8 p0 hu a2)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k364 hu a1 a2
   let p4:=fun hu=>k343 hu a2
   let p5:=nn (fun hu=>k370 hu p2 a0 p3 p4)
   let p6:=fun hu=>k238 p5 hu
   let p7:=nn (fun hu=>k62 p6 hu p4)
   let p8:=fun hu=>k103 hu p7
   let p9:=nn (fun hu=>k17 hu p8 a1)
   let p10:=fun hu=>k261 p9 hu
   let p11:=fun hu=>k85 p1 hu
   let p12:=fun hu=>k348 hu p11 p3
   let p13:=fun hu=>k235 p9 hu
   let p14:=fun hu=>k353 hu a1 a2
   let p15:=nn (fun hu=>k34 p13 p14 hu)
   let p16:=fun hu=>k248 p15 hu
   let p17:=fun hu=>k199 p1 hu
   let p18:=fun hu=>k347 hu p16 p17 p3 a2
   let p19:=fun hu=>k242 p1 hu
   let p20:=fun hu=>k218 p1 hu
   let p21:=fun hu=>k202 hu p1
   let p22:=fun hu=>k162 p1 hu
   let p23:=nn (fun hu=>k350 hu p12 p18 p16 p19 p20 p21 p22 p10 a1)
   let p24:=fun hu=>k116 hu p23
   let p25:=fun hu=>k107 p23 hu
   let p26:=nn (fun hu=>k371 hu p25 p18 p16 p10 p20 p21 p22 a1)
   let p27:=fun hu=>k186 hu p26
   let p28:=fun hu=>k335 hu p24 p27 p18 p16 a1 a2
   let p29:=fun hu=>k225 p1 hu
   let p30:=nn (fun hu=>k25 p28 p29 hu)
   let p31:=fun hu=>k169 p30 hu
   let p32:=nn (fun hu=>k40 p10 hu p31)
   let p33:=fun hu=>k89 hu p32
   let p34:=fun hu=>k139 hu p15
   let p35:=nn (fun hu=>k13 hu p33 p34)
   let p36:=fun hu=>k70 p35 hu
   let p37:=fun hu=>k272 p1 hu
   let p38:=nn (fun hu=>k18 hu p37 p24)
   let p39:=fun hu=>k280 hu p38
   let p40:=nn (fun hu=>k6 p39 p27 hu)
   let p41:=fun hu=>k260 hu p40
   let p42:=nn (fun hu=>k3 hu p21 p41)
   let p43:=fun hu=>k204 p42 hu
   let p44:=nn (fun hu=>k51 p43 hu p16)
   let p45:=fun hu=>k134 hu p44
   let p46:=fun hu=>k83 p40 hu
   k28 p36 p45 p46
  have k373:c 13 = 0 → c 36 ≠ 2 → c 11 ≠ 2 → c 5 = 1 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k261 a0 hu
   let p1:=fun hu=>k85 a3 hu
   let p2:=fun hu=>k353 hu a4 a5
   let p3:=fun hu=>k343 hu a5
   let p4:=fun hu=>k359 a3 hu p2 a4 p3
   let p5:=fun hu=>k348 hu p1 p4
   let p6:=fun hu=>k242 a3 hu
   let p7:=fun hu=>k218 a3 hu
   let p8:=fun hu=>k202 hu a3
   let p9:=fun hu=>k162 a3 hu
   let p10:=nn (fun hu=>k350 hu p5 a2 a1 p6 p7 p8 p9 p0 a4)
   let p11:=fun hu=>k116 hu p10
   let p12:=fun hu=>k107 p10 hu
   let p13:=nn (fun hu=>k371 hu p12 a2 a1 p0 p7 p8 p9 a4)
   let p14:=fun hu=>k186 hu p13
   let p15:=fun hu=>k335 hu p11 p14 a2 a1 a4 a5
   let p16:=fun hu=>k225 a3 hu
   let p17:=nn (fun hu=>k25 p15 p16 hu)
   let p18:=fun hu=>k169 p17 hu
   let p19:=nn (fun hu=>k40 p0 hu p18)
   let p20:=fun hu=>k89 hu p19
   let p21:=fun hu=>k235 a0 hu
   let p22:=nn (fun hu=>k34 p21 p2 hu)
   let p23:=fun hu=>k139 hu p22
   let p24:=nn (fun hu=>k13 hu p20 p23)
   let p25:=fun hu=>k70 p24 hu
   let p26:=fun hu=>k272 a3 hu
   let p27:=nn (fun hu=>k18 hu p26 p11)
   let p28:=fun hu=>k280 hu p27
   let p29:=nn (fun hu=>k6 p28 p14 hu)
   let p30:=fun hu=>k260 hu p29
   let p31:=nn (fun hu=>k3 hu p8 p30)
   let p32:=fun hu=>k204 p31 hu
   let p33:=nn (fun hu=>k51 p32 hu a1)
   let p34:=fun hu=>k134 hu p33
   let p35:=fun hu=>k83 p29 hu
   k28 p25 p34 p35
  have k374:c 13 = 1 → c 12 ≠ 0 → c 30 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k103 a0 hu
   let p1:=nn (fun hu=>k62 hu p0 a3)
   let p2:=fun hu=>k238 hu p1
   let p3:=fun hu=>k192 hu a0
   let p4:=nn (fun hu=>k15 a1 p3 hu)
   let p5:=fun hu=>k113 p4 hu
   k41 p2 a2 p5
  have k375:c 5 = 1 → c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k372 hu a1 a2)
   let p1:=fun hu=>k146 p0 hu
   let p2:=fun hu=>k165 a0 hu
   let p3:=fun hu=>k11 hu p0
   let p4:=fun hu=>k308 hu p2 p3
   let p5:=nn (fun hu=>k46 hu p1 p4)
   let p6:=fun hu=>k173 hu p5
   let p7:=fun hu=>k189 p0 hu
   let p8:=fun hu=>k343 hu a2
   let p9:=fun hu=>k374 hu p6 p7 p8
   let p10:=nn (fun hu=>k17 hu p9 a1)
   let p11:=fun hu=>k235 p10 hu
   let p12:=fun hu=>k353 hu a1 a2
   let p13:=nn (fun hu=>k34 p11 p12 hu)
   let p14:=fun hu=>k248 p13 hu
   let p15:=fun hu=>k199 a0 hu
   let p16:=fun hu=>k359 a0 hu p12 a1 p8
   let p17:=fun hu=>k347 hu p14 p15 p16 a2
   k373 p10 p14 p17 a0 a1 a2
  have k376:c 13 ≠ 2 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k375 hu a0 a1
   let p1:=nn (fun hu=>k8 hu p0 a1)
   let p2:=fun hu=>k161 p1 hu
   let p3:=fun hu=>k271 p1 hu
   let p4:=nn (fun hu=>k372 hu a0 a1)
   let p5:=fun hu=>k160 p4 hu
   let p6:=fun hu=>k295 hu
   let p7:=nn (fun hu=>k12 hu p5 p6)
   let p8:=fun hu=>k73 hu p7
   let p9:=fun hu=>k84 p1 hu
   let p10:=fun hu=>k364 hu a0 a1
   let p11:=fun hu=>k353 hu a0 a1
   let p12:=fun hu=>k343 hu a1
   let p13:=fun hu=>k365 hu p1 p10 p11 a0 p12
   let p14:=nn (fun hu=>k17 p13 hu a0)
   let p15:=fun hu=>k189 p4 hu
   let p16:=nn (fun hu=>k374 p14 hu p15 p12)
   let p17:=fun hu=>k111 p16 hu
   let p18:=nn (fun hu=>k41 p17 p15 hu)
   let p19:=fun hu=>k285 p18 hu
   let p20:=nn (fun hu=>k58 p10 hu p19)
   let p21:=fun hu=>k149 p20 hu
   let p22:=nn (fun hu=>k59 p9 p21 hu)
   let p23:=fun hu=>k279 hu p22
   let p24:=nn (fun hu=>k2 p8 hu p23)
   let p25:=fun hu=>k228 p24 hu
   let p26:=fun hu=>k299 hu
   let p27:=nn (fun hu=>k5 hu p25 p26)
   let p28:=fun hu=>k157 p27 hu
   let p29:=fun hu=>k241 p1 hu
   let p30:=fun hu=>k183 p24 hu
   let p31:=nn (fun hu=>k57 p29 p30 hu)
   let p32:=fun hu=>k127 hu p31
   let p33:=nn (fun hu=>k23 p28 hu p32)
   let p34:=fun hu=>k115 hu p33
   let p35:=nn (fun hu=>k18 p3 p34 hu)
   let p36:=fun hu=>k282 hu p35
   let p37:=fun hu=>k201 hu p1
   let p38:=fun hu=>k253 p1 hu
   let p39:=fun hu=>k176 hu p16
   let p40:=fun hu=>k97 p1 hu
   let p41:=fun hu=>k173 p16 hu
   let p42:=fun hu=>k146 p4 hu
   let p43:=nn (fun hu=>k46 p41 p42 hu)
   let p44:=fun hu=>k251 hu p43
   let p45:=nn (fun hu=>k24 p40 hu p44)
   let p46:=fun hu=>k129 hu p45
   let p47:=nn (fun hu=>k4 p39 p46 hu)
   let p48:=fun hu=>k69 p47 hu
   let p49:=nn (fun hu=>k60 p38 hu p48)
   let p50:=fun hu=>k230 hu p49
   let p51:=fun hu=>k344 hu p36 p37 p50
   let p52:=fun hu=>k215 p47 hu
   let p53:=nn (fun hu=>k34 hu p11 p52)
   let p54:=fun hu=>k246 p53 hu
   let p55:=nn (fun hu=>k51 p54 p50 hu)
   let p56:=fun hu=>k135 hu p55
   let p57:=nn (fun hu=>k28 p51 hu p56)
   let p58:=fun hu=>k244 p57 hu
   let p59:=fun hu=>k206 hu p55
   let p60:=nn (fun hu=>k3 p37 hu p59)
   let p61:=fun hu=>k259 p60 hu
   let p62:=nn (fun hu=>k6 hu p61 p36)
   let p63:=fun hu=>k185 p62 hu
   let p64:=fun hu=>k106 p33 hu
   let p65:=nn (fun hu=>k48 p63 p64 hu)
   let p66:=fun hu=>k122 p65 hu
   let p67:=nn (fun hu=>k50 hu p58 p66)
   let p68:=fun hu=>k154 hu p67
   let p69:=fun hu=>k137 hu p53
   let p70:=fun hu=>k71 hu p57
   let p71:=nn (fun hu=>k13 p69 p70 hu)
   let p72:=fun hu=>k223 p71 hu
   let p73:=nn (fun hu=>k37 p68 hu p72)
   let p74:=fun hu=>k76 hu p73
   let p75:=fun hu=>k265 p27 hu
   let p76:=nn (fun hu=>k311 p67 hu p64 p75)
   let p77:=fun hu=>k93 p76 hu
   k32 p2 p74 p77
  have k377:c 23 = 1 → c 27 ≠ 1 → c 35 ≠ 2 → c 21 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k71 hu a0
   let p1:=fun hu=>k244 a0 hu
   let p2:=nn (fun hu=>k50 hu p1 a2)
   let p3:=fun hu=>k154 hu p2
   let p4:=nn (fun hu=>k37 p3 a1 hu)
   let p5:=fun hu=>k223 hu p4
   let p6:=nn (fun hu=>k13 hu p0 p5)
   let p7:=fun hu=>k88 p6 hu
   let p8:=fun hu=>k96 hu p4
   let p9:=nn (fun hu=>k26 a3 hu p8)
   let p10:=fun hu=>k171 p9 hu
   k40 p7 p10 a4
  have k378:c 10 = 0 → c 27 ≠ 1 → c 21 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k88 a0 hu
   let p1:=nn (fun hu=>k40 p0 hu a3)
   let p2:=fun hu=>k171 hu p1
   let p3:=fun hu=>k221 a0 hu
   let p4:=nn (fun hu=>k37 p3 a1 hu)
   let p5:=fun hu=>k96 hu p4
   k26 a2 p2 p5
  have k379:c 36 ≠ 2 → c 36 ≠ 0 → c 11 = 2 → c 5 = 0 → c 12 = 0 → c 32 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k198 a3 hu
   let p1:=nn (fun hu=>k361 a2 a0 p0 hu a6)
   let p2:=fun hu=>k111 a4 hu
   let p3:=fun hu=>k84 a3 hu
   let p4:=fun hu=>k74 p1 hu
   let p5:=fun hu=>k295 hu
   let p6:=nn (fun hu=>k12 hu p4 p5)
   let p7:=fun hu=>k143 p6 hu
   let p8:=nn (fun hu=>k366 p1 p2 p3 hu p7)
   let p9:=fun hu=>k146 p8 hu
   let p10:=fun hu=>k97 a3 hu
   let p11:=fun hu=>k176 hu a4
   let p12:=fun hu=>k253 a3 hu
   let p13:=nn (fun hu=>k51 a1 hu a0)
   let p14:=fun hu=>k230 p13 hu
   let p15:=nn (fun hu=>k60 p12 p14 hu)
   let p16:=fun hu=>k69 hu p15
   let p17:=nn (fun hu=>k4 p11 hu p16)
   let p18:=fun hu=>k129 p17 hu
   let p19:=nn (fun hu=>k24 p10 p18 hu)
   let p20:=fun hu=>k251 p19 hu
   k46 a5 p9 p20
  have k380:c 36 = 2 → c 23 ≠ 1 → c 0 ≠ 0 → c 18 ≠ 0 → c 5 = 0 → c 40 ≠ 2 → c 8 ≠ 2 → c 2 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k164 a4 hu
   let p1:=fun hu=>k97 a4 hu
   let p2:=fun hu=>k253 a4 hu
   let p3:=fun hu=>k231 a0 hu
   let p4:=nn (fun hu=>k60 p2 hu p3)
   let p5:=fun hu=>k68 hu p4
   let p6:=nn (fun hu=>k4 a7 p5 hu)
   let p7:=fun hu=>k130 p6 hu
   let p8:=nn (fun hu=>k24 p1 hu p7)
   let p9:=fun hu=>k250 p8 hu
   let p10:=nn (fun hu=>k46 a8 p9 hu)
   let p11:=fun hu=>k142 hu p10
   let p12:=nn (fun hu=>k21 p0 hu p11)
   let p13:=fun hu=>k101 hu p12
   let p14:=fun hu=>k307 hu
   let p15:=nn (fun hu=>k20 hu p13 p14)
   let p16:=fun hu=>k131 hu p15
   let p17:=nn (fun hu=>k10 p16 hu a6)
   let p18:=fun hu=>k160 p17 hu
   let p19:=fun hu=>k295 hu
   let p20:=nn (fun hu=>k12 hu p18 p19)
   let p21:=fun hu=>k84 a4 hu
   let p22:=fun hu=>k241 a4 hu
   let p23:=fun hu=>k271 a4 hu
   let p24:=fun hu=>k135 hu a0
   let p25:=nn (fun hu=>k28 hu a1 p24)
   let p26:=fun hu=>k201 hu a4
   let p27:=fun hu=>k54 hu a0
   let p28:=nn (fun hu=>k344 p25 hu p26 p27)
   let p29:=fun hu=>k282 p28 hu
   let p30:=nn (fun hu=>k18 p23 hu p29)
   let p31:=fun hu=>k115 p30 hu
   let p32:=nn (fun hu=>k23 a3 p31 hu)
   let p33:=fun hu=>k127 p32 hu
   let p34:=nn (fun hu=>k57 p22 hu p33)
   let p35:=fun hu=>k183 hu p34
   let p36:=nn (fun hu=>k2 a2 p35 hu)
   let p37:=fun hu=>k279 p36 hu
   let p38:=nn (fun hu=>k59 p21 hu p37)
   let p39:=fun hu=>k149 hu p38
   let p40:=nn (fun hu=>k58 hu p39 a5)
   k143 p20 p40
  have k381:c 11 = 2 → c 5 = 0 → c 40 ≠ 2 → c 8 ≠ 2 → c 12 = 0 → c 32 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k161 a1 hu
   let p1:=fun hu=>k93 a0 hu
   let p2:=nn (fun hu=>k32 p0 hu p1)
   let p3:=fun hu=>k76 p2 hu
   let p4:=fun hu=>k217 a1 hu
   let p5:=nn (fun hu=>k376 hu a6)
   let p6:=fun hu=>k263 p5 hu
   let p7:=fun hu=>k378 hu p3 p4 p6
   let p8:=fun hu=>k211 a0 hu
   let p9:=fun hu=>k377 hu p3 p8 p4 p6
   let p10:=fun hu=>k198 a1 hu
   let p11:=fun hu=>k119 a0 hu
   let p12:=nn (fun hu=>k55 p10 hu p11)
   let p13:=fun hu=>k181 hu p12
   let p14:=fun hu=>k298 hu
   let p15:=nn (fun hu=>k33 hu p13 p14)
   let p16:=fun hu=>k232 hu p15
   let p17:=fun hu=>k153 a0 hu
   let p18:=nn (fun hu=>k19 p16 hu p17)
   let p19:=fun hu=>k266 hu p18
   let p20:=fun hu=>k299 hu
   let p21:=nn (fun hu=>k5 hu p19 p20)
   let p22:=fun hu=>k227 hu p21
   let p23:=fun hu=>k157 p21 hu
   let p24:=fun hu=>k176 hu a4
   let p25:=fun hu=>k380 hu p9 p22 p23 a1 a2 a3 p24 a5
   let p26:=nn (fun hu=>k379 p25 hu a0 a1 a4 a5 a6)
   let p27:=fun hu=>k246 hu p26
   let p28:=fun hu=>k237 p5 hu
   let p29:=nn (fun hu=>k34 p27 hu p28)
   let p30:=fun hu=>k138 hu p29
   let p31:=fun hu=>k133 hu p26
   let p32:=nn (fun hu=>k28 p31 p9 hu)
   let p33:=fun hu=>k72 hu p32
   k13 p7 p30 p33
  have k382:c 36 = 0 → c 10 ≠ 2 → c 5 = 0 → c 40 ≠ 2 → c 8 ≠ 2 → c 2 ≠ 0 → c 32 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k164 a2 hu
   let p1:=fun hu=>k97 a2 hu
   let p2:=fun hu=>k246 hu a0
   let p3:=fun hu=>k237 a7 hu
   let p4:=nn (fun hu=>k34 p2 hu p3)
   let p5:=fun hu=>k214 hu p4
   let p6:=nn (fun hu=>k4 a5 p5 hu)
   let p7:=fun hu=>k130 p6 hu
   let p8:=nn (fun hu=>k24 p1 hu p7)
   let p9:=fun hu=>k250 p8 hu
   let p10:=nn (fun hu=>k46 a6 p9 hu)
   let p11:=fun hu=>k142 hu p10
   let p12:=nn (fun hu=>k21 p0 hu p11)
   let p13:=fun hu=>k101 hu p12
   let p14:=fun hu=>k307 hu
   let p15:=nn (fun hu=>k20 hu p13 p14)
   let p16:=fun hu=>k131 hu p15
   let p17:=nn (fun hu=>k10 p16 hu a4)
   let p18:=fun hu=>k160 p17 hu
   let p19:=fun hu=>k295 hu
   let p20:=nn (fun hu=>k12 hu p18 p19)
   let p21:=fun hu=>k143 p20 hu
   let p22:=fun hu=>k138 hu p4
   let p23:=nn (fun hu=>k13 hu p22 a1)
   let p24:=fun hu=>k88 p23 hu
   let p25:=fun hu=>k263 a7 hu
   let p26:=nn (fun hu=>k40 p24 hu p25)
   let p27:=fun hu=>k168 hu p26
   let p28:=fun hu=>k52 a0 hu
   let p29:=nn (fun hu=>k346 a2 p21 hu p27 p24 p28 p22)
   let p30:=nn (fun hu=>k58 p21 hu a3)
   k268 p29 p30
  have k383:c 18 = 2 → c 10 ≠ 0 → c 26 ≠ 1 → c 36 ≠ 2 → c 4 ≠ 2 → c 11 ≠ 2 → c 14 ≠ 0 → c 1 ≠ 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k116 hu a0
   let p1:=nn (fun hu=>k18 a6 hu p0)
   let p2:=fun hu=>k281 hu p1
   let p3:=nn (fun hu=>k6 hu p2 a4)
   let p4:=fun hu=>k81 p3 hu
   let p5:=fun hu=>k185 p3 hu
   let p6:=fun hu=>k107 a0 hu
   let p7:=nn (fun hu=>k48 p5 hu p6)
   let p8:=fun hu=>k121 p7 hu
   let p9:=nn (fun hu=>k318 p4 p8 a2 a1 hu a3)
   let p10:=fun hu=>k65 hu p7
   k325 p9 p5 a5 p10 a8
  have k384:c 18 = 0 → c 27 ≠ 1 → c 10 ≠ 0 → c 26 ≠ 1 → c 36 ≠ 2 → c 11 ≠ 2 → c 1 ≠ 0 → c 24 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k105 a0 hu
   let p1:=fun hu=>k157 hu a0
   let p2:=fun hu=>k299 hu
   let p3:=nn (fun hu=>k5 p1 hu p2)
   let p4:=fun hu=>k266 p3 hu
   let p5:=fun hu=>k325 hu p0 a5 p4 a7
   let p6:=fun hu=>k319 hu a3 a2 p5 a6 a4
   let p7:=nn (fun hu=>k37 hu a1 p5)
   let p8:=fun hu=>k154 p7 hu
   let p9:=fun hu=>k326 hu p8 a5 p4
   k48 p0 p6 p9
  have k385:c 23 = 2 → c 11 ≠ 2 → c 5 = 0 → c 40 ≠ 2 → c 8 ≠ 2 → c 2 ≠ 0 → c 32 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k253 a2 hu
   let p1:=fun hu=>k72 hu a0
   let p2:=fun hu=>k382 hu p1 a2 a3 a4 a5 a6 a7
   let p3:=fun hu=>k135 a0 hu
   let p4:=nn (fun hu=>k51 p2 hu p3)
   let p5:=fun hu=>k230 p4 hu
   let p6:=nn (fun hu=>k60 p0 p5 hu)
   let p7:=fun hu=>k69 hu p6
   let p8:=nn (fun hu=>k4 a5 hu p7)
   let p9:=fun hu=>k177 p8 hu
   let p10:=fun hu=>k193 hu a7
   let p11:=nn (fun hu=>k15 hu p9 p10)
   let p12:=fun hu=>k111 p11 hu
   let p13:=fun hu=>k97 a2 hu
   let p14:=fun hu=>k129 p8 hu
   let p15:=nn (fun hu=>k24 p13 p14 hu)
   let p16:=fun hu=>k251 p15 hu
   let p17:=nn (fun hu=>k46 a6 hu p16)
   let p18:=fun hu=>k146 hu p17
   let p19:=fun hu=>k369 hu p12 p18
   let p20:=nn (fun hu=>k58 hu p19 a3)
   let p21:=fun hu=>k143 hu p20
   let p22:=fun hu=>k247 hu p4
   let p23:=fun hu=>k237 a7 hu
   let p24:=nn (fun hu=>k34 hu p22 p23)
   let p25:=fun hu=>k137 hu p24
   let p26:=nn (fun hu=>k13 p25 hu p1)
   let p27:=fun hu=>k222 p26 hu
   let p28:=fun hu=>k201 hu a2
   let p29:=fun hu=>k161 a2 hu
   let p30:=fun hu=>k384 hu p27 p25 p22 p3 a1 p28 p29
   let p31:=fun hu=>k83 hu a0
   let p32:=fun hu=>k271 a2 hu
   let p33:=fun hu=>k383 hu p25 p22 p3 p31 a1 p32 p28 p29
   let p34:=nn (fun hu=>k23 p30 hu p33)
   let p35:=fun hu=>k158 hu p34
   let p36:=fun hu=>k299 hu
   let p37:=nn (fun hu=>k5 hu p35 p36)
   let p38:=fun hu=>k227 hu p37
   let p39:=fun hu=>k241 a2 hu
   let p40:=fun hu=>k126 p34 hu
   let p41:=nn (fun hu=>k57 p39 p40 hu)
   let p42:=fun hu=>k184 hu p41
   let p43:=nn (fun hu=>k2 p38 hu p42)
   let p44:=fun hu=>k74 p43 hu
   let p45:=fun hu=>k295 hu
   k12 p21 p44 p45
  have k386:c 18 = 1 → c 0 ≠ 1 → c 39 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k158 hu a0
   let p1:=fun hu=>k299 hu
   let p2:=nn (fun hu=>k5 hu p0 p1)
   let p3:=fun hu=>k227 hu p2
   let p4:=fun hu=>k126 a0 hu
   let p5:=nn (fun hu=>k57 a2 p4 hu)
   let p6:=fun hu=>k184 hu p5
   k2 p3 a1 p6
  have k387:c 36 = 1 → c 26 = 0 → c 23 ≠ 2 → c 11 ≠ 2 → c 14 ≠ 0 → c 42 ≠ 0 → c 39 ≠ 0 → c 1 ≠ 0 → c 24 ≠ 0 → c 19 ≠ 0 → c 8 ≠ 2 → c 2 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k230 a0 hu
   let p1:=nn (fun hu=>k60 a5 p0 hu)
   let p2:=fun hu=>k69 hu p1
   let p3:=nn (fun hu=>k4 a11 hu p2)
   let p4:=fun hu=>k129 p3 hu
   let p5:=nn (fun hu=>k24 a9 p4 hu)
   let p6:=fun hu=>k251 p5 hu
   let p7:=nn (fun hu=>k46 a12 hu p6)
   let p8:=fun hu=>k146 hu p7
   let p9:=nn (fun hu=>k10 hu p8 a10)
   let p10:=fun hu=>k159 p9 hu
   let p11:=fun hu=>k295 hu
   let p12:=nn (fun hu=>k12 p10 hu p11)
   let p13:=fun hu=>k74 hu p12
   let p14:=fun hu=>k386 hu p13 a6
   let p15:=fun hu=>k137 hu a1
   let p16:=fun hu=>k35 a1 hu
   let p17:=fun hu=>k54 a0 hu
   let p18:=fun hu=>k205 hu a0
   let p19:=nn (fun hu=>k3 a7 p18 hu)
   let p20:=fun hu=>k260 p19 hu
   let p21:=fun hu=>k383 hu p15 p16 p17 p20 a3 a4 a7 a8
   let p22:=nn (fun hu=>k23 hu p14 p21)
   let p23:=fun hu=>k157 hu p22
   let p24:=fun hu=>k299 hu
   let p25:=nn (fun hu=>k5 p23 hu p24)
   let p26:=fun hu=>k134 hu a0
   let p27:=nn (fun hu=>k28 hu p26 a2)
   let p28:=fun hu=>k81 hu p27
   let p29:=nn (fun hu=>k6 p28 hu p20)
   let p30:=fun hu=>k186 p29 hu
   let p31:=nn (fun hu=>k320 p27 p30 a3 hu p14 a4 a7 p17)
   k266 p25 p31
  have k388:c 36 = 2 → c 11 ≠ 2 → c 5 = 0 → c 40 ≠ 2 → c 8 ≠ 2 → c 2 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k201 hu a2
   let p1:=fun hu=>k206 hu a0
   let p2:=nn (fun hu=>k3 p0 hu p1)
   let p3:=fun hu=>k259 p2 hu
   let p4:=fun hu=>k271 a2 hu
   let p5:=fun hu=>k164 a2 hu
   let p6:=fun hu=>k97 a2 hu
   let p7:=fun hu=>k253 a2 hu
   let p8:=fun hu=>k231 a0 hu
   let p9:=nn (fun hu=>k60 p7 hu p8)
   let p10:=fun hu=>k68 hu p9
   let p11:=nn (fun hu=>k4 a5 p10 hu)
   let p12:=fun hu=>k130 p11 hu
   let p13:=nn (fun hu=>k24 p6 hu p12)
   let p14:=fun hu=>k250 p13 hu
   let p15:=nn (fun hu=>k46 a6 p14 hu)
   let p16:=fun hu=>k142 hu p15
   let p17:=nn (fun hu=>k21 p5 hu p16)
   let p18:=fun hu=>k101 hu p17
   let p19:=fun hu=>k307 hu
   let p20:=nn (fun hu=>k20 hu p18 p19)
   let p21:=fun hu=>k131 hu p20
   let p22:=nn (fun hu=>k10 p21 hu a4)
   let p23:=fun hu=>k160 p22 hu
   let p24:=fun hu=>k295 hu
   let p25:=nn (fun hu=>k12 hu p23 p24)
   let p26:=fun hu=>k73 hu p25
   let p27:=fun hu=>k84 a2 hu
   let p28:=fun hu=>k143 p25 hu
   let p29:=nn (fun hu=>k58 p28 hu a3)
   let p30:=fun hu=>k149 p29 hu
   let p31:=nn (fun hu=>k59 p27 p30 hu)
   let p32:=fun hu=>k279 hu p31
   let p33:=nn (fun hu=>k2 p26 hu p32)
   let p34:=fun hu=>k228 p33 hu
   let p35:=fun hu=>k299 hu
   let p36:=nn (fun hu=>k5 hu p34 p35)
   let p37:=fun hu=>k157 p36 hu
   let p38:=fun hu=>k241 a2 hu
   let p39:=fun hu=>k183 p33 hu
   let p40:=nn (fun hu=>k57 p38 p39 hu)
   let p41:=fun hu=>k127 hu p40
   let p42:=nn (fun hu=>k23 p37 hu p41)
   let p43:=fun hu=>k115 hu p42
   let p44:=nn (fun hu=>k18 p4 p43 hu)
   let p45:=fun hu=>k282 hu p44
   let p46:=nn (fun hu=>k6 hu p3 p45)
   let p47:=fun hu=>k106 p42 hu
   let p48:=fun hu=>k265 p36 hu
   let p49:=fun hu=>k311 hu a1 p47 p48
   let p50:=nn (fun hu=>k380 a0 hu p26 p37 a2 a3 a4 a5 a6)
   let p51:=fun hu=>k244 p50 hu
   let p52:=nn (fun hu=>k50 p49 p51 hu)
   let p53:=fun hu=>k122 hu p52
   let p54:=nn (fun hu=>k48 hu p47 p53)
   k185 p46 p54
  have k389:c 18 = 1 → c 23 ≠ 2 → c 11 ≠ 2 → c 14 ≠ 0 → c 42 ≠ 0 → c 39 ≠ 0 → c 1 ≠ 0 → c 19 ≠ 0 → c 41 ≠ 0 → c 12 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k115 hu a0
   let p1:=nn (fun hu=>k18 a3 p0 hu)
   let p2:=fun hu=>k282 hu p1
   let p3:=fun hu=>k176 hu a9
   let p4:=nn (fun hu=>k386 a0 hu a5)
   let p5:=fun hu=>k111 a9 hu
   let p6:=fun hu=>k74 p4 hu
   let p7:=fun hu=>k295 hu
   let p8:=nn (fun hu=>k12 hu p6 p7)
   let p9:=fun hu=>k143 p8 hu
   let p10:=nn (fun hu=>k366 p4 p5 a8 hu p9)
   let p11:=fun hu=>k146 p10 hu
   let p12:=nn (fun hu=>k46 a10 p11 hu)
   let p13:=fun hu=>k251 hu p12
   let p14:=nn (fun hu=>k24 a7 hu p13)
   let p15:=fun hu=>k129 hu p14
   let p16:=nn (fun hu=>k4 p3 p15 hu)
   let p17:=fun hu=>k69 p16 hu
   let p18:=nn (fun hu=>k60 a4 hu p17)
   let p19:=fun hu=>k230 hu p18
   let p20:=fun hu=>k344 hu p2 a6 p19
   let p21:=nn (fun hu=>k28 p20 hu a1)
   let p22:=fun hu=>k82 hu p21
   let p23:=nn (fun hu=>k6 hu p22 p2)
   let p24:=fun hu=>k185 p23 hu
   let p25:=fun hu=>k106 a0 hu
   let p26:=fun hu=>k158 hu a0
   let p27:=fun hu=>k299 hu
   let p28:=nn (fun hu=>k5 hu p26 p27)
   let p29:=fun hu=>k265 p28 hu
   let p30:=fun hu=>k311 hu a2 p25 p29
   let p31:=fun hu=>k244 p21 hu
   let p32:=nn (fun hu=>k50 p30 p31 hu)
   let p33:=fun hu=>k122 hu p32
   k48 p24 p25 p33
  have k390:c 26 = 0 → c 36 ≠ 2 → c 23 ≠ 2 → c 11 ≠ 2 → c 14 ≠ 0 → c 42 ≠ 0 → c 39 ≠ 0 → c 1 ≠ 0 → c 24 ≠ 0 → c 19 ≠ 0 → c 8 ≠ 2 → c 2 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=fun hu=>k387 hu a0 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
   k51 p0 p1 a1
  have k391:c 5 = 0 → c 40 ≠ 2 → c 8 ≠ 2 → c 12 = 0 → c 32 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k164 a0 hu
   let p1:=fun hu=>k97 a0 hu
   let p2:=fun hu=>k176 hu a3
   let p3:=fun hu=>k381 hu a0 a1 a2 a3 a4 a5
   let p4:=fun hu=>k388 hu p3 a0 a1 a2 p2 a4
   let p5:=nn (fun hu=>k376 hu a5)
   let p6:=fun hu=>k385 hu p3 a0 a1 a2 p2 a4 p5
   let p7:=fun hu=>k271 a0 hu
   let p8:=fun hu=>k253 a0 hu
   let p9:=fun hu=>k241 a0 hu
   let p10:=fun hu=>k201 hu a0
   let p11:=fun hu=>k161 a0 hu
   let p12:=fun hu=>k390 hu p4 p6 p3 p7 p8 p9 p10 p11 p1 a2 p2 a4
   let p13:=fun hu=>k237 p5 hu
   let p14:=nn (fun hu=>k34 p12 hu p13)
   let p15:=fun hu=>k214 hu p14
   let p16:=nn (fun hu=>k4 p2 p15 hu)
   let p17:=fun hu=>k130 p16 hu
   let p18:=nn (fun hu=>k24 p1 hu p17)
   let p19:=fun hu=>k250 p18 hu
   let p20:=nn (fun hu=>k46 a4 p19 hu)
   let p21:=fun hu=>k142 hu p20
   let p22:=nn (fun hu=>k21 p0 hu p21)
   let p23:=fun hu=>k101 hu p22
   let p24:=fun hu=>k307 hu
   let p25:=nn (fun hu=>k20 hu p23 p24)
   let p26:=fun hu=>k131 hu p25
   let p27:=nn (fun hu=>k10 p26 hu a2)
   let p28:=fun hu=>k160 p27 hu
   let p29:=fun hu=>k295 hu
   let p30:=nn (fun hu=>k12 hu p28 p29)
   let p31:=fun hu=>k73 hu p30
   let p32:=fun hu=>k84 a0 hu
   let p33:=fun hu=>k143 p30 hu
   let p34:=nn (fun hu=>k58 p33 hu a1)
   let p35:=fun hu=>k149 p34 hu
   let p36:=nn (fun hu=>k59 p32 p35 hu)
   let p37:=fun hu=>k279 hu p36
   let p38:=nn (fun hu=>k2 p31 hu p37)
   let p39:=fun hu=>k228 p38 hu
   let p40:=fun hu=>k299 hu
   let p41:=nn (fun hu=>k5 hu p39 p40)
   let p42:=fun hu=>k157 p41 hu
   let p43:=fun hu=>k389 hu p6 p3 p7 p8 p9 p10 p1 p32 a3 a4
   let p44:=fun hu=>k183 p38 hu
   let p45:=nn (fun hu=>k57 p9 p44 hu)
   let p46:=fun hu=>k127 hu p45
   k23 p42 p43 p46
  have k392:c 23 = 0 → c 15 ≠ 1 → c 18 ≠ 1 → c 14 ≠ 0 → c 4 ≠ 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k81 hu a0
   let p1:=nn (fun hu=>k6 p0 hu a4)
   let p2:=nn (fun hu=>k320 a0 hu a7 a1 a2 a3 a6 a5)
   k186 p1 p2
  have k393:c 26 = 0 → c 18 = 0 → c 23 = 2 → c 36 ≠ 2 → c 1 ≠ 0 → c 11 ≠ 2 → c 21 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k137 hu a0
   let p1:=fun hu=>k72 hu a2
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=fun hu=>k89 p2 hu
   let p4:=nn (fun hu=>k40 hu p3 a7)
   let p5:=fun hu=>k222 p2 hu
   let p6:=fun hu=>k35 a0 hu
   let p7:=nn (fun hu=>k384 a1 p5 p0 p6 a3 a5 a4 hu)
   let p8:=fun hu=>k75 p7 hu
   let p9:=fun hu=>k245 a2 hu
   k355 p4 a3 p8 p9 a6 p6
  have k394:c 26 = 1 → c 36 ≠ 2 → c 42 ≠ 1 → c 2 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k247 a0 hu
   let p1:=nn (fun hu=>k51 hu p0 a1)
   let p2:=fun hu=>k229 p1 hu
   let p3:=fun hu=>k214 hu a0
   let p4:=nn (fun hu=>k4 a3 p3 hu)
   let p5:=fun hu=>k69 p4 hu
   k60 p2 a2 p5
  have k395:c 9 = 0 → c 22 ≠ 1 → c 17 ≠ 1 → c 30 ≠ 0 → c 32 ≠ 0 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=nn (fun hu=>k370 a3 a1 hu p0 a5)
   let p2:=fun hu=>k159 hu a0
   let p3:=fun hu=>k308 hu a2 p2
   let p4:=nn (fun hu=>k46 a4 hu p3)
   k146 p1 p4
  have k396:c 1 ≠ 0 → c 26 = 0 → c 36 ≠ 2 → c 11 ≠ 2 → c 4 ≠ 2 → c 15 ≠ 1 → c 18 = 0 → c 18 ≠ 1 → c 21 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k114 hu a6
   let p1:=fun hu=>k392 hu a5 a7 p0 a4 a2 a0 a3
   let p2:=fun hu=>k393 a1 a6 hu a2 a0 a3 a8 a9
   let p3:=nn (fun hu=>k28 p1 hu p2)
   let p4:=fun hu=>k246 a1 hu
   let p5:=nn (fun hu=>k51 p4 hu a2)
   k134 p3 p5
  have k397:c 36 ≠ 2 → c 11 ≠ 2 → c 4 ≠ 2 → c 15 ≠ 1 → c 18 = 0 → c 18 ≠ 1 → c 42 ≠ 1 → c 21 ≠ 1 → c 2 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k394 hu a0 a6 a8
   let p1:=fun hu=>k237 a9 hu
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k137 hu p2
   let p4:=fun hu=>k105 a4 hu
   let p5:=fun hu=>k263 a9 hu
   let p6:=nn (fun hu=>k396 hu p2 a0 a1 a2 a3 a4 a5 a7 p5)
   let p7:=fun hu=>k258 p6 hu
   let p8:=nn (fun hu=>k6 p7 hu a2)
   let p9:=fun hu=>k186 p8 hu
   let p10:=nn (fun hu=>k48 p4 p9 hu)
   let p11:=nn (fun hu=>k326 p10 hu a1 a3)
   let p12:=fun hu=>k243 hu p11
   let p13:=fun hu=>k317 hu p12 p0 a0
   let p14:=nn (fun hu=>k13 p3 hu p13)
   let p15:=fun hu=>k154 hu p11
   let p16:=fun hu=>k122 p10 hu
   let p17:=fun hu=>k355 hu a0 p15 p16 a7 p0
   let p18:=nn (fun hu=>k40 p17 hu p5)
   k89 p14 p18
  have k398:c 11 ≠ 2 → c 4 ≠ 2 → c 15 ≠ 1 → c 18 = 0 → c 18 ≠ 1 → c 42 ≠ 1 → c 21 ≠ 1 → c 1 ≠ 1 → c 2 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k105 a3 hu
   let p1:=nn (fun hu=>k397 hu a0 a1 a2 a3 a4 a5 a6 a8 a9)
   let p2:=fun hu=>k206 hu p1
   let p3:=nn (fun hu=>k3 hu a7 p2)
   let p4:=fun hu=>k258 p3 hu
   let p5:=nn (fun hu=>k6 p4 hu a1)
   let p6:=fun hu=>k186 p5 hu
   let p7:=nn (fun hu=>k48 p0 p6 hu)
   let p8:=fun hu=>k82 p5 hu
   let p9:=fun hu=>k135 hu p1
   let p10:=nn (fun hu=>k28 hu p8 p9)
   let p11:=fun hu=>k243 p10 hu
   k326 p7 p11 a0 a2
  have k399:c 23 = 0 → c 27 ≠ 0 → c 35 ≠ 2 → c 21 ≠ 1 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k243 a0 hu
   let p1:=nn (fun hu=>k50 p0 hu a2)
   let p2:=fun hu=>k155 hu p1
   let p3:=nn (fun hu=>k37 a1 p2 hu)
   let p4:=fun hu=>k96 hu p3
   let p5:=nn (fun hu=>k26 hu a3 p4)
   let p6:=fun hu=>k170 p5 hu
   let p7:=fun hu=>k70 hu a0
   let p8:=fun hu=>k223 hu p3
   let p9:=nn (fun hu=>k13 p7 hu p8)
   let p10:=fun hu=>k89 p9 hu
   k40 p6 p10 a4
  have k400:c 23 = 2 → c 27 ≠ 0 → c 35 ≠ 2 → c 42 ≠ 1 → c 21 ≠ 1 → c 2 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k135 a0 hu
   let p1:=fun hu=>k394 hu p0 a3 a5
   let p2:=fun hu=>k237 a6 hu
   let p3:=nn (fun hu=>k34 hu p1 p2)
   let p4:=fun hu=>k137 hu p3
   let p5:=fun hu=>k72 hu a0
   let p6:=nn (fun hu=>k13 p4 hu p5)
   let p7:=fun hu=>k355 hu p0 a1 a2 a4 p1
   let p8:=fun hu=>k263 a6 hu
   let p9:=nn (fun hu=>k40 p7 hu p8)
   k89 p6 p9
  have k401:c 39 ≠ 0 → c 0 ≠ 1 → c 14 ≠ 1 → c 42 ≠ 1 → c 39 ≠ 1 → c 21 ≠ 1 → c 1 ≠ 1 → c 24 ≠ 1 → c 2 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k386 hu a1 a0
   let p1:=nn (fun hu=>k57 a0 a4 hu)
   let p2:=fun hu=>k127 hu p1
   let p3:=nn (fun hu=>k23 hu p0 p2)
   let p4:=fun hu=>k114 hu p3
   let p5:=nn (fun hu=>k18 p4 a2 hu)
   let p6:=fun hu=>k282 hu p5
   let p7:=fun hu=>k157 hu p3
   let p8:=fun hu=>k299 hu
   let p9:=nn (fun hu=>k5 p7 hu p8)
   let p10:=fun hu=>k266 p9 hu
   let p11:=nn (fun hu=>k398 hu p6 p10 p3 p0 a3 a5 a6 a8 a9)
   let p12:=fun hu=>k93 p11 hu
   let p13:=nn (fun hu=>k32 hu a7 p12)
   let p14:=fun hu=>k75 p13 hu
   let p15:=fun hu=>k211 p11 hu
   let p16:=fun hu=>k263 a9 hu
   let p17:=fun hu=>k399 hu p14 p15 a5 p16
   let p18:=fun hu=>k400 hu p14 p15 a3 a5 a8 a9
   let p19:=nn (fun hu=>k28 p17 hu p18)
   let p20:=fun hu=>k82 hu p19
   let p21:=nn (fun hu=>k6 hu p20 p6)
   let p22:=fun hu=>k258 hu p21
   let p23:=nn (fun hu=>k3 p22 a6 hu)
   let p24:=fun hu=>k206 p23 hu
   let p25:=fun hu=>k394 hu p24 a3 a8
   let p26:=fun hu=>k237 a9 hu
   let p27:=nn (fun hu=>k34 hu p25 p26)
   let p28:=fun hu=>k134 p19 hu
   let p29:=nn (fun hu=>k51 hu p28 p24)
   k246 p27 p29
  have k402:c 12 = 0 → c 32 ≠ 0 → c 30 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=nn (fun hu=>k41 p0 a2 hu)
   let p2:=fun hu=>k285 p1 hu
   let p3:=fun hu=>k190 hu p1
   let p4:=fun hu=>k391 hu p2 p3 a0 a1 a3
   let p5:=nn (fun hu=>k8 p4 hu a3)
   let p6:=fun hu=>k195 p5 hu
   let p7:=fun hu=>k165 p5 hu
   let p8:=fun hu=>k343 hu a3
   let p9:=fun hu=>k395 hu p6 p7 p0 a1 p8
   let p10:=fun hu=>k295 hu
   let p11:=nn (fun hu=>k12 p9 hu p10)
   let p12:=fun hu=>k74 hu p11
   let p13:=fun hu=>k272 p5 hu
   let p14:=fun hu=>k254 p5 hu
   let p15:=fun hu=>k242 p5 hu
   let p16:=fun hu=>k218 p5 hu
   let p17:=fun hu=>k202 hu p5
   let p18:=fun hu=>k162 p5 hu
   let p19:=fun hu=>k176 hu a0
   let p20:=nn (fun hu=>k376 hu a3)
   let p21:=nn (fun hu=>k401 hu p12 p13 p14 p15 p16 p17 p18 p19 p20)
   let p22:=fun hu=>k182 hu p21
   let p23:=nn (fun hu=>k2 p22 p12 hu)
   let p24:=fun hu=>k160 hu p11
   let p25:=nn (fun hu=>k370 p0 p6 p24 hu p8)
   let p26:=fun hu=>k148 p25 hu
   let p27:=fun hu=>k85 p5 hu
   let p28:=nn (fun hu=>k59 p26 p27 hu)
   k279 p23 p28
  have k403:c 5 = 1 → c 32 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k165 a0 hu
   let p1:=nn (fun hu=>k308 a1 p0 hu)
   let p2:=fun hu=>k159 p1 hu
   let p3:=fun hu=>k295 hu
   let p4:=nn (fun hu=>k12 p2 hu p3)
   let p5:=fun hu=>k74 hu p4
   let p6:=fun hu=>k272 a0 hu
   let p7:=fun hu=>k254 a0 hu
   let p8:=fun hu=>k242 a0 hu
   let p9:=fun hu=>k218 a0 hu
   let p10:=fun hu=>k202 hu a0
   let p11:=fun hu=>k162 a0 hu
   let p12:=fun hu=>k98 a0 hu
   let p13:=fun hu=>k251 hu a1
   let p14:=nn (fun hu=>k24 hu p12 p13)
   let p15:=fun hu=>k128 hu p14
   let p16:=nn (fun hu=>k376 hu a2)
   let p17:=nn (fun hu=>k401 hu p5 p6 p7 p8 p9 p10 p11 p15 p16)
   let p18:=fun hu=>k182 hu p17
   let p19:=fun hu=>k188 p1 hu
   let p20:=fun hu=>k195 a0 hu
   let p21:=fun hu=>k11 p1 hu
   let p22:=fun hu=>k343 hu a2
   let p23:=nn (fun hu=>k370 p19 p20 p21 hu p22)
   let p24:=fun hu=>k148 p23 hu
   let p25:=fun hu=>k85 a0 hu
   let p26:=nn (fun hu=>k59 p24 p25 hu)
   let p27:=fun hu=>k279 hu p26
   k2 p18 p5 p27
  have k404:c 40 = 2 → c 22 ≠ 0 → c 30 ≠ 1 → c 44 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k285 hu a0
   let p1:=nn (fun hu=>k41 hu a2 p0)
   let p2:=fun hu=>k238 p1 hu
   let p3:=fun hu=>k269 hu a0
   let p4:=nn (fun hu=>k27 a1 hu p3)
   let p5:=fun hu=>k109 p4 hu
   k62 p2 p5 a3
  have k405:c 23 = 1 → c 4 ≠ 2 → c 34 ≠ 1 → c 15 ≠ 0 → c 21 ≠ 0 → c 24 ≠ 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k244 a0 hu
   let p1:=fun hu=>k82 hu a0
   let p2:=nn (fun hu=>k6 hu p1 a1)
   let p3:=fun hu=>k185 p2 hu
   let p4:=nn (fun hu=>k48 p3 a2 hu)
   let p5:=fun hu=>k122 p4 hu
   let p6:=nn (fun hu=>k50 hu p0 p5)
   let p7:=nn (fun hu=>k311 p6 hu a2 a3)
   let p8:=nn (fun hu=>k377 a0 hu p5 a4 a6)
   let p9:=fun hu=>k76 hu p8
   let p10:=nn (fun hu=>k32 a5 p9 hu)
   k93 p7 p10
  have k406:c 2 ≠ 0 → c 23 ≠ 1 → c 4 ≠ 2 → c 18 ≠ 0 → c 40 ≠ 2 → c 0 ≠ 0 → c 5 = 0 → c 8 ≠ 2 → c 2 ≠ 1 → c 32 ≠ 0 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k253 a6 hu
   let p1:=nn (fun hu=>k4 a0 a8 hu)
   let p2:=fun hu=>k69 p1 hu
   let p3:=nn (fun hu=>k60 p0 hu p2)
   let p4:=fun hu=>k230 hu p3
   let p5:=fun hu=>k380 hu a1 a5 a3 a6 a4 a7 a0 a9
   let p6:=nn (fun hu=>k51 hu p4 p5)
   let p7:=fun hu=>k201 hu a6
   let p8:=fun hu=>k344 hu a2 p7 p4
   let p9:=nn (fun hu=>k28 p8 a1 hu)
   let p10:=fun hu=>k72 hu p9
   k382 p6 p10 a6 a4 a7 a0 a9 a10
  have k407:c 32 ≠ 0 → c 30 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k402 hu a0 a1 a2
   let p1:=nn (fun hu=>k376 hu a2)
   let p2:=fun hu=>k193 hu p1
   let p3:=nn (fun hu=>k15 p0 hu p2)
   let p4:=fun hu=>k174 p3 hu
   let p5:=nn (fun hu=>k46 a0 p4 hu)
   let p6:=fun hu=>k403 hu p5 a2
   let p7:=nn (fun hu=>k8 hu p6 a2)
   let p8:=fun hu=>k271 p7 hu
   let p9:=fun hu=>k164 p7 hu
   let p10:=fun hu=>k142 hu p5
   let p11:=nn (fun hu=>k21 p9 hu p10)
   let p12:=fun hu=>k101 hu p11
   let p13:=fun hu=>k307 hu
   let p14:=nn (fun hu=>k20 hu p12 p13)
   let p15:=fun hu=>k131 hu p14
   let p16:=fun hu=>k147 hu p5
   let p17:=nn (fun hu=>k10 p15 hu p16)
   let p18:=fun hu=>k160 p17 hu
   let p19:=fun hu=>k295 hu
   let p20:=nn (fun hu=>k12 hu p18 p19)
   let p21:=fun hu=>k73 hu p20
   let p22:=fun hu=>k84 p7 hu
   let p23:=fun hu=>k143 p20 hu
   let p24:=fun hu=>k194 p7 hu
   let p25:=fun hu=>k343 hu a2
   let p26:=fun hu=>k404 hu p24 a1 p25
   let p27:=nn (fun hu=>k58 p23 hu p26)
   let p28:=fun hu=>k149 p27 hu
   let p29:=nn (fun hu=>k59 p22 p28 hu)
   let p30:=fun hu=>k279 hu p29
   let p31:=nn (fun hu=>k2 p21 hu p30)
   let p32:=fun hu=>k228 p31 hu
   let p33:=fun hu=>k299 hu
   let p34:=nn (fun hu=>k5 hu p32 p33)
   let p35:=fun hu=>k157 p34 hu
   let p36:=fun hu=>k241 p7 hu
   let p37:=fun hu=>k183 p31 hu
   let p38:=nn (fun hu=>k57 p36 p37 hu)
   let p39:=fun hu=>k127 hu p38
   let p40:=nn (fun hu=>k23 p35 hu p39)
   let p41:=fun hu=>k115 hu p40
   let p42:=nn (fun hu=>k18 p8 p41 hu)
   let p43:=fun hu=>k282 hu p42
   let p44:=fun hu=>k106 p40 hu
   let p45:=fun hu=>k265 p34 hu
   let p46:=fun hu=>k217 p7 hu
   let p47:=fun hu=>k161 p7 hu
   let p48:=fun hu=>k263 p1 hu
   let p49:=fun hu=>k405 hu p43 p44 p45 p46 p47 p48
   let p50:=fun hu=>k177 hu p3
   let p51:=nn (fun hu=>k406 hu p49 p43 p35 p26 p21 p7 p16 p50 a0 p1)
   let p52:=fun hu=>k213 p51 hu
   let p53:=fun hu=>k237 p1 hu
   let p54:=nn (fun hu=>k34 p52 hu p53)
   let p55:=fun hu=>k138 hu p54
   let p56:=fun hu=>k201 hu p7
   let p57:=fun hu=>k247 p54 hu
   let p58:=fun hu=>k344 hu p43 p56 p57
   let p59:=nn (fun hu=>k28 p58 p49 hu)
   let p60:=fun hu=>k72 hu p59
   let p61:=nn (fun hu=>k13 hu p55 p60)
   let p62:=nn (fun hu=>k345 p59 p44 p45 hu p47 p55)
   let p63:=fun hu=>k38 hu p62
   k378 p61 p63 p46 p48
  have k408:c 10 ≠ 1 → c 34 ≠ 1 → c 15 ≠ 0 → c 23 = 2 → c 5 = 0 → c 29 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k72 hu a3
   let p1:=nn (fun hu=>k13 hu a0 p0)
   let p2:=fun hu=>k161 a4 hu
   let p3:=nn (fun hu=>k345 a3 a1 a2 hu p2 a0)
   let p4:=fun hu=>k38 hu p3
   let p5:=fun hu=>k217 a4 hu
   k378 p1 p4 p5 a5
  have k409:c 26 = 0 → c 36 ≠ 2 → c 42 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 a0 hu
   let p1:=nn (fun hu=>k51 p0 hu a1)
   let p2:=fun hu=>k230 p1 hu
   let p3:=fun hu=>k213 hu a0
   let p4:=nn (fun hu=>k4 p3 a3 hu)
   let p5:=fun hu=>k69 p4 hu
   k60 a2 p2 p5
  have k410:c 40 = 0 → c 8 ≠ 0 → c 30 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k143 hu a0
   let p1:=fun hu=>k295 hu
   let p2:=nn (fun hu=>k12 p0 hu p1)
   let p3:=fun hu=>k160 hu p2
   let p4:=fun hu=>k283 hu a0
   let p5:=nn (fun hu=>k41 p4 a2 hu)
   let p6:=fun hu=>k190 hu p5
   k10 a1 p3 p6
  have k411:c 23 = 2 → c 34 ≠ 1 → c 15 ≠ 0 → c 5 = 0 → c 2 ≠ 1 → c 13 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k263 a5 hu
   let p1:=nn (fun hu=>k408 hu a1 a2 a0 a3 p0)
   let p2:=fun hu=>k135 a0 hu
   let p3:=fun hu=>k253 a3 hu
   let p4:=fun hu=>k409 hu p2 p3 a4
   let p5:=fun hu=>k237 a5 hu
   let p6:=nn (fun hu=>k34 p4 hu p5)
   k138 p1 p6
  have k412:c 5 = 0 → c 30 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k271 a0 hu
   let p1:=nn (fun hu=>k407 hu a1 a2)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k410 hu p2 a1
   let p4:=fun hu=>k194 a0 hu
   let p5:=fun hu=>k343 hu a2
   let p6:=fun hu=>k404 hu p4 a1 p5
   let p7:=nn (fun hu=>k58 p3 hu p6)
   let p8:=fun hu=>k149 p7 hu
   let p9:=fun hu=>k348 hu p8 p3
   let p10:=fun hu=>k84 a0 hu
   let p11:=nn (fun hu=>k59 p10 p8 hu)
   let p12:=fun hu=>k279 hu p11
   let p13:=nn (fun hu=>k2 p9 hu p12)
   let p14:=fun hu=>k228 p13 hu
   let p15:=fun hu=>k299 hu
   let p16:=nn (fun hu=>k5 hu p14 p15)
   let p17:=fun hu=>k157 p16 hu
   let p18:=fun hu=>k241 a0 hu
   let p19:=fun hu=>k183 p13 hu
   let p20:=nn (fun hu=>k57 p18 p19 hu)
   let p21:=fun hu=>k127 hu p20
   let p22:=nn (fun hu=>k23 p17 hu p21)
   let p23:=fun hu=>k115 hu p22
   let p24:=nn (fun hu=>k18 p0 p23 hu)
   let p25:=fun hu=>k282 hu p24
   let p26:=fun hu=>k106 p22 hu
   let p27:=fun hu=>k265 p16 hu
   let p28:=fun hu=>k217 a0 hu
   let p29:=fun hu=>k161 a0 hu
   let p30:=nn (fun hu=>k376 hu a2)
   let p31:=fun hu=>k263 p30 hu
   let p32:=fun hu=>k405 hu p25 p26 p27 p28 p29 p31
   let p33:=fun hu=>k173 hu p1
   let p34:=fun hu=>k193 hu p30
   let p35:=nn (fun hu=>k15 p33 hu p34)
   let p36:=fun hu=>k177 hu p35
   let p37:=fun hu=>k411 hu p26 p27 a0 p36 p30
   let p38:=nn (fun hu=>k28 hu p32 p37)
   let p39:=fun hu=>k201 hu a0
   let p40:=nn (fun hu=>k344 p38 p25 p39 hu)
   let p41:=fun hu=>k54 p40 hu
   let p42:=fun hu=>k253 a0 hu
   let p43:=fun hu=>k409 hu p41 p42 p36
   let p44:=fun hu=>k247 hu p40
   let p45:=fun hu=>k237 p30 hu
   k34 p43 p44 p45
  have k413:c 3 = 0 → c 18 ≠ 2 → c 34 ≠ 0 → c 35 ≠ 1 → c 11 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k157 a0 hu
   let p1:=nn (fun hu=>k23 p0 hu a1)
   let p2:=fun hu=>k106 p1 hu
   let p3:=nn (fun hu=>k48 a2 p2 hu)
   let p4:=fun hu=>k265 a0 hu
   let p5:=fun hu=>k311 hu a4 p2 p4
   let p6:=nn (fun hu=>k50 p5 a3 hu)
   k122 p3 p6
  have k414:c 23 = 1 → c 4 ≠ 2 → c 11 ≠ 2 → c 0 ≠ 0 → c 14 ≠ 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k82 hu a0
   let p1:=nn (fun hu=>k6 hu p0 a1)
   let p2:=fun hu=>k280 p1 hu
   let p3:=nn (fun hu=>k18 p2 a4 hu)
   let p4:=fun hu=>k116 p3 hu
   let p5:=fun hu=>k185 p1 hu
   let p6:=fun hu=>k244 a0 hu
   let p7:=fun hu=>k413 hu p4 p5 p6 a2
   let p8:=fun hu=>k299 hu
   let p9:=nn (fun hu=>k5 p7 hu p8)
   let p10:=fun hu=>k158 p9 hu
   let p11:=nn (fun hu=>k23 hu p10 p4)
   let p12:=fun hu=>k125 p11 hu
   let p13:=fun hu=>k228 hu p9
   let p14:=nn (fun hu=>k2 a3 p13 hu)
   let p15:=fun hu=>k184 p14 hu
   k57 p12 a5 p15
  have k415:c 18 = 2 → c 34 ≠ 0 → c 4 ≠ 2 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k116 hu a0
   let p1:=nn (fun hu=>k18 hu a3 p0)
   let p2:=fun hu=>k280 hu p1
   let p3:=fun hu=>k107 a0 hu
   let p4:=nn (fun hu=>k48 a1 hu p3)
   let p5:=fun hu=>k186 hu p4
   k6 p2 p5 a2
  have k416:c 30 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k407 hu a0 a1)
   let p1:=fun hu=>k173 hu p0
   let p2:=nn (fun hu=>k376 hu a1)
   let p3:=fun hu=>k193 hu p2
   let p4:=nn (fun hu=>k15 p1 hu p3)
   let p5:=fun hu=>k177 hu p4
   let p6:=fun hu=>k249 hu p0
   let p7:=fun hu=>k412 hu a0 a1
   let p8:=nn (fun hu=>k8 p7 hu a1)
   let p9:=fun hu=>k98 p8 hu
   let p10:=nn (fun hu=>k24 p6 p9 hu)
   let p11:=fun hu=>k130 hu p10
   let p12:=nn (fun hu=>k4 hu p5 p11)
   let p13:=fun hu=>k213 p12 hu
   let p14:=fun hu=>k237 p2 hu
   let p15:=nn (fun hu=>k34 p13 hu p14)
   let p16:=fun hu=>k247 p15 hu
   let p17:=fun hu=>k67 p12 hu
   let p18:=fun hu=>k254 p8 hu
   let p19:=nn (fun hu=>k60 p17 p18 hu)
   let p20:=fun hu=>k231 hu p19
   let p21:=nn (fun hu=>k51 hu p16 p20)
   let p22:=fun hu=>k133 hu p21
   let p23:=fun hu=>k199 p8 hu
   let p24:=fun hu=>k145 hu p0
   let p25:=fun hu=>k410 hu p24 a0
   let p26:=fun hu=>k347 hu p20 p23 p25 a1
   let p27:=fun hu=>k138 hu p15
   let p28:=fun hu=>k204 hu p21
   let p29:=fun hu=>k202 hu p8
   let p30:=nn (fun hu=>k3 p28 p29 hu)
   let p31:=fun hu=>k260 p30 hu
   let p32:=fun hu=>k85 p8 hu
   let p33:=fun hu=>k348 hu p32 p25
   let p34:=fun hu=>k272 p8 hu
   let p35:=fun hu=>k242 p8 hu
   let p36:=fun hu=>k414 hu p31 p26 p33 p34 p35
   let p37:=nn (fun hu=>k28 p22 p36 hu)
   let p38:=fun hu=>k72 hu p37
   let p39:=nn (fun hu=>k13 hu p27 p38)
   let p40:=fun hu=>k88 p39 hu
   let p41:=fun hu=>k218 p8 hu
   let p42:=fun hu=>k162 p8 hu
   let p43:=fun hu=>k313 hu p22 p26 p40 p41 p42
   let p44:=fun hu=>k245 p37 hu
   let p45:=nn (fun hu=>k50 hu p43 p44)
   let p46:=fun hu=>k120 hu p45
   let p47:=fun hu=>k415 hu p46 p31 p34
   let p48:=fun hu=>k413 hu p47 p46 p43 p26
   let p49:=fun hu=>k299 hu
   let p50:=nn (fun hu=>k5 p48 hu p49)
   let p51:=fun hu=>k158 p50 hu
   let p52:=nn (fun hu=>k23 hu p51 p47)
   let p53:=fun hu=>k125 p52 hu
   let p54:=fun hu=>k228 hu p50
   let p55:=nn (fun hu=>k2 p33 p54 hu)
   let p56:=fun hu=>k184 p55 hu
   k57 p53 p35 p56
  have k417:c 5 = 1 → c 14 ≠ 1 → c 18 = 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 a2 hu
   let p1:=fun hu=>k157 hu a2
   let p2:=fun hu=>k299 hu
   let p3:=nn (fun hu=>k5 p1 hu p2)
   let p4:=fun hu=>k228 hu p3
   let p5:=fun hu=>k254 a0 hu
   let p6:=fun hu=>k242 a0 hu
   let p7:=fun hu=>k218 a0 hu
   let p8:=fun hu=>k202 hu a0
   let p9:=fun hu=>k162 a0 hu
   let p10:=nn (fun hu=>k376 hu a3)
   let p11:=nn (fun hu=>k401 p0 p4 a1 p5 p6 p7 p8 p9 hu p10)
   let p12:=nn (fun hu=>k416 hu a3)
   let p13:=fun hu=>k112 hu p12
   let p14:=fun hu=>k193 hu p10
   let p15:=nn (fun hu=>k15 hu p13 p14)
   k176 p11 p15
  have k418:c 42 ≠ 1 → c 5 = 0 → c 4 ≠ 2 → c 18 = 0 → c 18 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k253 a1 hu
   let p1:=nn (fun hu=>k60 p0 a0 hu)
   let p2:=fun hu=>k231 hu p1
   let p3:=fun hu=>k198 a1 hu
   let p4:=fun hu=>k157 hu a3
   let p5:=fun hu=>k299 hu
   let p6:=nn (fun hu=>k5 p4 hu p5)
   let p7:=fun hu=>k228 hu p6
   let p8:=fun hu=>k361 hu p2 p3 p7 a5
   let p9:=fun hu=>k266 p6 hu
   let p10:=nn (fun hu=>k416 hu a5)
   let p11:=fun hu=>k112 hu p10
   let p12:=nn (fun hu=>k376 hu a5)
   let p13:=fun hu=>k193 hu p12
   let p14:=nn (fun hu=>k15 hu p11 p13)
   let p15:=fun hu=>k176 hu p14
   let p16:=nn (fun hu=>k397 p2 p8 a2 p9 a3 a4 a0 hu p15 p12)
   let p17:=fun hu=>k95 p16 hu
   let p18:=fun hu=>k394 hu p2 a0 p15
   let p19:=fun hu=>k237 p12 hu
   let p20:=nn (fun hu=>k34 hu p18 p19)
   let p21:=fun hu=>k137 hu p20
   let p22:=fun hu=>k201 hu a1
   let p23:=fun hu=>k161 a1 hu
   k384 a3 p17 p21 p18 p2 p8 p22 p23
  have k419:c 5 = 0 → c 4 ≠ 2 → c 18 = 0 → c 18 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k416 hu a4)
   let p1:=fun hu=>k189 hu p0
   let p2:=fun hu=>k112 hu p0
   let p3:=nn (fun hu=>k376 hu a4)
   let p4:=fun hu=>k193 hu p3
   let p5:=nn (fun hu=>k15 hu p2 p4)
   let p6:=fun hu=>k173 p5 hu
   let p7:=fun hu=>k97 a0 hu
   let p8:=fun hu=>k176 hu p5
   let p9:=nn (fun hu=>k418 hu a0 a1 a2 a3 a4)
   let p10:=fun hu=>k68 hu p9
   let p11:=nn (fun hu=>k4 p8 p10 hu)
   let p12:=fun hu=>k130 p11 hu
   let p13:=nn (fun hu=>k24 p7 hu p12)
   let p14:=fun hu=>k250 p13 hu
   let p15:=nn (fun hu=>k46 p6 p14 hu)
   let p16:=fun hu=>k147 hu p15
   let p17:=nn (fun hu=>k10 hu p1 p16)
   let p18:=fun hu=>k131 p17 hu
   let p19:=fun hu=>k164 a0 hu
   let p20:=fun hu=>k142 hu p15
   let p21:=nn (fun hu=>k21 p19 hu p20)
   let p22:=fun hu=>k101 hu p21
   let p23:=fun hu=>k307 hu
   k20 p18 p22 p23
  have k420:c 5 = 1 → c 18 = 0 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k272 a0 hu
   k417 a0 p0 a1 a2
  have k421:c 42 ≠ 1 → c 36 ≠ 1 → c 42 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k60 a2 a0 hu)
   let p1:=fun hu=>k231 hu p0
   let p2:=nn (fun hu=>k51 hu a1 p1)
   let p3:=fun hu=>k246 hu p2
   let p4:=nn (fun hu=>k376 hu a3)
   let p5:=fun hu=>k237 p4 hu
   let p6:=nn (fun hu=>k34 p3 hu p5)
   let p7:=nn (fun hu=>k416 hu a3)
   let p8:=fun hu=>k112 hu p7
   let p9:=fun hu=>k193 hu p4
   let p10:=nn (fun hu=>k15 hu p8 p9)
   let p11:=fun hu=>k176 hu p10
   k394 p6 p1 a0 p11
  have k422:c 18 = 0 → c 18 ≠ 1 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k416 hu a2)
   let p1:=fun hu=>k189 hu p0
   let p2:=fun hu=>k112 hu p0
   let p3:=nn (fun hu=>k376 hu a2)
   let p4:=fun hu=>k193 hu p3
   let p5:=nn (fun hu=>k15 hu p2 p4)
   let p6:=fun hu=>k173 p5 hu
   let p7:=fun hu=>k420 hu a0 a2
   let p8:=nn (fun hu=>k8 hu p7 a2)
   let p9:=fun hu=>k97 p8 hu
   let p10:=fun hu=>k176 hu p5
   let p11:=fun hu=>k201 hu p8
   let p12:=nn (fun hu=>k419 p8 hu a0 a1 a2)
   let p13:=fun hu=>k260 hu p12
   let p14:=nn (fun hu=>k3 p11 hu p13)
   let p15:=fun hu=>k205 p14 hu
   let p16:=fun hu=>k253 p8 hu
   let p17:=nn (fun hu=>k421 hu p15 p16 a2)
   let p18:=fun hu=>k68 hu p17
   let p19:=nn (fun hu=>k4 p10 p18 hu)
   let p20:=fun hu=>k130 p19 hu
   let p21:=nn (fun hu=>k24 p9 hu p20)
   let p22:=fun hu=>k250 p21 hu
   let p23:=nn (fun hu=>k46 p6 p22 hu)
   let p24:=fun hu=>k147 hu p23
   let p25:=nn (fun hu=>k10 hu p1 p24)
   let p26:=fun hu=>k131 p25 hu
   let p27:=fun hu=>k164 p8 hu
   let p28:=fun hu=>k142 hu p23
   let p29:=nn (fun hu=>k21 p27 hu p28)
   let p30:=fun hu=>k101 hu p29
   let p31:=fun hu=>k307 hu
   k20 p26 p30 p31
  have k423:c 32 = 2 → c 17 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k147 hu a0
   let p1:=nn (fun hu=>k10 hu a2 p0)
   let p2:=fun hu=>k131 p1 hu
   let p3:=fun hu=>k142 hu a0
   let p4:=nn (fun hu=>k21 a1 hu p3)
   let p5:=fun hu=>k101 hu p4
   let p6:=fun hu=>k307 hu
   k20 p2 p5 p6
  have k424:c 5 = 0 → c 18 = 2 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k201 hu a0
   let p1:=nn (fun hu=>k416 hu a2)
   let p2:=fun hu=>k112 hu p1
   let p3:=nn (fun hu=>k376 hu a2)
   let p4:=fun hu=>k193 hu p3
   let p5:=nn (fun hu=>k15 hu p2 p4)
   let p6:=fun hu=>k176 hu p5
   let p7:=fun hu=>k97 a0 hu
   let p8:=fun hu=>k173 p5 hu
   let p9:=fun hu=>k164 a0 hu
   let p10:=fun hu=>k189 hu p1
   let p11:=fun hu=>k423 hu p9 p10
   let p12:=nn (fun hu=>k46 p8 hu p11)
   let p13:=fun hu=>k250 hu p12
   let p14:=nn (fun hu=>k24 p7 p13 hu)
   let p15:=fun hu=>k130 hu p14
   let p16:=nn (fun hu=>k4 p6 hu p15)
   let p17:=fun hu=>k68 p16 hu
   let p18:=fun hu=>k253 a0 hu
   let p19:=nn (fun hu=>k421 p17 hu p18 a2)
   let p20:=fun hu=>k205 hu p19
   let p21:=nn (fun hu=>k3 p0 p20 hu)
   let p22:=fun hu=>k214 p16 hu
   let p23:=fun hu=>k237 p3 hu
   let p24:=nn (fun hu=>k34 hu p22 p23)
   let p25:=fun hu=>k137 hu p24
   let p26:=fun hu=>k54 p19 hu
   let p27:=fun hu=>k198 a0 hu
   let p28:=fun hu=>k241 a0 hu
   let p29:=fun hu=>k127 a1 hu
   let p30:=nn (fun hu=>k57 p28 hu p29)
   let p31:=fun hu=>k183 hu p30
   let p32:=fun hu=>k361 hu p26 p27 p31 a2
   let p33:=fun hu=>k271 a0 hu
   let p34:=fun hu=>k161 a0 hu
   let p35:=nn (fun hu=>k383 a1 p25 p22 p26 hu p32 p33 p0 p34)
   k260 p21 p35
  have k425:c 18 = 2 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k424 hu a0 a1
   let p1:=nn (fun hu=>k8 p0 hu a1)
   let p2:=fun hu=>k242 p1 hu
   let p3:=fun hu=>k127 a0 hu
   let p4:=nn (fun hu=>k57 hu p2 p3)
   let p5:=fun hu=>k182 hu p4
   let p6:=nn (fun hu=>k416 hu a1)
   let p7:=fun hu=>k42 hu p6
   let p8:=fun hu=>k195 p1 hu
   let p9:=fun hu=>k189 hu p6
   let p10:=fun hu=>k343 hu a1
   let p11:=nn (fun hu=>k370 p7 p8 p9 hu p10)
   let p12:=fun hu=>k143 hu p11
   let p13:=fun hu=>k295 hu
   let p14:=nn (fun hu=>k12 p12 hu p13)
   let p15:=fun hu=>k74 hu p14
   let p16:=fun hu=>k148 p11 hu
   let p17:=fun hu=>k85 p1 hu
   let p18:=nn (fun hu=>k59 p16 p17 hu)
   let p19:=fun hu=>k279 hu p18
   k2 p5 p15 p19
  have k426:c 5 = 1 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k420 a0 hu a1
   let p1:=fun hu=>k425 hu a1
   let p2:=nn (fun hu=>k23 p0 hu p1)
   let p3:=fun hu=>k158 hu p2
   let p4:=fun hu=>k299 hu
   let p5:=nn (fun hu=>k5 hu p3 p4)
   let p6:=fun hu=>k227 hu p5
   let p7:=nn (fun hu=>k416 hu a1)
   let p8:=fun hu=>k42 hu p7
   let p9:=fun hu=>k195 a0 hu
   let p10:=fun hu=>k189 hu p7
   let p11:=fun hu=>k343 hu a1
   let p12:=nn (fun hu=>k370 p8 p9 p10 hu p11)
   let p13:=fun hu=>k143 hu p12
   let p14:=fun hu=>k295 hu
   let p15:=nn (fun hu=>k12 p13 hu p14)
   let p16:=fun hu=>k74 hu p15
   let p17:=fun hu=>k148 p12 hu
   let p18:=fun hu=>k85 a0 hu
   let p19:=nn (fun hu=>k59 p17 p18 hu)
   let p20:=fun hu=>k279 hu p19
   k2 p6 p16 p20
  have k427:c 0 = 1 → c 5 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k416 hu a1)
   let p1:=fun hu=>k42 hu p0
   let p2:=fun hu=>k426 hu a1
   let p3:=nn (fun hu=>k8 hu p2 a1)
   let p4:=fun hu=>k84 p3 hu
   let p5:=fun hu=>k189 hu p0
   let p6:=fun hu=>k74 a0 hu
   let p7:=fun hu=>k295 hu
   let p8:=nn (fun hu=>k12 hu p6 p7)
   let p9:=fun hu=>k143 p8 hu
   k366 a0 p1 p4 p5 p9
  have k428:c 5 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k427 hu a0
   let p1:=fun hu=>k426 hu a0
   let p2:=nn (fun hu=>k8 hu p1 a0)
   let p3:=fun hu=>k241 p2 hu
   let p4:=fun hu=>k386 hu p0 p3
   let p5:=fun hu=>k422 hu p4 a0
   let p6:=fun hu=>k425 hu a0
   k23 p5 p4 p6
  have k429:c 19 = 2 → False :=fun a0=>
   let p0:=fun hu=>k99 hu a0
   k428 p0
  have k430:c 24 = 2 → False :=fun a0=>
   let p0:=fun hu=>k163 hu a0
   k428 p0
  have k431:c 17 = 2 → False :=fun a0=>
   let p0:=fun hu=>k166 hu a0
   k428 p0
  have k432:c 22 = 2 → False :=fun a0=>
   let p0:=fun hu=>k196 hu a0
   k428 p0
  have k433:c 37 = 2 → False :=fun a0=>
   let p0:=fun hu=>k200 hu a0
   k428 p0
  have k434:c 1 = 2 → False :=fun a0=>
   let p0:=fun hu=>k203 a0 hu
   k428 p0
  have k435:c 21 = 2 → False :=fun a0=>
   let p0:=fun hu=>k219 hu a0
   k428 p0
  have k436:c 20 = 2 → False :=fun a0=>
   let p0:=fun hu=>k226 hu a0
   k428 p0
  have k437:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k255 hu a0
   k428 p0
  have k438:c 14 = 2 → False :=fun a0=>
   let p0:=fun hu=>k273 hu a0
   k428 p0
  have k439:c 46 = 2 → False :=fun a0=>
   let p0:=fun hu=>k274 hu a0
   k428 p0
  have k440:c 35 ≠ 0 → c 23 ≠ 1 → c 35 ≠ 1 → c 24 ≠ 1 → c 11 ≠ 2 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k430 hu
   let p1:=nn (fun hu=>k32 hu a3 p0)
   let p2:=fun hu=>k75 p1 hu
   let p3:=nn (fun hu=>k50 a0 a2 hu)
   let p4:=fun hu=>k156 hu p3
   let p5:=nn (fun hu=>k37 p2 hu p4)
   let p6:=fun hu=>k95 hu p5
   let p7:=fun hu=>k435 hu
   let p8:=nn (fun hu=>k26 hu p6 p7)
   let p9:=fun hu=>k245 hu p3
   let p10:=nn (fun hu=>k28 hu a1 p9)
   let p11:=fun hu=>k70 hu p10
   let p12:=fun hu=>k309 hu p11 p4 p6
   let p13:=nn (fun hu=>k40 hu a5 p12)
   k170 p8 p13
  have k441:c 23 ≠ 1 → c 4 ≠ 0 → c 35 ≠ 1 → c 24 ≠ 1 → c 11 ≠ 2 → c 15 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k440 hu a0 a2 a3 a4 a6)
   let p1:=nn (fun hu=>k311 p0 a4 hu a5)
   let p2:=fun hu=>k186 hu p1
   let p3:=fun hu=>k243 hu p0
   let p4:=nn (fun hu=>k28 p3 a0 hu)
   let p5:=fun hu=>k83 hu p4
   k6 a1 p2 p5
  have k442:c 10 = 2 → c 27 ≠ 0 → c 29 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k90 a0 hu
   let p1:=nn (fun hu=>k40 hu a2 p0)
   let p2:=fun hu=>k170 hu p1
   let p3:=fun hu=>k223 a0 hu
   let p4:=nn (fun hu=>k37 a1 hu p3)
   let p5:=fun hu=>k95 hu p4
   let p6:=fun hu=>k435 hu
   k26 p2 p5 p6
  have k443:c 23 = 1 → c 36 ≠ 0 → c 10 ≠ 2 → c 44 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k102 hu a3
   let p1:=fun hu=>k71 hu a0
   let p2:=nn (fun hu=>k13 hu p1 a2)
   let p3:=fun hu=>k137 p2 hu
   let p4:=fun hu=>k134 a0 hu
   let p5:=nn (fun hu=>k51 a1 p4 hu)
   let p6:=fun hu=>k248 hu p5
   let p7:=nn (fun hu=>k34 p3 hu p6)
   let p8:=fun hu=>k236 hu p7
   let p9:=fun hu=>k88 p2 hu
   let p10:=fun hu=>k78 hu a3
   let p11:=fun hu=>k436 hu
   let p12:=nn (fun hu=>k25 p10 hu p11)
   let p13:=fun hu=>k168 p12 hu
   let p14:=nn (fun hu=>k40 p9 p13 hu)
   let p15:=fun hu=>k263 hu p14
   k17 p0 p8 p15
  have k444:c 36 ≠ 0 → c 35 ≠ 1 → c 24 ≠ 1 → c 11 ≠ 2 → c 15 ≠ 0 → c 44 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k430 hu
   let p1:=nn (fun hu=>k32 hu a2 p0)
   let p2:=fun hu=>k75 p1 hu
   let p3:=fun hu=>k78 hu a5
   let p4:=fun hu=>k436 hu
   let p5:=nn (fun hu=>k25 p3 hu p4)
   let p6:=fun hu=>k168 p5 hu
   let p7:=fun hu=>k442 hu p2 p6
   let p8:=fun hu=>k443 hu a0 p7 a5
   let p9:=nn (fun hu=>k441 p8 hu a1 a2 a3 a4 p6)
   let p10:=fun hu=>k258 hu p9
   let p11:=fun hu=>k434 hu
   let p12:=nn (fun hu=>k3 p10 hu p11)
   let p13:=fun hu=>k205 p12 hu
   let p14:=fun hu=>k81 p9 hu
   let p15:=nn (fun hu=>k28 p14 p8 hu)
   let p16:=fun hu=>k135 p15 hu
   k51 a0 p13 p16
  have k445:c 26 = 1 → c 10 ≠ 2 → c 44 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k138 hu a0
   let p1:=nn (fun hu=>k13 hu p0 a1)
   let p2:=fun hu=>k88 p1 hu
   let p3:=fun hu=>k78 hu a2
   let p4:=fun hu=>k436 hu
   let p5:=nn (fun hu=>k25 p3 hu p4)
   let p6:=fun hu=>k168 p5 hu
   let p7:=fun hu=>k102 hu a2
   let p8:=fun hu=>k236 hu a0
   let p9:=nn (fun hu=>k17 p7 p8 hu)
   let p10:=fun hu=>k263 p9 hu
   k40 p2 p6 p10
  have k446:c 15 ≠ 0 → c 44 = 0 → c 37 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k433 hu
   let p1:=nn (fun hu=>k55 hu a2 p0)
   let p2:=fun hu=>k117 hu p1
   let p3:=fun hu=>k315 hu a0 a2
   let p4:=nn (fun hu=>k14 p2 hu p3)
   let p5:=fun hu=>k210 p4 hu
   let p6:=fun hu=>k92 p4 hu
   let p7:=nn (fun hu=>k444 hu p5 p6 p3 a0 a1)
   let p8:=fun hu=>k229 p7 hu
   let p9:=fun hu=>k437 hu
   let p10:=nn (fun hu=>k60 p8 hu p9)
   let p11:=fun hu=>k68 hu p10
   let p12:=fun hu=>k246 hu p7
   let p13:=fun hu=>k430 hu
   let p14:=nn (fun hu=>k32 hu p6 p13)
   let p15:=fun hu=>k75 p14 hu
   let p16:=fun hu=>k78 hu a1
   let p17:=fun hu=>k436 hu
   let p18:=nn (fun hu=>k25 p16 hu p17)
   let p19:=fun hu=>k168 p18 hu
   let p20:=fun hu=>k442 hu p15 p19
   let p21:=fun hu=>k445 hu p20 a1
   let p22:=nn (fun hu=>k34 p12 p21 hu)
   let p23:=fun hu=>k215 hu p22
   let p24:=nn (fun hu=>k4 hu p11 p23)
   let p25:=fun hu=>k128 p24 hu
   let p26:=fun hu=>k429 hu
   let p27:=nn (fun hu=>k24 p25 hu p26)
   let p28:=fun hu=>k250 p27 hu
   let p29:=fun hu=>k176 p24 hu
   let p30:=fun hu=>k102 hu a1
   let p31:=fun hu=>k237 hu p22
   let p32:=nn (fun hu=>k17 p30 hu p31)
   let p33:=fun hu=>k192 hu p32
   let p34:=nn (fun hu=>k15 p29 p33 hu)
   let p35:=fun hu=>k175 p34 hu
   k46 a3 p28 p35
  have k447:c 2 = 0 → c 12 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k128 a0 hu
   let p1:=fun hu=>k429 hu
   let p2:=nn (fun hu=>k24 p0 hu p1)
   let p3:=fun hu=>k250 p2 hu
   let p4:=fun hu=>k176 a0 hu
   let p5:=nn (fun hu=>k15 p4 a1 hu)
   let p6:=fun hu=>k175 p5 hu
   k46 a2 p3 p6
  have k448:c 23 = 0 → c 27 ≠ 0 → c 10 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k70 hu a0
   let p1:=nn (fun hu=>k13 p0 hu a2)
   let p2:=fun hu=>k222 p1 hu
   let p3:=fun hu=>k243 a0 hu
   let p4:=nn (fun hu=>k50 p3 a3 hu)
   let p5:=fun hu=>k156 hu p4
   k37 a1 p2 p5
  have k449:c 36 = 0 → c 26 ≠ 1 → c 13 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k229 a0 hu
   let p1:=fun hu=>k437 hu
   let p2:=nn (fun hu=>k60 p0 hu p1)
   let p3:=fun hu=>k68 hu p2
   let p4:=fun hu=>k246 hu a0
   let p5:=nn (fun hu=>k34 p4 a1 hu)
   let p6:=fun hu=>k215 hu p5
   let p7:=nn (fun hu=>k4 hu p3 p6)
   let p8:=fun hu=>k237 hu p5
   let p9:=nn (fun hu=>k17 a2 hu p8)
   let p10:=fun hu=>k192 hu p9
   k447 p7 p10 a3
  have k450:c 23 = 2 → c 36 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k83 hu a0
   let p1:=nn (fun hu=>k6 hu a2 p0)
   let p2:=fun hu=>k258 hu p1
   let p3:=fun hu=>k135 a0 hu
   let p4:=nn (fun hu=>k51 a1 hu p3)
   let p5:=fun hu=>k205 hu p4
   let p6:=fun hu=>k434 hu
   k3 p2 p5 p6
  have k451:c 10 ≠ 2 → c 4 ≠ 1 → c 35 ≠ 1 → c 44 = 0 → c 11 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k445 hu a0 a3
   let p1:=fun hu=>k102 hu a3
   let p2:=fun hu=>k449 hu p0 p1 a5
   let p3:=fun hu=>k443 hu p2 a0 a3
   let p4:=fun hu=>k450 hu p2 a1
   let p5:=nn (fun hu=>k28 hu p3 p4)
   let p6:=fun hu=>k243 p5 hu
   let p7:=nn (fun hu=>k50 p6 a2 hu)
   let p8:=fun hu=>k211 hu p7
   let p9:=nn (fun hu=>k14 a4 hu p8)
   let p10:=fun hu=>k78 hu a3
   let p11:=fun hu=>k436 hu
   let p12:=nn (fun hu=>k25 p10 hu p11)
   let p13:=fun hu=>k168 p12 hu
   let p14:=nn (fun hu=>k440 p6 p3 a2 hu p8 p13)
   k92 p9 p14
  have k452:c 44 = 0 → c 37 ≠ 1 → c 34 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k433 hu
   let p1:=nn (fun hu=>k55 hu a1 p0)
   let p2:=fun hu=>k117 hu p1
   let p3:=nn (fun hu=>k446 hu a0 a1 a3)
   let p4:=fun hu=>k64 p3 hu
   let p5:=nn (fun hu=>k48 p4 hu a2)
   let p6:=fun hu=>k186 hu p5
   let p7:=fun hu=>k121 p5 hu
   let p8:=nn (fun hu=>k451 hu p6 p7 a0 p2 a3)
   let p9:=fun hu=>k78 hu a0
   let p10:=fun hu=>k436 hu
   let p11:=nn (fun hu=>k25 p9 hu p10)
   let p12:=fun hu=>k168 p11 hu
   let p13:=nn (fun hu=>k442 p8 hu p12)
   let p14:=fun hu=>k75 hu p13
   let p15:=fun hu=>k430 hu
   let p16:=nn (fun hu=>k32 p14 hu p15)
   let p17:=fun hu=>k92 hu p16
   let p18:=fun hu=>k154 p13 hu
   let p19:=nn (fun hu=>k50 p18 p7 hu)
   let p20:=fun hu=>k211 hu p19
   k14 p2 p17 p20
  have k453:c 27 = 0 → c 35 ≠ 1 → c 11 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k75 hu a0
   let p1:=fun hu=>k430 hu
   let p2:=nn (fun hu=>k32 p0 hu p1)
   let p3:=fun hu=>k92 hu p2
   let p4:=fun hu=>k154 a0 hu
   let p5:=nn (fun hu=>k50 p4 a1 hu)
   let p6:=fun hu=>k211 hu p5
   k14 a2 p3 p6
  have k454:c 10 = 2 → c 27 ≠ 0 → c 2 ≠ 0 → c 12 ≠ 1 → c 30 ≠ 2 → c 13 ≠ 2 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k442 a0 a1 hu)
   let p1:=fun hu=>k262 hu p0
   let p2:=nn (fun hu=>k17 hu p1 a5)
   let p3:=fun hu=>k139 a0 hu
   let p4:=nn (fun hu=>k340 p2 a2 a6 hu p3 a4)
   let p5:=fun hu=>k129 hu p4
   let p6:=fun hu=>k191 hu p2
   let p7:=nn (fun hu=>k15 p6 a3 hu)
   let p8:=fun hu=>k178 hu p7
   k4 a2 p5 p8
  have k455:c 13 = 0 → c 23 ≠ 0 → c 4 ≠ 1 → c 12 ≠ 1 → c 30 ≠ 2 → c 17 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k447 hu a3 a6
   let p1:=fun hu=>k191 hu a0
   let p2:=nn (fun hu=>k15 p1 a3 hu)
   let p3:=fun hu=>k178 hu p2
   let p4:=nn (fun hu=>k4 p0 hu p3)
   let p5:=fun hu=>k68 p4 hu
   let p6:=fun hu=>k437 hu
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k229 hu p7
   let p9:=fun hu=>k450 hu p8 a2
   let p10:=nn (fun hu=>k28 a1 hu p9)
   let p11:=fun hu=>k129 p4 hu
   let p12:=nn (fun hu=>k340 a0 p0 a5 p11 hu a4)
   let p13:=fun hu=>k248 p12 hu
   let p14:=nn (fun hu=>k51 p8 hu p13)
   k134 p10 p14
  have k456:c 34 = 1 → c 12 ≠ 1 → c 30 ≠ 2 → c 13 ≠ 2 → c 17 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k121 a0 hu
   let p1:=fun hu=>k431 hu
   let p2:=nn (fun hu=>k21 hu a4 p1)
   let p3:=fun hu=>k100 hu p2
   let p4:=fun hu=>k307 hu
   let p5:=nn (fun hu=>k20 p3 hu p4)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k439 hu
   let p8:=nn (fun hu=>k63 hu p6 p7)
   let p9:=fun hu=>k123 hu p8
   let p10:=fun hu=>k298 hu
   let p11:=nn (fun hu=>k33 p9 hu p10)
   let p12:=fun hu=>k181 p11 hu
   let p13:=fun hu=>k433 hu
   let p14:=nn (fun hu=>k55 hu p12 p13)
   let p15:=fun hu=>k117 hu p14
   let p16:=fun hu=>k453 hu p0 p15
   let p17:=fun hu=>k447 hu a1 a5
   let p18:=fun hu=>k454 hu p16 p17 a1 a2 a3 a4
   let p19:=fun hu=>k448 hu p16 p18 p0
   let p20:=fun hu=>k186 hu a0
   let p21:=fun hu=>k455 hu p19 p20 a1 a2 a4 a5
   let p22:=nn (fun hu=>k17 p21 hu a3)
   let p23:=fun hu=>k236 p22 hu
   let p24:=fun hu=>k449 hu p23 p21 a5
   let p25:=fun hu=>k450 hu p24 p20
   let p26:=nn (fun hu=>k28 p19 hu p25)
   let p27:=fun hu=>k71 hu p26
   let p28:=nn (fun hu=>k13 hu p27 p18)
   let p29:=fun hu=>k137 p28 hu
   let p30:=fun hu=>k134 p26 hu
   let p31:=nn (fun hu=>k51 p24 p30 hu)
   let p32:=fun hu=>k248 hu p31
   k34 p29 p23 p32
  have k457:c 17 ≠ 1 → c 34 ≠ 2 → c 32 ≠ 0 → c 40 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k431 hu
   let p1:=nn (fun hu=>k21 hu a0 p0)
   let p2:=fun hu=>k100 hu p1
   let p3:=fun hu=>k307 hu
   let p4:=nn (fun hu=>k20 p2 hu p3)
   let p5:=fun hu=>k208 p4 hu
   let p6:=fun hu=>k439 hu
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k123 hu p7
   let p9:=fun hu=>k298 hu
   let p10:=nn (fun hu=>k33 p8 hu p9)
   let p11:=fun hu=>k181 p10 hu
   let p12:=fun hu=>k433 hu
   let p13:=nn (fun hu=>k55 hu p11 p12)
   let p14:=fun hu=>k117 hu p13
   let p15:=fun hu=>k283 hu a3
   let p16:=fun hu=>k452 hu p11 a1 a2
   let p17:=fun hu=>k267 hu a3
   let p18:=fun hu=>k432 hu
   let p19:=nn (fun hu=>k27 p17 hu p18)
   let p20:=fun hu=>k109 p19 hu
   let p21:=nn (fun hu=>k62 p16 p20 hu)
   let p22:=fun hu=>k240 hu p21
   let p23:=nn (fun hu=>k41 p15 hu p22)
   let p24:=fun hu=>k112 hu p23
   let p25:=fun hu=>k104 hu p21
   let p26:=fun hu=>k456 hu p24 p22 p25 a0 a2
   let p27:=nn (fun hu=>k48 hu p26 a1)
   let p28:=fun hu=>k64 hu p27
   let p29:=fun hu=>k315 hu p28 p11
   let p30:=nn (fun hu=>k14 p14 hu p29)
   let p31:=fun hu=>k210 p30 hu
   let p32:=fun hu=>k453 hu p31 p14
   let p33:=fun hu=>k120 p27 hu
   let p34:=fun hu=>k92 p30 hu
   let p35:=fun hu=>k339 hu p33 p29 p34
   let p36:=nn (fun hu=>k37 p32 hu p35)
   let p37:=fun hu=>k222 hu p36
   let p38:=fun hu=>k447 hu p24 a2
   let p39:=fun hu=>k454 hu p32 p38 p24 p22 p25 a0
   let p40:=nn (fun hu=>k13 hu p37 p39)
   let p41:=fun hu=>k137 p40 hu
   let p42:=fun hu=>k448 hu p32 p39 p31
   let p43:=nn (fun hu=>k50 p33 p31 hu)
   let p44:=fun hu=>k245 hu p43
   let p45:=nn (fun hu=>k28 p42 hu p44)
   let p46:=fun hu=>k82 hu p45
   let p47:=fun hu=>k455 hu p42 p46 p24 p22 a0 a2
   let p48:=nn (fun hu=>k17 p47 hu p25)
   let p49:=fun hu=>k236 p48 hu
   let p50:=nn (fun hu=>k34 p41 p49 hu)
   let p51:=fun hu=>k449 hu p49 p47 a2
   let p52:=fun hu=>k134 p45 hu
   let p53:=nn (fun hu=>k51 p51 p52 hu)
   k248 p50 p53
  have k458:c 17 = 1 → c 32 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k141 a0 hu
   let p1:=fun hu=>k22 hu a0
   let p2:=fun hu=>k423 hu p1 a2
   k46 a1 p0 p2
  have k459:c 10 ≠ 2 → c 35 ≠ 1 → c 12 ≠ 1 → c 36 ≠ 1 → c 11 ≠ 0 → c 23 ≠ 0 → c 4 ≠ 1 → c 17 ≠ 1 → c 32 ≠ 0 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k451 a0 a6 a1 hu a4 a8
   let p1:=nn (fun hu=>k62 p0 a9 hu)
   let p2:=fun hu=>k240 hu p1
   let p3:=fun hu=>k455 hu a5 a6 a2 p2 a7 a8
   let p4:=fun hu=>k104 hu p1
   let p5:=nn (fun hu=>k17 p3 hu p4)
   let p6:=fun hu=>k236 p5 hu
   let p7:=fun hu=>k449 hu p6 p3 a8
   let p8:=fun hu=>k450 hu p7 a6
   let p9:=nn (fun hu=>k28 a5 hu p8)
   let p10:=fun hu=>k71 hu p9
   let p11:=nn (fun hu=>k13 hu p10 a0)
   let p12:=nn (fun hu=>k51 p7 a3 hu)
   let p13:=fun hu=>k248 hu p12
   let p14:=nn (fun hu=>k34 hu p6 p13)
   k137 p11 p14
  have k460:c 10 = 2 → c 27 ≠ 0 → c 2 ≠ 0 → c 12 ≠ 1 → c 17 ≠ 1 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k442 a0 a1 hu)
   let p1:=fun hu=>k168 hu p0
   let p2:=fun hu=>k436 hu
   let p3:=nn (fun hu=>k25 hu p1 p2)
   let p4:=fun hu=>k78 p3 hu
   let p5:=nn (fun hu=>k62 p4 a5 hu)
   let p6:=fun hu=>k240 hu p5
   let p7:=fun hu=>k104 hu p5
   k454 a0 a1 a2 a3 p6 p7 a4
  have k461:c 10 ≠ 2 → c 12 ≠ 1 → c 36 ≠ 1 → c 11 ≠ 0 → c 23 ≠ 0 → c 4 ≠ 1 → c 17 ≠ 1 → c 32 ≠ 0 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k447 hu a1 a7
   let p1:=nn (fun hu=>k459 a0 hu a1 a2 a3 a4 a5 a6 a7 a8)
   let p2:=fun hu=>k244 hu p1
   let p3:=nn (fun hu=>k28 a4 p2 hu)
   let p4:=nn (fun hu=>k450 p3 hu a5)
   let p5:=fun hu=>k229 p4 hu
   let p6:=fun hu=>k437 hu
   let p7:=nn (fun hu=>k60 p5 hu p6)
   let p8:=fun hu=>k68 hu p7
   let p9:=nn (fun hu=>k4 p0 p8 hu)
   let p10:=fun hu=>k178 p9 hu
   let p11:=nn (fun hu=>k15 hu a1 p10)
   let p12:=fun hu=>k191 p11 hu
   let p13:=fun hu=>k246 hu p4
   let p14:=fun hu=>k215 p9 hu
   let p15:=nn (fun hu=>k34 p13 hu p14)
   let p16:=fun hu=>k236 hu p15
   let p17:=nn (fun hu=>k17 p12 p16 hu)
   let p18:=fun hu=>k445 p15 a0 hu
   let p19:=nn (fun hu=>k62 p18 a8 hu)
   k104 p17 p19
  have k462:c 12 ≠ 1 → c 36 ≠ 1 → c 11 ≠ 0 → c 23 ≠ 0 → c 4 ≠ 1 → c 17 ≠ 1 → c 32 ≠ 0 → c 44 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k461 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k447 hu a0 a6
   let p2:=nn (fun hu=>k460 p0 hu p1 a0 a5 a7)
   let p3:=fun hu=>k72 p0 hu
   let p4:=nn (fun hu=>k28 a3 hu p3)
   let p5:=fun hu=>k244 p4 hu
   k453 p2 p5 a2
  have k463:c 32 ≠ 0 → c 40 = 0 → c 18 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k458 hu a0 a3
   let p1:=nn (fun hu=>k457 p0 hu a0 a1)
   let p2:=fun hu=>k107 hu p1
   let p3:=nn (fun hu=>k23 hu a2 p2)
   let p4:=fun hu=>k114 hu p3
   let p5:=fun hu=>k438 hu
   let p6:=nn (fun hu=>k18 p4 hu p5)
   let p7:=fun hu=>k281 hu p6
   let p8:=fun hu=>k187 hu p1
   let p9:=nn (fun hu=>k6 hu p7 p8)
   let p10:=fun hu=>k81 p9 hu
   let p11:=fun hu=>k267 hu a1
   let p12:=fun hu=>k432 hu
   let p13:=nn (fun hu=>k27 p11 hu p12)
   let p14:=fun hu=>k109 p13 hu
   let p15:=fun hu=>k283 hu a1
   let p16:=fun hu=>k258 hu p9
   let p17:=fun hu=>k434 hu
   let p18:=nn (fun hu=>k3 p16 hu p17)
   let p19:=fun hu=>k205 p18 hu
   let p20:=fun hu=>k431 hu
   let p21:=nn (fun hu=>k21 hu p0 p20)
   let p22:=fun hu=>k100 hu p21
   let p23:=fun hu=>k307 hu
   let p24:=nn (fun hu=>k20 p22 hu p23)
   let p25:=fun hu=>k208 p24 hu
   let p26:=fun hu=>k439 hu
   let p27:=nn (fun hu=>k63 hu p25 p26)
   let p28:=fun hu=>k123 hu p27
   let p29:=fun hu=>k298 hu
   let p30:=nn (fun hu=>k33 p28 hu p29)
   let p31:=fun hu=>k181 p30 hu
   let p32:=fun hu=>k433 hu
   let p33:=nn (fun hu=>k55 hu p31 p32)
   let p34:=fun hu=>k117 hu p33
   let p35:=nn (fun hu=>k462 hu p19 p34 p10 p7 p0 a0 p14)
   let p36:=fun hu=>k112 p35 hu
   let p37:=nn (fun hu=>k41 p15 p36 hu)
   let p38:=fun hu=>k240 p37 hu
   let p39:=nn (fun hu=>k62 hu p14 p38)
   let p40:=fun hu=>k78 hu p39
   let p41:=fun hu=>k436 hu
   let p42:=nn (fun hu=>k25 p40 hu p41)
   let p43:=fun hu=>k168 p42 hu
   let p44:=fun hu=>k102 hu p39
   let p45:=fun hu=>k192 p35 hu
   let p46:=nn (fun hu=>k17 p44 p45 hu)
   let p47:=fun hu=>k263 p46 hu
   let p48:=nn (fun hu=>k40 hu p43 p47)
   let p49:=fun hu=>k170 hu p48
   let p50:=fun hu=>k435 hu
   let p51:=nn (fun hu=>k26 p49 hu p50)
   let p52:=fun hu=>k95 p51 hu
   let p53:=fun hu=>k122 p1 hu
   let p54:=fun hu=>k377 hu p52 p53 p49 p47
   let p55:=nn (fun hu=>k28 p10 p54 hu)
   let p56:=fun hu=>k72 hu p55
   let p57:=fun hu=>k445 hu p56 p39
   let p58:=fun hu=>k449 hu p57 p44 a0
   k450 p55 p58 p7
  have k464:c 11 = 2 → c 23 ≠ 0 → c 4 ≠ 1 → c 15 ≠ 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k153 a0 hu
   let p1:=nn (fun hu=>k19 a3 hu p0)
   let p2:=fun hu=>k65 p1 hu
   let p3:=fun hu=>k266 hu p1
   let p4:=fun hu=>k299 hu
   let p5:=nn (fun hu=>k5 hu p3 p4)
   let p6:=fun hu=>k157 p5 hu
   let p7:=nn (fun hu=>k23 p6 a4 hu)
   let p8:=fun hu=>k107 p7 hu
   let p9:=nn (fun hu=>k48 hu p2 p8)
   let p10:=fun hu=>k120 p9 hu
   let p11:=fun hu=>k211 a0 hu
   let p12:=nn (fun hu=>k50 p10 hu p11)
   let p13:=fun hu=>k244 hu p12
   let p14:=fun hu=>k185 hu p9
   let p15:=nn (fun hu=>k6 p14 a2 hu)
   let p16:=fun hu=>k83 p15 hu
   k28 a1 p13 p16
  have k465:c 34 = 2 → c 35 ≠ 0 → c 11 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k23 hu a3 p0)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k326 a0 a1 a2 hu)
   let p4:=fun hu=>k266 hu p3
   let p5:=fun hu=>k299 hu
   k5 p2 p4 p5
  have k466:c 34 ≠ 0 → c 34 ≠ 2 → c 35 ≠ 0 → c 24 ≠ 0 → c 11 ≠ 2 → c 23 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k430 hu
   let p1:=nn (fun hu=>k32 a3 hu p0)
   let p2:=fun hu=>k76 p1 hu
   let p3:=nn (fun hu=>k48 a0 hu a1)
   let p4:=fun hu=>k65 hu p3
   let p5:=fun hu=>k325 hu a0 a4 p4 a3
   let p6:=nn (fun hu=>k37 hu p2 p5)
   let p7:=fun hu=>k221 hu p6
   let p8:=fun hu=>k121 p3 hu
   let p9:=nn (fun hu=>k50 a2 p8 hu)
   let p10:=fun hu=>k245 hu p9
   let p11:=nn (fun hu=>k28 a5 hu p10)
   let p12:=fun hu=>k71 hu p11
   k13 p7 p12 a6
  have k467:c 23 ≠ 0 → c 4 ≠ 1 → c 10 ≠ 2 → c 25 = 0 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k180 a3 hu
   let p1:=fun hu=>k433 hu
   let p2:=nn (fun hu=>k55 p0 hu p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k232 hu a3
   let p5:=fun hu=>k464 hu a0 a1 p4 a4
   let p6:=nn (fun hu=>k14 hu p3 p5)
   let p7:=fun hu=>k209 p6 hu
   let p8:=fun hu=>k465 hu p7 p5 a4
   let p9:=fun hu=>k91 p6 hu
   let p10:=nn (fun hu=>k466 hu p8 p7 p9 p5 a0 a2)
   let p11:=fun hu=>k185 hu p10
   let p12:=nn (fun hu=>k6 p11 a1 hu)
   let p13:=fun hu=>k83 p12 hu
   let p14:=nn (fun hu=>k28 a0 hu p13)
   let p15:=fun hu=>k71 hu p14
   let p16:=nn (fun hu=>k13 hu p15 a2)
   let p17:=fun hu=>k221 p16 hu
   let p18:=fun hu=>k430 hu
   let p19:=nn (fun hu=>k32 p9 hu p18)
   let p20:=fun hu=>k76 p19 hu
   let p21:=fun hu=>k244 p14 hu
   let p22:=nn (fun hu=>k50 p7 p21 hu)
   let p23:=fun hu=>k156 hu p22
   k37 p17 p20 p23
  have k468:c 23 = 0 → c 10 ≠ 2 → c 42 ≠ 0 → c 13 ≠ 2 → c 12 ≠ 1 → c 19 ≠ 0 → c 17 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k133 a0 hu
   let p1:=fun hu=>k437 hu
   let p2:=nn (fun hu=>k60 a2 hu p1)
   let p3:=fun hu=>k230 hu p2
   let p4:=fun hu=>k70 hu a0
   let p5:=nn (fun hu=>k13 p4 hu a1)
   let p6:=fun hu=>k138 p5 hu
   let p7:=fun hu=>k360 hu a4 a2 a6 a5 a7 p6 a3
   k51 p0 p3 p7
  have k469:c 10 ≠ 2 → c 40 = 0 → c 18 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k463 hu a1 a2 a3)
   let p1:=fun hu=>k249 hu p0
   let p2:=fun hu=>k429 hu
   let p3:=nn (fun hu=>k24 p1 hu p2)
   let p4:=fun hu=>k129 hu p3
   let p5:=fun hu=>k173 hu p0
   let p6:=fun hu=>k145 hu p0
   let p7:=nn (fun hu=>k410 a1 p6 hu)
   let p8:=fun hu=>k112 hu p7
   let p9:=nn (fun hu=>k15 p5 p8 hu)
   let p10:=fun hu=>k178 hu p9
   let p11:=nn (fun hu=>k4 hu p4 p10)
   let p12:=fun hu=>k67 p11 hu
   let p13:=fun hu=>k193 p9 hu
   let p14:=fun hu=>k140 hu p0
   let p15:=fun hu=>k468 hu a0 p12 p13 p8 p1 p14 a3
   let p16:=fun hu=>k431 hu
   let p17:=nn (fun hu=>k21 p14 hu p16)
   let p18:=fun hu=>k101 hu p17
   let p19:=fun hu=>k307 hu
   let p20:=nn (fun hu=>k20 hu p18 p19)
   let p21:=fun hu=>k207 p20 hu
   let p22:=fun hu=>k439 hu
   let p23:=nn (fun hu=>k63 p21 hu p22)
   let p24:=fun hu=>k124 hu p23
   let p25:=fun hu=>k298 hu
   let p26:=nn (fun hu=>k33 hu p24 p25)
   let p27:=nn (fun hu=>k467 p15 hu a0 p26 a2)
   let p28:=fun hu=>k259 hu p27
   let p29:=fun hu=>k434 hu
   let p30:=nn (fun hu=>k3 hu p28 p29)
   let p31:=fun hu=>k204 p30 hu
   let p32:=fun hu=>k437 hu
   let p33:=nn (fun hu=>k60 p12 hu p32)
   let p34:=fun hu=>k230 hu p33
   let p35:=fun hu=>k82 p27 hu
   let p36:=nn (fun hu=>k28 p15 p35 hu)
   let p37:=fun hu=>k135 p36 hu
   k51 p31 p34 p37
  have k470:c 40 = 0 → c 18 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k463 hu a0 a1 a2)
   let p1:=fun hu=>k249 hu p0
   let p2:=fun hu=>k429 hu
   let p3:=nn (fun hu=>k24 p1 hu p2)
   let p4:=fun hu=>k129 hu p3
   let p5:=fun hu=>k140 hu p0
   let p6:=fun hu=>k145 hu p0
   let p7:=nn (fun hu=>k410 a0 p6 hu)
   let p8:=fun hu=>k44 p7 hu
   let p9:=fun hu=>k173 hu p0
   let p10:=fun hu=>k112 hu p7
   let p11:=nn (fun hu=>k15 p9 p10 hu)
   let p12:=fun hu=>k193 p11 hu
   let p13:=fun hu=>k342 hu p4 p5 p1 p8 p12
   let p14:=nn (fun hu=>k469 hu a0 a1 a2)
   let p15:=fun hu=>k139 p14 hu
   let p16:=nn (fun hu=>k34 p13 hu p15)
   let p17:=fun hu=>k236 hu p16
   let p18:=nn (fun hu=>k17 hu p17 p12)
   let p19:=fun hu=>k261 p18 hu
   let p20:=fun hu=>k90 p14 hu
   let p21:=nn (fun hu=>k40 p19 hu p20)
   let p22:=fun hu=>k171 hu p21
   let p23:=fun hu=>k435 hu
   let p24:=nn (fun hu=>k26 hu p22 p23)
   let p25:=fun hu=>k94 p24 hu
   let p26:=fun hu=>k223 p14 hu
   let p27:=nn (fun hu=>k37 p25 hu p26)
   let p28:=fun hu=>k76 hu p27
   let p29:=fun hu=>k430 hu
   let p30:=nn (fun hu=>k32 hu p28 p29)
   let p31:=fun hu=>k91 hu p30
   let p32:=fun hu=>k431 hu
   let p33:=nn (fun hu=>k21 p5 hu p32)
   let p34:=fun hu=>k101 hu p33
   let p35:=fun hu=>k307 hu
   let p36:=nn (fun hu=>k20 hu p34 p35)
   let p37:=fun hu=>k207 p36 hu
   let p38:=fun hu=>k439 hu
   let p39:=nn (fun hu=>k63 p37 hu p38)
   let p40:=fun hu=>k124 hu p39
   let p41:=fun hu=>k298 hu
   let p42:=nn (fun hu=>k33 hu p40 p41)
   let p43:=fun hu=>k180 p42 hu
   let p44:=fun hu=>k433 hu
   let p45:=nn (fun hu=>k55 p43 hu p44)
   let p46:=fun hu=>k118 hu p45
   let p47:=nn (fun hu=>k14 p31 p46 hu)
   let p48:=fun hu=>k211 p47 hu
   let p49:=fun hu=>k399 hu p25 p48 p22 p20
   let p50:=fun hu=>k232 hu p42
   let p51:=nn (fun hu=>k464 p47 p49 hu p50 a1)
   let p52:=fun hu=>k72 p14 hu
   let p53:=nn (fun hu=>k28 p49 hu p52)
   k82 p51 p53
  have k471:c 16 = 0 → c 2 ≠ 0 → c 26 ≠ 1 → c 10 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k100 a0 hu
   let p1:=fun hu=>k431 hu
   let p2:=nn (fun hu=>k21 p0 hu p1)
   let p3:=nn (fun hu=>k458 p2 hu a4)
   let p4:=fun hu=>k249 hu p3
   let p5:=fun hu=>k429 hu
   let p6:=nn (fun hu=>k24 p4 hu p5)
   let p7:=fun hu=>k129 hu p6
   let p8:=nn (fun hu=>k4 a1 p7 hu)
   let p9:=fun hu=>k215 p8 hu
   let p10:=nn (fun hu=>k34 hu a2 p9)
   let p11:=fun hu=>k137 hu p10
   let p12:=nn (fun hu=>k13 p11 hu a3)
   let p13:=fun hu=>k89 p12 hu
   let p14:=fun hu=>k131 hu a0
   let p15:=nn (fun hu=>k10 p14 a4 hu)
   let p16:=fun hu=>k190 p15 hu
   let p17:=nn (fun hu=>k342 p10 p7 p0 p4 p16 hu)
   let p18:=fun hu=>k263 p17 hu
   let p19:=nn (fun hu=>k40 hu p13 p18)
   let p20:=fun hu=>k167 hu p19
   let p21:=fun hu=>k173 hu p3
   let p22:=fun hu=>k178 p8 hu
   let p23:=nn (fun hu=>k15 p21 hu p22)
   let p24:=fun hu=>k112 p23 hu
   let p25:=nn (fun hu=>k41 hu p24 p16)
   let p26:=fun hu=>k238 p25 hu
   let p27:=fun hu=>k104 p17 hu
   let p28:=nn (fun hu=>k62 p26 hu p27)
   let p29:=fun hu=>k79 hu p28
   let p30:=fun hu=>k436 hu
   k25 p20 p29 p30
  have k472:c 23 = 2 → c 35 ≠ 0 → c 15 ≠ 0 → c 36 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k245 a0 hu
   let p1:=nn (fun hu=>k50 a1 hu p0)
   let p2:=fun hu=>k210 hu p1
   let p3:=fun hu=>k135 a0 hu
   let p4:=nn (fun hu=>k51 a3 hu p3)
   let p5:=fun hu=>k230 p4 hu
   let p6:=fun hu=>k437 hu
   let p7:=nn (fun hu=>k60 hu p5 p6)
   let p8:=fun hu=>k67 hu p7
   let p9:=fun hu=>k247 hu p4
   let p10:=fun hu=>k72 hu a0
   let p11:=fun hu=>k471 hu p8 p9 p10 a4
   let p12:=fun hu=>k307 hu
   let p13:=nn (fun hu=>k20 p11 hu p12)
   let p14:=fun hu=>k208 p13 hu
   let p15:=fun hu=>k439 hu
   let p16:=nn (fun hu=>k63 hu p14 p15)
   let p17:=fun hu=>k123 hu p16
   let p18:=fun hu=>k298 hu
   let p19:=nn (fun hu=>k33 p17 hu p18)
   let p20:=fun hu=>k181 p19 hu
   let p21:=fun hu=>k315 hu a2 p20
   let p22:=nn (fun hu=>k14 hu p2 p21)
   let p23:=fun hu=>k433 hu
   let p24:=nn (fun hu=>k55 hu p20 p23)
   k117 p22 p24
  have k473:c 37 ≠ 1 → c 29 ≠ 1 → c 35 ≠ 0 → c 15 ≠ 0 → c 23 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k433 hu
   let p1:=nn (fun hu=>k55 hu a0 p0)
   let p2:=fun hu=>k117 hu p1
   let p3:=fun hu=>k315 hu a3 a0
   let p4:=nn (fun hu=>k14 p2 hu p3)
   let p5:=fun hu=>k210 p4 hu
   let p6:=fun hu=>k92 p4 hu
   k440 a2 a4 p5 p6 p3 a1
  have k474:c 10 ≠ 2 → c 35 ≠ 0 → c 15 ≠ 0 → c 36 ≠ 0 → c 23 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k472 hu a1 a2 a3 a5
   let p1:=nn (fun hu=>k28 hu a4 p0)
   let p2:=fun hu=>k70 hu p1
   let p3:=nn (fun hu=>k13 p2 hu a0)
   let p4:=fun hu=>k89 p3 hu
   let p5:=nn (fun hu=>k473 hu p4 a1 a2 a4)
   let p6:=fun hu=>k181 hu p5
   let p7:=fun hu=>k298 hu
   let p8:=nn (fun hu=>k33 hu p6 p7)
   let p9:=fun hu=>k123 p8 hu
   let p10:=fun hu=>k439 hu
   let p11:=nn (fun hu=>k63 p9 hu p10)
   let p12:=fun hu=>k208 hu p11
   let p13:=fun hu=>k307 hu
   let p14:=nn (fun hu=>k20 hu p12 p13)
   let p15:=fun hu=>k138 p3 hu
   let p16:=nn (fun hu=>k471 p14 hu p15 a0 a5)
   let p17:=fun hu=>k67 p16 hu
   let p18:=fun hu=>k437 hu
   let p19:=nn (fun hu=>k60 p17 hu p18)
   let p20:=fun hu=>k230 hu p19
   let p21:=fun hu=>k213 p16 hu
   let p22:=nn (fun hu=>k34 p21 p15 hu)
   let p23:=fun hu=>k248 p22 hu
   k51 a3 p20 p23
  have k475:c 13 = 2 → c 44 ≠ 1 → c 12 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k104 a0 hu
   let p1:=nn (fun hu=>k62 hu a1 p0)
   let p2:=fun hu=>k238 hu p1
   let p3:=fun hu=>k193 hu a0
   let p4:=nn (fun hu=>k15 a2 hu p3)
   let p5:=fun hu=>k112 p4 hu
   k41 p2 p5 a3
  have k476:c 29 = 0 → c 19 ≠ 0 → c 12 ≠ 0 → c 30 ≠ 2 → c 17 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k429 hu
   let p1:=nn (fun hu=>k24 a1 hu p0)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k167 hu a0
   let p4:=fun hu=>k436 hu
   let p5:=nn (fun hu=>k25 p3 hu p4)
   let p6:=fun hu=>k79 p5 hu
   let p7:=fun hu=>k475 hu p6 a2 a3
   let p8:=fun hu=>k342 hu p2 a4 a1 a3 p7
   let p9:=fun hu=>k261 hu a0
   let p10:=nn (fun hu=>k17 p9 hu p7)
   let p11:=fun hu=>k236 p10 hu
   k34 p8 p11 a5
  have k477:c 25 = 0 → c 27 ≠ 2 → c 26 ≠ 2 → c 29 ≠ 2 → c 23 = 0 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k180 a0 hu
   let p1:=fun hu=>k433 hu
   let p2:=nn (fun hu=>k55 p0 hu p1)
   let p3:=fun hu=>k118 hu p2
   let p4:=fun hu=>k123 a0 hu
   let p5:=fun hu=>k439 hu
   let p6:=nn (fun hu=>k63 p4 hu p5)
   let p7:=fun hu=>k208 hu p6
   let p8:=fun hu=>k307 hu
   let p9:=nn (fun hu=>k20 hu p7 p8)
   let p10:=fun hu=>k100 p9 hu
   let p11:=fun hu=>k431 hu
   let p12:=nn (fun hu=>k21 p10 hu p11)
   let p13:=nn (fun hu=>k458 p12 hu a5)
   let p14:=fun hu=>k249 hu p13
   let p15:=fun hu=>k173 hu p13
   let p16:=fun hu=>k131 hu p9
   let p17:=nn (fun hu=>k10 p16 a5 hu)
   let p18:=fun hu=>k190 p17 hu
   let p19:=fun hu=>k476 hu p14 p15 p18 p10 a2
   let p20:=nn (fun hu=>k40 p19 hu a3)
   let p21:=fun hu=>k171 hu p20
   let p22:=fun hu=>k435 hu
   let p23:=nn (fun hu=>k26 hu p21 p22)
   let p24:=fun hu=>k94 p23 hu
   let p25:=nn (fun hu=>k399 a4 p24 hu p21 a3)
   let p26:=fun hu=>k211 hu p25
   let p27:=nn (fun hu=>k14 hu p3 p26)
   let p28:=nn (fun hu=>k37 p24 hu a1)
   let p29:=fun hu=>k76 hu p28
   let p30:=fun hu=>k430 hu
   let p31:=nn (fun hu=>k32 hu p29 p30)
   k91 p27 p31
  have k478:c 30 = 1 → c 27 ≠ 0 → c 17 ≠ 1 → c 10 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k112 hu a0
   let p1:=fun hu=>k239 a0 hu
   let p2:=nn (fun hu=>k460 a3 a1 hu p0 a2 p1)
   let p3:=fun hu=>k431 hu
   let p4:=nn (fun hu=>k21 hu a2 p3)
   let p5:=fun hu=>k140 p4 hu
   k447 p2 p0 p5
  have k479:c 30 ≠ 2 → c 27 ≠ 0 → c 17 ≠ 1 → c 10 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k478 hu a1 a2 a3
   let p1:=nn (fun hu=>k41 hu p0 a0)
   let p2:=fun hu=>k111 hu p1
   let p3:=fun hu=>k431 hu
   let p4:=nn (fun hu=>k21 hu a2 p3)
   let p5:=fun hu=>k140 p4 hu
   let p6:=fun hu=>k188 hu p1
   let p7:=fun hu=>k308 hu a2 p6
   let p8:=nn (fun hu=>k46 p5 hu p7)
   let p9:=fun hu=>k174 hu p8
   let p10:=nn (fun hu=>k15 p2 p9 hu)
   let p11:=fun hu=>k447 hu p9 p5
   let p12:=nn (fun hu=>k454 a3 a1 p11 p9 a0 hu a2)
   k193 p10 p12
  have k480:c 30 = 2 → c 40 ≠ 0 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k43 hu a0
   let p1:=fun hu=>k369 hu p0 a2
   let p2:=fun hu=>k285 a0 hu
   k58 a1 p1 p2
  have k481:c 17 ≠ 1 → c 10 = 2 → c 30 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k431 hu
   let p1:=nn (fun hu=>k21 hu a0 p0)
   let p2:=fun hu=>k100 hu p1
   let p3:=fun hu=>k307 hu
   let p4:=nn (fun hu=>k20 p2 hu p3)
   let p5:=fun hu=>k208 p4 hu
   let p6:=fun hu=>k439 hu
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k123 hu p7
   let p9:=fun hu=>k298 hu
   let p10:=nn (fun hu=>k33 p8 hu p9)
   let p11:=fun hu=>k181 p10 hu
   let p12:=fun hu=>k433 hu
   let p13:=nn (fun hu=>k55 hu p11 p12)
   let p14:=fun hu=>k117 hu p13
   let p15:=nn (fun hu=>k479 a2 hu a0 a1)
   let p16:=fun hu=>k75 hu p15
   let p17:=fun hu=>k430 hu
   let p18:=nn (fun hu=>k32 p16 hu p17)
   let p19:=fun hu=>k92 hu p18
   let p20:=nn (fun hu=>k14 p14 p19 hu)
   let p21:=nn (fun hu=>k315 p20 hu p11)
   let p22:=fun hu=>k64 p21 hu
   let p23:=nn (fun hu=>k453 p15 hu p14)
   let p24:=fun hu=>k121 hu p23
   let p25:=nn (fun hu=>k48 p22 p24 hu)
   let p26:=fun hu=>k107 hu p25
   let p27:=nn (fun hu=>k23 hu a3 p26)
   let p28:=fun hu=>k114 hu p27
   let p29:=fun hu=>k244 hu p23
   let p30:=fun hu=>k72 a1 hu
   let p31:=nn (fun hu=>k28 hu p29 p30)
   let p32:=fun hu=>k81 hu p31
   let p33:=fun hu=>k187 hu p25
   let p34:=nn (fun hu=>k6 p32 hu p33)
   let p35:=fun hu=>k281 p34 hu
   let p36:=fun hu=>k438 hu
   k18 p28 p35 p36
  have k482:c 10 = 2 → c 18 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k470 hu a1 a2
   let p1:=fun hu=>k480 hu p0 a2
   let p2:=nn (fun hu=>k481 hu a0 p1 a1)
   let p3:=fun hu=>k101 hu p2
   let p4:=fun hu=>k307 hu
   let p5:=nn (fun hu=>k20 hu p3 p4)
   let p6:=fun hu=>k207 p5 hu
   let p7:=fun hu=>k439 hu
   let p8:=nn (fun hu=>k63 p6 hu p7)
   let p9:=fun hu=>k124 hu p8
   let p10:=fun hu=>k298 hu
   let p11:=nn (fun hu=>k33 hu p9 p10)
   let p12:=fun hu=>k180 p11 hu
   let p13:=fun hu=>k433 hu
   let p14:=nn (fun hu=>k55 p12 hu p13)
   let p15:=fun hu=>k118 hu p14
   let p16:=fun hu=>k223 a0 hu
   let p17:=fun hu=>k139 a0 hu
   let p18:=fun hu=>k90 a0 hu
   let p19:=fun hu=>k477 p11 p16 p17 p18 hu a2
   let p20:=fun hu=>k72 a0 hu
   let p21:=nn (fun hu=>k28 p19 hu p20)
   let p22:=fun hu=>k82 hu p21
   let p23:=fun hu=>k232 hu p11
   let p24:=fun hu=>k464 hu p19 p22 p23 a1
   let p25:=nn (fun hu=>k14 hu p15 p24)
   let p26:=nn (fun hu=>k458 p2 hu a2)
   let p27:=fun hu=>k249 hu p26
   let p28:=fun hu=>k173 hu p26
   let p29:=fun hu=>k22 hu p2
   let p30:=fun hu=>k476 hu p27 p28 p1 p29 p17
   let p31:=nn (fun hu=>k40 p30 hu p18)
   let p32:=fun hu=>k171 hu p31
   let p33:=fun hu=>k435 hu
   let p34:=nn (fun hu=>k26 hu p32 p33)
   let p35:=fun hu=>k94 p34 hu
   let p36:=nn (fun hu=>k37 p35 hu p16)
   let p37:=fun hu=>k76 hu p36
   let p38:=fun hu=>k430 hu
   let p39:=nn (fun hu=>k32 hu p37 p38)
   k91 p25 p39
  have k483:c 23 = 1 → c 25 = 0 → c 10 ≠ 2 → c 18 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k29 hu a0
   let p1:=fun hu=>k82 hu a0
   k467 p0 p1 a2 a1 a3
  have k484:c 4 = 1 → c 25 = 0 → c 18 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k281 a0 hu
   let p1:=fun hu=>k438 hu
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k114 p2 hu
   let p4:=nn (fun hu=>k23 p3 a2 hu)
   let p5:=fun hu=>k482 hu a2 a3
   let p6:=fun hu=>k232 hu a1
   let p7:=fun hu=>k259 hu a0
   let p8:=fun hu=>k434 hu
   let p9:=nn (fun hu=>k3 hu p7 p8)
   let p10:=fun hu=>k204 p9 hu
   let p11:=fun hu=>k82 a0 hu
   let p12:=nn (fun hu=>k474 p5 hu p6 p10 p11 a3)
   let p13:=fun hu=>k120 hu p12
   let p14:=fun hu=>k7 a0 hu
   k415 p4 p13 p14 p0
  have k485:c 25 = 0 → c 18 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k482 hu a1 a2
   let p1:=fun hu=>k484 hu a0 a1 a2
   let p2:=nn (fun hu=>k467 hu p1 p0 a0 a1)
   let p3:=fun hu=>k243 p2 hu
   let p4:=fun hu=>k232 hu a0
   let p5:=fun hu=>k133 p2 hu
   let p6:=fun hu=>k483 hu a0 p0 a1
   k474 p0 p3 p4 p5 p6 a2
  have k486:c 35 ≠ 1 → c 23 = 0 → c 11 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k448 a1 hu a3 a0)
   k453 p0 a0 a2
  have k487:c 23 = 0 → c 23 ≠ 1 → c 18 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k485 hu a2 a3
   let p1:=fun hu=>k298 hu
   let p2:=nn (fun hu=>k33 p0 hu p1)
   let p3:=fun hu=>k181 p2 hu
   let p4:=fun hu=>k70 hu a0
   let p5:=fun hu=>k482 hu a2 a3
   let p6:=nn (fun hu=>k13 p4 hu p5)
   let p7:=fun hu=>k89 p6 hu
   let p8:=fun hu=>k243 a0 hu
   let p9:=nn (fun hu=>k473 p3 p7 p8 hu a1)
   let p10:=fun hu=>k64 p9 hu
   let p11:=fun hu=>k433 hu
   let p12:=nn (fun hu=>k55 hu p3 p11)
   let p13:=fun hu=>k117 hu p12
   let p14:=nn (fun hu=>k486 hu a0 p13 p5)
   let p15:=fun hu=>k121 hu p14
   let p16:=nn (fun hu=>k48 p10 p15 hu)
   let p17:=fun hu=>k107 hu p16
   let p18:=nn (fun hu=>k23 hu a2 p17)
   let p19:=fun hu=>k114 hu p18
   let p20:=fun hu=>k81 hu a0
   let p21:=fun hu=>k187 hu p16
   let p22:=nn (fun hu=>k6 p20 hu p21)
   let p23:=fun hu=>k281 p22 hu
   let p24:=fun hu=>k438 hu
   k18 p19 p23 p24
  have k488:c 32 = 2 → c 12 ≠ 0 → c 17 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k308 a0 a2 hu)
   let p1:=fun hu=>k188 p0 hu
   let p2:=fun hu=>k175 hu a0
   let p3:=nn (fun hu=>k15 a1 hu p2)
   let p4:=fun hu=>k112 p3 hu
   k41 p1 p4 a3
  have k489:c 12 ≠ 0 → c 2 ≠ 1 → c 17 ≠ 1 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k431 hu
   let p1:=nn (fun hu=>k21 hu a2 p0)
   let p2:=fun hu=>k140 p1 hu
   let p3:=fun hu=>k488 hu a0 a2 a3
   let p4:=nn (fun hu=>k46 p2 hu p3)
   let p5:=fun hu=>k174 hu p4
   let p6:=fun hu=>k447 hu p5 p2
   let p7:=nn (fun hu=>k4 p6 a1 hu)
   let p8:=nn (fun hu=>k15 a0 p5 hu)
   k178 p7 p8
  have k490:c 4 ≠ 1 → c 23 = 2 → c 23 ≠ 0 → c 17 ≠ 1 → c 11 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k450 a1 hu a0)
   let p1:=fun hu=>k229 p0 hu
   let p2:=fun hu=>k437 hu
   let p3:=nn (fun hu=>k60 p1 hu p2)
   let p4:=fun hu=>k68 hu p3
   let p5:=nn (fun hu=>k489 hu p4 a3 a5)
   let p6:=fun hu=>k111 p5 hu
   let p7:=nn (fun hu=>k41 p6 hu a5)
   let p8:=fun hu=>k16 p5 hu
   let p9:=fun hu=>k52 p0 hu
   let p10:=fun hu=>k431 hu
   let p11:=nn (fun hu=>k21 hu a3 p10)
   let p12:=fun hu=>k140 p11 hu
   let p13:=nn (fun hu=>k462 p8 p9 a4 a2 a0 a3 p12 hu)
   k239 p7 p13
  have k491:c 23 ≠ 1 → c 18 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k487 hu a0 a1 a2
   let p1:=nn (fun hu=>k28 p0 a0 hu)
   let p2:=fun hu=>k485 hu a1 a2
   let p3:=fun hu=>k298 hu
   let p4:=nn (fun hu=>k33 p2 hu p3)
   let p5:=fun hu=>k124 p4 hu
   let p6:=fun hu=>k439 hu
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k207 hu p7
   let p9:=fun hu=>k307 hu
   let p10:=nn (fun hu=>k20 p8 hu p9)
   let p11:=fun hu=>k101 p10 hu
   let p12:=fun hu=>k181 p4 hu
   let p13:=fun hu=>k433 hu
   let p14:=nn (fun hu=>k55 hu p12 p13)
   let p15:=fun hu=>k117 hu p14
   let p16:=fun hu=>k470 hu a1 a2
   let p17:=fun hu=>k480 hu p16 a2
   let p18:=nn (fun hu=>k490 hu p1 p0 p11 p15 p17)
   let p19:=fun hu=>k281 p18 hu
   let p20:=fun hu=>k438 hu
   let p21:=nn (fun hu=>k18 hu p19 p20)
   let p22:=fun hu=>k114 p21 hu
   let p23:=nn (fun hu=>k23 p22 a1 hu)
   let p24:=fun hu=>k83 hu p1
   let p25:=nn (fun hu=>k415 p23 hu p24 p19)
   let p26:=fun hu=>k120 p25 hu
   let p27:=fun hu=>k64 hu p25
   let p28:=fun hu=>k259 hu p18
   let p29:=fun hu=>k434 hu
   let p30:=nn (fun hu=>k3 hu p28 p29)
   let p31:=fun hu=>k204 p30 hu
   k472 p1 p26 p27 p31 a2
  have k492:c 12 = 0 → c 36 ≠ 1 → c 4 ≠ 1 → c 23 ≠ 0 → c 17 ≠ 1 → c 11 ≠ 0 → c 30 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k111 a0 hu
   let p1:=nn (fun hu=>k41 p0 hu a6)
   let p2:=fun hu=>k16 a0 hu
   let p3:=fun hu=>k173 a0 hu
   let p4:=nn (fun hu=>k462 p2 a1 a5 a3 a2 a4 p3 hu)
   k239 p1 p4
  have k493:c 18 ≠ 1 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k491 hu a0 a1)
   let p1:=fun hu=>k29 hu p0
   let p2:=fun hu=>k82 hu p0
   let p3:=fun hu=>k485 hu a0 a1
   let p4:=fun hu=>k298 hu
   let p5:=nn (fun hu=>k33 p3 hu p4)
   let p6:=fun hu=>k124 p5 hu
   let p7:=fun hu=>k439 hu
   let p8:=nn (fun hu=>k63 hu p6 p7)
   let p9:=fun hu=>k207 hu p8
   let p10:=fun hu=>k307 hu
   let p11:=nn (fun hu=>k20 p9 hu p10)
   let p12:=fun hu=>k101 p11 hu
   let p13:=fun hu=>k431 hu
   let p14:=nn (fun hu=>k21 hu p12 p13)
   let p15:=fun hu=>k140 p14 hu
   let p16:=fun hu=>k134 p0 hu
   let p17:=fun hu=>k181 p5 hu
   let p18:=fun hu=>k433 hu
   let p19:=nn (fun hu=>k55 hu p17 p18)
   let p20:=fun hu=>k117 hu p19
   let p21:=fun hu=>k470 hu a0 a1
   let p22:=fun hu=>k480 hu p21 a1
   let p23:=fun hu=>k492 hu p16 p2 p1 p12 p20 p22
   let p24:=fun hu=>k488 hu p23 p12 p22
   let p25:=nn (fun hu=>k46 p15 hu p24)
   let p26:=fun hu=>k174 hu p25
   let p27:=fun hu=>k455 hu p1 p2 p26 p22 p12 p15
   let p28:=nn (fun hu=>k462 p26 p16 p20 p1 p2 p12 p15 hu)
   let p29:=fun hu=>k103 hu p28
   let p30:=nn (fun hu=>k15 p23 p26 hu)
   let p31:=fun hu=>k193 p30 hu
   k17 p27 p29 p31
  have k494:c 17 ≠ 1 → c 30 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k431 hu
   let p1:=nn (fun hu=>k21 hu a0 p0)
   let p2:=fun hu=>k100 hu p1
   let p3:=fun hu=>k307 hu
   let p4:=nn (fun hu=>k20 p2 hu p3)
   let p5:=fun hu=>k208 p4 hu
   let p6:=fun hu=>k439 hu
   let p7:=nn (fun hu=>k63 hu p5 p6)
   let p8:=fun hu=>k123 hu p7
   let p9:=fun hu=>k298 hu
   let p10:=nn (fun hu=>k33 p8 hu p9)
   let p11:=fun hu=>k181 p10 hu
   let p12:=fun hu=>k433 hu
   let p13:=nn (fun hu=>k55 hu p11 p12)
   let p14:=fun hu=>k117 hu p13
   let p15:=fun hu=>k158 hu a2
   let p16:=fun hu=>k299 hu
   let p17:=nn (fun hu=>k5 hu p15 p16)
   let p18:=fun hu=>k265 p17 hu
   let p19:=fun hu=>k315 hu p18 p11
   let p20:=nn (fun hu=>k14 p14 hu p19)
   let p21:=fun hu=>k210 p20 hu
   let p22:=fun hu=>k453 hu p21 p14
   let p23:=fun hu=>k479 a1 p22 a0 hu
   let p24:=fun hu=>k486 p21 hu p14 p23
   let p25:=fun hu=>k106 a2 hu
   let p26:=fun hu=>k311 hu p19 p25 p18
   let p27:=nn (fun hu=>k50 p26 p21 hu)
   let p28:=fun hu=>k245 hu p27
   let p29:=nn (fun hu=>k28 p24 hu p28)
   let p30:=fun hu=>k82 hu p29
   let p31:=fun hu=>k140 p1 hu
   let p32:=fun hu=>k134 p29 hu
   let p33:=fun hu=>k492 hu p32 p30 p24 a0 p14 a1
   let p34:=fun hu=>k488 hu p33 a0 a1
   let p35:=nn (fun hu=>k46 p31 hu p34)
   let p36:=fun hu=>k174 hu p35
   let p37:=fun hu=>k455 hu p24 p30 p36 a1 a0 p31
   let p38:=nn (fun hu=>k462 p36 p32 p14 p24 p30 a0 p31 hu)
   let p39:=fun hu=>k103 hu p38
   let p40:=nn (fun hu=>k15 p33 p36 hu)
   let p41:=fun hu=>k193 p40 hu
   k17 p37 p39 p41
  have k495:c 23 = 1 → c 35 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k115 hu a2
   let p1:=fun hu=>k438 hu
   let p2:=nn (fun hu=>k18 hu p0 p1)
   let p3:=fun hu=>k280 hu p2
   let p4:=fun hu=>k82 hu a0
   let p5:=nn (fun hu=>k6 p3 p4 hu)
   let p6:=fun hu=>k244 a0 hu
   let p7:=nn (fun hu=>k50 hu p6 a1)
   let p8:=fun hu=>k120 hu p7
   let p9:=fun hu=>k106 a2 hu
   let p10:=nn (fun hu=>k48 p8 p9 hu)
   k187 p5 p10
  have k496:c 23 = 2 → c 16 = 0 → c 8 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k31 hu a0
   let p1:=nn (fun hu=>k491 p0 hu a2)
   let p2:=fun hu=>k115 hu p1
   let p3:=fun hu=>k438 hu
   let p4:=nn (fun hu=>k18 hu p2 p3)
   let p5:=fun hu=>k280 hu p4
   let p6:=fun hu=>k83 hu a0
   let p7:=nn (fun hu=>k6 p5 hu p6)
   let p8:=fun hu=>k259 hu p7
   let p9:=fun hu=>k434 hu
   let p10:=nn (fun hu=>k3 hu p8 p9)
   let p11:=fun hu=>k204 p10 hu
   let p12:=fun hu=>k135 a0 hu
   let p13:=nn (fun hu=>k51 p11 hu p12)
   let p14:=fun hu=>k247 hu p13
   let p15:=fun hu=>k72 hu a0
   let p16:=nn (fun hu=>k471 a1 hu p14 p15 a2)
   let p17:=fun hu=>k230 p13 hu
   let p18:=fun hu=>k437 hu
   let p19:=nn (fun hu=>k60 hu p17 p18)
   k67 p16 p19
  have k497:c 23 = 1 → c 19 ≠ 0 → c 12 ≠ 0 → c 30 ≠ 2 → c 18 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k494 hu a3 a4)
   let p1:=fun hu=>k22 hu p0
   let p2:=fun hu=>k101 hu p0
   let p3:=fun hu=>k307 hu
   let p4:=nn (fun hu=>k20 hu p2 p3)
   let p5:=fun hu=>k207 p4 hu
   let p6:=fun hu=>k439 hu
   let p7:=nn (fun hu=>k63 p5 hu p6)
   let p8:=fun hu=>k124 hu p7
   let p9:=fun hu=>k298 hu
   let p10:=nn (fun hu=>k33 hu p8 p9)
   let p11:=fun hu=>k180 p10 hu
   let p12:=fun hu=>k433 hu
   let p13:=nn (fun hu=>k55 p11 hu p12)
   let p14:=fun hu=>k118 hu p13
   let p15:=nn (fun hu=>k495 a0 hu a4)
   let p16:=fun hu=>k211 hu p15
   let p17:=nn (fun hu=>k14 hu p14 p16)
   let p18:=fun hu=>k91 p17 hu
   let p19:=fun hu=>k430 hu
   let p20:=nn (fun hu=>k32 p18 hu p19)
   let p21:=fun hu=>k76 p20 hu
   let p22:=fun hu=>k156 hu p15
   let p23:=nn (fun hu=>k37 hu p21 p22)
   let p24:=fun hu=>k221 hu p23
   let p25:=fun hu=>k71 hu a0
   let p26:=nn (fun hu=>k13 p24 p25 hu)
   let p27:=fun hu=>k139 p26 hu
   let p28:=fun hu=>k476 hu a1 a2 a3 p1 p27
   let p29:=fun hu=>k94 hu p23
   let p30:=fun hu=>k435 hu
   let p31:=nn (fun hu=>k26 p29 hu p30)
   let p32:=fun hu=>k171 p31 hu
   let p33:=fun hu=>k90 p26 hu
   k40 p28 p32 p33
  have k498:c 30 ≠ 2 → c 8 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k493 hu a1)
   let p1:=nn (fun hu=>k494 hu a0 p0)
   let p2:=fun hu=>k101 hu p1
   let p3:=fun hu=>k307 hu
   let p4:=nn (fun hu=>k20 hu p2 p3)
   let p5:=fun hu=>k207 p4 hu
   let p6:=fun hu=>k439 hu
   let p7:=nn (fun hu=>k63 p5 hu p6)
   let p8:=fun hu=>k124 hu p7
   let p9:=fun hu=>k298 hu
   let p10:=nn (fun hu=>k33 hu p8 p9)
   let p11:=nn (fun hu=>k458 p1 hu a1)
   let p12:=fun hu=>k249 hu p11
   let p13:=fun hu=>k173 hu p11
   let p14:=fun hu=>k497 hu p12 p13 a0 p0
   let p15:=fun hu=>k496 hu p4 a1
   let p16:=nn (fun hu=>k28 hu p14 p15)
   let p17:=fun hu=>k243 p16 hu
   let p18:=fun hu=>k158 hu p0
   let p19:=fun hu=>k299 hu
   let p20:=nn (fun hu=>k5 hu p18 p19)
   let p21:=fun hu=>k265 p20 hu
   let p22:=fun hu=>k133 p16 hu
   let p23:=nn (fun hu=>k474 hu p17 p21 p22 p14 a1)
   let p24:=fun hu=>k223 p23 hu
   let p25:=fun hu=>k139 p23 hu
   let p26:=fun hu=>k90 p23 hu
   k477 p10 p24 p25 p26 p16 a1
  have k499:c 8 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k498 hu a0)
   let p1:=fun hu=>k190 hu p0
   let p2:=nn (fun hu=>k10 hu a0 p1)
   let p3:=fun hu=>k131 p2 hu
   let p4:=fun hu=>k307 hu
   let p5:=nn (fun hu=>k20 p3 hu p4)
   let p6:=fun hu=>k208 p5 hu
   let p7:=fun hu=>k439 hu
   let p8:=nn (fun hu=>k63 hu p6 p7)
   let p9:=fun hu=>k123 hu p8
   let p10:=fun hu=>k298 hu
   let p11:=nn (fun hu=>k33 p9 hu p10)
   let p12:=nn (fun hu=>k493 hu a0)
   let p13:=fun hu=>k158 hu p12
   let p14:=fun hu=>k299 hu
   let p15:=nn (fun hu=>k5 hu p13 p14)
   let p16:=fun hu=>k265 p15 hu
   let p17:=nn (fun hu=>k480 p0 hu a0)
   let p18:=fun hu=>k267 hu p17
   let p19:=fun hu=>k432 hu
   let p20:=nn (fun hu=>k27 p18 hu p19)
   let p21:=fun hu=>k109 p20 hu
   let p22:=fun hu=>k240 p0 hu
   let p23:=nn (fun hu=>k62 hu p21 p22)
   let p24:=fun hu=>k145 p2 hu
   let p25:=nn (fun hu=>k446 p16 p23 hu p24)
   k181 p11 p25
  have k500:c 16 = 1 → False :=fun a0=>
   let p0:=fun hu=>k132 hu a0
   k499 p0
  have k501:c 32 = 1 → False :=fun a0=>
   let p0:=fun hu=>k146 hu a0
   k499 p0
  have k502:c 9 = 1 → False :=fun a0=>
   let p0:=fun hu=>k160 hu a0
   k499 p0
  have k503:c 30 = 1 → False :=fun a0=>
   let p0:=fun hu=>k44 a0 hu
   let p1:=fun hu=>k189 hu a0
   k498 p0 p1
  have k504:c 40 = 0 → False :=fun a0=>
   let p0:=fun hu=>k143 hu a0
   let p1:=fun hu=>k502 hu
   let p2:=fun hu=>k295 hu
   k12 p0 p1 p2
  have k505:c 16 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k500 hu
   let p1:=fun hu=>k307 hu
   k20 a0 p0 p1
  have k506:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k100 hu a0
   k505 p0
  have k507:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k207 hu a0
   k505 p0
  have k508:c 46 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k507 hu
   let p1:=fun hu=>k439 hu
   k63 p0 a0 p1
  have k509:c 25 = 1 → False :=fun a0=>
   let p0:=fun hu=>k124 a0 hu
   k508 p0
  have k510:c 25 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k509 hu
   let p1:=fun hu=>k298 hu
   k33 a0 p0 p1
  have k511:c 37 = 0 → False :=fun a0=>
   let p0:=fun hu=>k180 hu a0
   k510 p0
  have k512:c 15 = 0 → False :=fun a0=>
   let p0:=fun hu=>k232 a0 hu
   k510 p0
  have k513:c 37 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k511 hu
   let p1:=fun hu=>k433 hu
   k55 p0 a0 p1
  have k514:c 11 = 1 → False :=fun a0=>
   let p0:=fun hu=>k118 a0 hu
   k513 p0
  have k515:c 21 ≠ 1 → c 10 = 2 → c 23 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k514 hu
   let p1:=fun hu=>k435 hu
   let p2:=nn (fun hu=>k26 hu a0 p1)
   let p3:=fun hu=>k94 p2 hu
   let p4:=fun hu=>k90 a1 hu
   let p5:=nn (fun hu=>k399 a2 p3 hu a0 p4)
   let p6:=fun hu=>k211 hu p5
   let p7:=nn (fun hu=>k14 hu p0 p6)
   let p8:=fun hu=>k223 a1 hu
   let p9:=nn (fun hu=>k37 p3 hu p8)
   let p10:=fun hu=>k76 hu p9
   let p11:=fun hu=>k430 hu
   let p12:=nn (fun hu=>k32 hu p10 p11)
   k91 p7 p12
  have k516:c 30 = 2 → c 44 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=nn (fun hu=>k62 hu a1 p0)
   let p2:=fun hu=>k108 hu p1
   let p3:=fun hu=>k504 hu
   let p4:=fun hu=>k285 a0 hu
   let p5:=nn (fun hu=>k58 p3 hu p4)
   let p6:=fun hu=>k268 hu p5
   let p7:=fun hu=>k432 hu
   k27 p2 p6 p7
  have k517:c 10 = 2 → c 23 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k503 hu
   let p1:=nn (fun hu=>k515 hu a0 a1)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k90 a0 hu
   let p4:=nn (fun hu=>k40 hu p2 p3)
   let p5:=fun hu=>k167 hu p4
   let p6:=fun hu=>k436 hu
   let p7:=nn (fun hu=>k25 p5 hu p6)
   let p8:=fun hu=>k79 p7 hu
   let p9:=fun hu=>k516 hu p8
   let p10:=nn (fun hu=>k41 hu p0 p9)
   let p11:=fun hu=>k111 hu p10
   let p12:=fun hu=>k261 hu p4
   let p13:=fun hu=>k475 hu p8 p11 p9
   let p14:=nn (fun hu=>k17 p12 hu p13)
   let p15:=fun hu=>k192 hu p14
   let p16:=nn (fun hu=>k15 p11 p15 hu)
   let p17:=fun hu=>k506 hu
   let p18:=fun hu=>k139 a0 hu
   let p19:=nn (fun hu=>k476 p4 hu p11 p9 p17 p18)
   let p20:=fun hu=>k249 p19 hu
   let p21:=fun hu=>k501 hu
   let p22:=nn (fun hu=>k46 p20 p21 hu)
   k175 p16 p22
  have k518:c 29 = 0 → c 13 ≠ 2 → c 30 ≠ 2 → c 36 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k501 hu
   let p1:=fun hu=>k503 hu
   let p2:=nn (fun hu=>k41 hu p1 a2)
   let p3:=fun hu=>k111 hu p2
   let p4:=fun hu=>k261 hu a0
   let p5:=nn (fun hu=>k17 p4 hu a1)
   let p6:=fun hu=>k192 hu p5
   let p7:=nn (fun hu=>k15 p3 p6 hu)
   let p8:=fun hu=>k175 p7 hu
   let p9:=nn (fun hu=>k46 hu p0 p8)
   let p10:=fun hu=>k249 hu p9
   let p11:=fun hu=>k429 hu
   let p12:=nn (fun hu=>k24 p10 hu p11)
   let p13:=fun hu=>k129 hu p12
   let p14:=fun hu=>k178 hu p7
   let p15:=nn (fun hu=>k4 hu p13 p14)
   let p16:=fun hu=>k67 p15 hu
   let p17:=fun hu=>k506 hu
   let p18:=nn (fun hu=>k476 a0 p10 p3 a2 p17 hu)
   let p19:=fun hu=>k248 p18 hu
   let p20:=nn (fun hu=>k51 a3 hu p19)
   let p21:=fun hu=>k230 p20 hu
   let p22:=fun hu=>k437 hu
   k60 p16 p21 p22
  have k519:c 19 ≠ 0 → c 13 ≠ 2 → c 30 ≠ 2 → c 23 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k429 hu
   let p1:=nn (fun hu=>k24 a0 hu p0)
   let p2:=fun hu=>k129 hu p1
   let p3:=fun hu=>k506 hu
   let p4:=fun hu=>k342 hu p2 p3 a0 a2 a1
   let p5:=fun hu=>k70 hu a3
   let p6:=fun hu=>k517 hu a3
   let p7:=nn (fun hu=>k13 p5 hu p6)
   let p8:=fun hu=>k138 p7 hu
   let p9:=nn (fun hu=>k34 p4 p8 hu)
   let p10:=fun hu=>k215 hu p9
   let p11:=nn (fun hu=>k4 hu p2 p10)
   let p12:=fun hu=>k67 p11 hu
   let p13:=fun hu=>k133 a3 hu
   let p14:=fun hu=>k248 p9 hu
   let p15:=nn (fun hu=>k51 p13 hu p14)
   let p16:=fun hu=>k230 p15 hu
   let p17:=fun hu=>k437 hu
   k60 p12 p16 p17
  have k520:c 13 ≠ 2 → c 30 ≠ 2 → c 23 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k503 hu
   let p1:=nn (fun hu=>k41 hu p0 a1)
   let p2:=fun hu=>k111 hu p1
   let p3:=nn (fun hu=>k519 hu a0 a1 a2)
   let p4:=fun hu=>k249 p3 hu
   let p5:=fun hu=>k501 hu
   let p6:=nn (fun hu=>k46 p4 p5 hu)
   let p7:=fun hu=>k175 hu p6
   let p8:=nn (fun hu=>k15 p2 hu p7)
   let p9:=fun hu=>k192 p8 hu
   let p10:=nn (fun hu=>k17 hu p9 a0)
   let p11:=fun hu=>k235 p10 hu
   let p12:=fun hu=>k70 hu a2
   let p13:=fun hu=>k517 hu a2
   let p14:=nn (fun hu=>k13 p12 hu p13)
   let p15:=fun hu=>k138 p14 hu
   let p16:=fun hu=>k128 hu p3
   let p17:=fun hu=>k177 hu p8
   let p18:=nn (fun hu=>k4 p16 p17 hu)
   let p19:=fun hu=>k215 p18 hu
   k34 p11 p15 p19
  have k521:c 30 ≠ 2 → c 23 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k70 hu a1
   let p1:=fun hu=>k517 hu a1
   let p2:=nn (fun hu=>k13 p0 hu p1)
   let p3:=fun hu=>k89 p2 hu
   let p4:=nn (fun hu=>k520 hu a0 a1)
   let p5:=fun hu=>k263 p4 hu
   let p6:=nn (fun hu=>k40 hu p3 p5)
   let p7:=fun hu=>k167 hu p6
   let p8:=fun hu=>k503 hu
   let p9:=nn (fun hu=>k41 hu p8 a0)
   let p10:=fun hu=>k111 hu p9
   let p11:=nn (fun hu=>k475 p4 hu p10 a0)
   let p12:=fun hu=>k79 hu p11
   let p13:=fun hu=>k436 hu
   k25 p7 p12 p13
  have k522:c 23 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k521 hu a0)
   let p1:=nn (fun hu=>k516 p0 hu)
   let p2:=fun hu=>k103 hu p1
   let p3:=fun hu=>k79 hu p1
   let p4:=fun hu=>k436 hu
   let p5:=nn (fun hu=>k25 hu p3 p4)
   let p6:=fun hu=>k167 p5 hu
   let p7:=fun hu=>k70 hu a0
   let p8:=fun hu=>k517 hu a0
   let p9:=nn (fun hu=>k13 p7 hu p8)
   let p10:=fun hu=>k89 p9 hu
   let p11:=nn (fun hu=>k40 p6 p10 hu)
   let p12:=fun hu=>k263 hu p11
   let p13:=nn (fun hu=>k17 hu p2 p12)
   let p14:=fun hu=>k191 hu p13
   let p15:=fun hu=>k113 hu p0
   let p16:=nn (fun hu=>k15 p14 hu p15)
   let p17:=fun hu=>k177 hu p16
   let p18:=fun hu=>k235 p13 hu
   let p19:=fun hu=>k138 p9 hu
   let p20:=nn (fun hu=>k34 p18 p19 hu)
   let p21:=fun hu=>k215 hu p20
   let p22:=nn (fun hu=>k4 hu p17 p21)
   let p23:=fun hu=>k67 p22 hu
   let p24:=fun hu=>k133 a0 hu
   let p25:=fun hu=>k248 p20 hu
   let p26:=nn (fun hu=>k51 p24 hu p25)
   let p27:=fun hu=>k230 p26 hu
   let p28:=fun hu=>k437 hu
   k60 p23 p27 p28
  have k523:c 4 ≠ 1 → c 23 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k83 hu a1
   let p1:=nn (fun hu=>k6 hu a0 p0)
   let p2:=fun hu=>k280 p1 hu
   let p3:=fun hu=>k438 hu
   let p4:=nn (fun hu=>k18 p2 hu p3)
   let p5:=fun hu=>k30 hu a1
   let p6:=fun hu=>k72 hu a1
   let p7:=nn (fun hu=>k510 hu)
   let p8:=nn (fun hu=>k467 p5 a0 p6 p7 hu)
   k115 p4 p8
  have k524:c 26 = 0 → c 44 = 1 → c 10 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k79 hu a1
   let p1:=fun hu=>k436 hu
   let p2:=nn (fun hu=>k25 hu p0 p1)
   let p3:=fun hu=>k167 p2 hu
   let p4:=fun hu=>k137 hu a0
   let p5:=nn (fun hu=>k13 p4 hu a2)
   let p6:=fun hu=>k89 p5 hu
   let p7:=fun hu=>k235 hu a0
   let p8:=fun hu=>k103 hu a1
   let p9:=nn (fun hu=>k17 p7 p8 hu)
   let p10:=fun hu=>k263 p9 hu
   k40 p3 p6 p10
  have k525:c 30 = 2 → c 23 = 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k516 a0 hu)
   let p1:=fun hu=>k103 hu p0
   let p2:=fun hu=>k72 hu a1
   let p3:=fun hu=>k524 hu p0 p2
   let p4:=nn (fun hu=>k523 hu a1)
   let p5:=fun hu=>k259 hu p4
   let p6:=fun hu=>k434 hu
   let p7:=nn (fun hu=>k3 hu p5 p6)
   let p8:=fun hu=>k204 p7 hu
   let p9:=fun hu=>k135 a1 hu
   let p10:=nn (fun hu=>k51 p8 hu p9)
   let p11:=fun hu=>k247 hu p10
   let p12:=nn (fun hu=>k34 p3 p11 hu)
   let p13:=fun hu=>k237 hu p12
   let p14:=nn (fun hu=>k17 hu p1 p13)
   let p15:=fun hu=>k191 hu p14
   let p16:=fun hu=>k230 p10 hu
   let p17:=fun hu=>k437 hu
   let p18:=nn (fun hu=>k60 hu p16 p17)
   let p19:=fun hu=>k67 hu p18
   let p20:=fun hu=>k215 hu p12
   let p21:=nn (fun hu=>k4 p19 hu p20)
   let p22:=fun hu=>k177 p21 hu
   let p23:=fun hu=>k113 hu a0
   k15 p15 p22 p23
  have k526:c 2 = 1 → c 12 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k129 a0 hu
   let p1:=fun hu=>k429 hu
   let p2:=nn (fun hu=>k24 hu p0 p1)
   let p3:=fun hu=>k249 p2 hu
   let p4:=fun hu=>k501 hu
   let p5:=fun hu=>k177 a0 hu
   let p6:=nn (fun hu=>k15 a1 p5 hu)
   let p7:=fun hu=>k175 p6 hu
   k46 p3 p4 p7
  have k527:c 23 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k523 hu a0)
   let p1:=fun hu=>k259 hu p0
   let p2:=fun hu=>k434 hu
   let p3:=nn (fun hu=>k3 hu p1 p2)
   let p4:=fun hu=>k204 p3 hu
   let p5:=fun hu=>k135 a0 hu
   let p6:=nn (fun hu=>k51 p4 hu p5)
   let p7:=fun hu=>k247 hu p6
   let p8:=fun hu=>k230 p6 hu
   let p9:=fun hu=>k437 hu
   let p10:=nn (fun hu=>k60 hu p8 p9)
   let p11:=fun hu=>k67 hu p10
   let p12:=fun hu=>k503 hu
   let p13:=fun hu=>k525 hu a0
   let p14:=nn (fun hu=>k41 hu p12 p13)
   let p15:=fun hu=>k111 hu p14
   let p16:=fun hu=>k526 hu p15
   let p17:=nn (fun hu=>k4 p11 p16 hu)
   let p18:=fun hu=>k215 p17 hu
   let p19:=nn (fun hu=>k34 hu p7 p18)
   let p20:=fun hu=>k235 hu p19
   let p21:=fun hu=>k178 p17 hu
   let p22:=nn (fun hu=>k15 p15 hu p21)
   let p23:=fun hu=>k192 p22 hu
   let p24:=nn (fun hu=>k17 p20 p23 hu)
   let p25:=fun hu=>k238 p14 hu
   let p26:=fun hu=>k72 hu a0
   let p27:=fun hu=>k524 p19 hu p26
   let p28:=nn (fun hu=>k62 p25 p27 hu)
   k104 p24 p28
  have k528:c 23 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k522 hu
   let p1:=fun hu=>k527 hu
   k28 p0 a0 p1
  have k529:c 10 = 1 → False :=fun a0=>
   let p0:=fun hu=>k71 a0 hu
   k528 p0
  have k530:c 4 = 1 → False :=fun a0=>
   let p0:=fun hu=>k82 a0 hu
   k528 p0
  have k531:c 10 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k514 hu
   let p1:=nn (fun hu=>k528 hu)
   let p2:=fun hu=>k522 hu
   let p3:=fun hu=>k530 hu
   let p4:=nn (fun hu=>k510 hu)
   let p5:=nn (fun hu=>k467 p2 p3 a0 p4 hu)
   let p6:=nn (fun hu=>k495 p1 hu p5)
   let p7:=fun hu=>k211 hu p6
   let p8:=nn (fun hu=>k14 hu p0 p7)
   let p9:=fun hu=>k91 p8 hu
   let p10:=fun hu=>k529 hu
   let p11:=nn (fun hu=>k13 hu p10 a0)
   let p12:=fun hu=>k221 p11 hu
   let p13:=fun hu=>k156 hu p6
   let p14:=nn (fun hu=>k37 p12 hu p13)
   let p15:=fun hu=>k76 hu p14
   let p16:=fun hu=>k430 hu
   k32 p9 p15 p16
  have k532:c 29 = 2 → False :=fun a0=>
   let p0:=fun hu=>k90 hu a0
   k531 p0
  have k533:c 27 = 2 → False :=fun a0=>
   let p0:=fun hu=>k223 hu a0
   k531 p0
  have k534:c 11 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k528 hu)
   let p1:=fun hu=>k211 a0 hu
   let p2:=fun hu=>k522 hu
   let p3:=fun hu=>k530 hu
   let p4:=fun hu=>k512 hu
   let p5:=nn (fun hu=>k464 a0 p2 p3 p4 hu)
   k495 p0 p1 p5
  have k535:c 11 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k514 hu
   let p1:=fun hu=>k534 hu
   k14 a0 p0 p1
  have k536:c 24 = 0 → False :=fun a0=>
   let p0:=fun hu=>k91 hu a0
   k535 p0
  have k537:c 24 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k536 hu
   let p1:=fun hu=>k430 hu
   k32 p0 a0 p1
  have k538:c 27 = 1 → False :=fun a0=>
   let p0:=fun hu=>k76 hu a0
   k537 p0
  have k539:c 27 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k538 hu
   let p1:=fun hu=>k533 hu
   k37 a0 p0 p1
  have k540:c 21 = 0 → False :=fun a0=>
   let p0:=fun hu=>k94 a0 hu
   k539 p0
  have k541:c 21 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k540 hu
   let p1:=fun hu=>k435 hu
   k26 p0 a0 p1
  have k542:c 29 = 1 → False :=fun a0=>
   let p0:=fun hu=>k171 hu a0
   k541 p0
  have k543:c 29 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k542 hu
   let p1:=fun hu=>k532 hu
   k40 a0 p0 p1
  have k544:c 20 = 0 → False :=fun a0=>
   let p0:=fun hu=>k167 a0 hu
   k543 p0
  have k545:c 13 = 0 → False :=fun a0=>
   let p0:=fun hu=>k261 a0 hu
   k543 p0
  have k546:c 20 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k544 hu
   let p1:=fun hu=>k436 hu
   k25 p0 a0 p1
  have k547:c 44 = 1 → False :=fun a0=>
   let p0:=fun hu=>k79 hu a0
   k546 p0
  have k548:c 30 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k516 a0 hu)
   k547 p0
  have k549:c 30 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k503 hu
   let p1:=fun hu=>k548 hu
   k41 a0 p0 p1
  have k550:c 44 = 0 → False :=fun a0=>
   let p0:=fun hu=>k238 hu a0
   k549 p0
  have k551:c 13 ≠ 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k543 hu)
   let p1:=fun hu=>k548 hu
   let p2:=nn (fun hu=>k518 p0 a0 p1 hu)
   let p3:=nn (fun hu=>k531 hu)
   let p4:=fun hu=>k522 hu
   let p5:=fun hu=>k545 hu
   let p6:=nn (fun hu=>k17 p5 hu a0)
   let p7:=fun hu=>k236 p6 hu
   let p8:=nn (fun hu=>k317 p3 p4 p7 hu)
   k53 p2 p8
  have k552:c 44 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k550 hu
   let p1:=fun hu=>k547 hu
   k62 p0 p1 a0
  have k553:False :=
   let p0:=nn (fun hu=>k551 hu)
   let p1:=nn (fun hu=>k552 hu)
   k104 p0 p1
  exact k553
