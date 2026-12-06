import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27616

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

end PEqualNP.Outside.L_lib_27616

open PEqualNP.Outside.L_lib_27616 in
theorem PEqualNP.Outside.L_lib_27616 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 3), (0, 47), (0, 49), (1, 3), (1, 14), (1, 30), (2, 7), (2, 14), (2, 29), (2, 39), (3, 30), (4, 17), (4, 21), (4, 31), (4, 38), (5, 15), (5, 21), (5, 28), (5, 38), (6, 23), (6, 36), (6, 51), (7, 8), (7, 11), (7, 32), (8, 44), (8, 46), (9, 36), (9, 45), (9, 51), (10, 16), (10, 45), (10, 46), (11, 29), (11, 46), (12, 34), (12, 42), (12, 47), (13, 31), (13, 33), (13, 48), (13, 50), (14, 32), (14, 43), (15, 45), (15, 46), (16, 20), (16, 24), (16, 40), (17, 26), (17, 32), (17, 43), (18, 19), (18, 29), (18, 39), (18, 41), (19, 31), (19, 33), (19, 38), (20, 33), (20, 42), (20, 48), (21, 43), (21, 45), (22, 46), (22, 48), (22, 50), (23, 24), (23, 25), (23, 36), (24, 42), (24, 43), (25, 45), (25, 51), (26, 31), (26, 44), (26, 50), (27, 34), (27, 42), (27, 49), (28, 41), (28, 46), (29, 37), (30, 42), (32, 44), (33, 39), (34, 47), (34, 49), (35, 44), (35, 46), (35, 50), (36, 45), (37, 41), (37, 46), (38, 41), (39, 42), (40, 46), (40, 48), (47, 49)] →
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
  have h_uv := (peel h0_cur).1
  let c : ℕ → Fin 3 := fun n => perm (col0 9) (col0 45) (col0 n)
  have h : ∀ e ∈ [(0, 3), (0, 47), (0, 49), (1, 3), (1, 14), (1, 30), (2, 7), (2, 14), (2, 29), (2, 39), (3, 30), (4, 17), (4, 21), (4, 31), (4, 38), (5, 15), (5, 21), (5, 28), (5, 38), (6, 23), (6, 36), (6, 51), (7, 8), (7, 11), (7, 32), (8, 44), (8, 46), (9, 36), (9, 45), (9, 51), (10, 16), (10, 45), (10, 46), (11, 29), (11, 46), (12, 34), (12, 42), (12, 47), (13, 31), (13, 33), (13, 48), (13, 50), (14, 32), (14, 43), (15, 45), (15, 46), (16, 20), (16, 24), (16, 40), (17, 26), (17, 32), (17, 43), (18, 19), (18, 29), (18, 39), (18, 41), (19, 31), (19, 33), (19, 38), (20, 33), (20, 42), (20, 48), (21, 43), (21, 45), (22, 46), (22, 48), (22, 50), (23, 24), (23, 25), (23, 36), (24, 42), (24, 43), (25, 45), (25, 51), (26, 31), (26, 44), (26, 50), (27, 34), (27, 42), (27, 49), (28, 41), (28, 46), (29, 37), (30, 42), (32, 44), (33, 39), (34, 47), (34, 49), (35, 44), (35, 46), (35, 50), (36, 45), (37, 41), (37, 46), (38, 41), (39, 42), (40, 46), (40, 48), (47, 49)], c e.1 ≠ c e.2 :=
    fun e he heq => h0 e he (perm_inj (col0 9) (col0 45) h_uv (col0 e.1) (col0 e.2) heq)
  have cu0 : c 9 = 0 := perm_left (col0 9) (col0 45)
  have cv0 : c 45 = 1 := perm_right (col0 9) (col0 45) h_uv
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
  have ⟨_, h⟩ := peel h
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
  have ⟨e92, h⟩ := peel h
  have ⟨e93, h⟩ := peel h
  have ⟨e94, h⟩ := peel h
  have ⟨e95, h⟩ := peel h
  have ⟨e96, h⟩ := peel h
  have ⟨e97, h⟩ := peel h
  have e98 := (peel h).1
  have k0 : c 9 ≠ 0 → False := fun h => h cu0
  have k1 : c 45 ≠ 1 → False := fun h => h cv0
  have k2 : c 0 ≠ 0 → c 0 ≠ 1 → c 0 ≠ 2 → False := fun h0 h1 h2 => fc (c 0) h0 h1 h2
  have k3 : c 1 ≠ 0 → c 1 ≠ 1 → c 1 ≠ 2 → False := fun h0 h1 h2 => fc (c 1) h0 h1 h2
  have k4 : c 2 ≠ 0 → c 2 ≠ 1 → c 2 ≠ 2 → False := fun h0 h1 h2 => fc (c 2) h0 h1 h2
  have k5 : c 2 = 0 → c 2 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k6 : c 2 = 1 → c 2 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k7 : c 3 ≠ 0 → c 3 ≠ 1 → c 3 ≠ 2 → False := fun h0 h1 h2 => fc (c 3) h0 h1 h2
  have k8 : c 4 ≠ 0 → c 4 ≠ 1 → c 4 ≠ 2 → False := fun h0 h1 h2 => fc (c 4) h0 h1 h2
  have k9 : c 4 = 0 → c 4 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k10 : c 4 = 0 → c 4 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k11 : c 4 = 1 → c 4 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k12 : c 5 ≠ 0 → c 5 ≠ 1 → c 5 ≠ 2 → False := fun h0 h1 h2 => fc (c 5) h0 h1 h2
  have k13 : c 5 = 0 → c 5 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k14 : c 5 = 0 → c 5 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k15 : c 5 = 1 → c 5 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k16 : c 6 ≠ 0 → c 6 ≠ 1 → c 6 ≠ 2 → False := fun h0 h1 h2 => fc (c 6) h0 h1 h2
  have k17 : c 7 ≠ 0 → c 7 ≠ 1 → c 7 ≠ 2 → False := fun h0 h1 h2 => fc (c 7) h0 h1 h2
  have k18 : c 7 = 0 → c 7 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k19 : c 7 = 0 → c 7 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k20 : c 7 = 1 → c 7 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k21 : c 8 ≠ 0 → c 8 ≠ 1 → c 8 ≠ 2 → False := fun h0 h1 h2 => fc (c 8) h0 h1 h2
  have k22 : c 8 = 0 → c 8 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k23 : c 10 ≠ 0 → c 10 ≠ 1 → c 10 ≠ 2 → False := fun h0 h1 h2 => fc (c 10) h0 h1 h2
  have k24 : c 11 ≠ 0 → c 11 ≠ 1 → c 11 ≠ 2 → False := fun h0 h1 h2 => fc (c 11) h0 h1 h2
  have k25 : c 12 ≠ 0 → c 12 ≠ 1 → c 12 ≠ 2 → False := fun h0 h1 h2 => fc (c 12) h0 h1 h2
  have k26 : c 13 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → False := fun h0 h1 h2 => fc (c 13) h0 h1 h2
  have k27 : c 13 = 0 → c 13 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k28 : c 13 = 0 → c 13 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k29 : c 13 = 1 → c 13 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k30 : c 14 ≠ 0 → c 14 ≠ 1 → c 14 ≠ 2 → False := fun h0 h1 h2 => fc (c 14) h0 h1 h2
  have k31 : c 14 = 0 → c 14 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k32 : c 14 = 0 → c 14 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k33 : c 14 = 1 → c 14 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k34 : c 15 ≠ 0 → c 15 ≠ 1 → c 15 ≠ 2 → False := fun h0 h1 h2 => fc (c 15) h0 h1 h2
  have k35 : c 16 ≠ 0 → c 16 ≠ 1 → c 16 ≠ 2 → False := fun h0 h1 h2 => fc (c 16) h0 h1 h2
  have k36 : c 16 = 0 → c 16 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k37 : c 17 ≠ 0 → c 17 ≠ 1 → c 17 ≠ 2 → False := fun h0 h1 h2 => fc (c 17) h0 h1 h2
  have k38 : c 17 = 0 → c 17 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k39 : c 17 = 0 → c 17 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k40 : c 17 = 1 → c 17 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k41 : c 18 ≠ 0 → c 18 ≠ 1 → c 18 ≠ 2 → False := fun h0 h1 h2 => fc (c 18) h0 h1 h2
  have k42 : c 18 = 0 → c 18 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k43 : c 18 = 0 → c 18 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k44 : c 19 ≠ 0 → c 19 ≠ 1 → c 19 ≠ 2 → False := fun h0 h1 h2 => fc (c 19) h0 h1 h2
  have k45 : c 19 = 0 → c 19 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k46 : c 20 ≠ 0 → c 20 ≠ 1 → c 20 ≠ 2 → False := fun h0 h1 h2 => fc (c 20) h0 h1 h2
  have k47 : c 20 = 0 → c 20 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k48 : c 21 ≠ 0 → c 21 ≠ 1 → c 21 ≠ 2 → False := fun h0 h1 h2 => fc (c 21) h0 h1 h2
  have k49 : c 22 ≠ 0 → c 22 ≠ 1 → c 22 ≠ 2 → False := fun h0 h1 h2 => fc (c 22) h0 h1 h2
  have k50 : c 23 ≠ 0 → c 23 ≠ 1 → c 23 ≠ 2 → False := fun h0 h1 h2 => fc (c 23) h0 h1 h2
  have k51 : c 24 ≠ 0 → c 24 ≠ 1 → c 24 ≠ 2 → False := fun h0 h1 h2 => fc (c 24) h0 h1 h2
  have k52 : c 25 ≠ 0 → c 25 ≠ 1 → c 25 ≠ 2 → False := fun h0 h1 h2 => fc (c 25) h0 h1 h2
  have k53 : c 26 ≠ 0 → c 26 ≠ 1 → c 26 ≠ 2 → False := fun h0 h1 h2 => fc (c 26) h0 h1 h2
  have k54 : c 26 = 0 → c 26 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k55 : c 26 = 0 → c 26 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k56 : c 26 = 1 → c 26 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k57 : c 27 ≠ 0 → c 27 ≠ 1 → c 27 ≠ 2 → False := fun h0 h1 h2 => fc (c 27) h0 h1 h2
  have k58 : c 28 ≠ 0 → c 28 ≠ 1 → c 28 ≠ 2 → False := fun h0 h1 h2 => fc (c 28) h0 h1 h2
  have k59 : c 29 ≠ 0 → c 29 ≠ 1 → c 29 ≠ 2 → False := fun h0 h1 h2 => fc (c 29) h0 h1 h2
  have k60 : c 29 = 0 → c 29 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k61 : c 29 = 1 → c 29 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k62 : c 30 ≠ 0 → c 30 ≠ 1 → c 30 ≠ 2 → False := fun h0 h1 h2 => fc (c 30) h0 h1 h2
  have k63 : c 31 ≠ 0 → c 31 ≠ 1 → c 31 ≠ 2 → False := fun h0 h1 h2 => fc (c 31) h0 h1 h2
  have k64 : c 31 = 0 → c 31 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k65 : c 31 = 0 → c 31 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k66 : c 31 = 1 → c 31 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k67 : c 32 ≠ 0 → c 32 ≠ 1 → c 32 ≠ 2 → False := fun h0 h1 h2 => fc (c 32) h0 h1 h2
  have k68 : c 32 = 0 → c 32 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k69 : c 33 ≠ 0 → c 33 ≠ 1 → c 33 ≠ 2 → False := fun h0 h1 h2 => fc (c 33) h0 h1 h2
  have k70 : c 33 = 0 → c 33 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k71 : c 34 ≠ 0 → c 34 ≠ 1 → c 34 ≠ 2 → False := fun h0 h1 h2 => fc (c 34) h0 h1 h2
  have k72 : c 35 ≠ 0 → c 35 ≠ 1 → c 35 ≠ 2 → False := fun h0 h1 h2 => fc (c 35) h0 h1 h2
  have k73 : c 35 = 0 → c 35 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k74 : c 36 ≠ 0 → c 36 ≠ 1 → c 36 ≠ 2 → False := fun h0 h1 h2 => fc (c 36) h0 h1 h2
  have k75 : c 37 ≠ 0 → c 37 ≠ 1 → c 37 ≠ 2 → False := fun h0 h1 h2 => fc (c 37) h0 h1 h2
  have k76 : c 38 ≠ 0 → c 38 ≠ 1 → c 38 ≠ 2 → False := fun h0 h1 h2 => fc (c 38) h0 h1 h2
  have k77 : c 38 = 1 → c 38 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k78 : c 39 ≠ 0 → c 39 ≠ 1 → c 39 ≠ 2 → False := fun h0 h1 h2 => fc (c 39) h0 h1 h2
  have k79 : c 39 = 0 → c 39 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k80 : c 39 = 0 → c 39 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k81 : c 39 = 1 → c 39 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k82 : c 40 ≠ 0 → c 40 ≠ 1 → c 40 ≠ 2 → False := fun h0 h1 h2 => fc (c 40) h0 h1 h2
  have k83 : c 40 = 1 → c 40 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k84 : c 41 ≠ 0 → c 41 ≠ 1 → c 41 ≠ 2 → False := fun h0 h1 h2 => fc (c 41) h0 h1 h2
  have k85 : c 42 ≠ 0 → c 42 ≠ 1 → c 42 ≠ 2 → False := fun h0 h1 h2 => fc (c 42) h0 h1 h2
  have k86 : c 42 = 0 → c 42 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k87 : c 42 = 0 → c 42 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k88 : c 42 = 1 → c 42 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k89 : c 43 ≠ 0 → c 43 ≠ 1 → c 43 ≠ 2 → False := fun h0 h1 h2 => fc (c 43) h0 h1 h2
  have k90 : c 43 = 0 → c 43 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k91 : c 43 = 1 → c 43 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k92 : c 44 ≠ 0 → c 44 ≠ 1 → c 44 ≠ 2 → False := fun h0 h1 h2 => fc (c 44) h0 h1 h2
  have k93 : c 44 = 1 → c 44 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k94 : c 46 ≠ 0 → c 46 ≠ 1 → c 46 ≠ 2 → False := fun h0 h1 h2 => fc (c 46) h0 h1 h2
  have k95 : c 46 = 0 → c 46 = 1 → False := fun h1 h2 => ne01 (h1.symm.trans h2)
  have k96 : c 46 = 0 → c 46 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k97 : c 46 = 1 → c 46 = 2 → False := fun h1 h2 => ne12 (h1.symm.trans h2)
  have k98 : c 47 ≠ 0 → c 47 ≠ 1 → c 47 ≠ 2 → False := fun h0 h1 h2 => fc (c 47) h0 h1 h2
  have k99 : c 48 ≠ 0 → c 48 ≠ 1 → c 48 ≠ 2 → False := fun h0 h1 h2 => fc (c 48) h0 h1 h2
  have k100 : c 48 = 0 → c 48 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k101 : c 49 ≠ 0 → c 49 ≠ 1 → c 49 ≠ 2 → False := fun h0 h1 h2 => fc (c 49) h0 h1 h2
  have k102 : c 50 ≠ 0 → c 50 ≠ 1 → c 50 ≠ 2 → False := fun h0 h1 h2 => fc (c 50) h0 h1 h2
  have k103 : c 50 = 0 → c 50 = 2 → False := fun h1 h2 => ne02 (h1.symm.trans h2)
  have k104 : c 51 ≠ 0 → c 51 ≠ 1 → c 51 ≠ 2 → False := fun h0 h1 h2 => fc (c 51) h0 h1 h2
  have k105 : c 40 = 0 → c 48 = 0 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k106 : c 40 = 1 → c 48 = 1 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k107 : c 40 = 2 → c 48 = 2 → False := fun hu hv => e97 (hu.trans hv.symm)
  have k108 : c 4 = 0 → c 38 = 0 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k109 : c 4 = 1 → c 38 = 1 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k110 : c 4 = 2 → c 38 = 2 → False := fun hu hv => e14 (hu.trans hv.symm)
  have k111 : c 24 = 0 → c 43 = 0 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k112 : c 24 = 1 → c 43 = 1 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k113 : c 24 = 2 → c 43 = 2 → False := fun hu hv => e71 (hu.trans hv.symm)
  have k114 : c 24 = 0 → c 42 = 0 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k115 : c 24 = 1 → c 42 = 1 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k116 : c 24 = 2 → c 42 = 2 → False := fun hu hv => e70 (hu.trans hv.symm)
  have k117 : c 21 = 1 → c 45 = 1 → False := fun hu hv => e63 (hu.trans hv.symm)
  have k118 : c 0 = 0 → c 49 = 0 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k119 : c 0 = 1 → c 49 = 1 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k120 : c 0 = 2 → c 49 = 2 → False := fun hu hv => e2 (hu.trans hv.symm)
  have k121 : c 15 = 1 → c 45 = 1 → False := fun hu hv => e44 (hu.trans hv.symm)
  have k122 : c 4 = 0 → c 17 = 0 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k123 : c 4 = 1 → c 17 = 1 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k124 : c 4 = 2 → c 17 = 2 → False := fun hu hv => e11 (hu.trans hv.symm)
  have k125 : c 4 = 0 → c 21 = 0 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k126 : c 4 = 2 → c 21 = 2 → False := fun hu hv => e12 (hu.trans hv.symm)
  have k127 : c 19 = 0 → c 38 = 0 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k128 : c 19 = 1 → c 38 = 1 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k129 : c 19 = 2 → c 38 = 2 → False := fun hu hv => e58 (hu.trans hv.symm)
  have k130 : c 0 = 0 → c 47 = 0 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k131 : c 0 = 1 → c 47 = 1 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k132 : c 0 = 2 → c 47 = 2 → False := fun hu hv => e1 (hu.trans hv.symm)
  have k133 : c 14 = 0 → c 43 = 0 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k134 : c 14 = 1 → c 43 = 1 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k135 : c 14 = 2 → c 43 = 2 → False := fun hu hv => e43 (hu.trans hv.symm)
  have k136 : c 26 = 0 → c 44 = 0 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k137 : c 26 = 1 → c 44 = 1 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k138 : c 26 = 2 → c 44 = 2 → False := fun hu hv => e75 (hu.trans hv.symm)
  have k139 : c 29 = 0 → c 37 = 0 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k140 : c 29 = 1 → c 37 = 1 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k141 : c 29 = 2 → c 37 = 2 → False := fun hu hv => e82 (hu.trans hv.symm)
  have k142 : c 13 = 0 → c 31 = 0 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k143 : c 13 = 1 → c 31 = 1 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k144 : c 13 = 2 → c 31 = 2 → False := fun hu hv => e38 (hu.trans hv.symm)
  have k145 : c 18 = 0 → c 39 = 0 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k146 : c 18 = 1 → c 39 = 1 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k147 : c 18 = 2 → c 39 = 2 → False := fun hu hv => e54 (hu.trans hv.symm)
  have k148 : c 23 = 0 → c 25 = 0 → False := fun hu hv => e68 (hu.trans hv.symm)
  have k149 : c 12 = 0 → c 34 = 0 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k150 : c 12 = 1 → c 34 = 1 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k151 : c 12 = 2 → c 34 = 2 → False := fun hu hv => e35 (hu.trans hv.symm)
  have k152 : c 16 = 0 → c 24 = 0 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k153 : c 16 = 1 → c 24 = 1 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k154 : c 16 = 2 → c 24 = 2 → False := fun hu hv => e47 (hu.trans hv.symm)
  have k155 : c 2 = 0 → c 39 = 0 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k156 : c 2 = 1 → c 39 = 1 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k157 : c 2 = 2 → c 39 = 2 → False := fun hu hv => e9 (hu.trans hv.symm)
  have k158 : c 33 = 0 → c 39 = 0 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k159 : c 33 = 1 → c 39 = 1 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k160 : c 33 = 2 → c 39 = 2 → False := fun hu hv => e85 (hu.trans hv.symm)
  have k161 : c 39 = 0 → c 42 = 0 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k162 : c 39 = 1 → c 42 = 1 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k163 : c 39 = 2 → c 42 = 2 → False := fun hu hv => e95 (hu.trans hv.symm)
  have k164 : c 5 = 0 → c 28 = 0 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k165 : c 5 = 1 → c 28 = 1 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k166 : c 5 = 2 → c 28 = 2 → False := fun hu hv => e17 (hu.trans hv.symm)
  have k167 : c 40 = 0 → c 46 = 0 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k168 : c 40 = 1 → c 46 = 1 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k169 : c 40 = 2 → c 46 = 2 → False := fun hu hv => e96 (hu.trans hv.symm)
  have k170 : c 20 = 0 → c 42 = 0 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k171 : c 20 = 1 → c 42 = 1 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k172 : c 20 = 2 → c 42 = 2 → False := fun hu hv => e60 (hu.trans hv.symm)
  have k173 : c 15 = 0 → c 46 = 0 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k174 : c 15 = 2 → c 46 = 2 → False := fun hu hv => e45 (hu.trans hv.symm)
  have k175 : c 19 = 0 → c 33 = 0 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k176 : c 19 = 1 → c 33 = 1 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k177 : c 19 = 2 → c 33 = 2 → False := fun hu hv => e57 (hu.trans hv.symm)
  have k178 : c 17 = 0 → c 26 = 0 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k179 : c 17 = 1 → c 26 = 1 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k180 : c 17 = 2 → c 26 = 2 → False := fun hu hv => e49 (hu.trans hv.symm)
  have k181 : c 1 = 0 → c 3 = 0 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k182 : c 1 = 1 → c 3 = 1 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k183 : c 1 = 2 → c 3 = 2 → False := fun hu hv => e3 (hu.trans hv.symm)
  have k184 : c 6 = 1 → c 51 = 1 → False := fun hu hv => e21 (hu.trans hv.symm)
  have k185 : c 17 = 0 → c 32 = 0 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k186 : c 17 = 1 → c 32 = 1 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k187 : c 17 = 2 → c 32 = 2 → False := fun hu hv => e50 (hu.trans hv.symm)
  have k188 : c 28 = 0 → c 46 = 0 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k189 : c 28 = 1 → c 46 = 1 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k190 : c 28 = 2 → c 46 = 2 → False := fun hu hv => e81 (hu.trans hv.symm)
  have k191 : c 34 = 0 → c 49 = 0 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k192 : c 34 = 1 → c 49 = 1 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k193 : c 34 = 2 → c 49 = 2 → False := fun hu hv => e87 (hu.trans hv.symm)
  have k194 : c 19 = 0 → c 31 = 0 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k195 : c 19 = 1 → c 31 = 1 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k196 : c 19 = 2 → c 31 = 2 → False := fun hu hv => e56 (hu.trans hv.symm)
  have k197 : c 37 = 0 → c 41 = 0 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k198 : c 37 = 1 → c 41 = 1 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k199 : c 37 = 2 → c 41 = 2 → False := fun hu hv => e92 (hu.trans hv.symm)
  have k200 : c 5 = 0 → c 38 = 0 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k201 : c 5 = 1 → c 38 = 1 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k202 : c 5 = 2 → c 38 = 2 → False := fun hu hv => e18 (hu.trans hv.symm)
  have k203 : c 27 = 0 → c 49 = 0 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k204 : c 27 = 1 → c 49 = 1 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k205 : c 27 = 2 → c 49 = 2 → False := fun hu hv => e79 (hu.trans hv.symm)
  have k206 : c 21 = 0 → c 43 = 0 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k207 : c 21 = 2 → c 43 = 2 → False := fun hu hv => e62 (hu.trans hv.symm)
  have k208 : c 16 = 0 → c 20 = 0 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k209 : c 16 = 1 → c 20 = 1 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k210 : c 16 = 2 → c 20 = 2 → False := fun hu hv => e46 (hu.trans hv.symm)
  have k211 : c 7 = 0 → c 8 = 0 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k212 : c 7 = 1 → c 8 = 1 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k213 : c 7 = 2 → c 8 = 2 → False := fun hu hv => e22 (hu.trans hv.symm)
  have k214 : c 20 = 0 → c 33 = 0 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k215 : c 20 = 1 → c 33 = 1 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k216 : c 20 = 2 → c 33 = 2 → False := fun hu hv => e59 (hu.trans hv.symm)
  have k217 : c 34 = 0 → c 47 = 0 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k218 : c 34 = 1 → c 47 = 1 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k219 : c 34 = 2 → c 47 = 2 → False := fun hu hv => e86 (hu.trans hv.symm)
  have k220 : c 10 = 0 → c 46 = 0 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k221 : c 10 = 2 → c 46 = 2 → False := fun hu hv => e32 (hu.trans hv.symm)
  have k222 : c 4 = 0 → c 31 = 0 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k223 : c 4 = 1 → c 31 = 1 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k224 : c 4 = 2 → c 31 = 2 → False := fun hu hv => e13 (hu.trans hv.symm)
  have k225 : c 11 = 0 → c 46 = 0 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k226 : c 11 = 1 → c 46 = 1 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k227 : c 11 = 2 → c 46 = 2 → False := fun hu hv => e34 (hu.trans hv.symm)
  have k228 : c 18 = 0 → c 19 = 0 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k229 : c 18 = 1 → c 19 = 1 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k230 : c 18 = 2 → c 19 = 2 → False := fun hu hv => e52 (hu.trans hv.symm)
  have k231 : c 35 = 0 → c 44 = 0 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k232 : c 35 = 1 → c 44 = 1 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k233 : c 35 = 2 → c 44 = 2 → False := fun hu hv => e88 (hu.trans hv.symm)
  have k234 : c 12 = 0 → c 42 = 0 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k235 : c 12 = 1 → c 42 = 1 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k236 : c 12 = 2 → c 42 = 2 → False := fun hu hv => e36 (hu.trans hv.symm)
  have k237 : c 13 = 0 → c 33 = 0 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k238 : c 13 = 1 → c 33 = 1 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k239 : c 13 = 2 → c 33 = 2 → False := fun hu hv => e39 (hu.trans hv.symm)
  have k240 : c 18 = 0 → c 41 = 0 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k241 : c 18 = 1 → c 41 = 1 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k242 : c 18 = 2 → c 41 = 2 → False := fun hu hv => e55 (hu.trans hv.symm)
  have k243 : c 0 = 0 → c 3 = 0 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k244 : c 0 = 1 → c 3 = 1 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k245 : c 0 = 2 → c 3 = 2 → False := fun hu hv => e0 (hu.trans hv.symm)
  have k246 : c 1 = 0 → c 14 = 0 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k247 : c 1 = 1 → c 14 = 1 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k248 : c 1 = 2 → c 14 = 2 → False := fun hu hv => e4 (hu.trans hv.symm)
  have k249 : c 16 = 0 → c 40 = 0 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k250 : c 16 = 1 → c 40 = 1 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k251 : c 16 = 2 → c 40 = 2 → False := fun hu hv => e48 (hu.trans hv.symm)
  have k252 : c 30 = 0 → c 42 = 0 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k253 : c 30 = 1 → c 42 = 1 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k254 : c 30 = 2 → c 42 = 2 → False := fun hu hv => e83 (hu.trans hv.symm)
  have k255 : c 9 = 0 → c 51 = 0 → False := fun hu hv => e29 (hu.trans hv.symm)
  have k256 : c 47 = 0 → c 49 = 0 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k257 : c 47 = 1 → c 49 = 1 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k258 : c 47 = 2 → c 49 = 2 → False := fun hu hv => e98 (hu.trans hv.symm)
  have k259 : c 13 = 0 → c 50 = 0 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k260 : c 13 = 1 → c 50 = 1 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k261 : c 13 = 2 → c 50 = 2 → False := fun hu hv => e41 (hu.trans hv.symm)
  have k262 : c 14 = 0 → c 32 = 0 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k263 : c 14 = 1 → c 32 = 1 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k264 : c 14 = 2 → c 32 = 2 → False := fun hu hv => e42 (hu.trans hv.symm)
  have k265 : c 27 = 0 → c 34 = 0 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k266 : c 27 = 1 → c 34 = 1 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k267 : c 27 = 2 → c 34 = 2 → False := fun hu hv => e77 (hu.trans hv.symm)
  have k268 : c 8 = 0 → c 44 = 0 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k269 : c 8 = 1 → c 44 = 1 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k270 : c 8 = 2 → c 44 = 2 → False := fun hu hv => e25 (hu.trans hv.symm)
  have k271 : c 5 = 0 → c 21 = 0 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k272 : c 5 = 2 → c 21 = 2 → False := fun hu hv => e16 (hu.trans hv.symm)
  have k273 : c 25 = 2 → c 51 = 2 → False := fun hu hv => e73 (hu.trans hv.symm)
  have k274 : c 32 = 0 → c 44 = 0 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k275 : c 32 = 1 → c 44 = 1 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k276 : c 32 = 2 → c 44 = 2 → False := fun hu hv => e84 (hu.trans hv.symm)
  have k277 : c 8 = 0 → c 46 = 0 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k278 : c 8 = 1 → c 46 = 1 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k279 : c 8 = 2 → c 46 = 2 → False := fun hu hv => e26 (hu.trans hv.symm)
  have k280 : c 11 = 0 → c 29 = 0 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k281 : c 11 = 1 → c 29 = 1 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k282 : c 11 = 2 → c 29 = 2 → False := fun hu hv => e33 (hu.trans hv.symm)
  have k283 : c 35 = 0 → c 50 = 0 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k284 : c 35 = 1 → c 50 = 1 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k285 : c 35 = 2 → c 50 = 2 → False := fun hu hv => e90 (hu.trans hv.symm)
  have k286 : c 22 = 0 → c 50 = 0 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k287 : c 22 = 1 → c 50 = 1 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k288 : c 22 = 2 → c 50 = 2 → False := fun hu hv => e66 (hu.trans hv.symm)
  have k289 : c 18 = 0 → c 29 = 0 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k290 : c 18 = 1 → c 29 = 1 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k291 : c 18 = 2 → c 29 = 2 → False := fun hu hv => e53 (hu.trans hv.symm)
  have k292 : c 28 = 0 → c 41 = 0 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k293 : c 28 = 1 → c 41 = 1 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k294 : c 28 = 2 → c 41 = 2 → False := fun hu hv => e80 (hu.trans hv.symm)
  have k295 : c 1 = 0 → c 30 = 0 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k296 : c 1 = 1 → c 30 = 1 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k297 : c 1 = 2 → c 30 = 2 → False := fun hu hv => e5 (hu.trans hv.symm)
  have k298 : c 10 = 1 → c 45 = 1 → False := fun hu hv => e31 (hu.trans hv.symm)
  have k299 : c 25 = 1 → c 45 = 1 → False := fun hu hv => e72 (hu.trans hv.symm)
  have k300 : c 5 = 0 → c 15 = 0 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k301 : c 5 = 2 → c 15 = 2 → False := fun hu hv => e15 (hu.trans hv.symm)
  have k302 : c 17 = 0 → c 43 = 0 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k303 : c 17 = 1 → c 43 = 1 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k304 : c 17 = 2 → c 43 = 2 → False := fun hu hv => e51 (hu.trans hv.symm)
  have k305 : c 10 = 0 → c 16 = 0 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k306 : c 10 = 2 → c 16 = 2 → False := fun hu hv => e30 (hu.trans hv.symm)
  have k307 : c 27 = 0 → c 42 = 0 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k308 : c 27 = 1 → c 42 = 1 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k309 : c 27 = 2 → c 42 = 2 → False := fun hu hv => e78 (hu.trans hv.symm)
  have k310 : c 26 = 0 → c 50 = 0 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k311 : c 26 = 1 → c 50 = 1 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k312 : c 26 = 2 → c 50 = 2 → False := fun hu hv => e76 (hu.trans hv.symm)
  have k313 : c 2 = 0 → c 29 = 0 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k314 : c 2 = 1 → c 29 = 1 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k315 : c 2 = 2 → c 29 = 2 → False := fun hu hv => e8 (hu.trans hv.symm)
  have k316 : c 7 = 0 → c 11 = 0 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k317 : c 7 = 1 → c 11 = 1 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k318 : c 7 = 2 → c 11 = 2 → False := fun hu hv => e23 (hu.trans hv.symm)
  have k319 : c 3 = 0 → c 30 = 0 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k320 : c 3 = 1 → c 30 = 1 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k321 : c 3 = 2 → c 30 = 2 → False := fun hu hv => e10 (hu.trans hv.symm)
  have k322 : c 22 = 0 → c 48 = 0 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k323 : c 22 = 1 → c 48 = 1 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k324 : c 22 = 2 → c 48 = 2 → False := fun hu hv => e65 (hu.trans hv.symm)
  have k325 : c 35 = 0 → c 46 = 0 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k326 : c 35 = 1 → c 46 = 1 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k327 : c 35 = 2 → c 46 = 2 → False := fun hu hv => e89 (hu.trans hv.symm)
  have k328 : c 6 = 2 → c 36 = 2 → False := fun hu hv => e20 (hu.trans hv.symm)
  have k329 : c 23 = 1 → c 24 = 1 → False := fun hu hv => e67 (hu.trans hv.symm)
  have k330 : c 22 = 0 → c 46 = 0 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k331 : c 22 = 1 → c 46 = 1 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k332 : c 22 = 2 → c 46 = 2 → False := fun hu hv => e64 (hu.trans hv.symm)
  have k333 : c 20 = 0 → c 48 = 0 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k334 : c 20 = 1 → c 48 = 1 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k335 : c 20 = 2 → c 48 = 2 → False := fun hu hv => e61 (hu.trans hv.symm)
  have k336 : c 37 = 0 → c 46 = 0 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k337 : c 37 = 1 → c 46 = 1 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k338 : c 37 = 2 → c 46 = 2 → False := fun hu hv => e93 (hu.trans hv.symm)
  have k339 : c 2 = 0 → c 7 = 0 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k340 : c 2 = 1 → c 7 = 1 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k341 : c 2 = 2 → c 7 = 2 → False := fun hu hv => e6 (hu.trans hv.symm)
  have k342 : c 36 = 1 → c 45 = 1 → False := fun hu hv => e91 (hu.trans hv.symm)
  have k343 : c 13 = 0 → c 48 = 0 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k344 : c 13 = 1 → c 48 = 1 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k345 : c 13 = 2 → c 48 = 2 → False := fun hu hv => e40 (hu.trans hv.symm)
  have k346 : c 38 = 0 → c 41 = 0 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k347 : c 38 = 1 → c 41 = 1 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k348 : c 38 = 2 → c 41 = 2 → False := fun hu hv => e94 (hu.trans hv.symm)
  have k349 : c 23 = 2 → c 36 = 2 → False := fun hu hv => e69 (hu.trans hv.symm)
  have k350 : c 26 = 0 → c 31 = 0 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k351 : c 26 = 1 → c 31 = 1 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k352 : c 26 = 2 → c 31 = 2 → False := fun hu hv => e74 (hu.trans hv.symm)
  have k353 : c 2 = 0 → c 14 = 0 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k354 : c 2 = 1 → c 14 = 1 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k355 : c 2 = 2 → c 14 = 2 → False := fun hu hv => e7 (hu.trans hv.symm)
  have k356 : c 9 = 0 → c 36 = 0 → False := fun hu hv => e27 (hu.trans hv.symm)
  have k357 : c 12 = 0 → c 47 = 0 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k358 : c 12 = 1 → c 47 = 1 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k359 : c 12 = 2 → c 47 = 2 → False := fun hu hv => e37 (hu.trans hv.symm)
  have k360 : c 7 = 0 → c 32 = 0 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k361 : c 7 = 1 → c 32 = 1 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k362 : c 7 = 2 → c 32 = 2 → False := fun hu hv => e24 (hu.trans hv.symm)
  have k363 : c 6 = 0 → c 23 = 0 → False := fun hu hv => e19 (hu.trans hv.symm)
  have k364:c 21 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k117 a0 p0
  have k365:c 15 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k121 a0 p0
  have k366:c 51 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k255 p0 a0
  have k367:c 10 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k298 a0 p0
  have k368:c 25 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k299 a0 p0
  have k369:c 36 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k1 hu)
   k342 a0 p0
  have k370:c 36 = 0 → False :=fun a0=>
   let p0:=nn (fun hu=>k0 hu)
   k356 p0 a0
  have k371:c 36 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k370 hu
   let p1:=fun hu=>k369 hu
   k74 p0 p1 a0
  have k372:c 6 = 2 → False :=fun a0=>
   let p0:=fun hu=>k328 a0 hu
   k371 p0
  have k373:c 23 = 2 → False :=fun a0=>
   let p0:=fun hu=>k349 a0 hu
   k371 p0
  have k374:c 33 = 0 → c 31 ≠ 0 → c 19 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k237 hu a0
   let p1:=nn (fun hu=>k26 p0 hu a3)
   let p2:=fun hu=>k143 p1 hu
   let p3:=fun hu=>k175 hu a0
   let p4:=nn (fun hu=>k44 p3 a2 hu)
   let p5:=fun hu=>k196 p4 hu
   k63 a1 p2 p5
  have k375:c 41 = 2 → c 5 ≠ 2 → c 28 ≠ 0 → c 33 ≠ 1 → c 39 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k294 hu a0
   let p1:=nn (fun hu=>k58 a2 hu p0)
   let p2:=fun hu=>k165 hu p1
   let p3:=nn (fun hu=>k12 hu p2 a1)
   let p4:=fun hu=>k200 p3 hu
   let p5:=fun hu=>k348 hu a0
   let p6:=nn (fun hu=>k76 p4 hu p5)
   let p7:=fun hu=>k128 hu p6
   let p8:=fun hu=>k109 hu p6
   let p9:=fun hu=>k271 p3 hu
   let p10:=fun hu=>k364 hu
   let p11:=nn (fun hu=>k48 p9 p10 hu)
   let p12:=fun hu=>k126 hu p11
   let p13:=nn (fun hu=>k8 hu p8 p12)
   let p14:=fun hu=>k222 p13 hu
   let p15:=fun hu=>k374 hu p14 p7 a5
   let p16:=nn (fun hu=>k69 p15 a3 hu)
   let p17:=fun hu=>k177 hu p16
   let p18:=nn (fun hu=>k44 hu p7 p17)
   let p19:=fun hu=>k228 hu p18
   let p20:=fun hu=>k160 p16 hu
   let p21:=nn (fun hu=>k78 a4 hu p20)
   let p22:=fun hu=>k146 hu p21
   let p23:=fun hu=>k242 hu a0
   k41 p19 p22 p23
  have k376:c 30 = 2 → c 1 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k297 hu a0
   let p1:=nn (fun hu=>k3 a1 hu p0)
   let p2:=fun hu=>k321 hu a0
   let p3:=nn (fun hu=>k7 a2 hu p2)
   k182 p1 p3
  have k377:c 1 ≠ 0 → c 30 ≠ 0 → c 3 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k376 hu a0 a2
   let p1:=nn (fun hu=>k62 a1 hu p0)
   let p2:=fun hu=>k296 hu p1
   let p3:=nn (fun hu=>k3 a0 p2 hu)
   let p4:=fun hu=>k320 hu p1
   let p5:=nn (fun hu=>k7 a2 p4 hu)
   k183 p3 p5
  have k378:c 38 = 1 → c 2 ≠ 2 → c 7 ≠ 1 → c 41 ≠ 2 → c 5 ≠ 2 → c 11 ≠ 0 → c 33 ≠ 1 → c 39 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k109 hu a0
   let p1:=fun hu=>k201 hu a0
   let p2:=nn (fun hu=>k12 hu p1 a4)
   let p3:=fun hu=>k271 p2 hu
   let p4:=fun hu=>k364 hu
   let p5:=nn (fun hu=>k48 p3 p4 hu)
   let p6:=fun hu=>k126 hu p5
   let p7:=nn (fun hu=>k8 hu p0 p6)
   let p8:=fun hu=>k222 p7 hu
   let p9:=fun hu=>k128 hu a0
   let p10:=fun hu=>k374 hu p8 p9 a8
   let p11:=nn (fun hu=>k69 p10 a6 hu)
   let p12:=fun hu=>k160 p11 hu
   let p13:=nn (fun hu=>k78 a7 hu p12)
   let p14:=fun hu=>k156 hu p13
   let p15:=nn (fun hu=>k4 hu p14 a1)
   let p16:=fun hu=>k313 p15 hu
   let p17:=fun hu=>k347 a0 hu
   let p18:=nn (fun hu=>k84 hu p17 a3)
   let p19:=fun hu=>k240 hu p18
   let p20:=fun hu=>k146 hu p13
   let p21:=nn (fun hu=>k41 p19 p20 hu)
   let p22:=fun hu=>k291 p21 hu
   let p23:=nn (fun hu=>k59 p16 hu p22)
   let p24:=fun hu=>k281 hu p23
   let p25:=fun hu=>k339 p15 hu
   let p26:=nn (fun hu=>k17 p25 a2 hu)
   let p27:=fun hu=>k318 p26 hu
   k24 a5 p24 p27
  have k379:c 39 = 1 → c 2 ≠ 2 → c 7 ≠ 1 → c 41 ≠ 2 → c 37 ≠ 0 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k156 hu a0
   let p2:=nn (fun hu=>k4 hu p1 a1)
   let p3:=fun hu=>k313 p2 hu
   let p4:=fun hu=>k339 p2 hu
   let p5:=nn (fun hu=>k17 p4 a2 hu)
   let p6:=fun hu=>k318 p5 hu
   let p7:=nn (fun hu=>k24 a5 hu p6)
   let p8:=fun hu=>k281 p7 hu
   let p9:=nn (fun hu=>k59 p3 p8 hu)
   let p10:=fun hu=>k291 hu p9
   let p11:=nn (fun hu=>k41 hu p0 p10)
   let p12:=fun hu=>k240 p11 hu
   let p13:=fun hu=>k141 p9 hu
   let p14:=nn (fun hu=>k75 a4 hu p13)
   let p15:=fun hu=>k198 p14 hu
   k84 p12 p15 a3
  have k380:c 29 = 1 → c 2 ≠ 2 → c 7 ≠ 1 → c 11 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k314 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a1)
   let p2:=fun hu=>k339 p1 hu
   let p3:=fun hu=>k281 hu a0
   let p4:=nn (fun hu=>k24 a3 p3 hu)
   let p5:=fun hu=>k318 hu p4
   k17 p2 a2 p5
  have k381:c 18 = 1 → c 19 ≠ 0 → c 38 ≠ 1 → c 41 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k241 a0 hu
   let p1:=nn (fun hu=>k84 hu p0 a3)
   let p2:=fun hu=>k346 hu p1
   let p3:=fun hu=>k229 a0 hu
   let p4:=nn (fun hu=>k44 a1 p3 hu)
   let p5:=fun hu=>k129 p4 hu
   k76 p2 a2 p5
  have k382:c 2 ≠ 2 → c 7 ≠ 1 → c 41 ≠ 2 → c 5 ≠ 2 → c 37 ≠ 0 → c 11 ≠ 0 → c 33 ≠ 1 → c 39 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k379 hu a0 a1 a2 a4 a5
   let p1:=nn (fun hu=>k78 a7 p0 hu)
   let p2:=fun hu=>k160 hu p1
   let p3:=nn (fun hu=>k69 hu a6 p2)
   let p4:=fun hu=>k175 hu p3
   let p5:=fun hu=>k378 hu a0 a1 a2 a3 a5 a6 a7 a8
   let p6:=fun hu=>k381 hu p4 p5 a2
   let p7:=fun hu=>k147 hu p1
   let p8:=nn (fun hu=>k41 hu p6 p7)
   let p9:=fun hu=>k240 p8 hu
   let p10:=nn (fun hu=>k84 p9 hu a2)
   let p11:=fun hu=>k198 hu p10
   let p12:=fun hu=>k289 p8 hu
   let p13:=fun hu=>k380 hu a0 a1 a5
   let p14:=nn (fun hu=>k59 p12 p13 hu)
   let p15:=fun hu=>k141 p14 hu
   k75 a4 p11 p15
  have k383:c 44 = 2 → c 14 ≠ 0 → c 41 ≠ 2 → c 5 ≠ 2 → c 37 ≠ 0 → c 8 ≠ 0 → c 11 ≠ 0 → c 33 ≠ 1 → c 39 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k21 a5 hu p0)
   let p2:=fun hu=>k212 hu p1
   let p3:=nn (fun hu=>k382 hu p2 a2 a3 a4 a6 a7 a8 a9)
   let p4:=fun hu=>k341 p3 hu
   let p5:=nn (fun hu=>k17 hu p2 p4)
   let p6:=fun hu=>k360 p5 hu
   let p7:=fun hu=>k355 p3 hu
   let p8:=nn (fun hu=>k30 a1 hu p7)
   let p9:=fun hu=>k263 p8 hu
   let p10:=fun hu=>k276 hu a0
   k67 p6 p9 p10
  have k384:c 14 = 1 → c 17 ≠ 1 → c 32 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k134 a0 hu
   let p1:=nn (fun hu=>k89 hu p0 a3)
   let p2:=fun hu=>k302 hu p1
   let p3:=fun hu=>k263 a0 hu
   let p4:=nn (fun hu=>k67 a2 p3 hu)
   let p5:=fun hu=>k187 hu p4
   k37 p2 a1 p5
  have k385:c 47 = 1 → c 48 = 2 → c 49 = 2 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k218 hu a0
   let p1:=fun hu=>k193 hu a2
   let p2:=nn (fun hu=>k71 hu p0 p1)
   let p3:=fun hu=>k265 hu p2
   let p4:=fun hu=>k205 hu a2
   let p5:=nn (fun hu=>k57 p3 hu p4)
   let p6:=fun hu=>k308 p5 hu
   let p7:=fun hu=>k149 hu p2
   let p8:=fun hu=>k358 hu a0
   let p9:=nn (fun hu=>k25 p7 p8 hu)
   let p10:=fun hu=>k236 p9 hu
   let p11:=nn (fun hu=>k85 hu p6 p10)
   let p12:=fun hu=>k252 hu p11
   let p13:=fun hu=>k131 hu a0
   let p14:=fun hu=>k120 hu a2
   let p15:=nn (fun hu=>k2 hu p13 p14)
   let p16:=fun hu=>k243 p15 hu
   let p17:=nn (fun hu=>k377 hu p12 p16)
   let p18:=fun hu=>k246 p17 hu
   let p19:=fun hu=>k170 hu p11
   let p20:=fun hu=>k335 hu a1
   let p21:=nn (fun hu=>k46 p19 hu p20)
   let p22:=fun hu=>k209 hu p21
   let p23:=fun hu=>k114 hu p11
   let p24:=nn (fun hu=>k51 p23 a4 hu)
   let p25:=fun hu=>k154 hu p24
   let p26:=nn (fun hu=>k35 hu p22 p25)
   let p27:=fun hu=>k249 p26 hu
   let p28:=fun hu=>k107 hu a1
   let p29:=nn (fun hu=>k82 p27 hu p28)
   let p30:=fun hu=>k168 p29 hu
   let p31:=fun hu=>k305 hu p26
   let p32:=fun hu=>k367 hu
   let p33:=nn (fun hu=>k23 p31 p32 hu)
   let p34:=fun hu=>k221 p33 hu
   let p35:=nn (fun hu=>k94 hu p30 p34)
   let p36:=fun hu=>k325 hu p35
   let p37:=fun hu=>k285 hu a3
   let p38:=nn (fun hu=>k72 p36 hu p37)
   let p39:=fun hu=>k232 p38 hu
   let p40:=fun hu=>k173 hu p35
   let p41:=fun hu=>k365 hu
   let p42:=nn (fun hu=>k34 p40 p41 hu)
   let p43:=fun hu=>k301 hu p42
   let p44:=fun hu=>k188 hu p35
   let p45:=fun hu=>k215 p21 hu
   let p46:=fun hu=>k161 hu p11
   let p47:=fun hu=>k261 hu a3
   let p48:=fun hu=>k375 hu p43 p44 p45 p46 p47
   let p49:=fun hu=>k336 hu p35
   let p50:=fun hu=>k277 hu p35
   let p51:=fun hu=>k225 hu p35
   let p52:=fun hu=>k383 hu p18 p48 p43 p49 p50 p51 p45 p46 p47
   let p53:=nn (fun hu=>k92 hu p39 p52)
   let p54:=fun hu=>k136 hu p53
   let p55:=fun hu=>k312 hu a3
   let p56:=nn (fun hu=>k53 p54 hu p55)
   let p57:=fun hu=>k179 hu p56
   let p58:=fun hu=>k274 hu p53
   let p59:=fun hu=>k113 p24 hu
   let p60:=fun hu=>k384 hu p57 p58 p59
   let p61:=nn (fun hu=>k30 p18 p60 hu)
   let p62:=fun hu=>k355 hu p61
   let p63:=nn (fun hu=>k382 p62 hu p48 p43 p49 p51 p45 p46 p47)
   let p64:=fun hu=>k264 p61 hu
   let p65:=nn (fun hu=>k67 p58 hu p64)
   k361 p63 p65
  have k386:c 28 = 1 → c 41 ≠ 2 → c 19 ≠ 2 → c 5 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k293 a0 hu
   let p1:=nn (fun hu=>k84 hu p0 a1)
   let p2:=fun hu=>k346 hu p1
   let p3:=fun hu=>k165 hu a0
   let p4:=nn (fun hu=>k12 a3 p3 hu)
   let p5:=fun hu=>k202 p4 hu
   let p6:=nn (fun hu=>k76 p2 hu p5)
   let p7:=fun hu=>k128 hu p6
   let p8:=nn (fun hu=>k44 hu p7 a2)
   let p9:=fun hu=>k194 p8 hu
   let p10:=fun hu=>k364 hu
   let p11:=fun hu=>k272 p4 hu
   let p12:=nn (fun hu=>k48 hu p10 p11)
   let p13:=fun hu=>k125 hu p12
   let p14:=fun hu=>k109 hu p6
   let p15:=nn (fun hu=>k8 p13 p14 hu)
   let p16:=fun hu=>k224 p15 hu
   k63 p9 a4 p16
  have k387:c 41 = 1 → c 18 ≠ 0 → c 29 ≠ 1 → c 37 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k198 hu a0
   let p1:=nn (fun hu=>k75 hu p0 a3)
   let p2:=fun hu=>k139 hu p1
   let p3:=fun hu=>k241 hu a0
   let p4:=nn (fun hu=>k41 a1 p3 hu)
   let p5:=fun hu=>k291 p4 hu
   k59 p2 a2 p5
  have k388:c 41 ≠ 2 → c 41 ≠ 1 → c 19 ≠ 2 → c 46 = 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k84 hu a1 a0)
   let p1:=fun hu=>k292 hu p0
   let p2:=fun hu=>k190 hu a3
   let p3:=nn (fun hu=>k58 p1 hu p2)
   let p4:=fun hu=>k365 hu
   let p5:=fun hu=>k174 hu a3
   let p6:=nn (fun hu=>k34 hu p4 p5)
   let p7:=fun hu=>k300 hu p6
   k386 p3 a0 a2 p7 a4
  have k389:c 33 = 2 → c 29 ≠ 1 → c 46 = 2 → c 31 ≠ 1 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k160 a0 hu
   let p1:=nn (fun hu=>k78 hu a4 p0)
   let p2:=fun hu=>k145 hu p1
   let p3:=fun hu=>k338 hu a2
   let p4:=fun hu=>k387 hu p2 a1 p3
   let p5:=fun hu=>k177 hu a0
   let p6:=nn (fun hu=>k388 hu p4 p5 a2 a3)
   let p7:=fun hu=>k242 hu p6
   let p8:=nn (fun hu=>k41 p2 hu p7)
   let p9:=fun hu=>k229 p8 hu
   let p10:=nn (fun hu=>k44 hu p9 p5)
   let p11:=fun hu=>k127 p10 hu
   let p12:=fun hu=>k348 hu p6
   let p13:=nn (fun hu=>k76 p11 hu p12)
   let p14:=fun hu=>k109 hu p13
   let p15:=fun hu=>k194 p10 hu
   let p16:=nn (fun hu=>k63 p15 a3 hu)
   let p17:=fun hu=>k224 hu p16
   let p18:=nn (fun hu=>k8 hu p14 p17)
   let p19:=fun hu=>k125 p18 hu
   let p20:=fun hu=>k364 hu
   let p21:=fun hu=>k365 hu
   let p22:=fun hu=>k174 hu a2
   let p23:=nn (fun hu=>k34 hu p21 p22)
   let p24:=fun hu=>k300 hu p23
   let p25:=fun hu=>k201 hu p13
   let p26:=nn (fun hu=>k12 p24 p25 hu)
   let p27:=fun hu=>k272 p26 hu
   k48 p19 p20 p27
  have k390:c 29 ≠ 1 → c 46 = 2 → c 31 ≠ 1 → c 33 ≠ 0 → c 39 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k389 hu a0 a1 a2 a4
   let p1:=nn (fun hu=>k69 a3 hu p0)
   let p2:=fun hu=>k176 hu p1
   let p3:=fun hu=>k238 hu p1
   let p4:=nn (fun hu=>k26 hu p3 a5)
   let p5:=fun hu=>k142 p4 hu
   let p6:=nn (fun hu=>k63 p5 a2 hu)
   let p7:=fun hu=>k196 hu p6
   let p8:=nn (fun hu=>k44 hu p2 p7)
   let p9:=fun hu=>k127 p8 hu
   let p10:=fun hu=>k228 hu p8
   let p11:=fun hu=>k338 hu a1
   let p12:=fun hu=>k387 hu p10 a0 p11
   let p13:=nn (fun hu=>k388 hu p12 p7 a1 a2)
   let p14:=fun hu=>k348 hu p13
   let p15:=nn (fun hu=>k76 p9 hu p14)
   let p16:=fun hu=>k109 hu p15
   let p17:=fun hu=>k224 hu p6
   let p18:=nn (fun hu=>k8 hu p16 p17)
   let p19:=fun hu=>k125 p18 hu
   let p20:=fun hu=>k364 hu
   let p21:=fun hu=>k365 hu
   let p22:=fun hu=>k174 hu a1
   let p23:=nn (fun hu=>k34 hu p21 p22)
   let p24:=fun hu=>k300 hu p23
   let p25:=fun hu=>k201 hu p15
   let p26:=nn (fun hu=>k12 p24 p25 hu)
   let p27:=fun hu=>k272 p26 hu
   k48 p19 p20 p27
  have k391:c 29 = 1 → c 31 ≠ 1 → c 2 ≠ 2 → c 33 ≠ 0 → c 39 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k314 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a2)
   let p2:=fun hu=>k155 p1 hu
   let p3:=nn (fun hu=>k78 p2 a4 hu)
   let p4:=fun hu=>k160 hu p3
   let p5:=nn (fun hu=>k69 a3 hu p4)
   let p6:=fun hu=>k238 hu p5
   let p7:=nn (fun hu=>k26 hu p6 a5)
   let p8:=fun hu=>k142 p7 hu
   let p9:=fun hu=>k290 hu a0
   let p10:=fun hu=>k147 hu p3
   let p11:=nn (fun hu=>k41 hu p9 p10)
   let p12:=fun hu=>k228 p11 hu
   let p13:=fun hu=>k176 hu p5
   let p14:=nn (fun hu=>k44 p12 p13 hu)
   let p15:=fun hu=>k196 p14 hu
   k63 p8 a1 p15
  have k392:c 46 = 0 → c 16 ≠ 0 → c 40 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k167 hu a0
   let p1:=nn (fun hu=>k82 p0 hu a2)
   let p2:=fun hu=>k250 hu p1
   let p3:=fun hu=>k220 hu a0
   let p4:=fun hu=>k367 hu
   let p5:=nn (fun hu=>k23 p3 p4 hu)
   let p6:=fun hu=>k306 p5 hu
   k35 a1 p2 p6
  have k393:c 18 = 0 → c 28 ≠ 1 → c 17 ≠ 1 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k145 a0 hu
   let p1:=nn (fun hu=>k78 p0 a4 hu)
   let p2:=fun hu=>k160 hu p1
   let p3:=nn (fun hu=>k69 a3 hu p2)
   let p4:=fun hu=>k238 hu p3
   let p5:=fun hu=>k261 hu a5
   let p6:=nn (fun hu=>k26 hu p4 p5)
   let p7:=fun hu=>k142 p6 hu
   let p8:=fun hu=>k228 a0 hu
   let p9:=fun hu=>k176 hu p3
   let p10:=nn (fun hu=>k44 p8 p9 hu)
   let p11:=fun hu=>k196 p10 hu
   let p12:=nn (fun hu=>k63 p7 hu p11)
   let p13:=fun hu=>k223 hu p12
   let p14:=fun hu=>k351 hu p12
   let p15:=fun hu=>k312 hu a5
   let p16:=nn (fun hu=>k53 hu p14 p15)
   let p17:=fun hu=>k178 hu p16
   let p18:=nn (fun hu=>k37 p17 a2 hu)
   let p19:=fun hu=>k124 hu p18
   let p20:=nn (fun hu=>k8 hu p13 p19)
   let p21:=fun hu=>k108 p20 hu
   let p22:=fun hu=>k129 p10 hu
   let p23:=nn (fun hu=>k76 p21 hu p22)
   let p24:=fun hu=>k201 hu p23
   let p25:=fun hu=>k125 p20 hu
   let p26:=fun hu=>k364 hu
   let p27:=nn (fun hu=>k48 p25 p26 hu)
   let p28:=fun hu=>k272 hu p27
   let p29:=nn (fun hu=>k12 hu p24 p28)
   let p30:=fun hu=>k164 p29 hu
   let p31:=fun hu=>k240 a0 hu
   let p32:=fun hu=>k347 p23 hu
   let p33:=nn (fun hu=>k84 p31 p32 hu)
   let p34:=fun hu=>k294 hu p33
   k58 p30 a1 p34
  have k394:c 19 = 2 → c 4 ≠ 2 → c 31 ≠ 0 → c 18 ≠ 0 → c 29 ≠ 0 → c 37 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k196 a0 hu
   let p1:=nn (fun hu=>k63 a2 hu p0)
   let p2:=fun hu=>k223 hu p1
   let p3:=nn (fun hu=>k8 hu p2 a1)
   let p4:=fun hu=>k108 p3 hu
   let p5:=fun hu=>k129 a0 hu
   let p6:=nn (fun hu=>k76 p4 hu p5)
   let p7:=fun hu=>k201 hu p6
   let p8:=fun hu=>k125 p3 hu
   let p9:=fun hu=>k364 hu
   let p10:=nn (fun hu=>k48 p8 p9 hu)
   let p11:=fun hu=>k272 hu p10
   let p12:=nn (fun hu=>k12 hu p7 p11)
   let p13:=fun hu=>k164 p12 hu
   let p14:=fun hu=>k230 hu a0
   let p15:=nn (fun hu=>k41 a3 hu p14)
   let p16:=fun hu=>k290 p15 hu
   let p17:=nn (fun hu=>k59 a4 p16 hu)
   let p18:=fun hu=>k141 p17 hu
   let p19:=nn (fun hu=>k75 hu a5 p18)
   let p20:=fun hu=>k197 p19 hu
   let p21:=fun hu=>k241 p15 hu
   let p22:=nn (fun hu=>k84 p20 p21 hu)
   let p23:=fun hu=>k294 hu p22
   k58 p13 a6 p23
  have k395:c 41 = 2 → c 5 ≠ 2 → c 38 ≠ 0 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k294 hu a0
   let p1:=nn (fun hu=>k58 hu a3 p0)
   let p2:=fun hu=>k164 hu p1
   let p3:=fun hu=>k348 hu a0
   let p4:=nn (fun hu=>k76 a2 hu p3)
   let p5:=fun hu=>k201 hu p4
   k12 p2 p5 a1
  have k396:c 18 = 2 → c 29 ≠ 0 → c 2 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k147 a0 hu
   let p1:=nn (fun hu=>k78 hu a3 p0)
   let p2:=fun hu=>k155 hu p1
   let p3:=fun hu=>k291 a0 hu
   let p4:=nn (fun hu=>k59 a1 hu p3)
   let p5:=fun hu=>k314 hu p4
   k4 p2 p5 a2
  have k397:c 19 = 2 → c 18 ≠ 0 → c 29 ≠ 0 → c 37 ≠ 1 → c 28 ≠ 1 → c 17 ≠ 1 → c 33 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k177 a0 hu
   let p1:=nn (fun hu=>k69 a6 hu p0)
   let p2:=fun hu=>k238 hu p1
   let p3:=fun hu=>k261 hu a7
   let p4:=nn (fun hu=>k26 hu p2 p3)
   let p5:=fun hu=>k142 p4 hu
   let p6:=nn (fun hu=>k394 a0 hu p5 a1 a2 a3 a4)
   let p7:=fun hu=>k124 p6 hu
   let p8:=nn (fun hu=>k37 hu a5 p7)
   let p9:=fun hu=>k196 a0 hu
   let p10:=nn (fun hu=>k63 p5 hu p9)
   let p11:=fun hu=>k351 hu p10
   let p12:=fun hu=>k312 hu a7
   let p13:=nn (fun hu=>k53 hu p11 p12)
   k178 p8 p13
  have k398:c 46 = 1 → c 32 = 1 → c 2 ≠ 2 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k186 hu a1
   let p1:=fun hu=>k364 hu
   let p2:=fun hu=>k337 hu a0
   let p3:=fun hu=>k226 hu a0
   let p4:=fun hu=>k278 hu a0
   let p5:=fun hu=>k326 hu a0
   let p6:=fun hu=>k285 hu a5
   let p7:=nn (fun hu=>k72 hu p5 p6)
   let p8:=fun hu=>k231 p7 hu
   let p9:=fun hu=>k275 a1 hu
   let p10:=nn (fun hu=>k92 p8 p9 hu)
   let p11:=fun hu=>k270 hu p10
   let p12:=nn (fun hu=>k21 hu p4 p11)
   let p13:=fun hu=>k211 hu p12
   let p14:=fun hu=>k361 hu a1
   let p15:=nn (fun hu=>k17 p13 p14 hu)
   let p16:=fun hu=>k318 p15 hu
   let p17:=nn (fun hu=>k24 hu p3 p16)
   let p18:=fun hu=>k280 p17 hu
   let p19:=fun hu=>k189 hu a0
   let p20:=fun hu=>k393 hu p19 p0 a3 a4 a5
   let p21:=fun hu=>k396 hu p18 a2 a4
   let p22:=nn (fun hu=>k41 p20 hu p21)
   let p23:=fun hu=>k290 p22 hu
   let p24:=nn (fun hu=>k59 p18 p23 hu)
   let p25:=fun hu=>k141 p24 hu
   let p26:=nn (fun hu=>k75 hu p2 p25)
   let p27:=fun hu=>k197 p26 hu
   let p28:=fun hu=>k241 p22 hu
   let p29:=nn (fun hu=>k84 p27 p28 hu)
   let p30:=fun hu=>k229 p22 hu
   let p31:=fun hu=>k397 hu p20 p18 p2 p19 p0 a3 a5
   let p32:=nn (fun hu=>k44 hu p30 p31)
   let p33:=fun hu=>k127 p32 hu
   let p34:=nn (fun hu=>k395 p29 hu p33 p19)
   let p35:=fun hu=>k272 p34 hu
   let p36:=nn (fun hu=>k48 hu p1 p35)
   let p37:=fun hu=>k125 hu p36
   let p38:=fun hu=>k348 hu p29
   let p39:=nn (fun hu=>k76 p33 hu p38)
   let p40:=fun hu=>k109 hu p39
   let p41:=nn (fun hu=>k8 p37 p40 hu)
   let p42:=fun hu=>k124 p41 hu
   let p43:=nn (fun hu=>k37 hu p0 p42)
   let p44:=fun hu=>k178 p43 hu
   let p45:=fun hu=>k194 p32 hu
   let p46:=fun hu=>k224 p41 hu
   let p47:=nn (fun hu=>k63 p45 hu p46)
   let p48:=fun hu=>k351 hu p47
   let p49:=fun hu=>k312 hu a5
   k53 p44 p48 p49
  have k399:c 18 = 1 → c 46 = 2 → c 17 ≠ 1 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k174 hu a1
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k300 hu p2
   let p4:=fun hu=>k290 a0 hu
   let p5:=fun hu=>k261 hu a5
   let p6:=nn (fun hu=>k390 p4 a1 hu a3 a4 p5)
   let p7:=fun hu=>k223 hu p6
   let p8:=fun hu=>k351 hu p6
   let p9:=fun hu=>k312 hu a5
   let p10:=nn (fun hu=>k53 hu p8 p9)
   let p11:=fun hu=>k178 hu p10
   let p12:=nn (fun hu=>k37 p11 a2 hu)
   let p13:=fun hu=>k124 hu p12
   let p14:=nn (fun hu=>k8 hu p7 p13)
   let p15:=fun hu=>k125 p14 hu
   let p16:=fun hu=>k364 hu
   let p17:=nn (fun hu=>k48 p15 p16 hu)
   let p18:=fun hu=>k272 hu p17
   let p19:=nn (fun hu=>k12 p3 hu p18)
   let p20:=fun hu=>k165 p19 hu
   let p21:=fun hu=>k190 hu a1
   let p22:=nn (fun hu=>k58 hu p20 p21)
   let p23:=fun hu=>k241 a0 hu
   let p24:=fun hu=>k108 p14 hu
   let p25:=fun hu=>k395 hu p18 p24 p20
   let p26:=nn (fun hu=>k84 hu p23 p25)
   k292 p22 p26
  have k400:c 18 ≠ 0 → c 46 = 2 → c 17 ≠ 1 → c 2 ≠ 2 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k399 hu a1 a2 a4 a5 a6
   let p1:=nn (fun hu=>k41 a0 p0 hu)
   let p2:=fun hu=>k242 p1 hu
   let p3:=nn (fun hu=>k396 p1 hu a3 a5)
   let p4:=fun hu=>k60 p3 hu
   let p5:=fun hu=>k338 hu a1
   let p6:=fun hu=>k387 hu a0 p4 p5
   let p7:=fun hu=>k230 p1 hu
   let p8:=nn (fun hu=>k388 p2 p6 p7 a1 hu)
   let p9:=fun hu=>k223 hu p8
   let p10:=fun hu=>k351 hu p8
   let p11:=fun hu=>k312 hu a6
   let p12:=nn (fun hu=>k53 hu p10 p11)
   let p13:=fun hu=>k178 hu p12
   let p14:=nn (fun hu=>k37 p13 a2 hu)
   let p15:=fun hu=>k124 hu p14
   let p16:=nn (fun hu=>k8 hu p9 p15)
   let p17:=fun hu=>k364 hu
   let p18:=fun hu=>k365 hu
   let p19:=fun hu=>k174 hu a1
   let p20:=nn (fun hu=>k34 hu p18 p19)
   let p21:=fun hu=>k300 hu p20
   let p22:=nn (fun hu=>k84 hu p6 p2)
   let p23:=fun hu=>k292 hu p22
   let p24:=fun hu=>k190 hu a1
   let p25:=nn (fun hu=>k58 p23 hu p24)
   let p26:=fun hu=>k165 hu p25
   let p27:=nn (fun hu=>k12 p21 p26 hu)
   let p28:=fun hu=>k272 p27 hu
   let p29:=nn (fun hu=>k48 hu p17 p28)
   k125 p16 p29
  have k401:c 32 = 1 → c 2 ≠ 2 → c 46 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k398 hu a0 a1 a3 a4 a5
   let p1:=nn (fun hu=>k94 a2 p0 hu)
   let p2:=fun hu=>k186 hu a0
   let p3:=nn (fun hu=>k400 hu p1 p2 a1 a3 a4 a5)
   let p4:=fun hu=>k145 p3 hu
   let p5:=nn (fun hu=>k78 p4 a4 hu)
   let p6:=fun hu=>k160 hu p5
   let p7:=nn (fun hu=>k69 a3 hu p6)
   let p8:=fun hu=>k238 hu p7
   let p9:=fun hu=>k261 hu a5
   let p10:=nn (fun hu=>k26 hu p8 p9)
   let p11:=fun hu=>k142 p10 hu
   let p12:=fun hu=>k228 p3 hu
   let p13:=fun hu=>k176 hu p7
   let p14:=nn (fun hu=>k44 p12 p13 hu)
   let p15:=fun hu=>k196 p14 hu
   let p16:=nn (fun hu=>k63 p11 hu p15)
   let p17:=fun hu=>k351 hu p16
   let p18:=fun hu=>k312 hu a5
   let p19:=nn (fun hu=>k53 hu p17 p18)
   let p20:=fun hu=>k178 hu p19
   let p21:=fun hu=>k364 hu
   let p22:=fun hu=>k365 hu
   let p23:=fun hu=>k174 hu p1
   let p24:=nn (fun hu=>k34 hu p22 p23)
   let p25:=fun hu=>k300 hu p24
   let p26:=nn (fun hu=>k393 p3 hu p2 a3 a4 a5)
   let p27:=fun hu=>k165 hu p26
   let p28:=nn (fun hu=>k12 p25 p27 hu)
   let p29:=fun hu=>k272 p28 hu
   let p30:=nn (fun hu=>k48 hu p21 p29)
   let p31:=fun hu=>k125 hu p30
   let p32:=fun hu=>k223 hu p16
   let p33:=nn (fun hu=>k8 p31 p32 hu)
   let p34:=fun hu=>k124 p33 hu
   k37 p20 p2 p34
  have k402:c 21 = 0 → c 4 ≠ 1 → c 17 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k206 a0 hu
   let p1:=nn (fun hu=>k89 p0 hu a3)
   let p2:=fun hu=>k303 hu p1
   let p3:=fun hu=>k125 hu a0
   let p4:=nn (fun hu=>k8 p3 a1 hu)
   let p5:=fun hu=>k124 p4 hu
   k37 a2 p2 p5
  have k403:c 18 = 0 → c 17 ≠ 0 → c 43 ≠ 2 → c 46 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=fun hu=>k145 a0 hu
   let p2:=nn (fun hu=>k78 p1 a5 hu)
   let p3:=fun hu=>k160 hu p2
   let p4:=nn (fun hu=>k69 a4 hu p3)
   let p5:=fun hu=>k238 hu p4
   let p6:=nn (fun hu=>k26 hu p5 a6)
   let p7:=fun hu=>k142 p6 hu
   let p8:=fun hu=>k228 a0 hu
   let p9:=fun hu=>k176 hu p4
   let p10:=nn (fun hu=>k44 p8 p9 hu)
   let p11:=fun hu=>k196 p10 hu
   let p12:=nn (fun hu=>k63 p7 hu p11)
   let p13:=fun hu=>k223 hu p12
   let p14:=fun hu=>k402 hu p13 a1 a2
   let p15:=fun hu=>k364 hu
   let p16:=nn (fun hu=>k48 p14 p15 hu)
   let p17:=fun hu=>k126 hu p16
   let p18:=nn (fun hu=>k8 hu p13 p17)
   let p19:=fun hu=>k108 p18 hu
   let p20:=fun hu=>k129 p10 hu
   let p21:=nn (fun hu=>k76 p19 hu p20)
   let p22:=fun hu=>k347 p21 hu
   let p23:=nn (fun hu=>k84 p0 p22 hu)
   let p24:=fun hu=>k272 hu p16
   let p25:=nn (fun hu=>k395 p23 p24 p19 hu)
   let p26:=fun hu=>k189 p25 hu
   let p27:=fun hu=>k201 hu p21
   let p28:=nn (fun hu=>k12 hu p27 p24)
   let p29:=fun hu=>k300 p28 hu
   let p30:=fun hu=>k365 hu
   let p31:=nn (fun hu=>k34 p29 p30 hu)
   let p32:=fun hu=>k174 p31 hu
   k94 a3 p26 p32
  have k404:c 46 = 2 → c 38 ≠ 0 → c 5 ≠ 2 → c 18 ≠ 0 → c 2 ≠ 2 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k174 hu a0
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k300 hu p2
   let p4:=nn (fun hu=>k12 p3 hu a2)
   let p5:=fun hu=>k165 p4 hu
   let p6:=fun hu=>k190 hu a0
   let p7:=nn (fun hu=>k58 hu p5 p6)
   let p8:=fun hu=>k292 p7 hu
   let p9:=fun hu=>k395 hu a2 a1 p5
   let p10:=nn (fun hu=>k84 p8 hu p9)
   let p11:=fun hu=>k241 hu p10
   let p12:=nn (fun hu=>k41 a3 p11 hu)
   let p13:=fun hu=>k338 hu a0
   let p14:=nn (fun hu=>k387 p10 a3 hu p13)
   let p15:=fun hu=>k60 hu p14
   k396 p12 p15 a4 a5
  have k405:c 29 = 0 → c 11 ≠ 1 → c 7 ≠ 0 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k313 hu a0
   let p1:=nn (fun hu=>k4 p0 hu a3)
   let p2:=fun hu=>k340 p1 hu
   let p3:=fun hu=>k280 hu a0
   let p4:=nn (fun hu=>k24 p3 a1 hu)
   let p5:=fun hu=>k318 hu p4
   k17 a2 p2 p5
  have k406:c 4 ≠ 1 → c 18 ≠ 0 → c 7 ≠ 0 → c 17 ≠ 0 → c 2 ≠ 2 → c 43 ≠ 2 → c 46 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k402 hu a0 a3 a5
   let p1:=fun hu=>k364 hu
   let p2:=nn (fun hu=>k48 p0 p1 hu)
   let p3:=fun hu=>k126 hu p2
   let p4:=nn (fun hu=>k8 hu a0 p3)
   let p5:=fun hu=>k108 p4 hu
   let p6:=fun hu=>k272 hu p2
   let p7:=fun hu=>k404 hu p5 p6 a1 a4 a7
   let p8:=nn (fun hu=>k94 a6 hu p7)
   let p9:=fun hu=>k226 hu p8
   let p10:=fun hu=>k405 hu p9 a2 a4
   let p11:=fun hu=>k396 hu p10 a4 a7
   let p12:=nn (fun hu=>k41 a1 hu p11)
   let p13:=fun hu=>k241 p12 hu
   let p14:=fun hu=>k189 hu p8
   let p15:=fun hu=>k395 hu p6 p5 p14
   let p16:=nn (fun hu=>k84 hu p13 p15)
   let p17:=fun hu=>k197 hu p16
   let p18:=fun hu=>k337 hu p8
   let p19:=fun hu=>k290 p12 hu
   let p20:=nn (fun hu=>k59 p10 p19 hu)
   let p21:=fun hu=>k141 p20 hu
   k75 p17 p18 p21
  have k407:c 14 = 2 → c 46 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k355 hu a0
   let p1:=fun hu=>k401 hu p0 a1 a2 a3 a4
   let p2:=fun hu=>k264 a0 hu
   let p3:=nn (fun hu=>k67 hu p1 p2)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k135 a0 hu
   let p6:=fun hu=>k261 hu a4
   let p7:=fun hu=>k403 hu p4 p5 a1 a2 a3 p6
   let p8:=fun hu=>k360 hu p3
   let p9:=nn (fun hu=>k406 hu p7 p8 p4 p0 p5 a1 a3)
   let p10:=fun hu=>k123 p9 hu
   let p11:=fun hu=>k400 p7 hu p10 p0 a2 a3 a4
   let p12:=nn (fun hu=>k94 a1 hu p11)
   let p13:=fun hu=>k226 hu p12
   let p14:=fun hu=>k405 hu p13 p8 p0
   let p15:=fun hu=>k223 p9 hu
   let p16:=fun hu=>k391 hu p15 p0 a2 a3 p6
   let p17:=nn (fun hu=>k59 p14 p16 hu)
   let p18:=fun hu=>k291 hu p17
   let p19:=nn (fun hu=>k41 p7 hu p18)
   let p20:=fun hu=>k229 p19 hu
   let p21:=fun hu=>k337 hu p12
   let p22:=fun hu=>k189 hu p12
   let p23:=fun hu=>k397 hu p7 p14 p21 p22 p10 a2 a4
   let p24:=nn (fun hu=>k44 hu p20 p23)
   let p25:=fun hu=>k127 p24 hu
   let p26:=fun hu=>k109 p9 hu
   let p27:=fun hu=>k141 p17 hu
   let p28:=nn (fun hu=>k75 hu p21 p27)
   let p29:=fun hu=>k197 p28 hu
   let p30:=fun hu=>k387 hu p7 p16 p27
   let p31:=nn (fun hu=>k84 p29 p30 hu)
   let p32:=fun hu=>k348 hu p31
   k76 p25 p26 p32
  have k408:c 43 ≠ 2 → c 31 ≠ 0 → c 19 ≠ 1 → c 43 ≠ 1 → c 7 ≠ 0 → c 17 ≠ 0 → c 29 ≠ 0 → c 18 ≠ 2 → c 2 ≠ 2 → c 46 = 1 → c 46 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
   let p0:=fun hu=>k337 hu a9
   let p1:=fun hu=>k403 hu a5 a0 a10 a11 a12 a13
   let p2:=nn (fun hu=>k41 p1 hu a7)
   let p3:=fun hu=>k290 p2 hu
   let p4:=nn (fun hu=>k59 a6 p3 hu)
   let p5:=fun hu=>k141 p4 hu
   let p6:=nn (fun hu=>k75 hu p0 p5)
   let p7:=fun hu=>k241 p2 hu
   let p8:=nn (fun hu=>k89 hu a3 a0)
   let p9:=fun hu=>k206 hu p8
   let p10:=fun hu=>k364 hu
   let p11:=nn (fun hu=>k48 p9 p10 hu)
   let p12:=fun hu=>k272 hu p11
   let p13:=nn (fun hu=>k406 hu p1 a4 a5 a8 a0 a10 a12)
   let p14:=fun hu=>k11 p13 hu
   let p15:=fun hu=>k189 hu a9
   let p16:=fun hu=>k394 hu p14 a1 p1 a6 p0 p15
   let p17:=nn (fun hu=>k44 hu a2 p16)
   let p18:=fun hu=>k127 p17 hu
   let p19:=fun hu=>k395 hu p12 p18 p15
   let p20:=nn (fun hu=>k84 hu p7 p19)
   k197 p6 p20
  have k409:c 1 = 0 → c 30 ≠ 1 → c 3 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k181 a0 hu
   let p1:=nn (fun hu=>k7 p0 a2 hu)
   let p2:=fun hu=>k295 a0 hu
   let p3:=nn (fun hu=>k62 p2 a1 hu)
   k321 p1 p3
  have k410:c 1 = 2 → c 30 ≠ 1 → c 3 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k183 a0 hu
   let p1:=nn (fun hu=>k7 hu a2 p0)
   let p2:=fun hu=>k297 a0 hu
   let p3:=nn (fun hu=>k62 hu a1 p2)
   k319 p1 p3
  have k411:c 41 = 0 → c 38 ≠ 2 → c 5 ≠ 0 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k346 hu a0
   let p1:=nn (fun hu=>k76 p0 hu a1)
   let p2:=fun hu=>k201 hu p1
   let p3:=fun hu=>k292 hu a0
   let p4:=nn (fun hu=>k58 p3 a3 hu)
   let p5:=fun hu=>k166 hu p4
   k12 a2 p2 p5
  have k412:c 2 ≠ 2 → c 46 = 1 → c 2 ≠ 0 → c 32 ≠ 0 → c 43 ≠ 0 → c 46 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k326 hu a1
   let p2:=fun hu=>k285 hu a8
   let p3:=nn (fun hu=>k72 hu p1 p2)
   let p4:=fun hu=>k231 p3 hu
   let p5:=fun hu=>k398 a1 hu a0 a6 a7 a8
   let p6:=nn (fun hu=>k67 a3 p5 hu)
   let p7:=fun hu=>k276 p6 hu
   let p8:=nn (fun hu=>k92 p4 hu p7)
   let p9:=fun hu=>k137 hu p8
   let p10:=fun hu=>k312 hu a8
   let p11:=nn (fun hu=>k53 hu p9 p10)
   let p12:=fun hu=>k178 hu p11
   let p13:=fun hu=>k187 hu p6
   let p14:=nn (fun hu=>k37 p12 hu p13)
   let p15:=fun hu=>k303 p14 hu
   let p16:=nn (fun hu=>k89 a4 p15 hu)
   let p17:=fun hu=>k207 hu p16
   let p18:=nn (fun hu=>k48 hu p0 p17)
   let p19:=fun hu=>k125 hu p18
   let p20:=fun hu=>k123 hu p14
   let p21:=nn (fun hu=>k8 p19 p20 hu)
   let p22:=fun hu=>k110 p21 hu
   let p23:=fun hu=>k271 hu p18
   let p24:=fun hu=>k189 hu a1
   let p25:=fun hu=>k411 hu p22 p23 p24
   let p26:=nn (fun hu=>k4 a2 hu a0)
   let p27:=fun hu=>k314 p26 hu
   let p28:=fun hu=>k340 p26 hu
   let p29:=fun hu=>k362 hu p6
   let p30:=nn (fun hu=>k17 hu p28 p29)
   let p31:=fun hu=>k316 p30 hu
   let p32:=fun hu=>k226 hu a1
   let p33:=nn (fun hu=>k24 p31 p32 hu)
   let p34:=fun hu=>k282 p33 hu
   let p35:=nn (fun hu=>k59 hu p27 p34)
   let p36:=fun hu=>k139 p35 hu
   let p37:=fun hu=>k337 hu a1
   let p38:=nn (fun hu=>k75 p36 p37 hu)
   let p39:=fun hu=>k199 p38 hu
   let p40:=nn (fun hu=>k84 p25 hu p39)
   let p41:=fun hu=>k347 hu p40
   let p42:=nn (fun hu=>k76 hu p41 p22)
   let p43:=fun hu=>k127 hu p42
   let p44:=fun hu=>k350 p11 hu
   let p45:=fun hu=>k224 p21 hu
   let p46:=nn (fun hu=>k63 p44 hu p45)
   let p47:=fun hu=>k195 hu p46
   let p48:=fun hu=>k289 hu p35
   let p49:=fun hu=>k241 hu p40
   let p50:=nn (fun hu=>k41 p48 p49 hu)
   let p51:=fun hu=>k230 p50 hu
   k44 p43 p47 p51
  have k413:c 44 = 2 → c 7 ≠ 2 → c 8 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k270 hu a0
   let p1:=nn (fun hu=>k21 hu a2 p0)
   let p2:=fun hu=>k211 hu p1
   let p3:=fun hu=>k276 hu a0
   let p4:=nn (fun hu=>k67 a3 hu p3)
   let p5:=fun hu=>k361 hu p4
   k17 p2 p5 a1
  have k414:c 38 = 0 → c 19 ≠ 2 → c 4 ≠ 1 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k127 hu a0
   let p1:=nn (fun hu=>k44 p0 hu a1)
   let p2:=fun hu=>k195 p1 hu
   let p3:=fun hu=>k108 hu a0
   let p4:=nn (fun hu=>k8 p3 a2 hu)
   let p5:=fun hu=>k224 p4 hu
   k63 a3 p2 p5
  have k415:c 41 = 1 → c 38 ≠ 2 → c 4 ≠ 1 → c 31 ≠ 0 → c 18 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k347 hu a0
   let p1:=nn (fun hu=>k76 hu p0 a1)
   let p2:=fun hu=>k241 hu a0
   let p3:=nn (fun hu=>k41 a4 p2 hu)
   let p4:=fun hu=>k230 p3 hu
   k414 p1 p4 a2 a3
  have k416:c 46 = 1 → c 2 ≠ 0 → c 32 ≠ 0 → c 43 ≠ 0 → c 46 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k337 hu a0
   let p1:=fun hu=>k364 hu
   let p2:=fun hu=>k326 hu a0
   let p3:=fun hu=>k285 hu a7
   let p4:=nn (fun hu=>k72 hu p2 p3)
   let p5:=fun hu=>k231 p4 hu
   let p6:=nn (fun hu=>k412 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p7:=fun hu=>k341 p6 hu
   let p8:=fun hu=>k278 hu a0
   let p9:=fun hu=>k413 hu p7 p8 a2
   let p10:=nn (fun hu=>k92 p5 hu p9)
   let p11:=fun hu=>k137 hu p10
   let p12:=fun hu=>k312 hu a7
   let p13:=nn (fun hu=>k53 hu p11 p12)
   let p14:=fun hu=>k178 hu p13
   let p15:=fun hu=>k275 hu p10
   let p16:=nn (fun hu=>k67 a2 p15 hu)
   let p17:=fun hu=>k187 hu p16
   let p18:=nn (fun hu=>k37 p14 hu p17)
   let p19:=fun hu=>k303 p18 hu
   let p20:=nn (fun hu=>k89 a3 p19 hu)
   let p21:=fun hu=>k207 hu p20
   let p22:=nn (fun hu=>k48 hu p1 p21)
   let p23:=fun hu=>k125 hu p22
   let p24:=fun hu=>k123 hu p18
   let p25:=nn (fun hu=>k8 p23 p24 hu)
   let p26:=fun hu=>k110 p25 hu
   let p27:=fun hu=>k271 hu p22
   let p28:=fun hu=>k189 hu a0
   let p29:=fun hu=>k411 hu p26 p27 p28
   let p30:=fun hu=>k350 p13 hu
   let p31:=fun hu=>k157 p6 hu
   let p32:=nn (fun hu=>k78 hu a6 p31)
   let p33:=fun hu=>k145 hu p32
   let p34:=fun hu=>k415 hu p26 p24 p30 p33
   let p35:=nn (fun hu=>k84 p29 p34 hu)
   let p36:=fun hu=>k199 hu p35
   let p37:=nn (fun hu=>k75 hu p0 p36)
   let p38:=fun hu=>k139 hu p37
   let p39:=fun hu=>k242 hu p35
   let p40:=nn (fun hu=>k41 p33 hu p39)
   let p41:=fun hu=>k290 p40 hu
   let p42:=fun hu=>k315 p6 hu
   k59 p38 p41 p42
  have k417:c 7 = 1 → c 18 ≠ 2 → c 11 ≠ 2 → c 2 ≠ 0 → c 39 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k340 hu a0
   let p1:=nn (fun hu=>k4 a3 p0 hu)
   let p2:=fun hu=>k157 p1 hu
   let p3:=nn (fun hu=>k78 hu a4 p2)
   let p4:=fun hu=>k145 hu p3
   let p5:=fun hu=>k317 a0 hu
   let p6:=nn (fun hu=>k24 hu p5 a2)
   let p7:=fun hu=>k280 p6 hu
   let p8:=fun hu=>k315 p1 hu
   let p9:=nn (fun hu=>k59 p7 hu p8)
   let p10:=fun hu=>k290 hu p9
   k41 p4 p10 a1
  have k418:c 17 = 1 → c 7 ≠ 1 → c 8 ≠ 2 → c 32 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k186 a0 hu
   let p1:=nn (fun hu=>k67 a3 p0 hu)
   let p2:=fun hu=>k362 hu p1
   let p3:=nn (fun hu=>k17 hu a1 p2)
   let p4:=fun hu=>k211 p3 hu
   let p5:=fun hu=>k179 a0 hu
   let p6:=nn (fun hu=>k53 hu p5 a4)
   let p7:=fun hu=>k136 p6 hu
   let p8:=fun hu=>k276 p1 hu
   let p9:=nn (fun hu=>k92 p7 hu p8)
   let p10:=fun hu=>k269 hu p9
   k21 p4 p10 a2
  have k419:c 18 ≠ 2 → c 17 ≠ 2 → c 46 = 2 → c 2 ≠ 0 → c 32 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k227 hu a2
   let p1:=fun hu=>k417 hu a0 p0 a3 a6
   let p2:=fun hu=>k279 hu a2
   let p3:=fun hu=>k312 hu a7
   let p4:=fun hu=>k418 hu p1 p2 a4 p3
   let p5:=nn (fun hu=>k37 hu p4 a1)
   let p6:=fun hu=>k178 p5 hu
   let p7:=nn (fun hu=>k53 p6 hu p3)
   let p8:=fun hu=>k351 p7 hu
   let p9:=fun hu=>k261 hu a7
   let p10:=nn (fun hu=>k390 hu a2 p8 a5 a6 p9)
   let p11:=nn (fun hu=>k391 p10 p8 hu a5 a6 p9)
   let p12:=fun hu=>k399 hu a2 p4 a5 a6 a7
   let p13:=nn (fun hu=>k41 hu p12 a0)
   let p14:=fun hu=>k145 p13 hu
   let p15:=nn (fun hu=>k78 p14 a6 hu)
   k157 p11 p15
  have k420:c 7 ≠ 1 → c 18 ≠ 0 → c 17 ≠ 2 → c 46 = 2 → c 32 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k279 hu a3
   let p1:=fun hu=>k312 hu a7
   let p2:=fun hu=>k418 hu a0 p0 a4 p1
   let p3:=nn (fun hu=>k400 a1 a3 p2 hu a5 a6 a7)
   let p4:=fun hu=>k341 p3 hu
   let p5:=nn (fun hu=>k17 hu a0 p4)
   let p6:=fun hu=>k316 p5 hu
   let p7:=nn (fun hu=>k37 hu p2 a2)
   let p8:=fun hu=>k178 p7 hu
   let p9:=nn (fun hu=>k53 p8 hu p1)
   let p10:=fun hu=>k351 p9 hu
   let p11:=fun hu=>k261 hu a7
   let p12:=nn (fun hu=>k390 hu a3 p10 a5 a6 p11)
   let p13:=fun hu=>k281 hu p12
   let p14:=fun hu=>k227 hu a3
   k24 p6 p13 p14
  have k421:c 4 = 2 → c 46 = 2 → c 2 ≠ 0 → c 32 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k124 a0 hu
   let p1:=nn (fun hu=>k419 hu p0 a1 a2 a3 a4 a5 a6)
   let p2:=fun hu=>k43 hu p1
   let p3:=nn (fun hu=>k420 hu p2 p0 a1 a3 a4 a5 a6)
   let p4:=fun hu=>k317 p3 hu
   let p5:=fun hu=>k227 hu a1
   let p6:=nn (fun hu=>k24 hu p4 p5)
   let p7:=fun hu=>k280 p6 hu
   let p8:=fun hu=>k291 p1 hu
   let p9:=nn (fun hu=>k59 p7 hu p8)
   let p10:=fun hu=>k140 p9 hu
   let p11:=fun hu=>k338 hu a1
   let p12:=nn (fun hu=>k75 hu p10 p11)
   let p13:=fun hu=>k197 p12 hu
   let p14:=fun hu=>k110 a0 hu
   let p15:=fun hu=>k11 hu a0
   let p16:=fun hu=>k212 p3 hu
   let p17:=fun hu=>k279 hu a1
   let p18:=nn (fun hu=>k21 hu p16 p17)
   let p19:=fun hu=>k268 p18 hu
   let p20:=fun hu=>k20 p3 hu
   let p21:=fun hu=>k413 hu p20 p16 a3
   let p22:=nn (fun hu=>k92 p19 hu p21)
   let p23:=fun hu=>k137 hu p22
   let p24:=fun hu=>k312 hu a6
   let p25:=nn (fun hu=>k53 hu p23 p24)
   let p26:=fun hu=>k350 p25 hu
   let p27:=fun hu=>k415 hu p14 p15 p26 p2
   let p28:=fun hu=>k242 p1 hu
   k84 p13 p27 p28
  have k422:c 17 = 1 → c 4 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k123 hu a0
   let p1:=nn (fun hu=>k8 hu p0 a1)
   let p2:=fun hu=>k125 p1 hu
   let p3:=fun hu=>k364 hu
   let p4:=fun hu=>k303 a0 hu
   let p5:=nn (fun hu=>k89 a2 p4 hu)
   let p6:=fun hu=>k207 hu p5
   k48 p2 p3 p6
  have k423:c 17 ≠ 2 → c 18 ≠ 0 → c 17 ≠ 1 → c 46 = 2 → c 32 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k420 hu a1 a0 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k212 p0 hu
   let p2:=fun hu=>k279 hu a3
   let p3:=nn (fun hu=>k21 hu p1 p2)
   let p4:=nn (fun hu=>k37 hu a2 a0)
   let p5:=fun hu=>k178 p4 hu
   let p6:=fun hu=>k312 hu a7
   let p7:=nn (fun hu=>k53 p5 hu p6)
   let p8:=fun hu=>k137 p7 hu
   let p9:=fun hu=>k20 p0 hu
   let p10:=fun hu=>k413 hu p9 p1 a4
   let p11:=nn (fun hu=>k92 hu p8 p10)
   k268 p3 p11
  have k424:c 18 = 2 → c 17 ≠ 1 → c 46 = 2 → c 32 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k365 hu
   let p1:=fun hu=>k174 hu a2
   let p2:=nn (fun hu=>k34 hu p0 p1)
   let p3:=fun hu=>k300 hu p2
   let p4:=fun hu=>k43 hu a0
   let p5:=nn (fun hu=>k423 hu p4 a1 a2 a3 a4 a5 a6)
   let p6:=fun hu=>k187 p5 hu
   let p7:=nn (fun hu=>k67 a3 hu p6)
   let p8:=fun hu=>k361 hu p7
   let p9:=nn (fun hu=>k400 p4 a2 a1 hu a4 a5 a6)
   let p10:=fun hu=>k341 p9 hu
   let p11:=nn (fun hu=>k17 hu p8 p10)
   let p12:=fun hu=>k316 p11 hu
   let p13:=fun hu=>k227 hu a2
   let p14:=nn (fun hu=>k24 p12 hu p13)
   let p15:=fun hu=>k281 p14 hu
   let p16:=fun hu=>k338 hu a2
   let p17:=fun hu=>k387 hu p4 p15 p16
   let p18:=fun hu=>k242 a0 hu
   let p19:=nn (fun hu=>k84 hu p17 p18)
   let p20:=fun hu=>k292 hu p19
   let p21:=fun hu=>k190 hu a2
   let p22:=nn (fun hu=>k58 p20 hu p21)
   let p23:=fun hu=>k165 hu p22
   let p24:=fun hu=>k230 a0 hu
   let p25:=nn (fun hu=>k388 p18 p17 p24 a2 hu)
   let p26:=fun hu=>k223 hu p25
   let p27:=fun hu=>k39 hu p5
   let p28:=fun hu=>k304 p5 hu
   let p29:=fun hu=>k402 hu p26 p27 p28
   let p30:=fun hu=>k364 hu
   let p31:=nn (fun hu=>k48 p29 p30 hu)
   let p32:=fun hu=>k272 hu p31
   k12 p3 p23 p32
  have k425:c 48 = 2 → c 49 = 2 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k385 hu a0 a1 a2 a3
   let p1:=fun hu=>k258 hu a1
   let p2:=nn (fun hu=>k98 hu p0 p1)
   let p3:=fun hu=>k217 hu p2
   let p4:=fun hu=>k193 hu a1
   let p5:=nn (fun hu=>k71 p3 hu p4)
   let p6:=fun hu=>k266 hu p5
   let p7:=fun hu=>k205 hu a1
   let p8:=nn (fun hu=>k57 hu p6 p7)
   let p9:=fun hu=>k307 p8 hu
   let p10:=fun hu=>k357 hu p2
   let p11:=fun hu=>k150 hu p5
   let p12:=nn (fun hu=>k25 p10 p11 hu)
   let p13:=fun hu=>k236 p12 hu
   let p14:=nn (fun hu=>k85 p9 hu p13)
   let p15:=fun hu=>k171 hu p14
   let p16:=fun hu=>k335 hu a0
   let p17:=nn (fun hu=>k46 hu p15 p16)
   let p18:=fun hu=>k208 hu p17
   let p19:=fun hu=>k107 hu a0
   let p20:=fun hu=>k392 hu p18 p19
   let p21:=fun hu=>k253 hu p14
   let p22:=fun hu=>k130 hu p2
   let p23:=fun hu=>k120 hu a1
   let p24:=nn (fun hu=>k2 p22 hu p23)
   let p25:=fun hu=>k244 p24 hu
   let p26:=fun hu=>k409 hu p21 p25
   let p27:=fun hu=>k410 hu p21 p25
   let p28:=nn (fun hu=>k3 p26 hu p27)
   let p29:=fun hu=>k247 p28 hu
   let p30:=fun hu=>k214 p17 hu
   let p31:=fun hu=>k162 hu p14
   let p32:=fun hu=>k407 hu p20 p30 p31 a2
   let p33:=nn (fun hu=>k30 hu p29 p32)
   let p34:=fun hu=>k353 hu p33
   let p35:=fun hu=>k262 p33 hu
   let p36:=fun hu=>k133 p33 hu
   let p37:=fun hu=>k416 hu p34 p35 p36 p20 p30 p31 a2
   let p38:=nn (fun hu=>k94 p20 p37 hu)
   let p39:=fun hu=>k421 hu p38 p34 p35 p30 p31 a2
   let p40:=fun hu=>k422 hu p39 p36
   let p41:=fun hu=>k399 hu p38 p40 p30 p31 a2
   let p42:=fun hu=>k424 hu p40 p38 p35 p30 p31 a2
   let p43:=nn (fun hu=>k41 hu p41 p42)
   let p44:=nn (fun hu=>k419 p42 hu p38 p34 p35 p30 p31 a2)
   let p45:=fun hu=>k39 hu p44
   let p46:=fun hu=>k304 p44 hu
   let p47:=fun hu=>k261 hu a2
   k403 p43 p45 p46 p20 p30 p31 p47
  have k426:c 33 ≠ 0 → c 46 = 2 → c 39 ≠ 1 → c 14 = 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k353 hu a3
   let p1:=fun hu=>k262 a3 hu
   let p2:=fun hu=>k421 hu a1 p0 p1 a0 a2 a4
   let p3:=fun hu=>k133 a3 hu
   let p4:=fun hu=>k422 hu p2 p3
   let p5:=fun hu=>k399 hu a1 p4 a0 a2 a4
   let p6:=fun hu=>k424 hu p4 a1 p1 a0 a2 a4
   let p7:=nn (fun hu=>k41 hu p5 p6)
   let p8:=nn (fun hu=>k419 p6 hu a1 p0 p1 a0 a2 a4)
   let p9:=fun hu=>k39 hu p8
   let p10:=fun hu=>k304 p8 hu
   let p11:=fun hu=>k96 hu a1
   let p12:=fun hu=>k261 hu a4
   k403 p7 p9 p10 p11 a0 a2 p12
  have k427:c 46 = 2 → c 39 ≠ 1 → c 14 = 0 → c 48 ≠ 2 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k221 hu a0
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k305 p2 hu
   let p4:=nn (fun hu=>k426 hu a0 a1 a2 a4)
   let p5:=fun hu=>k237 hu p4
   let p6:=fun hu=>k261 hu a4
   let p7:=nn (fun hu=>k26 p5 hu p6)
   let p8:=fun hu=>k344 p7 hu
   let p9:=nn (fun hu=>k99 hu p8 a3)
   let p10:=fun hu=>k105 hu p9
   let p11:=fun hu=>k169 hu a0
   let p12:=nn (fun hu=>k82 p10 hu p11)
   let p13:=fun hu=>k250 hu p12
   let p14:=nn (fun hu=>k35 p3 p13 hu)
   let p15:=fun hu=>k154 p14 hu
   let p16:=nn (fun hu=>k51 hu a5 p15)
   let p17:=fun hu=>k114 p16 hu
   let p18:=fun hu=>k214 hu p4
   let p19:=fun hu=>k210 p14 hu
   let p20:=nn (fun hu=>k46 p18 hu p19)
   let p21:=fun hu=>k171 p20 hu
   let p22:=fun hu=>k158 p4 hu
   let p23:=nn (fun hu=>k78 p22 a1 hu)
   let p24:=fun hu=>k163 p23 hu
   k85 p17 p21 p24
  have k428:c 33 = 0 → c 46 ≠ 2 → c 39 ≠ 1 → c 2 ≠ 0 → c 48 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k158 a0 hu
   let p1:=nn (fun hu=>k78 p0 a2 hu)
   let p2:=fun hu=>k157 hu p1
   let p3:=nn (fun hu=>k4 a3 hu p2)
   let p4:=fun hu=>k340 p3 hu
   let p5:=fun hu=>k237 hu a0
   let p6:=fun hu=>k261 hu a5
   let p7:=nn (fun hu=>k26 p5 hu p6)
   let p8:=fun hu=>k344 p7 hu
   let p9:=nn (fun hu=>k99 hu p8 a4)
   let p10:=fun hu=>k322 hu p9
   let p11:=fun hu=>k288 hu a5
   let p12:=nn (fun hu=>k49 p10 hu p11)
   let p13:=fun hu=>k331 p12 hu
   let p14:=nn (fun hu=>k94 hu p13 a1)
   let p15:=fun hu=>k173 hu p14
   let p16:=fun hu=>k365 hu
   let p17:=nn (fun hu=>k34 p15 p16 hu)
   let p18:=fun hu=>k301 hu p17
   let p19:=fun hu=>k188 hu p14
   let p20:=fun hu=>k70 a0 hu
   let p21:=fun hu=>k375 hu p18 p19 p20 p0 p6
   let p22:=fun hu=>k336 hu p14
   let p23:=fun hu=>k225 hu p14
   k382 p2 p4 p21 p18 p22 p23 p20 p0 p6
  have k429:c 46 ≠ 0 → c 33 ≠ 0 → c 46 ≠ 2 → c 39 ≠ 1 → c 14 = 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k94 a0 hu a2)
   let p1:=fun hu=>k353 hu a4
   let p2:=fun hu=>k262 a4 hu
   let p3:=fun hu=>k133 a4 hu
   k416 p0 p1 p2 p3 a0 a1 a3 a5
  have k430:c 39 ≠ 1 → c 14 = 0 → c 48 ≠ 2 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k427 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k353 hu a1
   let p2:=fun hu=>k428 hu p0 a0 p1 a2 a3
   let p3:=nn (fun hu=>k429 hu p2 p0 a0 a1 a3)
   let p4:=fun hu=>k330 hu p3
   let p5:=fun hu=>k288 hu a3
   let p6:=nn (fun hu=>k49 p4 hu p5)
   let p7:=fun hu=>k323 p6 hu
   let p8:=nn (fun hu=>k99 hu p7 a2)
   let p9:=fun hu=>k333 hu p8
   let p10:=fun hu=>k343 hu p8
   let p11:=fun hu=>k261 hu a3
   let p12:=nn (fun hu=>k26 p10 hu p11)
   let p13:=fun hu=>k238 p12 hu
   let p14:=nn (fun hu=>k69 p2 p13 hu)
   let p15:=fun hu=>k216 hu p14
   let p16:=nn (fun hu=>k46 p9 hu p15)
   let p17:=fun hu=>k209 hu p16
   let p18:=fun hu=>k220 hu p3
   let p19:=fun hu=>k367 hu
   let p20:=nn (fun hu=>k23 p18 p19 hu)
   let p21:=fun hu=>k306 p20 hu
   let p22:=nn (fun hu=>k35 hu p17 p21)
   let p23:=fun hu=>k152 p22 hu
   let p24:=fun hu=>k160 p14 hu
   let p25:=nn (fun hu=>k78 hu a0 p24)
   let p26:=fun hu=>k161 p25 hu
   let p27:=fun hu=>k171 p16 hu
   let p28:=nn (fun hu=>k85 p26 p27 hu)
   let p29:=fun hu=>k116 hu p28
   k51 p23 a4 p29
  have k431:c 42 = 0 → c 1 ≠ 0 → c 49 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k307 hu a0
   let p1:=fun hu=>k205 hu a2
   let p2:=nn (fun hu=>k57 p0 hu p1)
   let p3:=fun hu=>k266 p2 hu
   let p4:=fun hu=>k193 hu a2
   let p5:=nn (fun hu=>k71 hu p3 p4)
   let p6:=fun hu=>k217 p5 hu
   let p7:=fun hu=>k252 hu a0
   let p8:=nn (fun hu=>k377 a1 p7 hu)
   let p9:=fun hu=>k243 hu p8
   let p10:=fun hu=>k120 hu a2
   let p11:=nn (fun hu=>k2 p9 hu p10)
   let p12:=fun hu=>k131 p11 hu
   let p13:=fun hu=>k258 hu a2
   k98 p6 p12 p13
  have k432:c 47 = 0 → c 12 ≠ 2 → c 34 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k357 hu a0
   let p1:=nn (fun hu=>k25 p0 hu a1)
   let p2:=fun hu=>k217 hu a0
   let p3:=nn (fun hu=>k71 p2 hu a2)
   k150 p1 p3
  have k433:c 12 ≠ 2 → c 49 = 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k193 hu a1
   let p1:=fun hu=>k432 hu a0 p0
   let p2:=fun hu=>k258 hu a1
   let p3:=nn (fun hu=>k98 p1 hu p2)
   let p4:=fun hu=>k358 hu p3
   let p5:=nn (fun hu=>k25 hu p4 a0)
   let p6:=fun hu=>k218 hu p3
   let p7:=nn (fun hu=>k71 hu p6 p0)
   k149 p5 p7
  have k434:c 46 = 0 → c 39 = 1 → c 43 ≠ 2 → c 14 ≠ 0 → c 39 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k325 hu a0
   let p1:=fun hu=>k285 hu a5
   let p2:=nn (fun hu=>k72 p0 hu p1)
   let p3:=fun hu=>k232 p2 hu
   let p4:=fun hu=>k173 hu a0
   let p5:=fun hu=>k365 hu
   let p6:=nn (fun hu=>k34 p4 p5 hu)
   let p7:=fun hu=>k301 hu p6
   let p8:=fun hu=>k188 hu a0
   let p9:=fun hu=>k159 hu a1
   let p10:=fun hu=>k261 hu a5
   let p11:=fun hu=>k375 hu p7 p8 p9 a4 p10
   let p12:=fun hu=>k336 hu a0
   let p13:=fun hu=>k277 hu a0
   let p14:=fun hu=>k225 hu a0
   let p15:=fun hu=>k383 hu a3 p11 p7 p12 p13 p14 p9 a4 p10
   let p16:=nn (fun hu=>k92 hu p3 p15)
   let p17:=fun hu=>k136 hu p16
   let p18:=fun hu=>k312 hu a5
   let p19:=nn (fun hu=>k53 p17 hu p18)
   let p20:=fun hu=>k179 hu p19
   let p21:=fun hu=>k274 hu p16
   let p22:=fun hu=>k384 hu p20 p21 a2
   let p23:=nn (fun hu=>k30 a3 p22 hu)
   let p24:=fun hu=>k355 hu p23
   let p25:=nn (fun hu=>k379 a1 p24 hu p11 p12 p14)
   let p26:=fun hu=>k264 p23 hu
   let p27:=nn (fun hu=>k67 p21 hu p26)
   k361 p25 p27
  have k435:c 48 = 1 → c 33 ≠ 1 → c 20 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k344 hu a0
   let p1:=nn (fun hu=>k26 hu p0 a3)
   let p2:=fun hu=>k237 p1 hu
   let p3:=fun hu=>k334 hu a0
   let p4:=nn (fun hu=>k46 a2 p3 hu)
   let p5:=fun hu=>k216 p4 hu
   k69 p2 a1 p5
  have k436:c 39 = 1 → c 16 ≠ 2 → c 43 ≠ 2 → c 14 ≠ 0 → c 20 ≠ 0 → c 39 ≠ 0 → c 48 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k434 hu a0 a2 a3 a5 a7
   let p2:=fun hu=>k159 hu a0
   let p3:=fun hu=>k261 hu a7
   let p4:=fun hu=>k435 hu p2 a4 p3
   let p5:=nn (fun hu=>k99 hu p4 a6)
   let p6:=fun hu=>k322 hu p5
   let p7:=fun hu=>k288 hu a7
   let p8:=nn (fun hu=>k49 p6 hu p7)
   let p9:=fun hu=>k331 p8 hu
   let p10:=nn (fun hu=>k94 p1 p9 hu)
   let p11:=fun hu=>k221 hu p10
   let p12:=nn (fun hu=>k23 hu p0 p11)
   let p13:=fun hu=>k305 p12 hu
   let p14:=fun hu=>k105 hu p5
   let p15:=fun hu=>k169 hu p10
   let p16:=nn (fun hu=>k82 p14 hu p15)
   let p17:=fun hu=>k250 hu p16
   k35 p13 p17 a1
  have k437:c 46 = 2 → c 40 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k221 hu a0
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k305 p2 hu
   let p4:=fun hu=>k169 hu a0
   let p5:=nn (fun hu=>k82 a1 hu p4)
   let p6:=fun hu=>k250 hu p5
   k35 p3 p6 a2
  have k438:c 33 ≠ 1 → c 16 ≠ 2 → c 43 ≠ 2 → c 14 ≠ 0 → c 20 ≠ 0 → c 39 ≠ 0 → c 48 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k261 hu a7
   let p1:=fun hu=>k435 hu a0 a4 p0
   let p2:=nn (fun hu=>k99 hu p1 a6)
   let p3:=fun hu=>k322 hu p2
   let p4:=fun hu=>k288 hu a7
   let p5:=nn (fun hu=>k49 p3 hu p4)
   let p6:=fun hu=>k331 p5 hu
   let p7:=fun hu=>k105 hu p2
   let p8:=fun hu=>k437 hu p7 a1
   let p9:=nn (fun hu=>k94 hu p6 p8)
   let p10:=fun hu=>k325 hu p9
   let p11:=fun hu=>k285 hu a7
   let p12:=nn (fun hu=>k72 p10 hu p11)
   let p13:=fun hu=>k232 p12 hu
   let p14:=fun hu=>k173 hu p9
   let p15:=fun hu=>k365 hu
   let p16:=nn (fun hu=>k34 p14 p15 hu)
   let p17:=fun hu=>k301 hu p16
   let p18:=fun hu=>k188 hu p9
   let p19:=fun hu=>k375 hu p17 p18 a0 a5 p0
   let p20:=fun hu=>k336 hu p9
   let p21:=fun hu=>k277 hu p9
   let p22:=fun hu=>k225 hu p9
   let p23:=fun hu=>k383 hu a3 p19 p17 p20 p21 p22 a0 a5 p0
   let p24:=nn (fun hu=>k92 hu p13 p23)
   let p25:=fun hu=>k136 hu p24
   let p26:=fun hu=>k312 hu a7
   let p27:=nn (fun hu=>k53 p25 hu p26)
   let p28:=fun hu=>k179 hu p27
   let p29:=fun hu=>k274 hu p24
   let p30:=fun hu=>k384 hu p28 p29 a2
   let p31:=fun hu=>k436 hu a1 a2 a3 a4 a5 a6 a7
   let p32:=nn (fun hu=>k78 a5 p31 hu)
   let p33:=fun hu=>k157 hu p32
   let p34:=nn (fun hu=>k382 p33 hu p19 p17 p20 p22 a0 a5 p0)
   let p35:=fun hu=>k361 p34 hu
   let p36:=nn (fun hu=>k67 p29 p35 hu)
   let p37:=fun hu=>k264 hu p36
   k30 a3 p30 p37
  have k439:c 42 = 0 → c 49 = 2 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k431 a0 hu a1)
   let p1:=fun hu=>k246 p0 hu
   let p2:=fun hu=>k114 hu a0
   let p3:=nn (fun hu=>k51 p2 a3 hu)
   let p4:=fun hu=>k154 hu p3
   let p5:=fun hu=>k113 p3 hu
   let p6:=fun hu=>k170 hu a0
   let p7:=fun hu=>k161 hu a0
   let p8:=fun hu=>k425 hu a1 a2 a3
   let p9:=nn (fun hu=>k438 hu p4 p5 p1 p6 p7 p8 a2)
   let p10:=fun hu=>k238 hu p9
   let p11:=fun hu=>k261 hu a2
   let p12:=nn (fun hu=>k26 hu p10 p11)
   let p13:=fun hu=>k343 p12 hu
   let p14:=nn (fun hu=>k99 p13 hu p8)
   let p15:=fun hu=>k323 hu p14
   let p16:=fun hu=>k288 hu a2
   let p17:=nn (fun hu=>k49 hu p15 p16)
   let p18:=fun hu=>k330 p17 hu
   let p19:=fun hu=>k70 hu p9
   let p20:=fun hu=>k436 hu p4 p5 p1 p6 p7 p8 a2
   let p21:=fun hu=>k407 hu p18 p19 p20 a2
   let p22:=nn (fun hu=>k30 p1 hu p21)
   let p23:=fun hu=>k134 p22 hu
   let p24:=nn (fun hu=>k89 hu p23 p5)
   let p25:=fun hu=>k302 hu p24
   let p26:=fun hu=>k403 hu p25 p5 p18 p19 p20 p11
   let p27:=nn (fun hu=>k78 p7 p20 hu)
   let p28:=fun hu=>k147 hu p27
   let p29:=nn (fun hu=>k41 p26 hu p28)
   let p30:=fun hu=>k290 p29 hu
   let p31:=fun hu=>k142 p12 hu
   let p32:=fun hu=>k176 hu p9
   let p33:=fun hu=>k354 hu p22
   let p34:=fun hu=>k157 hu p27
   let p35:=nn (fun hu=>k4 hu p33 p34)
   let p36:=fun hu=>k339 p35 hu
   let p37:=fun hu=>k313 p35 hu
   let p38:=fun hu=>k408 p5 p31 p32 p23 p36 p25 p37 p28 p34 hu p18 p19 p20 p11
   let p39:=nn (fun hu=>k94 p18 p38 hu)
   let p40:=nn (fun hu=>k406 hu p26 p36 p25 p34 p5 p18 p20)
   let p41:=fun hu=>k223 p40 hu
   k390 p30 p39 p41 p19 p20 p11
  have k440:c 48 = 1 → c 14 = 2 → c 39 ≠ 1 → c 50 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k323 hu a0
   let p1:=fun hu=>k288 hu a3
   let p2:=nn (fun hu=>k49 hu p0 p1)
   let p3:=fun hu=>k330 p2 hu
   let p4:=fun hu=>k344 hu a0
   let p5:=fun hu=>k261 hu a3
   let p6:=nn (fun hu=>k26 hu p4 p5)
   let p7:=fun hu=>k237 p6 hu
   k407 a1 p3 p7 a2 a3
  have k441:c 49 = 2 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k439 hu a0 a1 a2
   let p1:=nn (fun hu=>k433 hu a0)
   let p2:=fun hu=>k236 p1 hu
   let p3:=nn (fun hu=>k85 p0 hu p2)
   let p4:=fun hu=>k162 hu p3
   let p5:=fun hu=>k425 hu a0 a1 a2
   let p6:=fun hu=>k430 p4 hu p5 a1 a2
   let p7:=fun hu=>k253 hu p3
   let p8:=fun hu=>k308 hu p3
   let p9:=fun hu=>k205 hu a0
   let p10:=nn (fun hu=>k57 hu p8 p9)
   let p11:=fun hu=>k265 p10 hu
   let p12:=fun hu=>k193 hu a0
   let p13:=nn (fun hu=>k71 p11 hu p12)
   let p14:=fun hu=>k218 p13 hu
   let p15:=fun hu=>k258 hu a0
   let p16:=nn (fun hu=>k98 hu p14 p15)
   let p17:=fun hu=>k130 hu p16
   let p18:=fun hu=>k120 hu a0
   let p19:=nn (fun hu=>k2 p17 hu p18)
   let p20:=fun hu=>k244 p19 hu
   let p21:=fun hu=>k409 hu p7 p20
   let p22:=fun hu=>k410 hu p7 p20
   let p23:=nn (fun hu=>k3 p21 hu p22)
   let p24:=fun hu=>k247 p23 hu
   let p25:=nn (fun hu=>k30 p6 p24 hu)
   let p26:=fun hu=>k440 hu p25 p4 a1
   let p27:=nn (fun hu=>k99 hu p26 p5)
   let p28:=fun hu=>k343 hu p27
   let p29:=fun hu=>k261 hu a1
   let p30:=nn (fun hu=>k26 p28 hu p29)
   let p31:=fun hu=>k238 p30 hu
   let p32:=fun hu=>k333 hu p27
   let p33:=fun hu=>k171 hu p3
   let p34:=nn (fun hu=>k46 p32 p33 hu)
   let p35:=fun hu=>k216 p34 hu
   let p36:=nn (fun hu=>k69 hu p31 p35)
   let p37:=fun hu=>k210 hu p34
   let p38:=fun hu=>k135 p25 hu
   let p39:=nn (fun hu=>k438 p31 p37 p38 p6 p32 hu p5 a1)
   k158 p36 p39
  have k442:c 39 ≠ 0 → c 39 ≠ 1 → c 43 ≠ 2 → c 14 ≠ 0 → c 48 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k343 hu a4
   let p1:=fun hu=>k261 hu a5
   let p2:=nn (fun hu=>k26 p0 hu p1)
   let p3:=fun hu=>k238 p2 hu
   let p4:=fun hu=>k333 hu a4
   let p5:=fun hu=>k100 a4 hu
   let p6:=nn (fun hu=>k438 p3 hu a2 a3 p4 a0 p5 a5)
   let p7:=fun hu=>k154 p6 hu
   let p8:=nn (fun hu=>k51 hu a6 p7)
   let p9:=fun hu=>k114 p8 hu
   let p10:=fun hu=>k210 p6 hu
   let p11:=nn (fun hu=>k46 p4 hu p10)
   let p12:=fun hu=>k171 p11 hu
   let p13:=nn (fun hu=>k78 a0 a1 hu)
   let p14:=fun hu=>k163 p13 hu
   k85 p9 p12 p14
  have k443:c 39 ≠ 1 → c 14 = 2 → c 14 ≠ 0 → c 48 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k333 hu a3
   let p1:=fun hu=>k135 a1 hu
   let p2:=nn (fun hu=>k442 hu a0 p1 a2 a3 a4 a5)
   let p3:=fun hu=>k158 hu p2
   let p4:=fun hu=>k343 hu a3
   let p5:=fun hu=>k261 hu a4
   let p6:=nn (fun hu=>k26 p4 hu p5)
   let p7:=fun hu=>k238 p6 hu
   let p8:=nn (fun hu=>k69 p3 p7 hu)
   let p9:=fun hu=>k216 hu p8
   let p10:=nn (fun hu=>k46 p0 hu p9)
   let p11:=fun hu=>k209 hu p10
   let p12:=nn (fun hu=>k407 a1 hu p3 a0 a4)
   let p13:=fun hu=>k220 hu p12
   let p14:=fun hu=>k367 hu
   let p15:=nn (fun hu=>k23 p13 p14 hu)
   let p16:=fun hu=>k306 p15 hu
   let p17:=nn (fun hu=>k35 hu p11 p16)
   let p18:=fun hu=>k152 p17 hu
   let p19:=fun hu=>k161 p2 hu
   let p20:=fun hu=>k171 p10 hu
   let p21:=nn (fun hu=>k85 p19 p20 hu)
   let p22:=fun hu=>k116 hu p21
   k51 p18 a5 p22
  have k444:c 34 = 1 → c 27 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k266 hu a0
   let p1:=nn (fun hu=>k57 hu p0 a1)
   let p2:=fun hu=>k192 a0 hu
   let p3:=nn (fun hu=>k101 hu p2 a2)
   k203 p1 p3
  have k445:c 34 = 0 → c 27 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k265 hu a0
   let p1:=nn (fun hu=>k57 p0 hu a1)
   let p2:=fun hu=>k191 a0 hu
   let p3:=nn (fun hu=>k101 p2 hu a2)
   k204 p1 p3
  have k446:c 47 = 0 → c 0 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k130 hu a0
   let p1:=nn (fun hu=>k2 p0 hu a1)
   let p2:=fun hu=>k256 a0 hu
   let p3:=nn (fun hu=>k101 p2 hu a2)
   k119 p1 p3
  have k447:c 0 ≠ 2 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k446 hu a0 a2
   let p1:=nn (fun hu=>k98 p0 hu a1)
   let p2:=fun hu=>k131 hu p1
   let p3:=nn (fun hu=>k2 hu p2 a0)
   let p4:=fun hu=>k257 p1 hu
   let p5:=nn (fun hu=>k101 hu p4 a2)
   k118 p3 p5
  have k448:c 1 = 1 → c 3 ≠ 2 → c 30 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k182 a0 hu
   let p1:=nn (fun hu=>k7 hu p0 a1)
   let p2:=fun hu=>k296 a0 hu
   let p3:=nn (fun hu=>k62 hu p2 a2)
   k319 p1 p3
  have k449:c 14 = 2 → c 14 ≠ 0 → c 48 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k443 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k135 a0 hu
   let p2:=fun hu=>k333 hu a2
   let p3:=fun hu=>k79 hu p0
   let p4:=fun hu=>k100 a2 hu
   let p5:=nn (fun hu=>k436 p0 hu p1 a1 p2 p3 p4 a3)
   let p6:=fun hu=>k154 p5 hu
   let p7:=nn (fun hu=>k51 hu a4 p6)
   let p8:=fun hu=>k114 p7 hu
   let p9:=fun hu=>k162 p0 hu
   let p10:=nn (fun hu=>k85 p8 p9 hu)
   let p11:=fun hu=>k309 hu p10
   let p12:=fun hu=>k441 hu a3 a4
   let p13:=fun hu=>k445 hu p11 p12
   let p14:=fun hu=>k444 hu p11 p12
   let p15:=nn (fun hu=>k71 p13 p14 hu)
   let p16:=fun hu=>k219 p15 hu
   let p17:=nn (fun hu=>k447 hu p16 p12)
   let p18:=fun hu=>k245 p17 hu
   let p19:=fun hu=>k254 hu p10
   let p20:=fun hu=>k448 hu p18 p19
   let p21:=fun hu=>k248 hu a0
   let p22:=nn (fun hu=>k3 hu p20 p21)
   let p23:=fun hu=>k181 p22 hu
   let p24:=nn (fun hu=>k7 p23 hu p18)
   let p25:=fun hu=>k295 p22 hu
   let p26:=nn (fun hu=>k62 p25 hu p19)
   k320 p24 p26
  have k450:c 1 = 0 → c 30 ≠ 2 → c 3 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k181 a0 hu
   let p1:=nn (fun hu=>k7 p0 hu a2)
   let p2:=fun hu=>k295 a0 hu
   let p3:=nn (fun hu=>k62 p2 hu a1)
   k320 p1 p3
  have k451:c 17 = 0 → c 7 ≠ 0 → c 8 ≠ 2 → c 32 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k178 a0 hu
   let p1:=nn (fun hu=>k53 p0 hu a4)
   let p2:=fun hu=>k137 p1 hu
   let p3:=fun hu=>k185 a0 hu
   let p4:=nn (fun hu=>k67 p3 a3 hu)
   let p5:=fun hu=>k276 p4 hu
   let p6:=nn (fun hu=>k92 hu p2 p5)
   let p7:=fun hu=>k268 hu p6
   let p8:=fun hu=>k362 hu p4
   let p9:=nn (fun hu=>k17 a1 hu p8)
   let p10:=fun hu=>k212 p9 hu
   k21 p7 p10 a2
  have k452:c 17 = 1 → c 43 ≠ 0 → c 31 ≠ 1 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k179 a0 hu
   let p1:=nn (fun hu=>k53 hu p0 a3)
   let p2:=fun hu=>k350 p1 hu
   let p3:=nn (fun hu=>k422 a0 hu a1)
   let p4:=fun hu=>k224 p3 hu
   k63 p2 a2 p4
  have k453:c 18 = 2 → c 41 ≠ 1 → c 46 = 2 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k242 a0 hu
   let p1:=fun hu=>k230 a0 hu
   k388 p0 a1 p1 a2 a3
  have k454:c 42 = 2 → c 14 = 1 → c 48 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k116 hu a0
   let p1:=nn (fun hu=>k51 hu a4 p0)
   let p2:=fun hu=>k111 p1 hu
   let p3:=fun hu=>k343 hu a2
   let p4:=fun hu=>k261 hu a3
   let p5:=nn (fun hu=>k26 p3 hu p4)
   let p6:=fun hu=>k143 p5 hu
   let p7:=fun hu=>k312 hu a3
   let p8:=fun hu=>k452 hu p2 p6 p7
   let p9:=fun hu=>k134 a1 hu
   let p10:=nn (fun hu=>k89 p2 p9 hu)
   let p11:=fun hu=>k304 hu p10
   let p12:=nn (fun hu=>k37 hu p8 p11)
   let p13:=fun hu=>k152 hu p1
   let p14:=fun hu=>k333 hu a2
   let p15:=fun hu=>k172 hu a0
   let p16:=nn (fun hu=>k46 p14 hu p15)
   let p17:=fun hu=>k209 hu p16
   let p18:=nn (fun hu=>k35 p13 p17 hu)
   let p19:=fun hu=>k251 p18 hu
   let p20:=fun hu=>k392 hu p13 p19
   let p21:=fun hu=>k322 hu a2
   let p22:=fun hu=>k288 hu a3
   let p23:=nn (fun hu=>k49 p21 hu p22)
   let p24:=fun hu=>k331 p23 hu
   let p25:=nn (fun hu=>k94 p20 p24 hu)
   let p26:=fun hu=>k279 hu p25
   let p27:=fun hu=>k263 a1 hu
   let p28:=nn (fun hu=>k451 p12 hu p26 p27 p7)
   let p29:=fun hu=>k316 p28 hu
   let p30:=fun hu=>k227 hu p25
   let p31:=nn (fun hu=>k24 p29 hu p30)
   let p32:=fun hu=>k281 p31 hu
   let p33:=fun hu=>k339 hu p28
   let p34:=fun hu=>k354 hu a1
   let p35:=nn (fun hu=>k4 p33 p34 hu)
   let p36:=fun hu=>k315 p35 hu
   let p37:=nn (fun hu=>k59 hu p32 p36)
   let p38:=fun hu=>k289 hu p37
   let p39:=fun hu=>k338 hu p25
   let p40:=fun hu=>k387 hu p38 p32 p39
   let p41:=fun hu=>k453 hu p40 p25 p6
   let p42:=nn (fun hu=>k41 p38 hu p41)
   let p43:=fun hu=>k146 p42 hu
   let p44:=nn (fun hu=>k390 p32 p25 p6 hu p43 p4)
   let p45:=fun hu=>k163 hu a0
   let p46:=nn (fun hu=>k78 hu p43 p45)
   k158 p44 p46
  have k455:c 16 = 2 → c 42 ≠ 2 → c 20 ≠ 0 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k154 a0 hu
   let p1:=nn (fun hu=>k51 hu a3 p0)
   let p2:=fun hu=>k114 p1 hu
   let p3:=fun hu=>k210 a0 hu
   let p4:=nn (fun hu=>k46 a2 hu p3)
   let p5:=fun hu=>k171 p4 hu
   k85 p2 p5 a1
  have k456:c 34 = 2 → c 42 = 1 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k235 hu a1
   let p1:=fun hu=>k151 hu a0
   let p2:=nn (fun hu=>k25 hu p0 p1)
   let p3:=fun hu=>k357 p2 hu
   let p4:=nn (fun hu=>k98 p3 hu a2)
   let p5:=fun hu=>k308 hu a1
   let p6:=fun hu=>k267 hu a0
   let p7:=nn (fun hu=>k57 hu p5 p6)
   let p8:=fun hu=>k203 p7 hu
   let p9:=nn (fun hu=>k101 p8 hu a3)
   k257 p4 p9
  have k457:c 27 ≠ 2 → c 34 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k445 hu a0 a2
   let p1:=fun hu=>k444 hu a0 a2
   k71 p0 p1 a1
  have k458:c 34 = 0 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k217 a0 hu
   let p1:=nn (fun hu=>k98 p0 hu a1)
   let p2:=fun hu=>k191 a0 hu
   let p3:=nn (fun hu=>k101 p2 hu a2)
   k257 p1 p3
  have k459:c 34 = 1 → c 47 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k218 a0 hu
   let p1:=nn (fun hu=>k98 hu p0 a1)
   let p2:=fun hu=>k192 a0 hu
   let p3:=nn (fun hu=>k101 hu p2 a2)
   k256 p1 p3
  have k460:c 42 = 0 → c 14 ≠ 0 → c 48 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k343 hu a2
   let p1:=fun hu=>k261 hu a3
   let p2:=nn (fun hu=>k26 p0 hu p1)
   let p3:=fun hu=>k238 p2 hu
   let p4:=fun hu=>k87 a0 hu
   let p5:=fun hu=>k170 hu a0
   let p6:=fun hu=>k455 hu p4 p5 a4
   let p7:=fun hu=>k114 hu a0
   let p8:=nn (fun hu=>k51 p7 a4 hu)
   let p9:=fun hu=>k113 p8 hu
   let p10:=fun hu=>k161 hu a0
   let p11:=fun hu=>k100 a2 hu
   k438 p3 p6 p9 a1 p5 p10 p11 a3
  have k461:c 47 ≠ 2 → c 42 = 1 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k458 hu a0 a2
   let p1:=fun hu=>k459 hu a0 a2
   let p2:=fun hu=>k456 hu a1 a0 a2
   k71 p0 p1 p2
  have k462:c 14 ≠ 0 → c 48 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k460 hu a0 a1 a2 a3
   let p1:=fun hu=>k449 hu a0 a1 a2 a3
   let p2:=nn (fun hu=>k30 a0 hu p1)
   let p3:=fun hu=>k454 hu p2 a1 a2 a3
   let p4:=nn (fun hu=>k85 p0 hu p3)
   let p5:=fun hu=>k253 hu p4
   let p6:=fun hu=>k235 hu p4
   let p7:=fun hu=>k441 hu a2 a3
   let p8:=nn (fun hu=>k461 hu p4 p7)
   let p9:=fun hu=>k359 hu p8
   let p10:=nn (fun hu=>k25 hu p6 p9)
   let p11:=fun hu=>k149 p10 hu
   let p12:=fun hu=>k219 hu p8
   let p13:=nn (fun hu=>k71 p11 hu p12)
   let p14:=fun hu=>k192 p13 hu
   let p15:=nn (fun hu=>k101 hu p14 p7)
   let p16:=fun hu=>k118 hu p15
   let p17:=fun hu=>k132 hu p8
   let p18:=nn (fun hu=>k2 p16 hu p17)
   let p19:=fun hu=>k244 p18 hu
   let p20:=fun hu=>k409 hu p5 p19
   let p21:=fun hu=>k247 hu p2
   let p22:=fun hu=>k410 hu p5 p19
   k3 p20 p21 p22
  have k463:c 47 = 2 → c 0 ≠ 0 → c 12 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k359 hu a0
   let p1:=nn (fun hu=>k25 a2 hu p0)
   let p2:=fun hu=>k150 p1 hu
   let p3:=fun hu=>k219 hu a0
   let p4:=nn (fun hu=>k71 hu p2 p3)
   let p5:=fun hu=>k132 hu a0
   let p6:=nn (fun hu=>k2 a1 hu p5)
   let p7:=fun hu=>k119 p6 hu
   let p8:=nn (fun hu=>k101 hu p7 a3)
   k191 p4 p8
  have k464:c 42 = 0 → c 1 ≠ 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k234 hu a0
   let p1:=fun hu=>k252 hu a0
   let p2:=nn (fun hu=>k377 a1 p1 hu)
   let p3:=fun hu=>k243 hu p2
   let p4:=fun hu=>k463 hu p3 p0 a2
   let p5:=fun hu=>k458 hu p4 a2
   let p6:=fun hu=>k459 hu p4 a2
   let p7:=nn (fun hu=>k71 p5 p6 hu)
   let p8:=fun hu=>k151 hu p7
   let p9:=nn (fun hu=>k25 p0 hu p8)
   let p10:=fun hu=>k358 p9 hu
   let p11:=nn (fun hu=>k98 hu p10 p4)
   let p12:=fun hu=>k307 hu a0
   let p13:=fun hu=>k267 hu p7
   let p14:=nn (fun hu=>k57 p12 hu p13)
   let p15:=fun hu=>k204 p14 hu
   let p16:=nn (fun hu=>k101 hu p15 a2)
   k256 p11 p16
  have k465:c 7 ≠ 0 → c 8 ≠ 2 → c 7 ≠ 2 → c 17 ≠ 1 → c 32 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k17 a0 hu a2)
   let p1:=fun hu=>k361 p0 hu
   let p2:=fun hu=>k451 hu a0 a1 p1 a5
   let p3:=nn (fun hu=>k37 p2 a3 hu)
   let p4:=nn (fun hu=>k67 a4 p1 hu)
   k187 p3 p4
  have k466:c 48 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k462 hu a0 a1 a2)
   let p1:=fun hu=>k246 hu p0
   let p2:=fun hu=>k441 hu a1 a2
   let p3:=fun hu=>k464 hu p1 p2
   let p4:=fun hu=>k100 a0 hu
   let p5:=nn (fun hu=>k430 hu p0 p4 a1 a2)
   let p6:=fun hu=>k162 p5 hu
   let p7:=nn (fun hu=>k85 p3 p6 hu)
   let p8:=fun hu=>k116 hu p7
   let p9:=nn (fun hu=>k51 hu a2 p8)
   let p10:=fun hu=>k152 hu p9
   let p11:=fun hu=>k333 hu a0
   let p12:=fun hu=>k172 hu p7
   let p13:=nn (fun hu=>k46 p11 hu p12)
   let p14:=fun hu=>k209 hu p13
   let p15:=nn (fun hu=>k35 p10 p14 hu)
   let p16:=fun hu=>k251 p15 hu
   let p17:=fun hu=>k392 hu p10 p16
   let p18:=fun hu=>k322 hu a0
   let p19:=fun hu=>k288 hu a1
   let p20:=nn (fun hu=>k49 p18 hu p19)
   let p21:=fun hu=>k331 p20 hu
   let p22:=nn (fun hu=>k94 p17 p21 hu)
   let p23:=fun hu=>k279 hu p22
   let p24:=fun hu=>k353 hu p0
   let p25:=fun hu=>k156 hu p5
   let p26:=nn (fun hu=>k4 p24 p25 hu)
   let p27:=fun hu=>k341 p26 hu
   let p28:=fun hu=>k133 p0 hu
   let p29:=fun hu=>k343 hu a0
   let p30:=fun hu=>k261 hu a1
   let p31:=nn (fun hu=>k26 p29 hu p30)
   let p32:=fun hu=>k143 p31 hu
   let p33:=fun hu=>k312 hu a1
   let p34:=fun hu=>k452 hu p28 p32 p33
   let p35:=fun hu=>k262 p0 hu
   let p36:=nn (fun hu=>k465 hu p23 p27 p34 p35 p33)
   let p37:=fun hu=>k316 p36 hu
   let p38:=fun hu=>k227 hu p22
   let p39:=nn (fun hu=>k24 p37 hu p38)
   let p40:=fun hu=>k281 p39 hu
   let p41:=fun hu=>k315 p26 hu
   let p42:=nn (fun hu=>k59 hu p40 p41)
   let p43:=fun hu=>k289 hu p42
   let p44:=fun hu=>k146 hu p5
   let p45:=fun hu=>k338 hu p22
   let p46:=fun hu=>k387 hu p43 p40 p45
   let p47:=fun hu=>k453 hu p46 p22 p32
   k41 p43 p44 p47
  have k467:c 2 = 2 → c 29 ≠ 1 → c 17 ≠ 1 → c 31 ≠ 1 → c 46 = 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k315 a0 hu
   let p1:=nn (fun hu=>k59 hu a1 p0)
   let p2:=fun hu=>k289 hu p1
   let p3:=fun hu=>k338 hu a4
   let p4:=fun hu=>k387 hu p2 a1 p3
   let p5:=fun hu=>k453 hu p4 a4 a3
   let p6:=nn (fun hu=>k41 p2 hu p5)
   let p7:=fun hu=>k146 p6 hu
   let p8:=fun hu=>k261 hu a5
   let p9:=nn (fun hu=>k390 a1 a4 a3 hu p7 p8)
   let p10:=fun hu=>k157 a0 hu
   let p11:=nn (fun hu=>k78 hu p7 p10)
   k158 p9 p11
  have k468:c 39 ≠ 1 → c 46 = 2 → c 14 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k367 hu
   let p1:=fun hu=>k221 hu a1
   let p2:=nn (fun hu=>k23 hu p0 p1)
   let p3:=fun hu=>k305 p2 hu
   let p4:=nn (fun hu=>k426 hu a1 a0 a2 a3)
   let p5:=fun hu=>k214 hu p4
   let p6:=nn (fun hu=>k430 a0 a2 hu a3 a4)
   let p7:=fun hu=>k335 hu p6
   let p8:=nn (fun hu=>k46 p5 hu p7)
   let p9:=fun hu=>k209 hu p8
   let p10:=fun hu=>k158 p4 hu
   let p11:=nn (fun hu=>k78 p10 a0 hu)
   let p12:=fun hu=>k163 p11 hu
   let p13:=fun hu=>k455 hu p12 p5 a4
   k35 p3 p9 p13
  have k469:c 31 ≠ 1 → c 2 = 2 → c 46 = 2 → c 14 = 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k279 hu a2
   let p1:=fun hu=>k341 a1 hu
   let p2:=fun hu=>k133 a3 hu
   let p3:=fun hu=>k312 hu a4
   let p4:=fun hu=>k452 hu p2 a0 p3
   let p5:=fun hu=>k262 a3 hu
   let p6:=nn (fun hu=>k465 hu p0 p1 p4 p5 p3)
   let p7:=fun hu=>k316 p6 hu
   let p8:=nn (fun hu=>k467 a1 hu p4 a0 a2 a4)
   let p9:=fun hu=>k281 hu p8
   let p10:=fun hu=>k227 hu a2
   k24 p7 p9 p10
  have k470:c 17 ≠ 1 → c 41 ≠ 2 → c 18 ≠ 0 → c 17 ≠ 0 → c 4 ≠ 1 → c 7 ≠ 2 → c 5 ≠ 0 → c 37 ≠ 2 → c 8 ≠ 2 → c 11 ≠ 2 → c 28 ≠ 2 → c 32 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=nn (fun hu=>k37 a3 a0 hu)
   let p1:=fun hu=>k304 p0 hu
   let p2:=fun hu=>k402 hu a4 a3 p1
   let p3:=fun hu=>k364 hu
   let p4:=nn (fun hu=>k48 p2 p3 hu)
   let p5:=fun hu=>k272 hu p4
   let p6:=nn (fun hu=>k12 a6 hu p5)
   let p7:=fun hu=>k165 p6 hu
   let p8:=nn (fun hu=>k58 hu p7 a10)
   let p9:=nn (fun hu=>k465 hu a8 a5 a0 a11 a12)
   let p10:=fun hu=>k316 p9 hu
   let p11:=nn (fun hu=>k24 p10 hu a9)
   let p12:=fun hu=>k281 p11 hu
   let p13:=fun hu=>k387 hu a2 p12 a7
   let p14:=nn (fun hu=>k84 hu p13 a1)
   k292 p8 p14
  have k471:c 46 = 2 → c 14 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k353 hu a1
   let p1:=nn (fun hu=>k468 hu a0 a1 a2 a3)
   let p2:=fun hu=>k156 hu p1
   let p3:=nn (fun hu=>k4 p0 p2 hu)
   let p4:=nn (fun hu=>k469 hu p3 a0 a1 a2)
   let p5:=fun hu=>k195 hu p4
   let p6:=fun hu=>k64 hu p4
   let p7:=fun hu=>k261 hu a2
   let p8:=fun hu=>k374 hu p6 p5 p7
   let p9:=fun hu=>k159 hu p1
   let p10:=nn (fun hu=>k69 p8 p9 hu)
   let p11:=fun hu=>k177 hu p10
   let p12:=nn (fun hu=>k44 hu p5 p11)
   let p13:=fun hu=>k228 hu p12
   let p14:=fun hu=>k146 hu p1
   let p15:=nn (fun hu=>k41 p13 p14 hu)
   let p16:=fun hu=>k242 p15 hu
   let p17:=fun hu=>k351 hu p4
   let p18:=fun hu=>k312 hu a2
   let p19:=nn (fun hu=>k53 hu p17 p18)
   let p20:=fun hu=>k178 hu p19
   let p21:=fun hu=>k223 hu p4
   let p22:=fun hu=>k341 p3 hu
   let p23:=fun hu=>k365 hu
   let p24:=fun hu=>k174 hu a0
   let p25:=nn (fun hu=>k34 hu p23 p24)
   let p26:=fun hu=>k300 hu p25
   let p27:=fun hu=>k338 hu a0
   let p28:=fun hu=>k279 hu a0
   let p29:=fun hu=>k227 hu a0
   let p30:=fun hu=>k190 hu a0
   let p31:=fun hu=>k262 a1 hu
   let p32:=nn (fun hu=>k470 hu p16 p13 p20 p21 p22 p26 p27 p28 p29 p30 p31 p18)
   let p33:=nn (fun hu=>k418 p32 hu p28 p31 p18)
   let p34:=fun hu=>k317 p33 hu
   let p35:=nn (fun hu=>k24 hu p34 p29)
   let p36:=fun hu=>k280 p35 hu
   let p37:=fun hu=>k315 p3 hu
   let p38:=nn (fun hu=>k59 p36 hu p37)
   let p39:=fun hu=>k133 a1 hu
   let p40:=nn (fun hu=>k422 p32 hu p39)
   let p41:=fun hu=>k110 p40 hu
   let p42:=fun hu=>k415 hu p41 p21 p6 p13
   let p43:=nn (fun hu=>k84 hu p42 p16)
   let p44:=fun hu=>k197 hu p43
   let p45:=nn (fun hu=>k75 p44 hu p27)
   k140 p38 p45
  have k472:c 17 = 1 → c 31 = 1 → c 46 ≠ 2 → c 14 = 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k195 hu a1
   let p1:=fun hu=>k64 hu a1
   let p2:=fun hu=>k261 hu a4
   let p3:=fun hu=>k374 hu p1 p0 p2
   let p4:=fun hu=>k179 a0 hu
   let p5:=fun hu=>k312 hu a4
   let p6:=nn (fun hu=>k53 hu p4 p5)
   let p7:=fun hu=>k136 p6 hu
   let p8:=fun hu=>k262 a3 hu
   let p9:=fun hu=>k186 a0 hu
   let p10:=nn (fun hu=>k67 p8 p9 hu)
   let p11:=fun hu=>k276 p10 hu
   let p12:=nn (fun hu=>k92 p7 hu p11)
   let p13:=fun hu=>k232 hu p12
   let p14:=fun hu=>k285 hu a4
   let p15:=nn (fun hu=>k72 hu p13 p14)
   let p16:=fun hu=>k325 p15 hu
   let p17:=nn (fun hu=>k429 p16 p3 a2 hu a3 a4)
   let p18:=fun hu=>k159 hu p17
   let p19:=nn (fun hu=>k69 p3 p18 hu)
   let p20:=fun hu=>k177 hu p19
   let p21:=nn (fun hu=>k44 hu p0 p20)
   let p22:=fun hu=>k228 hu p21
   let p23:=fun hu=>k146 hu p17
   let p24:=nn (fun hu=>k41 p22 p23 hu)
   let p25:=fun hu=>k133 a3 hu
   let p26:=nn (fun hu=>k422 a0 hu p25)
   let p27:=fun hu=>k110 p26 hu
   let p28:=fun hu=>k364 hu
   let p29:=fun hu=>k126 p26 hu
   let p30:=nn (fun hu=>k48 hu p28 p29)
   let p31:=fun hu=>k271 hu p30
   let p32:=nn (fun hu=>k94 p16 hu a2)
   let p33:=fun hu=>k189 hu p32
   let p34:=fun hu=>k411 hu p27 p31 p33
   let p35:=fun hu=>k123 hu a0
   let p36:=fun hu=>k414 hu p20 p35 p1
   let p37:=nn (fun hu=>k76 p36 hu p27)
   let p38:=fun hu=>k347 p37 hu
   let p39:=nn (fun hu=>k84 p34 p38 hu)
   k242 p24 p39
  have k473:c 39 = 1 → c 44 = 2 → c 14 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k466 hu a3 a4
   let p1:=fun hu=>k353 hu a2
   let p2:=fun hu=>k156 hu a0
   let p3:=nn (fun hu=>k4 p1 p2 hu)
   let p4:=fun hu=>k341 p3 hu
   let p5:=fun hu=>k262 a2 hu
   let p6:=nn (fun hu=>k413 a1 p4 hu p5)
   let p7:=fun hu=>k278 p6 hu
   let p8:=fun hu=>k471 hu a2 a3 a4
   let p9:=nn (fun hu=>k94 hu p7 p8)
   let p10:=fun hu=>k330 hu p9
   let p11:=fun hu=>k288 hu a3
   let p12:=nn (fun hu=>k49 p10 hu p11)
   let p13:=fun hu=>k323 p12 hu
   let p14:=fun hu=>k246 hu a2
   let p15:=fun hu=>k441 hu a3 a4
   let p16:=fun hu=>k464 hu p14 p15
   let p17:=fun hu=>k162 a0 hu
   let p18:=nn (fun hu=>k85 p16 p17 hu)
   let p19:=fun hu=>k116 hu p18
   let p20:=nn (fun hu=>k51 hu a4 p19)
   let p21:=fun hu=>k152 hu p20
   let p22:=nn (fun hu=>k392 p9 p21 hu)
   let p23:=fun hu=>k107 p22 hu
   k99 p0 p13 p23
  have k474:c 31 = 1 → c 14 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k246 hu a1
   let p1:=fun hu=>k441 hu a2 a3
   let p2:=fun hu=>k464 hu p0 p1
   let p3:=fun hu=>k64 hu a0
   let p4:=fun hu=>k195 hu a0
   let p5:=fun hu=>k261 hu a2
   let p6:=fun hu=>k374 hu p3 p4 p5
   let p7:=fun hu=>k471 hu a1 a2 a3
   let p8:=fun hu=>k351 hu a0
   let p9:=fun hu=>k312 hu a2
   let p10:=nn (fun hu=>k53 hu p8 p9)
   let p11:=fun hu=>k136 p10 hu
   let p12:=fun hu=>k262 a1 hu
   let p13:=fun hu=>k178 hu p10
   let p14:=fun hu=>k472 hu a0 p7 a1 a2
   let p15:=nn (fun hu=>k37 p13 p14 hu)
   let p16:=fun hu=>k187 p15 hu
   let p17:=nn (fun hu=>k67 p12 hu p16)
   let p18:=fun hu=>k275 p17 hu
   let p19:=nn (fun hu=>k92 p11 p18 hu)
   let p20:=fun hu=>k473 hu p19 a1 a2 a3
   let p21:=nn (fun hu=>k429 hu p6 p7 p20 a1 a2)
   let p22:=nn (fun hu=>k430 p20 a1 hu a2 a3)
   let p23:=fun hu=>k107 hu p22
   let p24:=nn (fun hu=>k392 p21 hu p23)
   let p25:=fun hu=>k208 p24 hu
   let p26:=fun hu=>k335 hu p22
   let p27:=nn (fun hu=>k46 p25 hu p26)
   let p28:=fun hu=>k171 p27 hu
   let p29:=fun hu=>k152 p24 hu
   let p30:=nn (fun hu=>k51 p29 a3 hu)
   let p31:=fun hu=>k116 p30 hu
   k85 p2 p28 p31
  have k475:c 16 = 0 → c 20 ≠ 2 → c 42 ≠ 0 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k208 a0 hu
   let p1:=nn (fun hu=>k46 p0 hu a1)
   let p2:=fun hu=>k171 p1 hu
   let p3:=fun hu=>k152 a0 hu
   let p4:=nn (fun hu=>k51 p3 a3 hu)
   let p5:=fun hu=>k116 p4 hu
   k85 a2 p2 p5
  have k476:c 39 ≠ 1 → c 14 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k430 a0 a1 hu a2 a3)
   let p1:=fun hu=>k335 hu p0
   let p2:=fun hu=>k246 hu a1
   let p3:=fun hu=>k441 hu a2 a3
   let p4:=fun hu=>k464 hu p2 p3
   let p5:=fun hu=>k475 hu p1 p4 a3
   let p6:=fun hu=>k107 hu p0
   let p7:=fun hu=>k392 hu p5 p6
   let p8:=fun hu=>k471 hu a1 a2 a3
   let p9:=nn (fun hu=>k429 p7 hu p8 a0 a1 a2)
   let p10:=fun hu=>k214 hu p9
   let p11:=nn (fun hu=>k46 p10 hu p1)
   let p12:=fun hu=>k209 hu p11
   let p13:=fun hu=>k158 p9 hu
   let p14:=nn (fun hu=>k78 p13 a0 hu)
   let p15:=fun hu=>k163 p14 hu
   let p16:=fun hu=>k455 hu p15 p10 a3
   k35 p5 p12 p16
  have k477:c 44 = 1 → c 17 ≠ 1 → c 32 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k137 hu a0
   let p1:=nn (fun hu=>k53 hu p0 a3)
   let p2:=fun hu=>k178 hu p1
   let p3:=fun hu=>k275 hu a0
   let p4:=nn (fun hu=>k67 a2 p3 hu)
   let p5:=fun hu=>k187 hu p4
   k37 p2 a1 p5
  have k478:c 14 = 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k466 hu a1 a2
   let p1:=fun hu=>k133 a0 hu
   let p2:=fun hu=>k474 hu a0 a1 a2
   let p3:=fun hu=>k312 hu a1
   let p4:=fun hu=>k452 hu p1 p2 p3
   let p5:=fun hu=>k262 a0 hu
   let p6:=fun hu=>k477 hu p4 p5 p3
   let p7:=nn (fun hu=>k476 hu a0 a1 a2)
   let p8:=fun hu=>k473 p7 hu a0 a1 a2
   let p9:=nn (fun hu=>k92 hu p6 p8)
   let p10:=fun hu=>k231 hu p9
   let p11:=fun hu=>k285 hu a1
   let p12:=nn (fun hu=>k72 p10 hu p11)
   let p13:=fun hu=>k326 p12 hu
   let p14:=fun hu=>k471 hu a0 a1 a2
   let p15:=nn (fun hu=>k94 hu p13 p14)
   let p16:=fun hu=>k330 hu p15
   let p17:=fun hu=>k288 hu a1
   let p18:=nn (fun hu=>k49 p16 hu p17)
   let p19:=fun hu=>k323 p18 hu
   let p20:=fun hu=>k246 hu a0
   let p21:=fun hu=>k441 hu a1 a2
   let p22:=fun hu=>k464 hu p20 p21
   let p23:=fun hu=>k162 p7 hu
   let p24:=nn (fun hu=>k85 p22 p23 hu)
   let p25:=fun hu=>k172 hu p24
   let p26:=fun hu=>k475 hu p25 p22 a2
   let p27:=nn (fun hu=>k392 p15 p26 hu)
   let p28:=fun hu=>k107 p27 hu
   k99 p0 p19 p28
  have k479:c 46 = 0 → c 17 ≠ 1 → c 32 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k466 hu a3 a4
   let p1:=fun hu=>k330 hu a0
   let p2:=fun hu=>k288 hu a3
   let p3:=nn (fun hu=>k49 p1 hu p2)
   let p4:=fun hu=>k323 p3 hu
   let p5:=nn (fun hu=>k99 p0 p4 hu)
   let p6:=fun hu=>k107 hu p5
   let p7:=nn (fun hu=>k392 a0 hu p6)
   let p8:=fun hu=>k335 hu p5
   let p9:=nn (fun hu=>k475 p7 p8 hu a4)
   let p10:=fun hu=>k161 hu p9
   let p11:=fun hu=>k114 hu p9
   let p12:=nn (fun hu=>k51 p11 a4 hu)
   let p13:=fun hu=>k113 p12 hu
   let p14:=fun hu=>k478 hu a3 a4
   let p15:=fun hu=>k434 a0 hu p13 p14 p10 a3
   let p16:=nn (fun hu=>k78 p10 p15 hu)
   let p17:=fun hu=>k157 hu p16
   let p18:=fun hu=>k173 hu a0
   let p19:=fun hu=>k365 hu
   let p20:=nn (fun hu=>k34 p18 p19 hu)
   let p21:=fun hu=>k301 hu p20
   let p22:=fun hu=>k188 hu a0
   let p23:=fun hu=>k170 hu p9
   let p24:=nn (fun hu=>k46 p23 hu p8)
   let p25:=fun hu=>k215 p24 hu
   let p26:=fun hu=>k261 hu a3
   let p27:=fun hu=>k375 hu p21 p22 p25 p10 p26
   let p28:=fun hu=>k336 hu a0
   let p29:=fun hu=>k225 hu a0
   let p30:=nn (fun hu=>k382 p17 hu p27 p21 p28 p29 p25 p10 p26)
   let p31:=fun hu=>k384 hu a1 a2 p13
   let p32:=nn (fun hu=>k30 p14 p31 hu)
   let p33:=fun hu=>k264 p32 hu
   let p34:=nn (fun hu=>k67 a2 hu p33)
   k361 p30 p34
  have k480:c 42 = 0 → c 44 = 0 → c 32 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k466 hu a3 a4
   let p1:=fun hu=>k478 hu a3 a4
   let p2:=fun hu=>k136 hu a1
   let p3:=fun hu=>k312 hu a3
   let p4:=nn (fun hu=>k53 p2 hu p3)
   let p5:=fun hu=>k179 hu p4
   let p6:=fun hu=>k114 hu a0
   let p7:=nn (fun hu=>k51 p6 a4 hu)
   let p8:=fun hu=>k113 p7 hu
   let p9:=fun hu=>k384 hu p5 a2 p8
   let p10:=nn (fun hu=>k30 p1 p9 hu)
   let p11:=fun hu=>k87 a0 hu
   let p12:=fun hu=>k170 hu a0
   let p13:=fun hu=>k455 hu p11 p12 a4
   let p14:=fun hu=>k161 hu a0
   let p15:=fun hu=>k479 hu p5 a2 a3 a4
   let p16:=fun hu=>k231 hu a1
   let p17:=fun hu=>k285 hu a3
   let p18:=nn (fun hu=>k72 p16 hu p17)
   let p19:=fun hu=>k326 p18 hu
   let p20:=nn (fun hu=>k94 p15 p19 hu)
   let p21:=nn (fun hu=>k437 p20 hu p13)
   let p22:=fun hu=>k249 hu p21
   let p23:=nn (fun hu=>k35 p22 hu p13)
   let p24:=fun hu=>k209 p23 hu
   let p25:=nn (fun hu=>k46 p12 p24 hu)
   let p26:=fun hu=>k335 p25 hu
   let p27:=fun hu=>k436 hu p13 p8 p1 p12 p14 p26 a3
   let p28:=fun hu=>k440 hu p10 p27 a3
   k99 p0 p28 p26
  have k481:c 39 ≠ 1 → c 39 ≠ 2 → c 33 ≠ 0 → c 46 = 2 → c 17 ≠ 1 → c 32 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k78 hu a0 a1)
   let p1:=fun hu=>k145 hu p0
   let p2:=fun hu=>k399 hu a3 a4 a2 a0 a6
   let p3:=fun hu=>k424 hu a4 a3 a5 a2 a0 a6
   k41 p1 p2 p3
  have k482:c 39 = 1 → c 42 ≠ 0 → c 46 = 2 → c 31 ≠ 1 → c 17 ≠ 1 → c 32 ≠ 0 → c 14 ≠ 0 → c 49 ≠ 2 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k279 hu a2
   let p1:=fun hu=>k162 a0 hu
   let p2:=nn (fun hu=>k85 a1 p1 hu)
   let p3:=fun hu=>k254 hu p2
   let p4:=fun hu=>k309 hu p2
   let p5:=nn (fun hu=>k457 p4 hu a7)
   let p6:=fun hu=>k219 p5 hu
   let p7:=nn (fun hu=>k447 hu p6 a7)
   let p8:=fun hu=>k245 p7 hu
   let p9:=fun hu=>k450 hu p3 p8
   let p10:=fun hu=>k448 hu p8 p3
   let p11:=nn (fun hu=>k3 p9 p10 hu)
   let p12:=fun hu=>k248 p11 hu
   let p13:=nn (fun hu=>k30 a6 hu p12)
   let p14:=fun hu=>k263 p13 hu
   let p15:=nn (fun hu=>k67 a5 p14 hu)
   let p16:=fun hu=>k362 hu p15
   let p17:=fun hu=>k312 hu a8
   let p18:=nn (fun hu=>k465 hu p0 p16 a4 a5 p17)
   let p19:=fun hu=>k339 hu p18
   let p20:=fun hu=>k156 hu a0
   let p21:=nn (fun hu=>k4 p19 p20 hu)
   let p22:=fun hu=>k316 p18 hu
   let p23:=fun hu=>k227 hu a2
   let p24:=nn (fun hu=>k24 p22 hu p23)
   let p25:=fun hu=>k281 p24 hu
   k467 p21 p25 a4 a3 a2 a8
  have k483:c 33 ≠ 0 → c 39 ≠ 1 → c 46 = 2 → c 31 ≠ 1 → c 17 ≠ 1 → c 32 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k261 hu a6
   let p1:=nn (fun hu=>k390 hu a2 a3 a0 a1 p0)
   let p2:=nn (fun hu=>k391 p1 a3 hu a0 a1 p0)
   let p3:=nn (fun hu=>k481 a1 hu a0 a2 a4 a5 a6)
   k157 p2 p3
  have k484:c 44 = 0 → c 32 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k480 hu a0 a1 a2 a3
   let p1:=fun hu=>k136 hu a0
   let p2:=fun hu=>k312 hu a2
   let p3:=nn (fun hu=>k53 p1 hu p2)
   let p4:=fun hu=>k179 hu p3
   let p5:=fun hu=>k479 hu p4 a1 a2 a3
   let p6:=fun hu=>k231 hu a0
   let p7:=fun hu=>k285 hu a2
   let p8:=nn (fun hu=>k72 p6 hu p7)
   let p9:=fun hu=>k326 p8 hu
   let p10:=nn (fun hu=>k94 p5 p9 hu)
   let p11:=fun hu=>k351 p3 hu
   let p12:=fun hu=>k478 hu a2 a3
   let p13:=fun hu=>k441 hu a2 a3
   let p14:=fun hu=>k482 hu p0 p10 p11 p4 a1 p12 p13 a2
   let p15:=nn (fun hu=>k483 hu p14 p10 p11 p4 a1 a2)
   let p16:=fun hu=>k214 hu p15
   let p17:=fun hu=>k466 hu a2 a3
   let p18:=fun hu=>k70 p15 hu
   let p19:=fun hu=>k261 hu a2
   let p20:=fun hu=>k435 hu p18 p16 p19
   let p21:=nn (fun hu=>k99 p17 p20 hu)
   let p22:=fun hu=>k335 hu p21
   let p23:=nn (fun hu=>k46 p16 hu p22)
   let p24:=fun hu=>k158 p15 hu
   let p25:=nn (fun hu=>k78 p24 p14 hu)
   let p26:=fun hu=>k163 p25 hu
   let p27:=nn (fun hu=>k85 p0 hu p26)
   k171 p23 p27
  have k485:c 39 ≠ 1 → c 14 = 2 → c 46 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k407 a1 a2 hu a0 a3)
   let p1:=fun hu=>k214 hu p0
   let p2:=fun hu=>k466 hu a3 a4
   let p3:=fun hu=>k440 hu a1 a0 a3
   let p4:=nn (fun hu=>k99 p2 p3 hu)
   let p5:=fun hu=>k335 hu p4
   let p6:=nn (fun hu=>k46 p1 hu p5)
   let p7:=fun hu=>k209 hu p6
   let p8:=fun hu=>k158 p0 hu
   let p9:=nn (fun hu=>k78 p8 a0 hu)
   let p10:=fun hu=>k163 p9 hu
   let p11:=fun hu=>k455 hu p10 p1 a4
   let p12:=nn (fun hu=>k35 hu p7 p11)
   let p13:=fun hu=>k249 p12 hu
   let p14:=fun hu=>k107 hu p4
   let p15:=nn (fun hu=>k82 p13 hu p14)
   let p16:=fun hu=>k437 hu p13 p11
   let p17:=nn (fun hu=>k94 a2 hu p16)
   k168 p15 p17
  have k486:c 42 = 2 → c 1 ≠ 2 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k254 hu a0
   let p1:=fun hu=>k309 hu a0
   let p2:=nn (fun hu=>k457 p1 hu a2)
   let p3:=fun hu=>k219 p2 hu
   let p4:=nn (fun hu=>k447 hu p3 a2)
   let p5:=fun hu=>k245 p4 hu
   let p6:=fun hu=>k450 hu p0 p5
   let p7:=fun hu=>k448 hu p5 p0
   k3 p6 p7 a1
  have k487:c 17 ≠ 1 → c 32 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k478 hu a2 a3
   let p1:=fun hu=>k484 hu a1 a2 a3
   let p2:=fun hu=>k312 hu a2
   let p3:=fun hu=>k477 hu a0 a1 p2
   let p4:=nn (fun hu=>k92 p1 p3 hu)
   let p5:=fun hu=>k276 hu p4
   let p6:=nn (fun hu=>k67 a1 hu p5)
   let p7:=fun hu=>k263 hu p6
   let p8:=nn (fun hu=>k30 p0 p7 hu)
   let p9:=fun hu=>k479 hu a0 a1 a2 a3
   let p10:=nn (fun hu=>k485 hu p8 p9 a2 a3)
   let p11:=fun hu=>k162 p10 hu
   let p12:=fun hu=>k248 hu p8
   let p13:=fun hu=>k441 hu a2 a3
   let p14:=fun hu=>k486 hu p12 p13
   let p15:=nn (fun hu=>k85 hu p11 p14)
   let p16:=fun hu=>k170 hu p15
   let p17:=fun hu=>k466 hu a2 a3
   let p18:=fun hu=>k159 hu p10
   let p19:=fun hu=>k261 hu a2
   let p20:=fun hu=>k435 hu p18 p16 p19
   let p21:=nn (fun hu=>k99 p17 p20 hu)
   let p22:=fun hu=>k335 hu p21
   let p23:=nn (fun hu=>k46 p16 hu p22)
   let p24:=fun hu=>k209 hu p23
   let p25:=fun hu=>k455 hu p14 p16 a3
   let p26:=nn (fun hu=>k35 hu p24 p25)
   let p27:=fun hu=>k249 p26 hu
   let p28:=fun hu=>k107 hu p21
   let p29:=nn (fun hu=>k82 p27 hu p28)
   let p30:=fun hu=>k437 hu p27 p25
   let p31:=nn (fun hu=>k94 p9 hu p30)
   k168 p29 p31
  have k488:c 48 = 2 → c 16 ≠ 2 → c 20 ≠ 0 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k335 hu a0
   let p1:=nn (fun hu=>k46 a2 hu p0)
   let p2:=fun hu=>k209 hu p1
   let p3:=nn (fun hu=>k35 hu p2 a1)
   let p4:=fun hu=>k249 p3 hu
   let p5:=fun hu=>k107 hu a0
   let p6:=nn (fun hu=>k82 p4 hu p5)
   let p7:=fun hu=>k437 hu p4 a1
   let p8:=nn (fun hu=>k94 a3 hu p7)
   k168 p6 p8
  have k489:c 2 ≠ 2 → c 18 ≠ 0 → c 43 ≠ 2 → c 39 ≠ 1 → c 46 ≠ 0 → c 2 ≠ 1 → c 4 ≠ 1 → c 17 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k4 hu a5 a0)
   let p1:=fun hu=>k339 p0 hu
   k406 a6 a1 p1 a7 a0 a2 a4 a3
  have k490:c 42 = 1 → c 1 = 0 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k235 hu a0
   let p1:=nn (fun hu=>k461 hu a0 a2)
   let p2:=fun hu=>k359 hu p1
   let p3:=nn (fun hu=>k25 hu p0 p2)
   let p4:=fun hu=>k149 p3 hu
   let p5:=fun hu=>k219 hu p1
   let p6:=nn (fun hu=>k71 p4 hu p5)
   let p7:=fun hu=>k253 hu a0
   let p8:=nn (fun hu=>k409 a1 p7 hu)
   let p9:=fun hu=>k244 hu p8
   let p10:=fun hu=>k132 hu p1
   let p11:=nn (fun hu=>k2 hu p9 p10)
   let p12:=fun hu=>k118 p11 hu
   let p13:=nn (fun hu=>k101 p12 hu a2)
   k192 p6 p13
  have k491:c 42 = 0 → c 33 = 1 → c 46 ≠ 0 → c 2 ≠ 1 → c 4 ≠ 1 → c 17 ≠ 0 → c 13 ≠ 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k161 hu a0
   let p1:=fun hu=>k159 a1 hu
   let p2:=nn (fun hu=>k78 p0 p1 hu)
   let p3:=fun hu=>k157 hu p2
   let p4:=fun hu=>k114 hu a0
   let p5:=nn (fun hu=>k51 p4 a7 hu)
   let p6:=fun hu=>k113 p5 hu
   let p7:=fun hu=>k70 hu a1
   let p8:=fun hu=>k403 hu a5 p6 a2 p7 p1 a6
   k489 p3 p8 p6 p1 a2 a3 a4 a5
  have k492:c 42 = 1 → c 1 ≠ 1 → c 49 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k490 a0 hu a2
   let p1:=nn (fun hu=>k3 p0 a1 hu)
   let p2:=fun hu=>k253 hu a0
   let p3:=nn (fun hu=>k410 p1 p2 hu)
   let p4:=fun hu=>k244 hu p3
   let p5:=nn (fun hu=>k461 hu a0 a2)
   let p6:=fun hu=>k132 hu p5
   let p7:=nn (fun hu=>k2 hu p4 p6)
   let p8:=fun hu=>k118 p7 hu
   let p9:=fun hu=>k235 hu a0
   let p10:=fun hu=>k359 hu p5
   let p11:=nn (fun hu=>k25 hu p9 p10)
   let p12:=fun hu=>k149 p11 hu
   let p13:=fun hu=>k219 hu p5
   let p14:=nn (fun hu=>k71 p12 hu p13)
   let p15:=fun hu=>k192 p14 hu
   k101 p8 p15 a2
  have k493:c 42 ≠ 2 → c 32 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k466 hu a2 a3
   let p1:=fun hu=>k478 hu a2 a3
   let p2:=nn (fun hu=>k487 hu a1 a2 a3)
   let p3:=fun hu=>k186 p2 hu
   let p4:=nn (fun hu=>k67 a1 p3 hu)
   let p5:=fun hu=>k264 hu p4
   let p6:=nn (fun hu=>k30 p1 hu p5)
   let p7:=fun hu=>k247 hu p6
   let p8:=fun hu=>k441 hu a2 a3
   let p9:=fun hu=>k492 hu p7 p8
   let p10:=nn (fun hu=>k85 hu p9 a0)
   let p11:=fun hu=>k170 hu p10
   let p12:=fun hu=>k455 hu a0 p11 a3
   let p13:=fun hu=>k484 hu a1 a2 a3
   let p14:=fun hu=>k276 p4 hu
   let p15:=nn (fun hu=>k92 p13 hu p14)
   let p16:=fun hu=>k232 hu p15
   let p17:=fun hu=>k285 hu a2
   let p18:=nn (fun hu=>k72 hu p16 p17)
   let p19:=fun hu=>k325 p18 hu
   let p20:=fun hu=>k488 hu p12 p11 p19
   let p21:=nn (fun hu=>k99 p0 hu p20)
   let p22:=fun hu=>k354 hu p6
   let p23:=fun hu=>k123 hu p2
   let p24:=fun hu=>k38 hu p2
   let p25:=fun hu=>k261 hu a2
   let p26:=fun hu=>k491 p10 hu p19 p22 p23 p24 p25 a3
   k435 p21 p26 p11 p25
  have k494:c 39 ≠ 1 → c 33 ≠ 0 → c 4 = 2 → c 43 ≠ 0 → c 39 ≠ 2 → c 46 ≠ 0 → c 32 ≠ 0 → c 50 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k78 hu a0 a4)
   let p1:=fun hu=>k155 hu p0
   let p2:=fun hu=>k416 hu p1 a6 a3 a5 a1 a0 a7
   let p3:=fun hu=>k421 a2 hu p1 a6 a1 a0 a7
   k94 a5 p2 p3
  have k495:c 18 ≠ 0 → c 18 ≠ 1 → c 5 ≠ 0 → c 38 ≠ 2 → c 46 ≠ 0 → c 17 = 1 → c 32 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k123 hu a5
   let p1:=fun hu=>k179 a5 hu
   let p2:=nn (fun hu=>k53 hu p1 a7)
   let p3:=fun hu=>k350 p2 hu
   let p4:=fun hu=>k415 hu a3 p0 p3 a0
   let p5:=nn (fun hu=>k41 a0 a1 hu)
   let p6:=fun hu=>k242 p5 hu
   let p7:=nn (fun hu=>k84 hu p4 p6)
   let p8:=nn (fun hu=>k411 p7 a3 a2 hu)
   let p9:=fun hu=>k189 p8 hu
   let p10:=nn (fun hu=>k94 a4 p9 hu)
   let p11:=fun hu=>k279 hu p10
   let p12:=nn (fun hu=>k418 a5 hu p11 a6 a7)
   let p13:=fun hu=>k317 p12 hu
   let p14:=fun hu=>k227 hu p10
   let p15:=nn (fun hu=>k24 hu p13 p14)
   let p16:=fun hu=>k197 hu p7
   let p17:=fun hu=>k338 hu p10
   let p18:=nn (fun hu=>k75 p16 hu p17)
   let p19:=fun hu=>k140 hu p18
   let p20:=fun hu=>k291 p5 hu
   let p21:=nn (fun hu=>k59 hu p19 p20)
   k280 p15 p21
  have k496:c 32 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k487 hu a0 a1 a2)
   let p1:=fun hu=>k179 p0 hu
   let p2:=fun hu=>k312 hu a1
   let p3:=nn (fun hu=>k53 hu p1 p2)
   let p4:=fun hu=>k350 p3 hu
   let p5:=nn (fun hu=>k493 hu a0 a1 a2)
   let p6:=fun hu=>k116 hu p5
   let p7:=nn (fun hu=>k51 hu a2 p6)
   let p8:=fun hu=>k111 p7 hu
   let p9:=nn (fun hu=>k452 p0 p8 hu p2)
   let p10:=fun hu=>k195 hu p9
   let p11:=fun hu=>k261 hu a1
   let p12:=fun hu=>k374 hu p4 p10 p11
   let p13:=nn (fun hu=>k422 p0 hu p8)
   let p14:=fun hu=>k163 hu p5
   let p15:=fun hu=>k484 hu a0 a1 a2
   let p16:=fun hu=>k186 p0 hu
   let p17:=nn (fun hu=>k67 a0 p16 hu)
   let p18:=fun hu=>k276 p17 hu
   let p19:=nn (fun hu=>k92 p15 hu p18)
   let p20:=fun hu=>k232 hu p19
   let p21:=fun hu=>k285 hu a1
   let p22:=nn (fun hu=>k72 hu p20 p21)
   let p23:=fun hu=>k325 p22 hu
   let p24:=nn (fun hu=>k494 hu p12 p13 p8 p14 p23 a0 a1)
   let p25:=fun hu=>k146 hu p24
   let p26:=fun hu=>k364 hu
   let p27:=fun hu=>k126 p13 hu
   let p28:=nn (fun hu=>k48 hu p26 p27)
   let p29:=fun hu=>k271 hu p28
   let p30:=fun hu=>k110 p13 hu
   let p31:=nn (fun hu=>k495 hu p25 p29 p30 p23 p0 a0 p2)
   let p32:=fun hu=>k228 p31 hu
   let p33:=fun hu=>k159 hu p24
   let p34:=nn (fun hu=>k69 p12 p33 hu)
   let p35:=fun hu=>k177 hu p34
   k44 p32 p10 p35
  have k497:c 4 = 2 → c 39 = 1 → c 31 ≠ 0 → c 4 ≠ 1 → c 46 ≠ 0 → c 7 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k224 a0 hu
   let p1:=nn (fun hu=>k63 a2 hu p0)
   let p2:=fun hu=>k195 hu p1
   let p3:=fun hu=>k374 hu a2 p2 a6
   let p4:=fun hu=>k159 hu a1
   let p5:=nn (fun hu=>k69 p3 p4 hu)
   let p6:=fun hu=>k177 hu p5
   let p7:=fun hu=>k414 hu p6 a3 a2
   let p8:=fun hu=>k110 a0 hu
   let p9:=nn (fun hu=>k76 p7 hu p8)
   let p10:=fun hu=>k347 p9 hu
   let p11:=nn (fun hu=>k44 hu p2 p6)
   let p12:=fun hu=>k228 hu p11
   let p13:=fun hu=>k146 hu a1
   let p14:=nn (fun hu=>k41 p12 p13 hu)
   let p15:=fun hu=>k242 p14 hu
   let p16:=nn (fun hu=>k84 hu p10 p15)
   let p17:=fun hu=>k197 hu p16
   let p18:=fun hu=>k364 hu
   let p19:=fun hu=>k126 a0 hu
   let p20:=nn (fun hu=>k48 hu p18 p19)
   let p21:=fun hu=>k271 hu p20
   let p22:=nn (fun hu=>k411 p16 p8 p21 hu)
   let p23:=fun hu=>k189 p22 hu
   let p24:=nn (fun hu=>k94 a4 p23 hu)
   let p25:=fun hu=>k338 hu p24
   let p26:=nn (fun hu=>k75 p17 hu p25)
   let p27:=fun hu=>k140 hu p26
   let p28:=fun hu=>k291 p14 hu
   let p29:=nn (fun hu=>k59 hu p27 p28)
   let p30:=fun hu=>k280 hu p29
   let p31:=fun hu=>k227 hu p24
   let p32:=nn (fun hu=>k24 p30 hu p31)
   let p33:=fun hu=>k317 hu p32
   let p34:=fun hu=>k313 hu p29
   let p35:=fun hu=>k156 hu a1
   let p36:=nn (fun hu=>k4 p34 p35 hu)
   let p37:=fun hu=>k341 p36 hu
   k17 a5 p33 p37
  have k498:c 39 = 1 → c 17 = 1 → c 46 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k179 a1 hu
   let p1:=fun hu=>k312 hu a3
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k350 p2 hu
   let p4:=fun hu=>k123 hu a1
   let p5:=nn (fun hu=>k496 hu a3 a4)
   let p6:=fun hu=>k360 hu p5
   let p7:=fun hu=>k261 hu a3
   let p8:=fun hu=>k497 hu a0 p3 p4 a2 p6 p7
   let p9:=nn (fun hu=>k422 a1 p8 hu)
   let p10:=fun hu=>k111 hu p9
   let p11:=nn (fun hu=>k51 p10 a4 hu)
   let p12:=fun hu=>k154 hu p11
   let p13:=fun hu=>k90 p9 hu
   let p14:=fun hu=>k478 hu a3 a4
   let p15:=fun hu=>k162 a0 hu
   let p16:=fun hu=>k116 p11 hu
   let p17:=nn (fun hu=>k85 hu p15 p16)
   let p18:=fun hu=>k170 hu p17
   let p19:=fun hu=>k79 hu a0
   let p20:=nn (fun hu=>k436 a0 p12 p13 p14 p18 p19 hu a3)
   k488 p20 p12 p18 a2
  have k499:c 43 = 0 → c 17 = 1 → c 46 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k466 hu a3 a4
   let p1:=fun hu=>k111 hu a0
   let p2:=nn (fun hu=>k51 p1 a4 hu)
   let p3:=fun hu=>k154 hu p2
   let p4:=fun hu=>k133 hu a0
   let p5:=fun hu=>k498 hu a1 a2 a3 a4
   let p6:=fun hu=>k485 p5 hu a2 a3 a4
   let p7:=nn (fun hu=>k30 p4 hu p6)
   let p8:=fun hu=>k247 hu p7
   let p9:=fun hu=>k441 hu a3 a4
   let p10:=fun hu=>k492 hu p8 p9
   let p11:=fun hu=>k116 p2 hu
   let p12:=nn (fun hu=>k85 hu p10 p11)
   let p13:=fun hu=>k170 hu p12
   let p14:=fun hu=>k488 hu p3 p13 a2
   let p15:=nn (fun hu=>k99 p0 hu p14)
   let p16:=fun hu=>k354 hu p7
   let p17:=fun hu=>k123 hu a1
   let p18:=fun hu=>k38 hu a1
   let p19:=fun hu=>k261 hu a3
   let p20:=fun hu=>k491 p12 hu a2 p16 p17 p18 p19 a4
   k435 p15 p20 p13 p19
  have k500:c 41 = 0 → c 11 ≠ 1 → c 29 ≠ 2 → c 5 ≠ 0 → c 38 ≠ 2 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k411 a0 a4 a3 hu)
   let p1:=fun hu=>k189 p0 hu
   let p2:=nn (fun hu=>k94 a5 p1 hu)
   let p3:=fun hu=>k227 hu p2
   let p4:=nn (fun hu=>k24 hu a1 p3)
   let p5:=fun hu=>k280 p4 hu
   let p6:=fun hu=>k197 hu a0
   let p7:=fun hu=>k338 hu p2
   let p8:=nn (fun hu=>k75 p6 hu p7)
   let p9:=fun hu=>k140 hu p8
   k59 p5 p9 a2
  have k501:c 17 = 1 → c 46 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k498 hu a0 a1 a2 a3
   let p1:=fun hu=>k499 hu a0 a1 a2 a3
   let p2:=fun hu=>k303 a0 hu
   let p3:=nn (fun hu=>k89 p1 p2 hu)
   let p4:=fun hu=>k113 hu p3
   let p5:=nn (fun hu=>k51 hu a3 p4)
   let p6:=fun hu=>k114 p5 hu
   let p7:=fun hu=>k478 hu a2 a3
   let p8:=fun hu=>k135 hu p3
   let p9:=nn (fun hu=>k30 p7 hu p8)
   let p10:=fun hu=>k247 hu p9
   let p11:=fun hu=>k441 hu a2 a3
   let p12:=fun hu=>k492 hu p10 p11
   let p13:=nn (fun hu=>k85 p6 p12 hu)
   let p14:=fun hu=>k163 hu p13
   let p15:=nn (fun hu=>k78 hu p0 p14)
   let p16:=fun hu=>k145 hu p15
   let p17:=nn (fun hu=>k496 hu a2 a3)
   let p18:=fun hu=>k360 hu p17
   let p19:=fun hu=>k155 hu p15
   let p20:=fun hu=>k354 hu p9
   let p21:=nn (fun hu=>k4 p19 p20 hu)
   let p22:=fun hu=>k341 p21 hu
   let p23:=nn (fun hu=>k17 p18 hu p22)
   let p24:=fun hu=>k317 p23 hu
   let p25:=fun hu=>k315 p21 hu
   let p26:=fun hu=>k364 hu
   let p27:=fun hu=>k207 hu p3
   let p28:=nn (fun hu=>k48 hu p26 p27)
   let p29:=fun hu=>k271 hu p28
   let p30:=nn (fun hu=>k422 a0 hu p1)
   let p31:=fun hu=>k110 p30 hu
   let p32:=fun hu=>k500 hu p24 p25 p29 p31 a1
   let p33:=fun hu=>k123 hu a0
   let p34:=fun hu=>k179 a0 hu
   let p35:=fun hu=>k312 hu a2
   let p36:=nn (fun hu=>k53 hu p34 p35)
   let p37:=fun hu=>k350 p36 hu
   let p38:=fun hu=>k415 hu p31 p33 p37 p16
   let p39:=nn (fun hu=>k84 p32 p38 hu)
   let p40:=fun hu=>k242 hu p39
   let p41:=nn (fun hu=>k41 p16 hu p40)
   let p42:=fun hu=>k290 p41 hu
   let p43:=nn (fun hu=>k59 hu p42 p25)
   let p44:=fun hu=>k139 p43 hu
   let p45:=nn (fun hu=>k417 p23 p40 hu p19 p0)
   let p46:=fun hu=>k227 p45 hu
   let p47:=nn (fun hu=>k94 a1 hu p46)
   let p48:=fun hu=>k337 hu p47
   let p49:=fun hu=>k199 hu p39
   k75 p44 p48 p49
  have k502:c 14 = 2 → c 46 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k466 hu a2 a3
   let p1:=nn (fun hu=>k485 hu a0 a1 a2 a3)
   let p2:=fun hu=>k159 hu p1
   let p3:=fun hu=>k162 p1 hu
   let p4:=fun hu=>k248 hu a0
   let p5:=fun hu=>k441 hu a2 a3
   let p6:=fun hu=>k486 hu p4 p5
   let p7:=nn (fun hu=>k85 hu p3 p6)
   let p8:=fun hu=>k170 hu p7
   let p9:=fun hu=>k261 hu a2
   let p10:=fun hu=>k435 hu p2 p8 p9
   let p11:=fun hu=>k455 hu p6 p8 a3
   let p12:=fun hu=>k488 hu p11 p8 a1
   k99 p0 p10 p12
  have k503:c 46 ≠ 0 → c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k496 hu a1 a2)
   let p1:=fun hu=>k185 hu p0
   let p2:=fun hu=>k501 hu a0 a1 a2
   let p3:=nn (fun hu=>k37 p1 p2 hu)
   let p4:=fun hu=>k304 p3 hu
   let p5:=fun hu=>k466 hu a1 a2
   let p6:=fun hu=>k478 hu a1 a2
   let p7:=fun hu=>k502 hu a0 a1 a2
   let p8:=nn (fun hu=>k30 p6 hu p7)
   let p9:=fun hu=>k134 p8 hu
   let p10:=nn (fun hu=>k89 hu p9 p4)
   let p11:=fun hu=>k111 hu p10
   let p12:=nn (fun hu=>k51 p11 a2 hu)
   let p13:=fun hu=>k154 hu p12
   let p14:=fun hu=>k247 hu p8
   let p15:=fun hu=>k441 hu a1 a2
   let p16:=fun hu=>k492 hu p14 p15
   let p17:=fun hu=>k116 p12 hu
   let p18:=nn (fun hu=>k85 hu p16 p17)
   let p19:=fun hu=>k170 hu p18
   let p20:=fun hu=>k488 hu p13 p19 a0
   let p21:=nn (fun hu=>k99 p5 hu p20)
   let p22:=fun hu=>k344 hu p21
   let p23:=fun hu=>k261 hu a1
   let p24:=nn (fun hu=>k26 hu p22 p23)
   let p25:=fun hu=>k142 p24 hu
   let p26:=nn (fun hu=>k435 p21 hu p19 p23)
   let p27:=fun hu=>k176 hu p26
   let p28:=fun hu=>k360 hu p0
   let p29:=fun hu=>k354 hu p8
   let p30:=fun hu=>k161 hu p18
   let p31:=fun hu=>k436 hu p13 p4 p6 p19 p30 p20 a1
   let p32:=nn (fun hu=>k78 p30 p31 hu)
   let p33:=fun hu=>k157 hu p32
   let p34:=nn (fun hu=>k4 hu p29 p33)
   let p35:=fun hu=>k313 p34 hu
   let p36:=fun hu=>k147 hu p32
   let p37:=fun hu=>k70 hu p26
   let p38:=fun hu=>k408 p4 p25 p27 p9 p28 p1 p35 p36 p33 hu a0 p37 p31 p23
   let p39:=nn (fun hu=>k491 p18 p26 a0 p29 hu p1 p23 a2)
   let p40:=fun hu=>k223 p39 hu
   let p41:=fun hu=>k391 hu p40 p33 p37 p31 p23
   let p42:=fun hu=>k390 p41 hu p40 p37 p31 p23
   k94 a0 p38 p42
  have k504:c 50 = 2 → c 24 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k496 hu a0 a1)
   let p1:=fun hu=>k360 hu p0
   let p2:=nn (fun hu=>k503 hu a0 a1)
   let p3:=fun hu=>k277 hu p2
   let p4:=fun hu=>k274 p0 hu
   let p5:=fun hu=>k325 hu p2
   let p6:=fun hu=>k285 hu a0
   let p7:=nn (fun hu=>k72 p5 hu p6)
   let p8:=fun hu=>k232 p7 hu
   let p9:=nn (fun hu=>k92 p4 p8 hu)
   let p10:=fun hu=>k270 hu p9
   let p11:=nn (fun hu=>k21 p3 hu p10)
   let p12:=fun hu=>k212 hu p11
   let p13:=nn (fun hu=>k17 p1 p12 hu)
   let p14:=fun hu=>k341 hu p13
   let p15:=fun hu=>k173 hu p2
   let p16:=fun hu=>k365 hu
   let p17:=nn (fun hu=>k34 p15 p16 hu)
   let p18:=fun hu=>k301 hu p17
   let p19:=fun hu=>k188 hu p2
   let p20:=fun hu=>k466 hu a0 a1
   let p21:=fun hu=>k330 hu p2
   let p22:=fun hu=>k288 hu a0
   let p23:=nn (fun hu=>k49 p21 hu p22)
   let p24:=fun hu=>k323 p23 hu
   let p25:=nn (fun hu=>k99 p20 p24 hu)
   let p26:=fun hu=>k107 hu p25
   let p27:=nn (fun hu=>k392 p2 hu p26)
   let p28:=fun hu=>k335 hu p25
   let p29:=nn (fun hu=>k475 p27 p28 hu a1)
   let p30:=fun hu=>k170 hu p29
   let p31:=nn (fun hu=>k46 p30 hu p28)
   let p32:=fun hu=>k215 p31 hu
   let p33:=fun hu=>k161 hu p29
   let p34:=fun hu=>k261 hu a0
   let p35:=fun hu=>k375 hu p18 p19 p32 p33 p34
   let p36:=fun hu=>k336 hu p2
   let p37:=fun hu=>k225 hu p2
   k382 p14 p12 p35 p18 p36 p37 p32 p33 p34
  have k505:c 32 = 0 → c 31 ≠ 1 → c 44 ≠ 2 → c 26 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k274 a0 hu
   let p1:=nn (fun hu=>k92 p0 hu a2)
   let p2:=fun hu=>k137 hu p1
   let p3:=nn (fun hu=>k53 a3 p2 hu)
   let p4:=fun hu=>k352 p3 hu
   let p5:=nn (fun hu=>k63 hu a1 p4)
   let p6:=fun hu=>k222 hu p5
   let p7:=fun hu=>k185 hu a0
   let p8:=fun hu=>k180 hu p3
   let p9:=nn (fun hu=>k37 p7 hu p8)
   let p10:=fun hu=>k123 hu p9
   let p11:=nn (fun hu=>k8 p6 p10 hu)
   let p12:=fun hu=>k402 hu p10 p7 a4
   let p13:=fun hu=>k364 hu
   let p14:=nn (fun hu=>k48 p12 p13 hu)
   k126 p11 p14
  have k506:c 44 = 1 → c 32 ≠ 0 → c 31 ≠ 1 → c 26 ≠ 0 → c 14 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k137 hu a0
   let p1:=nn (fun hu=>k53 a3 p0 hu)
   let p2:=fun hu=>k352 p1 hu
   let p3:=nn (fun hu=>k63 hu a2 p2)
   let p4:=fun hu=>k222 hu p3
   let p5:=fun hu=>k275 hu a0
   let p6:=nn (fun hu=>k67 a1 p5 hu)
   let p7:=fun hu=>k264 hu p6
   let p8:=nn (fun hu=>k30 a4 hu p7)
   let p9:=nn (fun hu=>k384 p8 hu a1 a5)
   let p10:=fun hu=>k123 hu p9
   let p11:=nn (fun hu=>k8 p4 p10 hu)
   let p12:=fun hu=>k134 p8 hu
   let p13:=nn (fun hu=>k89 hu p12 a5)
   let p14:=fun hu=>k206 hu p13
   let p15:=fun hu=>k364 hu
   let p16:=nn (fun hu=>k48 p14 p15 hu)
   k126 p11 p16
  have k507:c 17 = 1 → c 31 ≠ 1 → c 26 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k123 hu a0
   let p1:=fun hu=>k38 hu a0
   let p2:=fun hu=>k402 hu p0 p1 a3
   let p3:=fun hu=>k364 hu
   let p4:=nn (fun hu=>k48 p2 p3 hu)
   let p5:=fun hu=>k126 hu p4
   let p6:=nn (fun hu=>k8 hu p0 p5)
   let p7:=fun hu=>k179 a0 hu
   let p8:=nn (fun hu=>k53 a2 p7 hu)
   let p9:=fun hu=>k352 p8 hu
   let p10:=nn (fun hu=>k63 hu a1 p9)
   k222 p6 p10
  have k508:c 48 = 2 → c 14 ≠ 0 → c 43 ≠ 2 → c 20 ≠ 0 → c 39 ≠ 0 → c 46 = 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k330 hu a5
   let p1:=fun hu=>k324 hu a0
   let p2:=nn (fun hu=>k49 p0 hu p1)
   let p3:=fun hu=>k287 p2 hu
   let p4:=nn (fun hu=>k102 hu p3 a6)
   let p5:=fun hu=>k259 hu p4
   let p6:=fun hu=>k345 hu a0
   let p7:=nn (fun hu=>k26 p5 hu p6)
   let p8:=fun hu=>k143 p7 hu
   let p9:=fun hu=>k310 hu p4
   let p10:=fun hu=>k507 hu p8 p9 a2
   let p11:=fun hu=>k173 hu a5
   let p12:=fun hu=>k365 hu
   let p13:=nn (fun hu=>k34 p11 p12 hu)
   let p14:=fun hu=>k301 hu p13
   let p15:=fun hu=>k188 hu a5
   let p16:=fun hu=>k335 hu a0
   let p17:=nn (fun hu=>k46 a3 hu p16)
   let p18:=fun hu=>k215 p17 hu
   let p19:=fun hu=>k375 hu p14 p15 p18 a4 p6
   let p20:=fun hu=>k336 hu a5
   let p21:=fun hu=>k277 hu a5
   let p22:=fun hu=>k225 hu a5
   let p23:=fun hu=>k383 hu a1 p19 p14 p20 p21 p22 p18 a4 p6
   let p24:=fun hu=>k505 hu p8 p23 p9 a2
   let p25:=fun hu=>k384 hu p10 p24 a2
   let p26:=nn (fun hu=>k30 a1 p25 hu)
   let p27:=fun hu=>k355 hu p26
   let p28:=nn (fun hu=>k382 p27 hu p19 p14 p20 p22 p18 a4 p6)
   let p29:=fun hu=>k264 p26 hu
   let p30:=nn (fun hu=>k67 p24 hu p29)
   k361 p28 p30
  have k509:c 13 = 1 → c 17 ≠ 1 → c 14 ≠ 0 → c 43 ≠ 2 → c 39 ≠ 0 → c 46 = 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k143 a0 hu
   let p1:=fun hu=>k173 hu a5
   let p2:=fun hu=>k365 hu
   let p3:=nn (fun hu=>k34 p1 p2 hu)
   let p4:=fun hu=>k301 hu p3
   let p5:=fun hu=>k188 hu a5
   let p6:=fun hu=>k238 a0 hu
   let p7:=fun hu=>k29 a0 hu
   let p8:=fun hu=>k375 hu p4 p5 p6 a4 p7
   let p9:=fun hu=>k336 hu a5
   let p10:=fun hu=>k277 hu a5
   let p11:=fun hu=>k225 hu a5
   let p12:=fun hu=>k383 hu a2 p8 p4 p9 p10 p11 p6 a4 p7
   let p13:=fun hu=>k260 a0 hu
   let p14:=nn (fun hu=>k102 hu p13 a6)
   let p15:=fun hu=>k310 hu p14
   let p16:=fun hu=>k505 hu p0 p12 p15 a3
   let p17:=fun hu=>k384 hu a1 p16 a3
   let p18:=nn (fun hu=>k30 a2 p17 hu)
   let p19:=fun hu=>k355 hu p18
   let p20:=nn (fun hu=>k382 p19 hu p8 p4 p9 p11 p6 a4 p7)
   let p21:=fun hu=>k264 p18 hu
   let p22:=nn (fun hu=>k67 p16 hu p21)
   k361 p20 p22
  have k510:c 18 = 0 → c 41 ≠ 2 → c 29 ≠ 1 → c 37 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k240 a0 hu
   let p1:=nn (fun hu=>k84 p0 hu a1)
   let p2:=fun hu=>k198 hu p1
   let p3:=fun hu=>k289 a0 hu
   let p4:=nn (fun hu=>k59 p3 a2 hu)
   let p5:=fun hu=>k141 p4 hu
   k75 a3 p2 p5
  have k511:c 38 = 1 → c 4 ≠ 0 → c 5 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k201 hu a0
   let p1:=nn (fun hu=>k12 hu p0 a2)
   let p2:=fun hu=>k271 p1 hu
   let p3:=fun hu=>k364 hu
   let p4:=fun hu=>k109 hu a0
   let p5:=nn (fun hu=>k8 a1 p4 hu)
   let p6:=fun hu=>k126 p5 hu
   k48 p2 p3 p6
  have k512:c 41 ≠ 2 → c 7 ≠ 1 → c 2 ≠ 2 → c 31 = 0 → c 39 ≠ 0 → c 46 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k225 hu a5
   let p1:=fun hu=>k380 hu a2 a1 p0
   let p2:=fun hu=>k336 hu a5
   let p3:=fun hu=>k510 hu a0 p1 p2
   let p4:=fun hu=>k379 hu a2 a1 a0 p2 p0
   let p5:=nn (fun hu=>k78 a4 p4 hu)
   let p6:=fun hu=>k147 hu p5
   let p7:=nn (fun hu=>k41 p3 hu p6)
   let p8:=fun hu=>k194 hu a3
   let p9:=fun hu=>k222 hu a3
   let p10:=fun hu=>k173 hu a5
   let p11:=fun hu=>k365 hu
   let p12:=nn (fun hu=>k34 p10 p11 hu)
   let p13:=fun hu=>k301 hu p12
   let p14:=fun hu=>k511 hu p9 p13
   k381 p7 p8 p14 a0
  have k513:c 41 = 2 → c 38 ≠ 1 → c 46 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k348 hu a0
   let p1:=nn (fun hu=>k76 hu a1 p0)
   let p2:=fun hu=>k200 hu p1
   let p3:=fun hu=>k188 hu a2
   let p4:=fun hu=>k294 hu a0
   let p5:=nn (fun hu=>k58 p3 hu p4)
   let p6:=fun hu=>k165 hu p5
   let p7:=fun hu=>k173 hu a2
   let p8:=fun hu=>k365 hu
   let p9:=nn (fun hu=>k34 p7 p8 hu)
   let p10:=fun hu=>k301 hu p9
   k12 p2 p6 p10
  have k514:c 7 = 1 → c 31 ≠ 1 → c 26 ≠ 0 → c 17 ≠ 1 → c 14 ≠ 0 → c 43 ≠ 2 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k212 a0 hu
   let p1:=nn (fun hu=>k21 a6 p0 hu)
   let p2:=fun hu=>k270 p1 hu
   let p3:=fun hu=>k505 hu a1 p2 a2 a5
   let p4:=fun hu=>k384 hu a3 p3 a5
   let p5:=fun hu=>k361 a0 hu
   let p6:=nn (fun hu=>k67 p3 p5 hu)
   let p7:=fun hu=>k264 hu p6
   k30 a4 p4 p7
  have k515:c 2 = 2 → c 7 ≠ 1 → c 17 ≠ 1 → c 14 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k355 a0 hu
   let p1:=nn (fun hu=>k30 a3 hu p0)
   let p2:=fun hu=>k341 a0 hu
   let p3:=nn (fun hu=>k17 hu a1 p2)
   let p4:=fun hu=>k360 p3 hu
   k384 p1 a2 p4 a4
  have k516:c 31 = 2 → c 26 ≠ 0 → c 13 ≠ 1 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k144 hu a0
   let p1:=nn (fun hu=>k26 hu a2 p0)
   let p2:=fun hu=>k259 p1 hu
   let p3:=fun hu=>k352 hu a0
   let p4:=nn (fun hu=>k53 a1 hu p3)
   let p5:=fun hu=>k311 p4 hu
   k102 p2 p5 a3
  have k517:c 31 ≠ 1 → c 31 ≠ 2 → c 26 ≠ 0 → c 17 ≠ 1 → c 14 ≠ 0 → c 43 ≠ 2 → c 39 ≠ 0 → c 46 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k277 hu a7
   let p1:=fun hu=>k514 hu a0 a2 a3 a4 a5 p0
   let p2:=fun hu=>k515 hu p1 a3 a4 a5
   let p3:=nn (fun hu=>k63 hu a0 a1)
   let p4:=nn (fun hu=>k512 hu p1 p2 p3 a6 a7)
   let p5:=fun hu=>k222 hu p3
   let p6:=fun hu=>k173 hu a7
   let p7:=fun hu=>k365 hu
   let p8:=nn (fun hu=>k34 p6 p7 hu)
   let p9:=fun hu=>k301 hu p8
   let p10:=fun hu=>k511 hu p5 p9
   k513 p4 p10 a7
  have k518:c 26 ≠ 0 → c 17 ≠ 1 → c 14 ≠ 0 → c 43 ≠ 2 → c 39 ≠ 0 → c 46 = 0 → c 50 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k509 hu a1 a2 a3 a4 a5 a6
   let p1:=fun hu=>k516 hu a0 p0 a6
   let p2:=nn (fun hu=>k517 hu p1 a0 a1 a2 a3 a4 a5)
   let p3:=fun hu=>k351 hu p2
   let p4:=nn (fun hu=>k53 a0 p3 hu)
   let p5:=fun hu=>k180 hu p4
   let p6:=nn (fun hu=>k37 hu a1 p5)
   let p7:=fun hu=>k122 hu p6
   let p8:=fun hu=>k173 hu a5
   let p9:=fun hu=>k365 hu
   let p10:=nn (fun hu=>k34 p8 p9 hu)
   let p11:=fun hu=>k301 hu p10
   let p12:=fun hu=>k511 hu p7 p11
   let p13:=fun hu=>k513 hu p12 a5
   let p14:=fun hu=>k185 p6 hu
   let p15:=fun hu=>k384 hu a1 p14 a3
   let p16:=nn (fun hu=>k30 a2 p15 hu)
   let p17:=fun hu=>k355 hu p16
   let p18:=fun hu=>k264 p16 hu
   let p19:=nn (fun hu=>k67 p14 hu p18)
   let p20:=fun hu=>k361 hu p19
   let p21:=fun hu=>k225 hu a5
   let p22:=fun hu=>k380 hu p17 p20 p21
   let p23:=fun hu=>k336 hu a5
   let p24:=fun hu=>k510 hu p13 p22 p23
   let p25:=fun hu=>k223 hu p2
   let p26:=nn (fun hu=>k8 p7 p25 hu)
   let p27:=fun hu=>k110 p26 hu
   let p28:=nn (fun hu=>k76 hu p12 p27)
   let p29:=fun hu=>k127 hu p28
   let p30:=fun hu=>k381 hu p29 p12 p13
   let p31:=nn (fun hu=>k41 p24 p30 hu)
   let p32:=fun hu=>k379 hu p17 p20 p13 p23 p21
   let p33:=nn (fun hu=>k78 a4 p32 hu)
   k147 p31 p33
  have k519:c 19 = 0 → c 42 ≠ 2 → c 18 ≠ 1 → c 29 ≠ 0 → c 2 ≠ 2 → c 48 ≠ 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k175 a0 hu
   let p1:=fun hu=>k228 hu a0
   let p2:=nn (fun hu=>k41 p1 a2 hu)
   let p3:=nn (fun hu=>k396 p2 a3 a4 hu)
   let p4:=fun hu=>k159 hu p3
   let p5:=nn (fun hu=>k69 p0 p4 hu)
   let p6:=fun hu=>k239 hu p5
   let p7:=nn (fun hu=>k26 hu a6 p6)
   let p8:=fun hu=>k162 p3 hu
   let p9:=nn (fun hu=>k85 hu p8 a1)
   let p10:=fun hu=>k170 hu p9
   let p11:=fun hu=>k435 hu p4 p10 p6
   let p12:=nn (fun hu=>k99 hu p11 a5)
   k343 p7 p12
  have k520:c 19 = 2 → c 18 ≠ 1 → c 41 ≠ 2 → c 38 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k230 hu a0
   let p1:=nn (fun hu=>k41 hu a1 p0)
   let p2:=fun hu=>k240 p1 hu
   let p3:=fun hu=>k129 a0 hu
   let p4:=nn (fun hu=>k76 a3 hu p3)
   let p5:=fun hu=>k347 p4 hu
   k84 p2 p5 a2
  have k521:c 2 ≠ 2 → c 41 ≠ 2 → c 29 ≠ 2 → c 11 ≠ 1 → c 7 ≠ 0 → c 48 ≠ 2 → c 14 ≠ 0 → c 38 ≠ 0 → c 43 ≠ 2 → c 31 = 1 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k195 hu a9
   let p1:=fun hu=>k405 hu a3 a4 a0
   let p2:=nn (fun hu=>k59 p1 hu a2)
   let p3:=fun hu=>k290 hu p2
   let p4:=fun hu=>k520 hu p3 a1 a7
   let p5:=nn (fun hu=>k44 hu p0 p4)
   let p6:=fun hu=>k143 hu a9
   let p7:=nn (fun hu=>k519 p5 hu p3 p1 a0 a5 p6)
   let p8:=fun hu=>k236 hu p7
   let p9:=fun hu=>k433 p8 hu
   let p10:=nn (fun hu=>k486 p7 hu p9)
   let p11:=fun hu=>k248 p10 hu
   let p12:=nn (fun hu=>k30 a6 hu p11)
   let p13:=fun hu=>k134 p12 hu
   let p14:=nn (fun hu=>k89 hu p13 a8)
   let p15:=fun hu=>k111 hu p14
   let p16:=fun hu=>k116 hu p7
   let p17:=nn (fun hu=>k51 p15 hu p16)
   let p18:=fun hu=>k153 hu p17
   let p19:=nn (fun hu=>k35 hu p18 a10)
   let p20:=fun hu=>k175 p5 hu
   let p21:=fun hu=>k228 hu p5
   let p22:=nn (fun hu=>k41 p21 p3 hu)
   let p23:=nn (fun hu=>k396 p22 p1 a0 hu)
   let p24:=fun hu=>k159 hu p23
   let p25:=nn (fun hu=>k69 p20 p24 hu)
   let p26:=fun hu=>k239 hu p25
   let p27:=nn (fun hu=>k26 hu p6 p26)
   let p28:=fun hu=>k343 p27 hu
   let p29:=nn (fun hu=>k99 p28 hu a5)
   let p30:=nn (fun hu=>k435 p29 p24 hu p26)
   k208 p19 p30
  have k522:c 41 ≠ 2 → c 29 ≠ 2 → c 11 ≠ 1 → c 7 ≠ 0 → c 48 ≠ 2 → c 14 ≠ 0 → c 38 ≠ 0 → c 43 ≠ 2 → c 31 = 1 → c 39 ≠ 0 → c 16 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k521 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a10)
   let p1:=fun hu=>k355 p0 hu
   let p2:=nn (fun hu=>k30 a5 hu p1)
   let p3:=fun hu=>k134 p2 hu
   let p4:=nn (fun hu=>k89 hu p3 a7)
   let p5:=fun hu=>k111 hu p4
   let p6:=fun hu=>k143 hu a8
   let p7:=fun hu=>k195 hu a8
   let p8:=fun hu=>k157 p0 hu
   let p9:=nn (fun hu=>k78 a9 hu p8)
   let p10:=fun hu=>k146 hu p9
   let p11:=fun hu=>k520 hu p10 a0 a6
   let p12:=nn (fun hu=>k44 hu p7 p11)
   let p13:=fun hu=>k175 p12 hu
   let p14:=fun hu=>k159 hu p9
   let p15:=nn (fun hu=>k69 p13 p14 hu)
   let p16:=fun hu=>k239 hu p15
   let p17:=nn (fun hu=>k26 hu p6 p16)
   let p18:=fun hu=>k343 p17 hu
   let p19:=nn (fun hu=>k99 p18 hu a4)
   let p20:=nn (fun hu=>k435 p19 p14 hu p16)
   let p21:=fun hu=>k208 hu p20
   let p22:=nn (fun hu=>k35 p21 hu a10)
   let p23:=fun hu=>k153 p22 hu
   let p24:=fun hu=>k170 p20 hu
   let p25:=fun hu=>k162 p9 hu
   let p26:=nn (fun hu=>k85 p24 p25 hu)
   let p27:=fun hu=>k116 hu p26
   k51 p5 p23 p27
  have k523:c 50 = 1 → c 14 ≠ 0 → c 26 = 0 → c 17 ≠ 1 → c 43 ≠ 2 → c 31 = 1 → c 39 ≠ 0 → c 46 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k336 hu a7
   let p1:=fun hu=>k225 hu a7
   let p2:=fun hu=>k136 a2 hu
   let p3:=fun hu=>k325 hu a7
   let p4:=fun hu=>k284 hu a0
   let p5:=nn (fun hu=>k72 p3 p4 hu)
   let p6:=fun hu=>k233 p5 hu
   let p7:=nn (fun hu=>k92 p2 hu p6)
   let p8:=fun hu=>k55 a2 hu
   let p9:=nn (fun hu=>k477 p7 a3 hu p8)
   let p10:=fun hu=>k360 hu p9
   let p11:=fun hu=>k277 hu a7
   let p12:=fun hu=>k269 hu p7
   let p13:=nn (fun hu=>k21 p11 p12 hu)
   let p14:=fun hu=>k213 hu p13
   let p15:=nn (fun hu=>k17 p10 hu p14)
   let p16:=fun hu=>k317 p15 hu
   let p17:=nn (fun hu=>k24 p1 p16 hu)
   let p18:=fun hu=>k282 p17 hu
   let p19:=fun hu=>k330 hu a7
   let p20:=fun hu=>k287 hu a0
   let p21:=nn (fun hu=>k49 p19 p20 hu)
   let p22:=fun hu=>k324 p21 hu
   let p23:=fun hu=>k223 hu a5
   let p24:=fun hu=>k178 hu a2
   let p25:=nn (fun hu=>k37 p24 a3 hu)
   let p26:=fun hu=>k124 hu p25
   let p27:=nn (fun hu=>k8 hu p23 p26)
   let p28:=fun hu=>k108 p27 hu
   let p29:=fun hu=>k220 hu a7
   let p30:=fun hu=>k367 hu
   let p31:=nn (fun hu=>k23 p29 p30 hu)
   let p32:=fun hu=>k306 p31 hu
   let p33:=nn (fun hu=>k522 hu p18 p16 p10 p22 a1 p28 a4 a5 a6 p32)
   let p34:=fun hu=>k199 hu p33
   let p35:=nn (fun hu=>k75 p0 hu p34)
   let p36:=fun hu=>k140 hu p35
   let p37:=nn (fun hu=>k59 hu p36 p18)
   let p38:=fun hu=>k289 hu p37
   let p39:=fun hu=>k242 hu p33
   let p40:=nn (fun hu=>k41 p38 hu p39)
   let p41:=fun hu=>k146 p40 hu
   let p42:=nn (fun hu=>k405 p37 p16 p10 hu)
   let p43:=fun hu=>k157 p42 hu
   k78 a6 p41 p43
  have k524:c 14 ≠ 0 → c 26 = 0 → c 17 ≠ 1 → c 43 ≠ 2 → c 31 = 1 → c 39 ≠ 0 → c 46 = 0 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k310 a1 hu
   let p1:=fun hu=>k523 hu a0 a1 a2 a3 a4 a5 a6
   let p2:=nn (fun hu=>k102 p0 p1 hu)
   let p3:=nn (fun hu=>k504 p2 hu)
   let p4:=fun hu=>k115 p3 hu
   let p5:=fun hu=>k434 a6 hu a3 a0 a5 p2
   let p6:=nn (fun hu=>k78 a5 p5 hu)
   let p7:=fun hu=>k163 p6 hu
   let p8:=nn (fun hu=>k85 hu p4 p7)
   let p9:=fun hu=>k170 hu p8
   let p10:=fun hu=>k195 hu a4
   let p11:=fun hu=>k261 hu p2
   let p12:=fun hu=>k374 hu a7 p10 p11
   let p13:=fun hu=>k160 hu p6
   let p14:=nn (fun hu=>k69 p12 hu p13)
   let p15:=fun hu=>k215 hu p14
   let p16:=fun hu=>k143 hu a4
   let p17:=nn (fun hu=>k26 hu p16 p11)
   let p18:=fun hu=>k343 p17 hu
   let p19:=fun hu=>k330 hu a6
   let p20:=fun hu=>k288 hu p2
   let p21:=nn (fun hu=>k49 p19 hu p20)
   let p22:=fun hu=>k323 p21 hu
   let p23:=nn (fun hu=>k99 p18 p22 hu)
   let p24:=fun hu=>k335 hu p23
   k46 p9 p15 p24
  have k525:c 26 = 0 → c 17 ≠ 1 → c 43 ≠ 2 → c 31 = 1 → c 39 ≠ 0 → c 46 = 0 → c 31 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k325 hu a5
   let p1:=fun hu=>k136 a0 hu
   let p2:=nn (fun hu=>k524 hu a0 a1 a2 a3 a4 a5 a6)
   let p3:=fun hu=>k262 p2 hu
   let p4:=fun hu=>k55 a0 hu
   let p5:=fun hu=>k477 hu a1 p3 p4
   let p6:=nn (fun hu=>k92 p1 p5 hu)
   let p7:=fun hu=>k233 hu p6
   let p8:=nn (fun hu=>k72 p0 hu p7)
   let p9:=fun hu=>k310 a0 hu
   let p10:=fun hu=>k133 p2 hu
   let p11:=nn (fun hu=>k89 p10 hu a2)
   let p12:=fun hu=>k112 hu p11
   let p13:=fun hu=>k478 p2 hu p12
   let p14:=nn (fun hu=>k102 p9 hu p13)
   k284 p8 p14
  have k526:c 42 = 0 → c 1 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k431 a0 a1 hu
   k464 a0 a1 p0
  have k527:c 46 = 0 → c 39 ≠ 0 → c 14 = 0 → c 43 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k246 hu a2
   let p1:=fun hu=>k526 hu p0
   let p2:=fun hu=>k353 hu a2
   let p3:=fun hu=>k133 a2 hu
   let p4:=nn (fun hu=>k89 p3 hu a3)
   let p5:=fun hu=>k303 hu p4
   let p6:=fun hu=>k64 hu a4
   let p7:=fun hu=>k525 hu p5 a3 a4 a1 a0 p6
   let p8:=fun hu=>k351 hu a4
   let p9:=nn (fun hu=>k53 p7 p8 hu)
   let p10:=fun hu=>k180 hu p9
   let p11:=nn (fun hu=>k37 hu p5 p10)
   let p12:=fun hu=>k122 hu p11
   let p13:=fun hu=>k173 hu a0
   let p14:=fun hu=>k365 hu
   let p15:=nn (fun hu=>k34 p13 p14 hu)
   let p16:=fun hu=>k301 hu p15
   let p17:=fun hu=>k511 hu p12 p16
   let p18:=fun hu=>k223 hu a4
   let p19:=nn (fun hu=>k8 p12 p18 hu)
   let p20:=fun hu=>k110 p19 hu
   let p21:=nn (fun hu=>k76 hu p17 p20)
   let p22:=fun hu=>k346 p21 hu
   let p23:=fun hu=>k513 hu p17 a0
   let p24:=nn (fun hu=>k84 p22 hu p23)
   let p25:=nn (fun hu=>k415 p24 p20 p18 p6 hu)
   let p26:=fun hu=>k336 hu a0
   let p27:=nn (fun hu=>k510 p25 p23 hu p26)
   let p28:=fun hu=>k314 hu p27
   let p29:=nn (fun hu=>k4 p2 p28 hu)
   let p30:=fun hu=>k157 p29 hu
   let p31:=nn (fun hu=>k78 a1 hu p30)
   let p32:=fun hu=>k162 p31 hu
   let p33:=nn (fun hu=>k85 p1 p32 hu)
   let p34:=fun hu=>k172 hu p33
   let p35:=fun hu=>k112 hu p4
   let p36:=fun hu=>k475 hu p34 p1 p35
   let p37:=fun hu=>k220 hu a0
   let p38:=fun hu=>k367 hu
   let p39:=nn (fun hu=>k23 p37 p38 hu)
   let p40:=fun hu=>k306 p39 hu
   let p41:=nn (fun hu=>k35 p36 hu p40)
   let p42:=fun hu=>k159 hu p31
   let p43:=nn (fun hu=>k414 p21 hu p18 p6)
   let p44:=fun hu=>k177 p43 hu
   let p45:=nn (fun hu=>k69 hu p42 p44)
   let p46:=fun hu=>k214 hu p45
   let p47:=nn (fun hu=>k46 p46 hu p34)
   k209 p41 p47
  have k528:c 33 = 2 → c 29 ≠ 2 → c 39 = 1 → c 4 = 2 → c 44 ≠ 2 → c 46 ≠ 0 → c 50 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k143 hu a7
   let p1:=fun hu=>k239 hu a0
   let p2:=nn (fun hu=>k26 hu p0 p1)
   let p3:=fun hu=>k259 p2 hu
   let p4:=nn (fun hu=>k102 p3 hu a6)
   let p5:=fun hu=>k284 hu p4
   let p6:=fun hu=>k177 hu a0
   let p7:=fun hu=>k11 hu a3
   let p8:=fun hu=>k64 hu a7
   let p9:=fun hu=>k414 hu p6 p7 p8
   let p10:=fun hu=>k110 a3 hu
   let p11:=nn (fun hu=>k76 p9 hu p10)
   let p12:=fun hu=>k347 p11 hu
   let p13:=fun hu=>k195 hu a7
   let p14:=nn (fun hu=>k44 hu p13 p6)
   let p15:=fun hu=>k228 hu p14
   let p16:=fun hu=>k146 hu a2
   let p17:=nn (fun hu=>k41 p15 p16 hu)
   let p18:=fun hu=>k242 p17 hu
   let p19:=nn (fun hu=>k84 hu p12 p18)
   let p20:=fun hu=>k364 hu
   let p21:=fun hu=>k126 a3 hu
   let p22:=nn (fun hu=>k48 hu p20 p21)
   let p23:=fun hu=>k271 hu p22
   let p24:=nn (fun hu=>k411 p19 p10 p23 hu)
   let p25:=fun hu=>k189 p24 hu
   let p26:=nn (fun hu=>k94 a5 p25 hu)
   let p27:=fun hu=>k327 hu p26
   let p28:=nn (fun hu=>k72 hu p5 p27)
   let p29:=fun hu=>k231 p28 hu
   let p30:=nn (fun hu=>k497 a3 a2 p8 p7 a5 hu p1)
   let p31:=fun hu=>k211 p30 hu
   let p32:=fun hu=>k279 hu p26
   let p33:=nn (fun hu=>k21 p31 hu p32)
   let p34:=fun hu=>k269 p33 hu
   k92 p29 p34 a4
  have k529:c 39 = 1 → c 4 = 2 → c 44 ≠ 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 24 ≠ 1 → c 2 ≠ 0 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k146 hu a0
   let p1:=fun hu=>k159 hu a0
   let p2:=fun hu=>k156 hu a0
   let p3:=nn (fun hu=>k4 a6 p2 hu)
   let p4:=fun hu=>k315 p3 hu
   let p5:=fun hu=>k504 hu a5
   let p6:=fun hu=>k528 hu p4 a0 a1 a2 a3 p5 a7
   let p7:=nn (fun hu=>k69 hu p1 p6)
   let p8:=fun hu=>k175 hu p7
   let p9:=fun hu=>k195 hu a7
   let p10:=nn (fun hu=>k44 p8 p9 hu)
   let p11:=fun hu=>k230 hu p10
   let p12:=nn (fun hu=>k41 hu p0 p11)
   let p13:=fun hu=>k289 p12 hu
   let p14:=nn (fun hu=>k59 p13 hu p4)
   let p15:=fun hu=>k281 hu p14
   let p16:=fun hu=>k214 hu p7
   let p17:=fun hu=>k162 a0 hu
   let p18:=nn (fun hu=>k85 a4 p17 hu)
   let p19:=fun hu=>k172 hu p18
   let p20:=nn (fun hu=>k46 p16 hu p19)
   let p21:=fun hu=>k334 p20 hu
   let p22:=fun hu=>k64 hu a7
   let p23:=nn (fun hu=>k374 p7 p22 p9 hu)
   let p24:=fun hu=>k345 p23 hu
   let p25:=nn (fun hu=>k99 hu p21 p24)
   let p26:=fun hu=>k105 hu p25
   let p27:=fun hu=>k475 hu p19 a4 a5
   let p28:=fun hu=>k209 hu p20
   let p29:=nn (fun hu=>k35 p27 p28 hu)
   let p30:=fun hu=>k251 p29 hu
   let p31:=nn (fun hu=>k82 p26 hu p30)
   let p32:=fun hu=>k168 p31 hu
   let p33:=nn (fun hu=>k94 a3 p32 hu)
   let p34:=fun hu=>k227 hu p33
   let p35:=nn (fun hu=>k24 hu p15 p34)
   let p36:=fun hu=>k316 hu p35
   let p37:=fun hu=>k341 p3 hu
   let p38:=nn (fun hu=>k17 p36 hu p37)
   let p39:=fun hu=>k212 p38 hu
   let p40:=fun hu=>k279 hu p33
   let p41:=nn (fun hu=>k21 hu p39 p40)
   let p42:=fun hu=>k268 p41 hu
   let p43:=fun hu=>k322 hu p25
   let p44:=fun hu=>k332 hu p33
   let p45:=nn (fun hu=>k49 p43 hu p44)
   let p46:=fun hu=>k287 p45 hu
   let p47:=nn (fun hu=>k102 hu p46 p5)
   let p48:=fun hu=>k283 hu p47
   let p49:=fun hu=>k327 hu p33
   let p50:=nn (fun hu=>k72 p48 hu p49)
   let p51:=fun hu=>k232 p50 hu
   k92 p42 p51 a2
  have k530:c 44 = 1 → c 35 ≠ 0 → c 11 ≠ 2 → c 7 ≠ 1 → c 46 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k275 hu a0
   let p1:=nn (fun hu=>k67 a5 p0 hu)
   let p2:=fun hu=>k362 hu p1
   let p3:=nn (fun hu=>k17 hu a3 p2)
   let p4:=fun hu=>k316 p3 hu
   let p5:=fun hu=>k232 hu a0
   let p6:=nn (fun hu=>k72 a1 p5 hu)
   let p7:=fun hu=>k327 p6 hu
   let p8:=nn (fun hu=>k94 a4 hu p7)
   let p9:=fun hu=>k226 hu p8
   k24 p4 p9 a2
  have k531:c 46 = 1 → c 8 ≠ 0 → c 7 ≠ 1 → c 29 ≠ 1 → c 5 ≠ 0 → c 38 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k278 hu a0
   let p1:=nn (fun hu=>k21 a1 p0 hu)
   let p2:=fun hu=>k213 hu p1
   let p3:=nn (fun hu=>k17 hu a2 p2)
   let p4:=fun hu=>k316 p3 hu
   let p5:=fun hu=>k226 hu a0
   let p6:=nn (fun hu=>k24 p4 p5 hu)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k59 hu a3 p7)
   let p9:=fun hu=>k139 p8 hu
   let p10:=fun hu=>k337 hu a0
   let p11:=nn (fun hu=>k75 p9 p10 hu)
   let p12:=fun hu=>k189 hu a0
   let p13:=fun hu=>k411 hu a5 a4 p12
   let p14:=fun hu=>k223 hu a6
   let p15:=fun hu=>k64 hu a6
   let p16:=fun hu=>k289 hu p8
   let p17:=fun hu=>k415 hu a5 p14 p15 p16
   let p18:=nn (fun hu=>k84 p13 p17 hu)
   k199 p11 p18
  have k532:c 46 = 2 → c 42 ≠ 2 → c 48 ≠ 2 → c 22 ≠ 0 → c 24 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k332 hu a0
   let p1:=nn (fun hu=>k49 a3 hu p0)
   let p2:=fun hu=>k323 p1 hu
   let p3:=nn (fun hu=>k99 hu p2 a2)
   let p4:=fun hu=>k105 hu p3
   let p5:=nn (fun hu=>k437 a0 p4 hu)
   let p6:=fun hu=>k333 hu p3
   k455 p5 a1 p6 a4
  have k533:c 17 = 0 → c 32 ≠ 2 → c 44 ≠ 0 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k185 a0 hu
   let p1:=nn (fun hu=>k67 p0 hu a1)
   let p2:=fun hu=>k275 p1 hu
   let p3:=fun hu=>k178 a0 hu
   let p4:=nn (fun hu=>k53 p3 a3 hu)
   let p5:=fun hu=>k138 p4 hu
   k92 a2 p2 p5
  have k534:c 17 ≠ 0 → c 7 ≠ 0 → c 31 = 1 → c 39 = 2 → c 43 = 1 → c 28 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k223 hu a2
   let p1:=fun hu=>k157 hu a3
   let p2:=fun hu=>k91 a4 hu
   let p3:=fun hu=>k81 hu a3
   let p4:=nn (fun hu=>k406 p0 hu a1 a0 p1 p2 a6 p3)
   let p5:=fun hu=>k228 p4 hu
   let p6:=fun hu=>k195 hu a2
   let p7:=nn (fun hu=>k44 p5 p6 hu)
   let p8:=fun hu=>k42 p4 hu
   let p9:=fun hu=>k402 hu p0 a0 p2
   let p10:=fun hu=>k364 hu
   let p11:=nn (fun hu=>k48 p9 p10 hu)
   let p12:=fun hu=>k272 hu p11
   let p13:=fun hu=>k303 hu a4
   let p14:=nn (fun hu=>k37 a0 p13 hu)
   let p15:=fun hu=>k124 hu p14
   let p16:=nn (fun hu=>k8 hu p0 p15)
   let p17:=fun hu=>k108 p16 hu
   let p18:=fun hu=>k395 hu p12 p17 a5
   k520 p7 p8 p18 p17
  have k535:c 7 = 0 → c 5 ≠ 0 → c 38 ≠ 2 → c 31 = 1 → c 2 ≠ 2 → c 46 = 1 → c 8 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k18 a0 hu
   let p1:=fun hu=>k316 a0 hu
   let p2:=fun hu=>k380 hu a4 p0 p1
   k531 a5 a6 p0 p2 a1 a2 a3
  have k536:c 7 = 1 → c 2 ≠ 2 → c 14 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k340 hu a0
   let p1:=nn (fun hu=>k4 hu p0 a1)
   let p2:=fun hu=>k353 p1 hu
   let p3:=fun hu=>k361 a0 hu
   let p4:=nn (fun hu=>k67 a3 p3 hu)
   let p5:=fun hu=>k264 hu p4
   k30 p2 a2 p5
  have k537:c 39 = 2 → c 14 ≠ 1 → c 7 ≠ 2 → c 37 ≠ 1 → c 11 ≠ 1 → c 28 ≠ 1 → c 4 ≠ 0 → c 31 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k157 hu a0
   let p1:=fun hu=>k536 hu p0 a1 a8
   let p2:=nn (fun hu=>k17 hu p1 a2)
   let p3:=fun hu=>k316 p2 hu
   let p4:=fun hu=>k380 hu p0 p1 p3
   let p5:=nn (fun hu=>k24 p3 a4 hu)
   let p6:=fun hu=>k282 p5 hu
   let p7:=nn (fun hu=>k59 hu p4 p6)
   let p8:=fun hu=>k289 hu p7
   let p9:=fun hu=>k147 hu a0
   let p10:=nn (fun hu=>k41 p8 hu p9)
   let p11:=fun hu=>k241 p10 hu
   let p12:=fun hu=>k139 p7 hu
   let p13:=nn (fun hu=>k75 p12 a3 hu)
   let p14:=fun hu=>k199 p13 hu
   let p15:=nn (fun hu=>k84 hu p11 p14)
   let p16:=fun hu=>k292 hu p15
   let p17:=nn (fun hu=>k58 p16 a5 hu)
   let p18:=fun hu=>k166 hu p17
   let p19:=fun hu=>k511 hu a6 p18
   let p20:=nn (fun hu=>k381 p10 hu p19 p14)
   let p21:=fun hu=>k194 p20 hu
   let p22:=fun hu=>k346 hu p15
   let p23:=nn (fun hu=>k76 p22 p19 hu)
   let p24:=fun hu=>k110 hu p23
   let p25:=nn (fun hu=>k8 a6 hu p24)
   let p26:=fun hu=>k223 p25 hu
   k63 p21 p26 a7
  have k538:c 4 = 2 → c 31 ≠ 1 → c 41 ≠ 2 → c 22 ≠ 1 → c 28 ≠ 1 → c 40 ≠ 1 → c 24 ≠ 1 → c 39 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k158 hu a7
   let p1:=fun hu=>k224 a0 hu
   let p2:=nn (fun hu=>k63 hu a1 p1)
   let p3:=fun hu=>k194 hu p2
   let p4:=fun hu=>k145 hu a7
   let p5:=fun hu=>k110 a0 hu
   let p6:=fun hu=>k364 hu
   let p7:=fun hu=>k126 a0 hu
   let p8:=nn (fun hu=>k48 hu p6 p7)
   let p9:=fun hu=>k271 hu p8
   let p10:=fun hu=>k411 hu p5 p9 a4
   let p11:=nn (fun hu=>k84 p10 hu a2)
   let p12:=fun hu=>k241 hu p11
   let p13:=nn (fun hu=>k41 p4 p12 hu)
   let p14:=fun hu=>k230 p13 hu
   let p15:=nn (fun hu=>k44 p3 hu p14)
   let p16:=fun hu=>k176 p15 hu
   let p17:=nn (fun hu=>k69 p0 p16 hu)
   let p18:=fun hu=>k216 hu p17
   let p19:=fun hu=>k161 a7 hu
   let p20:=fun hu=>k475 hu p18 p19 a6
   let p21:=fun hu=>k142 hu p2
   let p22:=fun hu=>k239 hu p17
   let p23:=nn (fun hu=>k26 p21 hu p22)
   let p24:=fun hu=>k344 p23 hu
   let p25:=fun hu=>k260 p23 hu
   let p26:=fun hu=>k504 hu a6
   let p27:=nn (fun hu=>k102 hu p25 p26)
   let p28:=fun hu=>k286 hu p27
   let p29:=nn (fun hu=>k49 p28 a3 hu)
   let p30:=fun hu=>k324 p29 hu
   let p31:=nn (fun hu=>k99 hu p24 p30)
   let p32:=fun hu=>k333 hu p31
   let p33:=nn (fun hu=>k46 p32 hu p18)
   let p34:=fun hu=>k209 hu p33
   let p35:=fun hu=>k105 hu p31
   let p36:=nn (fun hu=>k82 p35 a5 hu)
   let p37:=fun hu=>k251 hu p36
   k35 p20 p34 p37
  have k539:c 48 = 0 → c 16 ≠ 0 → c 20 ≠ 2 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k333 hu a0
   let p1:=nn (fun hu=>k46 p0 hu a2)
   let p2:=fun hu=>k209 hu p1
   let p3:=fun hu=>k105 hu a0
   let p4:=nn (fun hu=>k82 p3 a3 hu)
   let p5:=fun hu=>k251 hu p4
   k35 a1 p2 p5
  have k540:c 20 ≠ 2 → c 48 = 0 → c 42 ≠ 0 → c 24 ≠ 1 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k475 hu a0 a2 a3
   k539 a1 p0 a0 a4
  have k541:c 21 = 0 → c 38 ≠ 2 → c 4 ≠ 2 → c 41 ≠ 2 → c 18 ≠ 0 → c 39 ≠ 1 → c 33 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k271 hu a0
   let p1:=fun hu=>k411 hu a1 p0 a7
   let p2:=nn (fun hu=>k84 p1 hu a3)
   let p3:=fun hu=>k241 hu p2
   let p4:=nn (fun hu=>k41 a4 p3 hu)
   let p5:=fun hu=>k147 p4 hu
   let p6:=nn (fun hu=>k78 hu a5 p5)
   let p7:=fun hu=>k158 hu p6
   let p8:=fun hu=>k125 hu a0
   let p9:=nn (fun hu=>k8 p8 hu a2)
   let p10:=fun hu=>k109 p9 hu
   let p11:=nn (fun hu=>k76 hu p10 a1)
   let p12:=fun hu=>k127 hu p11
   let p13:=fun hu=>k230 p4 hu
   let p14:=nn (fun hu=>k44 p12 hu p13)
   let p15:=fun hu=>k176 p14 hu
   k69 p7 p15 a6
  have k542:c 5 ≠ 0 → c 5 ≠ 2 → c 38 ≠ 2 → c 41 ≠ 2 → c 18 ≠ 0 → c 39 ≠ 1 → c 33 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k411 hu a2 a0 a7
   let p1:=nn (fun hu=>k84 p0 hu a3)
   let p2:=fun hu=>k241 hu p1
   let p3:=nn (fun hu=>k41 a4 p2 hu)
   let p4:=fun hu=>k147 p3 hu
   let p5:=nn (fun hu=>k78 hu a5 p4)
   let p6:=fun hu=>k158 hu p5
   let p7:=nn (fun hu=>k12 a0 hu a1)
   let p8:=fun hu=>k201 p7 hu
   let p9:=nn (fun hu=>k76 hu p8 a2)
   let p10:=fun hu=>k127 hu p9
   let p11:=fun hu=>k230 p3 hu
   let p12:=nn (fun hu=>k44 p10 hu p11)
   let p13:=fun hu=>k176 p12 hu
   k69 p6 p13 a6
  have k543:c 38 ≠ 2 → c 4 ≠ 2 → c 31 ≠ 1 → c 41 ≠ 2 → c 18 ≠ 0 → c 26 ≠ 0 → c 39 ≠ 1 → c 33 ≠ 2 → c 50 ≠ 2 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k541 hu a0 a1 a3 a4 a6 a7 a9
   let p1:=fun hu=>k364 hu
   let p2:=nn (fun hu=>k48 p0 p1 hu)
   let p3:=fun hu=>k272 hu p2
   let p4:=nn (fun hu=>k542 hu p3 a0 a3 a4 a6 a7 a9)
   let p5:=fun hu=>k200 p4 hu
   let p6:=nn (fun hu=>k76 p5 hu a0)
   let p7:=nn (fun hu=>k511 p6 hu p3)
   let p8:=fun hu=>k222 p7 hu
   let p9:=nn (fun hu=>k63 p8 a2 hu)
   let p10:=nn (fun hu=>k516 p9 a5 hu a8)
   let p11:=fun hu=>k128 hu p6
   let p12:=fun hu=>k144 hu p9
   let p13:=fun hu=>k374 hu p8 p11 p12
   let p14:=nn (fun hu=>k69 p13 hu a7)
   k238 p10 p14
  have k544:c 1 ≠ 1 → c 42 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k253 hu a1
   let p1:=fun hu=>k308 hu a1
   let p2:=nn (fun hu=>k492 a1 a0 hu)
   let p3:=fun hu=>k205 hu p2
   let p4:=nn (fun hu=>k57 hu p1 p3)
   let p5:=fun hu=>k265 p4 hu
   let p6:=fun hu=>k193 hu p2
   let p7:=nn (fun hu=>k71 p5 hu p6)
   let p8:=fun hu=>k218 p7 hu
   let p9:=fun hu=>k258 hu p2
   let p10:=nn (fun hu=>k98 hu p8 p9)
   let p11:=fun hu=>k130 hu p10
   let p12:=fun hu=>k120 hu p2
   let p13:=nn (fun hu=>k2 p11 hu p12)
   let p14:=fun hu=>k244 p13 hu
   let p15:=fun hu=>k409 hu p0 p14
   let p16:=fun hu=>k410 hu p0 p14
   k3 p15 a0 p16
  have k545:c 44 = 0 → c 17 ≠ 0 → c 42 = 1 → c 13 ≠ 1 → c 31 ≠ 0 → c 4 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k136 hu a0
   let p1:=fun hu=>k115 hu a2
   let p2:=fun hu=>k504 hu p1
   let p3:=fun hu=>k516 hu p0 a3 p2
   let p4:=nn (fun hu=>k63 a4 hu p3)
   let p5:=fun hu=>k351 hu p4
   let p6:=nn (fun hu=>k53 p0 p5 hu)
   let p7:=fun hu=>k180 hu p6
   let p8:=nn (fun hu=>k37 a1 hu p7)
   let p9:=nn (fun hu=>k422 p8 a5 hu)
   let p10:=fun hu=>k133 hu p9
   let p11:=nn (fun hu=>k544 hu a2)
   let p12:=fun hu=>k247 p11 hu
   let p13:=fun hu=>k274 hu a0
   let p14:=fun hu=>k186 p8 hu
   let p15:=nn (fun hu=>k67 p13 p14 hu)
   let p16:=fun hu=>k264 hu p15
   k30 p10 p12 p16
  have k546:c 17 = 1 → c 14 ≠ 1 → c 29 = 0 → c 4 ≠ 2 → c 11 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k422 a0 a3 hu)
   let p1:=fun hu=>k133 hu p0
   let p2:=nn (fun hu=>k30 p1 a1 hu)
   let p3:=fun hu=>k355 hu p2
   let p4:=nn (fun hu=>k405 a2 a4 hu p3)
   let p5:=fun hu=>k186 a0 hu
   let p6:=fun hu=>k264 p2 hu
   let p7:=nn (fun hu=>k67 hu p5 p6)
   k360 p4 p7
  have k547:c 33 = 1 → c 39 ≠ 1 → c 46 = 1 → c 43 ≠ 1 → c 2 ≠ 2 → c 43 ≠ 2 → c 7 ≠ 0 → c 17 ≠ 0 → c 19 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k176 hu a0
   let p1:=nn (fun hu=>k44 hu p0 a8)
   let p2:=fun hu=>k194 p1 hu
   let p3:=fun hu=>k228 hu p1
   let p4:=fun hu=>k95 hu a2
   let p5:=nn (fun hu=>k406 hu p3 a6 a7 a4 a5 p4 a1)
   let p6:=fun hu=>k223 p5 hu
   let p7:=fun hu=>k226 hu a2
   let p8:=fun hu=>k405 hu p7 a6 a4
   let p9:=fun hu=>k396 hu p8 a4 a1
   let p10:=fun hu=>k70 hu a0
   let p11:=nn (fun hu=>k408 a5 p2 p0 a3 a6 a7 p8 p9 a4 a2 p4 p10 a1 hu)
   let p12:=fun hu=>k144 p11 hu
   k63 p2 p6 p12
  have k548:c 50 = 0 → c 31 ≠ 1 → c 35 ≠ 1 → c 43 ≠ 2 → c 32 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k283 hu a0
   let p1:=nn (fun hu=>k72 p0 a2 hu)
   let p2:=fun hu=>k310 hu a0
   let p3:=nn (fun hu=>k505 a4 a1 hu p2 a3)
   k233 p1 p3
  have k549:c 42 = 2 → c 1 ≠ 2 → False :=fun a0 a1=>
   let p0:=fun hu=>k236 hu a0
   let p1:=fun hu=>k433 p0 hu
   k486 a0 a1 p1
  have k550:c 46 = 0 → c 35 ≠ 1 → c 26 = 0 → c 31 = 1 → c 17 ≠ 1 → c 32 = 0 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k360 hu a5
   let p1:=fun hu=>k135 a6 hu
   let p2:=fun hu=>k64 hu a3
   let p3:=nn (fun hu=>k525 a2 a4 p1 a3 hu a0 p2)
   let p4:=fun hu=>k155 hu p3
   let p5:=fun hu=>k355 hu a6
   let p6:=nn (fun hu=>k4 p4 hu p5)
   let p7:=fun hu=>k340 p6 hu
   let p8:=nn (fun hu=>k17 p0 p7 hu)
   let p9:=fun hu=>k277 hu a0
   let p10:=fun hu=>k136 a2 hu
   let p11:=fun hu=>k325 hu a0
   let p12:=nn (fun hu=>k72 p11 a1 hu)
   let p13:=fun hu=>k233 p12 hu
   let p14:=nn (fun hu=>k92 p10 hu p13)
   let p15:=fun hu=>k269 hu p14
   let p16:=nn (fun hu=>k21 p9 p15 hu)
   k213 p8 p16
  have k551:c 31 = 1 → c 17 = 2 → c 46 ≠ 1 → c 32 = 0 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k351 hu a0
   let p1:=fun hu=>k180 a1 hu
   let p2:=nn (fun hu=>k53 hu p0 p1)
   let p3:=fun hu=>k310 p2 hu
   let p4:=fun hu=>k115 hu a4
   let p5:=fun hu=>k504 hu p4
   let p6:=nn (fun hu=>k102 p3 hu p5)
   let p7:=fun hu=>k284 hu p6
   let p8:=fun hu=>k40 hu a1
   let p9:=fun hu=>k550 hu p7 p2 a0 p8 a3 a5
   let p10:=nn (fun hu=>k94 p9 a2 hu)
   let p11:=fun hu=>k223 hu a0
   let p12:=fun hu=>k124 hu a1
   let p13:=nn (fun hu=>k8 hu p11 p12)
   let p14:=fun hu=>k108 p13 hu
   let p15:=fun hu=>k39 hu a1
   let p16:=fun hu=>k135 a5 hu
   let p17:=fun hu=>k402 hu p11 p15 p16
   let p18:=fun hu=>k364 hu
   let p19:=nn (fun hu=>k48 p17 p18 hu)
   let p20:=fun hu=>k272 hu p19
   let p21:=fun hu=>k355 hu a5
   let p22:=fun hu=>k162 hu a4
   let p23:=nn (fun hu=>k404 p10 p14 p20 hu p21 p22)
   let p24:=fun hu=>k228 p23 hu
   let p25:=fun hu=>k195 hu a0
   let p26:=nn (fun hu=>k44 p24 p25 hu)
   let p27:=fun hu=>k42 p23 hu
   let p28:=fun hu=>k365 hu
   let p29:=fun hu=>k174 hu p10
   let p30:=nn (fun hu=>k34 hu p28 p29)
   let p31:=fun hu=>k300 hu p30
   let p32:=nn (fun hu=>k12 p31 hu p20)
   let p33:=fun hu=>k165 p32 hu
   let p34:=fun hu=>k395 hu p20 p14 p33
   k520 p26 p27 p34 p14
  have k552:c 13 = 2 → c 46 = 2 → c 31 ≠ 1 → c 26 ≠ 2 → c 24 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k144 a0 hu
   let p1:=nn (fun hu=>k63 hu a2 p0)
   let p2:=fun hu=>k350 hu p1
   let p3:=nn (fun hu=>k53 p2 hu a3)
   let p4:=fun hu=>k345 a0 hu
   let p5:=nn (fun hu=>k532 a1 a5 p4 hu a4)
   let p6:=fun hu=>k286 p5 hu
   let p7:=fun hu=>k261 a0 hu
   let p8:=nn (fun hu=>k102 p6 hu p7)
   k311 p3 p8
  have k553:c 33 ≠ 0 → c 13 ≠ 2 → c 46 = 2 → c 31 ≠ 1 → c 39 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k390 hu a2 a3 a0 a4 a1)
   k391 p0 a3 a5 a0 a4 a1
  have k554:c 46 = 2 → c 26 ≠ 2 → c 31 ≠ 1 → c 46 ≠ 0 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k88 a4 hu
   let p1:=fun hu=>k115 hu a4
   let p2:=fun hu=>k552 hu a0 a2 a1 p1 p0
   let p3:=fun hu=>k162 hu a4
   let p4:=fun hu=>k355 hu a5
   let p5:=nn (fun hu=>k553 hu p2 a0 a2 p3 p4)
   let p6:=fun hu=>k214 hu p5
   let p7:=fun hu=>k455 hu p0 p6 p1
   let p8:=fun hu=>k488 hu p7 p6 a3
   let p9:=nn (fun hu=>k532 a0 p0 p8 hu p1)
   let p10:=fun hu=>k70 p5 hu
   let p11:=fun hu=>k435 hu p10 p6 p2
   let p12:=nn (fun hu=>k99 hu p11 p8)
   k322 p9 p12
  have k555:c 18 ≠ 0 → c 46 ≠ 0 → c 32 = 0 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k185 hu a2
   let p1:=fun hu=>k360 hu a2
   let p2:=fun hu=>k355 hu a4
   let p3:=fun hu=>k135 a4 hu
   let p4:=fun hu=>k162 hu a3
   let p5:=nn (fun hu=>k406 hu a0 p1 p0 p2 p3 a1 p4)
   let p6:=fun hu=>k123 p5 hu
   let p7:=nn (fun hu=>k37 p0 p6 hu)
   let p8:=fun hu=>k180 p7 hu
   let p9:=fun hu=>k223 p5 hu
   let p10:=fun hu=>k554 hu p8 p9 a1 a3 a4
   let p11:=nn (fun hu=>k94 a1 hu p10)
   let p12:=fun hu=>k337 hu p11
   let p13:=fun hu=>k226 hu p11
   let p14:=fun hu=>k405 hu p13 p1 p2
   let p15:=fun hu=>k396 hu p14 p2 p4
   let p16:=nn (fun hu=>k41 a0 hu p15)
   let p17:=fun hu=>k290 p16 hu
   let p18:=nn (fun hu=>k59 p14 p17 hu)
   let p19:=fun hu=>k141 p18 hu
   let p20:=nn (fun hu=>k75 hu p12 p19)
   let p21:=fun hu=>k197 p20 hu
   let p22:=fun hu=>k241 p16 hu
   let p23:=fun hu=>k229 p16 hu
   let p24:=fun hu=>k11 p5 hu
   let p25:=fun hu=>k326 hu p11
   let p26:=fun hu=>k548 hu p9 p25 p3 a2
   let p27:=fun hu=>k115 hu a3
   let p28:=fun hu=>k504 hu p27
   let p29:=nn (fun hu=>k102 p26 hu p28)
   let p30:=fun hu=>k311 hu p29
   let p31:=nn (fun hu=>k53 hu p30 p8)
   let p32:=fun hu=>k350 p31 hu
   let p33:=fun hu=>k189 hu p11
   let p34:=fun hu=>k394 hu p24 p32 a0 p14 p12 p33
   let p35:=nn (fun hu=>k44 hu p23 p34)
   let p36:=fun hu=>k127 p35 hu
   let p37:=fun hu=>k109 p5 hu
   let p38:=nn (fun hu=>k76 p36 p37 hu)
   let p39:=fun hu=>k348 p38 hu
   k84 p21 p22 p39
  have k556:c 32 = 0 → c 17 ≠ 0 → c 26 ≠ 2 → c 31 ≠ 1 → c 35 ≠ 1 → c 46 ≠ 0 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k135 a7 hu
   let p1:=fun hu=>k548 hu a3 a4 p0 a0
   let p2:=fun hu=>k115 hu a6
   let p3:=fun hu=>k504 hu p2
   let p4:=nn (fun hu=>k102 p1 hu p3)
   let p5:=fun hu=>k260 hu p4
   let p6:=fun hu=>k311 hu p4
   let p7:=nn (fun hu=>k53 hu p6 a2)
   let p8:=fun hu=>k350 p7 hu
   let p9:=nn (fun hu=>k63 p8 a3 hu)
   let p10:=fun hu=>k144 hu p9
   let p11:=nn (fun hu=>k26 hu p5 p10)
   let p12:=nn (fun hu=>k555 hu a5 a0 a6 a7)
   let p13:=fun hu=>k162 hu a6
   let p14:=nn (fun hu=>k403 p12 a1 p0 a5 hu p13 p10)
   k237 p11 p14
  have k557:c 18 = 0 → c 29 ≠ 1 → c 7 ≠ 1 → c 44 ≠ 1 → c 17 ≠ 0 → c 26 ≠ 2 → c 31 ≠ 1 → c 46 = 1 → c 46 ≠ 0 → c 42 = 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k326 hu a7
   let p1:=fun hu=>k278 hu a7
   let p2:=fun hu=>k226 hu a7
   let p3:=fun hu=>k289 a0 hu
   let p4:=nn (fun hu=>k59 p3 a1 hu)
   let p5:=fun hu=>k282 hu p4
   let p6:=nn (fun hu=>k24 hu p2 p5)
   let p7:=fun hu=>k316 hu p6
   let p8:=nn (fun hu=>k17 p7 a2 hu)
   let p9:=fun hu=>k213 p8 hu
   let p10:=nn (fun hu=>k21 hu p1 p9)
   let p11:=fun hu=>k268 p10 hu
   let p12:=nn (fun hu=>k92 p11 a3 hu)
   let p13:=fun hu=>k233 hu p12
   let p14:=nn (fun hu=>k72 hu p0 p13)
   let p15:=fun hu=>k283 p14 hu
   let p16:=fun hu=>k115 hu a9
   let p17:=fun hu=>k504 hu p16
   let p18:=nn (fun hu=>k102 p15 hu p17)
   let p19:=fun hu=>k260 hu p18
   let p20:=fun hu=>k311 hu p18
   let p21:=nn (fun hu=>k53 hu p20 a5)
   let p22:=fun hu=>k350 p21 hu
   let p23:=nn (fun hu=>k63 p22 a6 hu)
   let p24:=fun hu=>k144 hu p23
   let p25:=nn (fun hu=>k26 hu p19 p24)
   let p26:=fun hu=>k162 hu a9
   let p27:=nn (fun hu=>k403 a0 a4 a10 a8 hu p26 p24)
   k237 p25 p27
  have k558:c 26 = 0 → c 18 ≠ 0 → c 29 ≠ 1 → c 44 ≠ 1 → c 32 ≠ 0 → c 38 ≠ 1 → c 31 ≠ 1 → c 46 = 1 → c 39 ≠ 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k226 hu a7
   let p1:=fun hu=>k136 a0 hu
   let p2:=nn (fun hu=>k92 p1 a3 hu)
   let p3:=fun hu=>k278 hu a7
   let p4:=nn (fun hu=>k413 p2 hu p3 a4)
   let p5:=fun hu=>k19 hu p4
   let p6:=fun hu=>k405 hu p0 p5 a9
   let p7:=nn (fun hu=>k59 p6 a2 hu)
   let p8:=fun hu=>k291 hu p7
   let p9:=nn (fun hu=>k41 a1 hu p8)
   let p10:=fun hu=>k229 p9 hu
   let p11:=fun hu=>k350 a0 hu
   let p12:=nn (fun hu=>k63 p11 a6 hu)
   let p13:=fun hu=>k196 hu p12
   let p14:=nn (fun hu=>k44 hu p10 p13)
   let p15:=fun hu=>k127 p14 hu
   let p16:=fun hu=>k337 hu a7
   let p17:=fun hu=>k141 p7 hu
   let p18:=nn (fun hu=>k75 hu p16 p17)
   let p19:=fun hu=>k197 p18 hu
   let p20:=fun hu=>k387 hu a1 a2 p17
   let p21:=nn (fun hu=>k84 p19 p20 hu)
   let p22:=fun hu=>k348 hu p21
   k76 p15 a5 p22
  have k559:c 31 ≠ 0 → c 44 = 0 → c 48 ≠ 2 → c 26 ≠ 0 → c 18 ≠ 0 → c 4 ≠ 2 → c 17 ≠ 0 → c 7 ≠ 1 → c 31 ≠ 1 → c 46 = 1 → c 42 = 1 → c 2 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=nn (fun hu=>k63 a0 a8 hu)
   let p1:=fun hu=>k115 hu a10
   let p2:=fun hu=>k504 hu p1
   let p3:=nn (fun hu=>k516 p0 a3 hu p2)
   let p4:=fun hu=>k238 p3 hu
   let p5:=fun hu=>k344 p3 hu
   let p6:=nn (fun hu=>k99 hu p5 a2)
   let p7:=fun hu=>k86 hu a10
   let p8:=fun hu=>k168 hu a9
   let p9:=nn (fun hu=>k540 hu p6 p7 p1 p8)
   let p10:=fun hu=>k216 p9 hu
   let p11:=nn (fun hu=>k69 hu p4 p10)
   let p12:=fun hu=>k144 hu p0
   let p13:=nn (fun hu=>k374 p11 a0 hu p12)
   let p14:=fun hu=>k229 hu p13
   let p15:=fun hu=>k158 p11 hu
   let p16:=fun hu=>k162 hu a10
   let p17:=nn (fun hu=>k78 p15 p16 hu)
   let p18:=fun hu=>k147 hu p17
   k41 a4 p14 p18
  have k560:c 26 ≠ 0 → c 18 ≠ 0 → c 17 ≠ 0 → c 32 ≠ 0 → c 26 ≠ 2 → c 31 ≠ 1 → c 46 = 1 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k53 a0 hu a4)
   let p1:=fun hu=>k311 p0 hu
   let p2:=fun hu=>k115 hu a7
   let p3:=fun hu=>k504 hu p2
   let p4:=nn (fun hu=>k102 hu p1 p3)
   let p5:=fun hu=>k259 hu p4
   let p6:=fun hu=>k162 hu a7
   let p7:=fun hu=>k33 hu a8
   let p8:=fun hu=>k137 p0 hu
   let p9:=fun hu=>k283 hu p4
   let p10:=fun hu=>k326 hu a6
   let p11:=nn (fun hu=>k72 p9 p10 hu)
   let p12:=fun hu=>k233 p11 hu
   let p13:=nn (fun hu=>k92 hu p8 p12)
   let p14:=fun hu=>k268 hu p13
   let p15:=fun hu=>k278 hu a6
   let p16:=nn (fun hu=>k21 p14 p15 hu)
   let p17:=fun hu=>k213 hu p16
   let p18:=fun hu=>k337 hu a6
   let p19:=fun hu=>k226 hu a6
   let p20:=fun hu=>k189 hu a6
   let p21:=fun hu=>k286 hu p4
   let p22:=fun hu=>k331 hu a6
   let p23:=nn (fun hu=>k49 p21 p22 hu)
   let p24:=fun hu=>k324 p23 hu
   let p25:=fun hu=>k179 hu p0
   let p26:=nn (fun hu=>k37 a2 p25 hu)
   let p27:=fun hu=>k124 hu p26
   let p28:=fun hu=>k355 hu a8
   let p29:=fun hu=>k536 hu p28 p7 a3
   let p30:=nn (fun hu=>k559 hu p13 p24 a0 a1 p27 a2 p29 a5 a6 a7 p28)
   let p31:=fun hu=>k222 hu p30
   let p32:=fun hu=>k65 p30 hu
   let p33:=fun hu=>k537 hu p7 p17 p18 p19 p20 p31 p32 a3
   let p34:=nn (fun hu=>k78 hu p6 p33)
   let p35:=fun hu=>k158 hu p34
   let p36:=fun hu=>k194 hu p30
   let p37:=nn (fun hu=>k8 p31 hu p27)
   let p38:=fun hu=>k109 p37 hu
   let p39:=nn (fun hu=>k17 hu p29 p17)
   let p40:=fun hu=>k316 p39 hu
   let p41:=fun hu=>k380 hu p28 p29 p40
   let p42:=nn (fun hu=>k24 p40 p19 hu)
   let p43:=fun hu=>k282 p42 hu
   let p44:=nn (fun hu=>k59 hu p41 p43)
   let p45:=fun hu=>k139 p44 hu
   let p46:=nn (fun hu=>k75 p45 p18 hu)
   let p47:=fun hu=>k199 p46 hu
   let p48:=fun hu=>k381 hu p36 p38 p47
   let p49:=nn (fun hu=>k41 a1 p48 hu)
   let p50:=fun hu=>k230 p49 hu
   let p51:=nn (fun hu=>k44 p36 hu p50)
   let p52:=fun hu=>k176 p51 hu
   let p53:=nn (fun hu=>k69 p35 p52 hu)
   let p54:=fun hu=>k239 hu p53
   let p55:=nn (fun hu=>k26 p5 hu p54)
   let p56:=fun hu=>k216 hu p53
   let p57:=fun hu=>k86 hu a7
   let p58:=fun hu=>k475 hu p56 p57 p2
   let p59:=fun hu=>k168 hu a6
   let p60:=fun hu=>k539 hu p58 p56 p59
   let p61:=nn (fun hu=>k99 p60 hu p24)
   k344 p55 p61
  have k561:c 18 ≠ 0 → c 17 ≠ 0 → c 32 ≠ 0 → c 26 ≠ 2 → c 31 ≠ 1 → c 46 = 1 → c 46 ≠ 0 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k560 hu a0 a1 a2 a3 a4 a5 a7 a8)
   let p1:=fun hu=>k136 p0 hu
   let p2:=fun hu=>k264 a8 hu
   let p3:=nn (fun hu=>k67 a2 hu p2)
   let p4:=fun hu=>k275 p3 hu
   let p5:=nn (fun hu=>k92 p1 p4 hu)
   let p6:=fun hu=>k278 hu a5
   let p7:=nn (fun hu=>k413 p5 hu p6 a2)
   let p8:=fun hu=>k19 hu p7
   let p9:=fun hu=>k355 hu a8
   let p10:=fun hu=>k135 a8 hu
   let p11:=fun hu=>k162 hu a7
   let p12:=nn (fun hu=>k406 hu a0 p8 a1 p9 p10 a6 p11)
   let p13:=fun hu=>k310 p0 hu
   let p14:=fun hu=>k115 hu a7
   let p15:=fun hu=>k504 hu p14
   let p16:=nn (fun hu=>k102 p13 hu p15)
   let p17:=fun hu=>k260 hu p16
   let p18:=fun hu=>k350 p0 hu
   let p19:=nn (fun hu=>k63 p18 a4 hu)
   let p20:=fun hu=>k144 hu p19
   let p21:=nn (fun hu=>k26 hu p17 p20)
   let p22:=fun hu=>k237 p21 hu
   let p23:=fun hu=>k391 hu a4 p9 p22 p11 p20
   let p24:=nn (fun hu=>k558 p0 a0 p23 p4 a2 hu a4 a5 p11 p9)
   k109 p12 p24
  have k562:c 17 ≠ 0 → c 32 ≠ 0 → c 26 ≠ 2 → c 31 ≠ 1 → c 46 = 1 → c 46 ≠ 0 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k326 hu a4
   let p1:=fun hu=>k278 hu a4
   let p2:=nn (fun hu=>k561 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p3:=fun hu=>k355 hu a7
   let p4:=fun hu=>k33 hu a7
   let p5:=fun hu=>k536 hu p3 p4 a1
   let p6:=fun hu=>k264 a7 hu
   let p7:=nn (fun hu=>k67 a1 hu p6)
   let p8:=fun hu=>k275 p7 hu
   let p9:=fun hu=>k135 a7 hu
   let p10:=nn (fun hu=>k557 p2 hu p5 p8 a0 a2 a3 a4 a5 a6 p9)
   let p11:=nn (fun hu=>k380 p10 p3 p5 hu)
   let p12:=fun hu=>k316 hu p11
   let p13:=nn (fun hu=>k17 p12 p5 hu)
   let p14:=fun hu=>k213 p13 hu
   let p15:=nn (fun hu=>k21 hu p1 p14)
   let p16:=fun hu=>k268 p15 hu
   let p17:=nn (fun hu=>k92 p16 p8 hu)
   let p18:=fun hu=>k233 hu p17
   let p19:=nn (fun hu=>k72 hu p0 p18)
   let p20:=fun hu=>k283 p19 hu
   let p21:=fun hu=>k115 hu a6
   let p22:=fun hu=>k504 hu p21
   let p23:=nn (fun hu=>k102 p20 hu p22)
   let p24:=fun hu=>k260 hu p23
   let p25:=fun hu=>k311 hu p23
   let p26:=nn (fun hu=>k53 hu p25 a2)
   let p27:=fun hu=>k350 p26 hu
   let p28:=nn (fun hu=>k63 p27 a3 hu)
   let p29:=fun hu=>k144 hu p28
   let p30:=nn (fun hu=>k26 hu p24 p29)
   let p31:=fun hu=>k162 hu a6
   let p32:=nn (fun hu=>k391 p10 a3 p3 hu p31 p29)
   k237 p30 p32
  have k563:c 31 ≠ 0 → c 18 ≠ 0 → c 26 ≠ 0 → c 31 ≠ 1 → c 46 = 1 → c 42 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k63 a0 a3 hu)
   let p1:=fun hu=>k115 hu a5
   let p2:=fun hu=>k504 hu p1
   let p3:=nn (fun hu=>k516 p0 a2 hu p2)
   let p4:=fun hu=>k238 p3 hu
   let p5:=fun hu=>k344 p3 hu
   let p6:=fun hu=>k260 p3 hu
   let p7:=nn (fun hu=>k102 hu p6 p2)
   let p8:=fun hu=>k286 hu p7
   let p9:=fun hu=>k331 hu a4
   let p10:=nn (fun hu=>k49 p8 p9 hu)
   let p11:=fun hu=>k324 p10 hu
   let p12:=nn (fun hu=>k99 hu p5 p11)
   let p13:=fun hu=>k86 hu a5
   let p14:=fun hu=>k168 hu a4
   let p15:=nn (fun hu=>k540 hu p12 p13 p1 p14)
   let p16:=fun hu=>k216 p15 hu
   let p17:=nn (fun hu=>k69 hu p4 p16)
   let p18:=fun hu=>k144 hu p0
   let p19:=nn (fun hu=>k374 p17 a0 hu p18)
   let p20:=fun hu=>k229 hu p19
   let p21:=fun hu=>k158 p17 hu
   let p22:=fun hu=>k162 hu a5
   let p23:=nn (fun hu=>k78 p21 p22 hu)
   let p24:=fun hu=>k147 hu p23
   k41 a1 p20 p24
  have k564:c 13 = 1 → c 31 ≠ 2 → c 4 ≠ 0 → c 44 ≠ 1 → c 32 ≠ 0 → c 46 = 1 → c 42 = 1 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k238 a0 hu
   let p1:=fun hu=>k344 a0 hu
   let p2:=fun hu=>k260 a0 hu
   let p3:=fun hu=>k115 hu a6
   let p4:=fun hu=>k504 hu p3
   let p5:=nn (fun hu=>k102 hu p2 p4)
   let p6:=fun hu=>k286 hu p5
   let p7:=fun hu=>k331 hu a5
   let p8:=nn (fun hu=>k49 p6 p7 hu)
   let p9:=fun hu=>k324 p8 hu
   let p10:=nn (fun hu=>k99 hu p1 p9)
   let p11:=fun hu=>k86 hu a6
   let p12:=fun hu=>k168 hu a5
   let p13:=nn (fun hu=>k540 hu p10 p11 p3 p12)
   let p14:=fun hu=>k216 p13 hu
   let p15:=nn (fun hu=>k69 hu p0 p14)
   let p16:=fun hu=>k162 hu a6
   let p17:=fun hu=>k283 hu p5
   let p18:=fun hu=>k326 hu a5
   let p19:=nn (fun hu=>k72 p17 p18 hu)
   let p20:=fun hu=>k233 p19 hu
   let p21:=nn (fun hu=>k92 hu a3 p20)
   let p22:=fun hu=>k268 hu p21
   let p23:=fun hu=>k278 hu a5
   let p24:=nn (fun hu=>k21 p22 p23 hu)
   let p25:=fun hu=>k213 hu p24
   let p26:=fun hu=>k337 hu a5
   let p27:=fun hu=>k226 hu a5
   let p28:=fun hu=>k189 hu a5
   let p29:=fun hu=>k537 hu a7 p25 p26 p27 p28 a2 a1 a4
   let p30:=nn (fun hu=>k78 hu p16 p29)
   k158 p15 p30
  have k565:c 44 ≠ 0 → c 17 = 0 → c 44 ≠ 1 → c 35 ≠ 1 → c 50 ≠ 2 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k92 a0 a2 hu)
   let p1:=fun hu=>k233 hu p0
   let p2:=nn (fun hu=>k72 hu a3 p1)
   let p3:=fun hu=>k283 p2 hu
   let p4:=nn (fun hu=>k533 a1 a5 a0 hu)
   let p5:=fun hu=>k311 p4 hu
   k102 p3 p5 a4
  have k566:c 18 ≠ 0 → c 41 ≠ 2 → c 7 ≠ 2 → c 26 ≠ 0 → c 4 ≠ 0 → c 44 ≠ 1 → c 32 ≠ 0 → c 31 ≠ 1 → c 46 = 1 → c 42 = 1 → c 14 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=nn (fun hu=>k563 hu a0 a3 a7 a8 a9)
   let p1:=fun hu=>k194 hu p0
   let p2:=fun hu=>k162 hu a9
   let p3:=fun hu=>k337 hu a8
   let p4:=fun hu=>k226 hu a8
   let p5:=fun hu=>k189 hu a8
   let p6:=fun hu=>k65 p0 hu
   let p7:=fun hu=>k537 hu a10 a2 p3 p4 p5 a4 p6 a6
   let p8:=nn (fun hu=>k78 hu p2 p7)
   let p9:=fun hu=>k158 hu p8
   let p10:=fun hu=>k142 hu p0
   let p11:=fun hu=>k564 hu p6 a4 a5 a6 a8 a9 a10
   let p12:=nn (fun hu=>k26 p10 p11 hu)
   let p13:=fun hu=>k239 p12 hu
   let p14:=nn (fun hu=>k69 p9 hu p13)
   let p15:=fun hu=>k176 hu p14
   let p16:=fun hu=>k331 hu a8
   let p17:=fun hu=>k168 hu a8
   let p18:=fun hu=>k115 hu a9
   let p19:=fun hu=>k538 hu a7 a1 p16 p5 p17 p18 p8
   let p20:=fun hu=>k504 hu p18
   let p21:=nn (fun hu=>k543 hu p19 a7 a1 a0 a3 p2 p13 p20 p5)
   let p22:=fun hu=>k129 hu p21
   k44 p1 p15 p22
  have k567:c 17 = 0 → c 32 ≠ 0 → c 31 ≠ 1 → c 46 = 1 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k355 hu a5
   let p1:=fun hu=>k33 hu a5
   let p2:=fun hu=>k536 hu p0 p1 a1
   let p3:=fun hu=>k178 a0 hu
   let p4:=fun hu=>k32 hu a5
   let p5:=fun hu=>k135 a5 hu
   let p6:=fun hu=>k506 hu a1 a2 p3 p4 p5
   let p7:=fun hu=>k326 hu a3
   let p8:=fun hu=>k115 hu a4
   let p9:=fun hu=>k504 hu p8
   let p10:=fun hu=>k264 a5 hu
   let p11:=nn (fun hu=>k565 hu a0 p6 p7 p9 p10)
   let p12:=fun hu=>k268 hu p11
   let p13:=fun hu=>k278 hu a3
   let p14:=nn (fun hu=>k21 p12 p13 hu)
   let p15:=fun hu=>k213 hu p14
   let p16:=nn (fun hu=>k17 hu p2 p15)
   let p17:=fun hu=>k316 p16 hu
   let p18:=fun hu=>k380 hu p0 p2 p17
   let p19:=fun hu=>k226 hu a3
   let p20:=nn (fun hu=>k24 p17 p19 hu)
   let p21:=fun hu=>k282 p20 hu
   let p22:=nn (fun hu=>k59 hu p18 p21)
   let p23:=fun hu=>k139 p22 hu
   let p24:=fun hu=>k337 hu a3
   let p25:=nn (fun hu=>k75 p23 p24 hu)
   let p26:=fun hu=>k289 hu p22
   let p27:=fun hu=>k122 hu a0
   let p28:=nn (fun hu=>k566 p26 hu p15 p3 p27 p6 a1 a2 a3 a4 p1)
   k199 p25 p28
  have k568:c 32 ≠ 0 → c 31 ≠ 1 → c 46 = 1 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k567 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k264 a4 hu
   let p2:=nn (fun hu=>k67 a0 hu p1)
   let p3:=fun hu=>k186 hu p2
   let p4:=nn (fun hu=>k37 p0 p3 hu)
   let p5:=fun hu=>k95 hu a2
   let p6:=nn (fun hu=>k562 p0 a0 hu a1 a2 p5 a3 a4)
   k180 p4 p6
  have k569:c 31 ≠ 1 → c 46 = 1 → c 42 = 1 → c 14 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k568 hu a0 a1 a2 a3)
   let p1:=fun hu=>k185 hu p0
   let p2:=fun hu=>k326 hu a1
   let p3:=fun hu=>k95 hu a1
   let p4:=nn (fun hu=>k556 p0 p1 hu a0 p2 p3 a2 a3)
   let p5:=fun hu=>k138 p4 hu
   let p6:=fun hu=>k55 hu p4
   let p7:=fun hu=>k135 a3 hu
   k505 p0 a0 p5 p6 p7
  have k570:c 18 = 0 → c 41 ≠ 2 → c 38 ≠ 0 → c 19 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k228 a0 hu
   let p1:=fun hu=>k42 a0 hu
   let p2:=fun hu=>k520 hu p1 a1 a2
   k44 p0 a3 p2
  have k571:c 42 = 1 → c 14 = 2 → c 17 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k569 hu a3 a0 a1)
   let p1:=fun hu=>k143 hu p0
   let p2:=fun hu=>k64 hu p0
   let p3:=fun hu=>k223 hu p0
   let p4:=fun hu=>k135 a1 hu
   let p5:=fun hu=>k402 hu p3 a2 p4
   let p6:=fun hu=>k364 hu
   let p7:=nn (fun hu=>k48 p5 p6 hu)
   let p8:=fun hu=>k126 hu p7
   let p9:=fun hu=>k545 hu a2 a0 p1 p2 p8
   let p10:=fun hu=>k272 hu p7
   let p11:=nn (fun hu=>k8 hu p3 p8)
   let p12:=fun hu=>k108 p11 hu
   let p13:=fun hu=>k189 hu a3
   let p14:=fun hu=>k395 hu p10 p12 p13
   let p15:=fun hu=>k195 hu p0
   let p16:=fun hu=>k570 hu p14 p12 p15
   let p17:=fun hu=>k95 hu a3
   let p18:=fun hu=>k555 p16 p17 hu a0 a1
   let p19:=fun hu=>k264 a1 hu
   let p20:=nn (fun hu=>k67 p18 hu p19)
   let p21:=fun hu=>k275 p20 hu
   let p22:=fun hu=>k355 hu a1
   let p23:=fun hu=>k162 hu a0
   let p24:=nn (fun hu=>k406 p3 p16 hu a2 p22 p4 p17 p23)
   let p25:=fun hu=>k19 p24 hu
   let p26:=fun hu=>k278 hu a3
   let p27:=fun hu=>k413 hu p25 p26 p18
   k92 p9 p21 p27
  have k572:c 23 = 0 → False :=fun a0=>
   let p0:=fun hu=>k366 hu
   let p1:=fun hu=>k363 hu a0
   let p2:=fun hu=>k372 hu
   let p3:=nn (fun hu=>k16 p1 hu p2)
   let p4:=fun hu=>k184 p3 hu
   let p5:=fun hu=>k148 a0 hu
   let p6:=fun hu=>k368 hu
   let p7:=nn (fun hu=>k52 p5 p6 hu)
   let p8:=fun hu=>k273 p7 hu
   k104 p0 p4 p8
  have k573:c 23 ≠ 1 → False :=fun a0=>
   let p0:=fun hu=>k572 hu
   let p1:=fun hu=>k373 hu
   k50 p0 a0 p1
  have k574:c 24 = 1 → False :=fun a0=>
   let p0:=fun hu=>k329 hu a0
   k573 p0
  have k575:c 50 = 2 → False :=fun a0=>
   let p0:=nn (fun hu=>k504 a0 hu)
   k574 p0
  have k576:c 46 = 1 → c 41 ≠ 2 → c 18 ≠ 0 → c 4 = 0 → c 48 ≠ 2 → c 46 ≠ 0 → c 31 = 1 → c 32 ≠ 0 → c 16 ≠ 2 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k9 a3 hu
   let p1:=fun hu=>k351 hu a6
   let p2:=fun hu=>k122 a3 hu
   let p3:=fun hu=>k264 a9 hu
   let p4:=nn (fun hu=>k67 a7 hu p3)
   let p5:=fun hu=>k186 hu p4
   let p6:=nn (fun hu=>k37 p2 p5 hu)
   let p7:=fun hu=>k180 p6 hu
   let p8:=nn (fun hu=>k53 hu p1 p7)
   let p9:=fun hu=>k136 p8 hu
   let p10:=fun hu=>k275 p4 hu
   let p11:=nn (fun hu=>k92 p9 p10 hu)
   let p12:=fun hu=>k278 hu a0
   let p13:=nn (fun hu=>k413 p11 hu p12 a7)
   let p14:=fun hu=>k19 hu p13
   let p15:=fun hu=>k355 hu a9
   let p16:=fun hu=>k135 a9 hu
   let p17:=nn (fun hu=>k406 p0 a2 p14 p2 p15 p16 a5 hu)
   let p18:=fun hu=>k146 hu p17
   let p19:=fun hu=>k226 hu a0
   let p20:=fun hu=>k32 hu a9
   let p21:=fun hu=>k108 a3 hu
   let p22:=nn (fun hu=>k521 p15 a1 hu p19 p14 a4 p20 p21 p16 a6 a8)
   let p23:=fun hu=>k291 hu p22
   k41 a2 p18 p23
  have k577:c 41 ≠ 2 → c 18 ≠ 0 → c 4 = 0 → c 48 ≠ 2 → c 46 ≠ 0 → c 31 = 1 → c 32 ≠ 0 → c 16 ≠ 2 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k195 hu a5
   let p1:=fun hu=>k576 hu a0 a1 a2 a3 a4 a5 a6 a7 a8
   let p2:=nn (fun hu=>k94 a4 p1 hu)
   let p3:=fun hu=>k108 a2 hu
   let p4:=fun hu=>k125 a2 hu
   let p5:=fun hu=>k364 hu
   let p6:=nn (fun hu=>k48 p4 p5 hu)
   let p7:=fun hu=>k272 hu p6
   let p8:=fun hu=>k355 hu a8
   let p9:=nn (fun hu=>k404 p2 p3 p7 a1 p8 hu)
   let p10:=fun hu=>k146 hu p9
   let p11:=fun hu=>k520 hu p10 a0 p3
   let p12:=nn (fun hu=>k44 hu p0 p11)
   let p13:=fun hu=>k248 hu a8
   let p14:=fun hu=>k549 hu p13
   let p15:=fun hu=>k156 hu p9
   let p16:=nn (fun hu=>k4 hu p15 p8)
   let p17:=fun hu=>k313 p16 hu
   let p18:=fun hu=>k143 hu a5
   k519 p12 p14 p10 p17 p8 a3 p18
  have k578:c 18 ≠ 0 → c 4 = 0 → c 48 ≠ 2 → c 46 ≠ 0 → c 31 = 1 → c 32 ≠ 0 → c 16 ≠ 2 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k577 hu a0 a1 a2 a3 a4 a5 a6 a7)
   let p1:=fun hu=>k125 a1 hu
   let p2:=fun hu=>k364 hu
   let p3:=nn (fun hu=>k48 p1 p2 hu)
   let p4:=fun hu=>k272 hu p3
   let p5:=fun hu=>k108 a1 hu
   let p6:=nn (fun hu=>k395 p0 p4 p5 hu)
   let p7:=fun hu=>k189 p6 hu
   let p8:=fun hu=>k355 hu a7
   let p9:=fun hu=>k242 hu p0
   let p10:=nn (fun hu=>k41 a0 hu p9)
   let p11:=fun hu=>k146 p10 hu
   let p12:=fun hu=>k404 hu p5 p4 a0 p8 p11
   k94 a3 p7 p12
  have k579:c 4 = 0 → c 48 ≠ 2 → c 46 ≠ 0 → c 31 = 1 → c 32 ≠ 0 → c 16 ≠ 2 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k578 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k108 a0 hu
   let p2:=fun hu=>k195 hu a3
   let p3:=nn (fun hu=>k570 p0 hu p1 p2)
   let p4:=fun hu=>k125 a0 hu
   let p5:=fun hu=>k364 hu
   let p6:=nn (fun hu=>k48 p4 p5 hu)
   let p7:=fun hu=>k272 hu p6
   let p8:=nn (fun hu=>k395 p3 p7 p1 hu)
   let p9:=fun hu=>k165 hu p8
   let p10:=nn (fun hu=>k12 hu p9 p7)
   let p11:=fun hu=>k300 p10 hu
   let p12:=fun hu=>k365 hu
   let p13:=fun hu=>k189 p8 hu
   let p14:=nn (fun hu=>k94 a2 p13 hu)
   let p15:=fun hu=>k174 hu p14
   k34 p11 p12 p15
  have k580:c 46 = 2 → c 35 ≠ 0 → c 13 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 hu a0
   let p1:=nn (fun hu=>k72 a1 hu p0)
   let p2:=fun hu=>k284 p1 hu
   let p3:=fun hu=>k575 hu
   let p4:=nn (fun hu=>k102 hu p2 p3)
   let p5:=fun hu=>k259 hu p4
   let p6:=nn (fun hu=>k26 p5 a2 hu)
   let p7:=fun hu=>k286 hu p4
   let p8:=fun hu=>k574 hu
   let p9:=nn (fun hu=>k532 a0 a3 hu p7 p8)
   k345 p6 p9
  have k581:c 4 = 2 → c 46 ≠ 0 → c 31 = 1 → c 32 ≠ 0 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k126 a0 hu
   let p2:=nn (fun hu=>k48 hu p0 p1)
   let p3:=fun hu=>k271 hu p2
   let p4:=fun hu=>k110 a0 hu
   let p5:=fun hu=>k355 hu a4
   let p6:=fun hu=>k11 hu a0
   let p7:=fun hu=>k135 a4 hu
   let p8:=nn (fun hu=>k402 p2 p6 hu p7)
   let p9:=fun hu=>k264 a4 hu
   let p10:=fun hu=>k351 hu a2
   let p11:=nn (fun hu=>k533 p8 p9 hu p10)
   let p12:=fun hu=>k231 hu p11
   let p13:=fun hu=>k143 hu a2
   let p14:=fun hu=>k248 hu a4
   let p15:=fun hu=>k549 hu p14
   let p16:=fun hu=>k580 hu p12 p13 p15
   let p17:=nn (fun hu=>k94 a1 hu p16)
   let p18:=fun hu=>k268 hu p11
   let p19:=fun hu=>k535 hu p3 p4 a2 p5 p17 p18
   let p20:=fun hu=>k33 hu a4
   let p21:=fun hu=>k536 hu p5 p20 a3
   let p22:=nn (fun hu=>k17 p19 p21 hu)
   let p23:=fun hu=>k278 hu p17
   let p24:=nn (fun hu=>k21 p18 p23 hu)
   k213 p22 p24
  have k582:c 20 ≠ 0 → c 46 ≠ 0 → c 31 = 1 → c 32 ≠ 0 → c 14 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k223 hu a2
   let p1:=fun hu=>k581 hu a1 a2 a3 a4
   let p2:=nn (fun hu=>k8 hu p0 p1)
   let p3:=fun hu=>k248 hu a4
   let p4:=fun hu=>k549 hu p3
   let p5:=fun hu=>k574 hu
   let p6:=fun hu=>k455 hu p4 a0 p5
   let p7:=fun hu=>k488 hu p6 a0 a1
   k579 p2 p7 a1 a2 a3 p6 a4
  have k583:c 46 ≠ 0 → c 31 = 1 → c 32 ≠ 0 → c 14 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k365 hu
   let p1:=nn (fun hu=>k582 hu a0 a1 a2 a3)
   let p2:=fun hu=>k170 p1 hu
   let p3:=fun hu=>k248 hu a3
   let p4:=fun hu=>k549 hu p3
   let p5:=nn (fun hu=>k85 p2 hu p4)
   let p6:=fun hu=>k223 hu a1
   let p7:=fun hu=>k581 hu a0 a1 a2 a3
   let p8:=nn (fun hu=>k8 hu p6 p7)
   let p9:=fun hu=>k122 p8 hu
   let p10:=fun hu=>k571 p5 a3 p9 hu
   let p11:=nn (fun hu=>k94 a0 p10 hu)
   let p12:=fun hu=>k174 hu p11
   let p13:=nn (fun hu=>k34 hu p0 p12)
   let p14:=fun hu=>k300 hu p13
   let p15:=fun hu=>k125 p8 hu
   let p16:=fun hu=>k364 hu
   let p17:=nn (fun hu=>k48 p15 p16 hu)
   let p18:=fun hu=>k272 hu p17
   let p19:=nn (fun hu=>k12 p14 hu p18)
   let p20:=fun hu=>k108 p8 hu
   let p21:=fun hu=>k355 hu a3
   let p22:=fun hu=>k162 hu p5
   let p23:=nn (fun hu=>k404 p11 p20 p18 hu p21 p22)
   let p24:=fun hu=>k195 hu a1
   let p25:=nn (fun hu=>k570 p23 hu p20 p24)
   let p26:=nn (fun hu=>k395 p25 p18 p20 hu)
   k165 p19 p26
  have k584:c 26 = 0 → c 35 ≠ 0 → c 44 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k310 a0 hu
   let p1:=fun hu=>k575 hu
   let p2:=nn (fun hu=>k102 p0 hu p1)
   let p3:=fun hu=>k284 hu p2
   let p4:=fun hu=>k136 a0 hu
   let p5:=nn (fun hu=>k92 p4 a2 hu)
   let p6:=fun hu=>k233 hu p5
   k72 a1 p3 p6
  have k585:c 31 = 1 → c 32 ≠ 0 → c 14 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k264 a2 hu
   let p1:=nn (fun hu=>k67 a1 hu p0)
   let p2:=fun hu=>k186 hu p1
   let p3:=nn (fun hu=>k583 hu a0 a1 a2)
   let p4:=fun hu=>k325 hu p3
   let p5:=fun hu=>k275 p1 hu
   let p6:=fun hu=>k584 hu p4 p5
   let p7:=fun hu=>k351 hu a0
   let p8:=nn (fun hu=>k53 p6 p7 hu)
   let p9:=fun hu=>k180 hu p8
   let p10:=nn (fun hu=>k37 hu p2 p9)
   let p11:=fun hu=>k122 hu p10
   let p12:=fun hu=>k173 hu p3
   let p13:=fun hu=>k365 hu
   let p14:=nn (fun hu=>k34 p12 p13 hu)
   let p15:=fun hu=>k301 hu p14
   let p16:=fun hu=>k511 hu p11 p15
   let p17:=fun hu=>k223 hu a0
   let p18:=nn (fun hu=>k8 p11 p17 hu)
   let p19:=fun hu=>k110 p18 hu
   let p20:=nn (fun hu=>k76 hu p16 p19)
   let p21:=fun hu=>k64 hu a0
   let p22:=fun hu=>k32 hu a2
   let p23:=fun hu=>k135 a2 hu
   let p24:=fun hu=>k575 hu
   let p25:=nn (fun hu=>k518 p6 p2 p22 p23 hu p3 p24)
   let p26:=fun hu=>k145 hu p25
   let p27:=fun hu=>k415 hu p19 p17 p21 p26
   let p28:=fun hu=>k513 hu p16 p3
   let p29:=nn (fun hu=>k84 hu p27 p28)
   k346 p20 p29
  have k586:c 26 = 2 → c 20 ≠ 1 → c 42 ≠ 0 → c 33 ≠ 0 → c 18 ≠ 0 → c 46 = 0 → c 31 ≠ 1 → c 17 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k352 a0 hu
   let p1:=nn (fun hu=>k63 hu a6 p0)
   let p2:=fun hu=>k194 hu p1
   let p3:=fun hu=>k180 hu a0
   let p4:=nn (fun hu=>k37 hu a7 p3)
   let p5:=fun hu=>k122 hu p4
   let p6:=fun hu=>k173 hu a5
   let p7:=fun hu=>k365 hu
   let p8:=nn (fun hu=>k34 p6 p7 hu)
   let p9:=fun hu=>k301 hu p8
   let p10:=fun hu=>k511 hu p5 p9
   let p11:=fun hu=>k513 hu p10 a5
   let p12:=fun hu=>k381 hu p2 p10 p11
   let p13:=nn (fun hu=>k41 a4 p12 hu)
   let p14:=fun hu=>k230 p13 hu
   let p15:=nn (fun hu=>k44 p2 hu p14)
   let p16:=fun hu=>k176 p15 hu
   let p17:=nn (fun hu=>k69 a3 p16 hu)
   let p18:=fun hu=>k216 hu p17
   let p19:=fun hu=>k574 hu
   let p20:=fun hu=>k475 hu p18 a2 p19
   let p21:=nn (fun hu=>k392 a5 p20 hu)
   let p22:=nn (fun hu=>k46 hu a1 p18)
   let p23:=fun hu=>k333 p22 hu
   let p24:=fun hu=>k142 hu p1
   let p25:=fun hu=>k239 hu p17
   let p26:=nn (fun hu=>k26 p24 hu p25)
   let p27:=fun hu=>k344 p26 hu
   let p28:=nn (fun hu=>k99 p23 p27 hu)
   k107 p21 p28
  have k587:c 33 = 2 → c 13 ≠ 0 → c 20 ≠ 1 → c 42 ≠ 0 → c 46 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k216 hu a0
   let p1:=nn (fun hu=>k46 hu a2 p0)
   let p2:=fun hu=>k208 hu p1
   let p3:=nn (fun hu=>k392 a4 p2 hu)
   let p4:=fun hu=>k333 p1 hu
   let p5:=fun hu=>k239 hu a0
   let p6:=nn (fun hu=>k26 a1 hu p5)
   let p7:=fun hu=>k344 p6 hu
   let p8:=nn (fun hu=>k99 p4 p7 hu)
   k107 p3 p8
  have k588:c 46 = 0 → c 32 ≠ 0 → c 14 = 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k325 hu a0
   let p1:=fun hu=>k264 a2 hu
   let p2:=nn (fun hu=>k67 a1 hu p1)
   let p3:=fun hu=>k275 p2 hu
   let p4:=fun hu=>k584 hu p0 p3
   let p5:=fun hu=>k186 hu p2
   let p6:=fun hu=>k32 hu a2
   let p7:=fun hu=>k135 a2 hu
   let p8:=fun hu=>k575 hu
   let p9:=nn (fun hu=>k518 p4 p5 p6 p7 hu a0 p8)
   let p10:=fun hu=>k145 hu p9
   let p11:=fun hu=>k585 hu a1 a2
   let p12:=fun hu=>k158 hu p9
   let p13:=fun hu=>k161 p9 hu
   let p14:=fun hu=>k248 hu a2
   let p15:=fun hu=>k549 hu p14
   let p16:=nn (fun hu=>k85 p13 hu p15)
   let p17:=fun hu=>k171 hu p16
   let p18:=fun hu=>k586 hu p17 p13 p12 p10 a0 p11 p5
   let p19:=nn (fun hu=>k53 p4 hu p18)
   let p20:=fun hu=>k311 p19 hu
   let p21:=nn (fun hu=>k102 hu p20 p8)
   let p22:=fun hu=>k259 hu p21
   let p23:=fun hu=>k587 hu p22 p17 p13 a0
   let p24:=nn (fun hu=>k69 p12 hu p23)
   let p25:=fun hu=>k238 hu p24
   let p26:=fun hu=>k516 hu p4 p25 p8
   let p27:=nn (fun hu=>k63 hu p11 p26)
   let p28:=fun hu=>k194 hu p27
   let p29:=fun hu=>k222 hu p27
   let p30:=fun hu=>k173 hu a0
   let p31:=fun hu=>k365 hu
   let p32:=nn (fun hu=>k34 p30 p31 hu)
   let p33:=fun hu=>k301 hu p32
   let p34:=fun hu=>k511 hu p29 p33
   let p35:=fun hu=>k513 hu p34 a0
   let p36:=fun hu=>k381 hu p28 p34 p35
   let p37:=fun hu=>k176 hu p24
   let p38:=nn (fun hu=>k44 p28 p37 hu)
   let p39:=fun hu=>k230 hu p38
   k41 p10 p36 p39
  have k589:c 11 ≠ 2 → c 18 ≠ 2 → c 32 ≠ 0 → c 44 ≠ 2 → c 8 ≠ 1 → c 11 ≠ 1 → c 35 ≠ 0 → c 39 = 0 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k155 hu a7
   let p1:=fun hu=>k79 a7 hu
   let p2:=fun hu=>k417 hu a1 a0 p0 p1
   let p3:=fun hu=>k530 hu a6 a0 p2 a8 a2
   let p4:=nn (fun hu=>k92 hu p3 a3)
   let p5:=fun hu=>k268 hu p4
   let p6:=nn (fun hu=>k24 hu a5 a0)
   let p7:=fun hu=>k316 hu p6
   let p8:=nn (fun hu=>k17 p7 p2 hu)
   let p9:=fun hu=>k213 p8 hu
   k21 p5 a4 p9
  have k590:c 46 = 1 → c 44 ≠ 2 → c 19 = 2 → c 18 ≠ 2 → c 32 ≠ 0 → c 50 = 0 → c 39 = 0 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k145 hu a6
   let p1:=nn (fun hu=>k41 p0 hu a3)
   let p2:=fun hu=>k45 hu a2
   let p3:=fun hu=>k290 p1 hu
   let p4:=fun hu=>k278 hu a0
   let p5:=fun hu=>k226 hu a0
   let p6:=fun hu=>k283 hu a5
   let p7:=nn (fun hu=>k589 hu a3 a4 a1 p4 p5 p6 a6 a7)
   let p8:=fun hu=>k282 p7 hu
   let p9:=nn (fun hu=>k59 hu p3 p8)
   let p10:=fun hu=>k139 p9 hu
   let p11:=fun hu=>k337 hu a0
   let p12:=nn (fun hu=>k75 p10 p11 hu)
   let p13:=fun hu=>k199 p12 hu
   let p14:=nn (fun hu=>k381 p1 p2 hu p13)
   let p15:=fun hu=>k241 p1 hu
   let p16:=nn (fun hu=>k84 hu p15 p13)
   let p17:=fun hu=>k129 a2 hu
   let p18:=fun hu=>k189 hu a0
   let p19:=nn (fun hu=>k411 p16 p17 hu p18)
   let p20:=fun hu=>k14 p19 hu
   let p21:=nn (fun hu=>k511 p14 hu p20)
   let p22:=fun hu=>k122 p21 hu
   let p23:=fun hu=>k310 hu a5
   let p24:=fun hu=>k10 p21 hu
   let p25:=fun hu=>k79 a6 hu
   let p26:=fun hu=>k177 a2 hu
   let p27:=fun hu=>k103 a5 hu
   let p28:=nn (fun hu=>k543 p17 p24 hu p13 p0 p23 p25 p26 p27 p18)
   let p29:=fun hu=>k351 hu p28
   let p30:=nn (fun hu=>k53 p23 p29 hu)
   let p31:=fun hu=>k180 hu p30
   let p32:=nn (fun hu=>k37 p22 hu p31)
   let p33:=nn (fun hu=>k422 p32 p24 hu)
   let p34:=fun hu=>k111 hu p33
   let p35:=fun hu=>k574 hu
   let p36:=nn (fun hu=>k51 p34 p35 hu)
   let p37:=fun hu=>k161 a6 hu
   let p38:=nn (fun hu=>k546 p32 hu p9 p24 p5)
   let p39:=fun hu=>k247 hu p38
   let p40:=fun hu=>k544 p39 hu
   let p41:=nn (fun hu=>k85 p37 p40 hu)
   k116 p36 p41
  have k591:c 46 = 2 → c 33 = 1 → c 50 = 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k215 hu a1
   let p1:=fun hu=>k283 hu a2
   let p2:=fun hu=>k238 hu a1
   let p3:=nn (fun hu=>k580 a0 p1 p2 hu)
   let p4:=fun hu=>k172 hu p3
   let p5:=nn (fun hu=>k46 hu p0 p4)
   let p6:=fun hu=>k286 hu a2
   let p7:=fun hu=>k332 hu a0
   let p8:=nn (fun hu=>k49 p6 hu p7)
   let p9:=fun hu=>k323 p8 hu
   let p10:=fun hu=>k259 hu a2
   let p11:=nn (fun hu=>k26 p10 p2 hu)
   let p12:=fun hu=>k345 p11 hu
   let p13:=nn (fun hu=>k99 hu p9 p12)
   k333 p5 p13
  have k592:c 19 = 2 → c 18 ≠ 2 → c 32 ≠ 0 → c 50 = 0 → c 39 = 0 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k283 hu a3
   let p1:=fun hu=>k158 hu a4
   let p2:=fun hu=>k177 a0 hu
   let p3:=nn (fun hu=>k69 p1 hu p2)
   let p4:=fun hu=>k591 hu p3 a3
   let p5:=nn (fun hu=>k94 a5 hu p4)
   let p6:=fun hu=>k326 hu p5
   let p7:=nn (fun hu=>k72 p0 p6 hu)
   let p8:=nn (fun hu=>k590 p5 hu a0 a1 a2 a3 a4 a5)
   k233 p7 p8
  have k593:c 21 = 0 → c 41 = 0 → c 4 ≠ 1 → c 28 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k125 hu a0
   let p1:=nn (fun hu=>k8 p0 a2 hu)
   let p2:=fun hu=>k271 hu a0
   let p3:=nn (fun hu=>k411 a1 hu p2 a3)
   k110 p1 p3
  have k594:c 42 = 1 → c 14 ≠ 0 → c 17 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k544 hu a0)
   let p1:=fun hu=>k571 a0 hu a2 a3
   let p2:=nn (fun hu=>k30 a1 hu p1)
   k247 p0 p2
  have k595:c 19 = 2 → c 18 ≠ 0 → c 41 ≠ 2 → c 38 ≠ 0 → c 31 ≠ 0 → c 4 ≠ 2 → c 2 ≠ 1 → c 39 ≠ 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k337 hu a8
   let p1:=fun hu=>k189 hu a8
   let p2:=nn (fun hu=>k394 a0 a5 a4 a1 hu p0 p1)
   let p3:=fun hu=>k313 hu p2
   let p4:=nn (fun hu=>k4 p3 a6 hu)
   let p5:=nn (fun hu=>k520 a0 hu a2 a3)
   let p6:=fun hu=>k146 p5 hu
   let p7:=nn (fun hu=>k78 a7 p6 hu)
   k157 p4 p7
  have k596:c 39 ≠ 1 → c 18 ≠ 0 → c 4 ≠ 1 → c 14 = 1 → c 42 = 0 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k161 hu a4
   let p1:=nn (fun hu=>k78 p0 a0 hu)
   let p2:=fun hu=>k157 hu p1
   let p3:=fun hu=>k114 hu a4
   let p4:=fun hu=>k574 hu
   let p5:=nn (fun hu=>k51 p3 p4 hu)
   let p6:=fun hu=>k113 p5 hu
   let p7:=fun hu=>k354 hu a3
   let p8:=nn (fun hu=>k489 p2 a1 p6 a0 a5 p7 a2 hu)
   let p9:=fun hu=>k134 a3 hu
   let p10:=nn (fun hu=>k89 hu p9 p6)
   k302 p8 p10
  have k597:c 31 = 1 → c 14 = 1 → c 48 ≠ 2 → c 42 = 0 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k143 hu a0
   let p1:=fun hu=>k195 hu a0
   let p2:=fun hu=>k134 a1 hu
   let p3:=fun hu=>k114 hu a3
   let p4:=fun hu=>k574 hu
   let p5:=nn (fun hu=>k51 p3 p4 hu)
   let p6:=fun hu=>k113 p5 hu
   let p7:=nn (fun hu=>k89 hu p2 p6)
   let p8:=fun hu=>k206 hu p7
   let p9:=fun hu=>k364 hu
   let p10:=nn (fun hu=>k48 p8 p9 hu)
   let p11:=fun hu=>k272 hu p10
   let p12:=fun hu=>k223 hu a0
   let p13:=fun hu=>k126 hu p10
   let p14:=nn (fun hu=>k8 hu p12 p13)
   let p15:=fun hu=>k108 p14 hu
   let p16:=fun hu=>k189 hu a4
   let p17:=fun hu=>k395 hu p11 p15 p16
   let p18:=fun hu=>k570 hu p17 p15 p1
   let p19:=fun hu=>k64 hu a0
   let p20:=fun hu=>k354 hu a1
   let p21:=fun hu=>k161 hu a3
   let p22:=fun hu=>k595 hu p18 p17 p15 p19 p13 p20 p21 a4
   let p23:=nn (fun hu=>k44 hu p1 p22)
   let p24:=fun hu=>k175 p23 hu
   let p25:=fun hu=>k95 hu a4
   let p26:=nn (fun hu=>k596 hu p18 p12 a1 a3 p25)
   let p27:=fun hu=>k159 hu p26
   let p28:=nn (fun hu=>k69 p24 p27 hu)
   let p29:=fun hu=>k239 hu p28
   let p30:=nn (fun hu=>k26 hu p0 p29)
   let p31:=fun hu=>k170 hu a3
   let p32:=fun hu=>k435 hu p27 p31 p29
   let p33:=nn (fun hu=>k99 hu p32 a2)
   k343 p30 p33
  have k598:c 50 = 0 → c 31 ≠ 1 → c 43 ≠ 2 → c 14 = 1 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k310 hu a0
   let p1:=fun hu=>k507 hu a1 p0 a2
   let p2:=fun hu=>k548 a0 a1 a4 a2 hu
   k384 a3 p1 p2 a2
  have k599:c 13 ≠ 2 → c 33 ≠ 1 → c 13 ≠ 1 → c 48 ≠ 2 → c 20 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k26 hu a2 a0)
   let p1:=fun hu=>k343 p0 hu
   let p2:=fun hu=>k435 hu a1 a4 a0
   k99 p1 p2 a3
  have k600:c 26 ≠ 0 → c 26 ≠ 1 → c 17 ≠ 0 → c 31 ≠ 1 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k507 hu a3 a0 a4
   let p1:=nn (fun hu=>k53 a0 a1 hu)
   let p2:=fun hu=>k180 hu p1
   k37 a2 p0 p2
  have k601:c 42 = 0 → c 14 = 1 → c 46 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k354 hu a1
   let p1:=fun hu=>k161 hu a0
   let p2:=fun hu=>k114 hu a0
   let p3:=fun hu=>k574 hu
   let p4:=nn (fun hu=>k51 p2 p3 hu)
   let p5:=fun hu=>k154 hu p4
   let p6:=fun hu=>k170 hu a0
   let p7:=fun hu=>k95 hu a2
   let p8:=fun hu=>k488 hu p5 p6 p7
   let p9:=fun hu=>k597 hu a1 p8 a0 a2
   let p10:=fun hu=>k113 p4 hu
   let p11:=fun hu=>k326 hu a2
   let p12:=fun hu=>k598 hu p9 p10 a1 p11
   let p13:=fun hu=>k575 hu
   let p14:=nn (fun hu=>k102 p12 hu p13)
   let p15:=fun hu=>k311 hu p14
   let p16:=fun hu=>k134 a1 hu
   let p17:=nn (fun hu=>k89 hu p16 p10)
   let p18:=fun hu=>k302 hu p17
   let p19:=nn (fun hu=>k600 hu p15 p18 p9 p10)
   let p20:=fun hu=>k350 p19 hu
   let p21:=nn (fun hu=>k63 p20 p9 hu)
   let p22:=fun hu=>k144 hu p21
   let p23:=fun hu=>k260 hu p14
   let p24:=nn (fun hu=>k599 p22 hu p23 p8 p6)
   let p25:=fun hu=>k159 p24 hu
   let p26:=nn (fun hu=>k78 p1 p25 hu)
   let p27:=fun hu=>k157 hu p26
   let p28:=nn (fun hu=>k4 hu p0 p27)
   let p29:=fun hu=>k196 hu p21
   let p30:=nn (fun hu=>k547 p24 p25 a2 p16 p27 p10 hu p18 p29)
   k339 p28 p30
  have k602:c 26 = 0 → c 31 ≠ 1 → c 17 ≠ 2 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k178 hu a0
   let p1:=fun hu=>k55 a0 hu
   let p2:=fun hu=>k452 hu a3 a1 p1
   k37 p0 p2 a2
  have k603:c 31 = 0 → c 5 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 2 → c 2 ≠ 1 → c 46 = 1 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k142 hu a0
   let p1:=nn (fun hu=>k26 p0 a6 hu)
   let p2:=fun hu=>k239 p1 hu
   let p3:=nn (fun hu=>k69 a2 hu p2)
   let p4:=fun hu=>k159 p3 hu
   let p5:=nn (fun hu=>k78 hu p4 a3)
   let p6:=fun hu=>k145 hu p5
   let p7:=fun hu=>k194 hu a0
   let p8:=fun hu=>k176 hu p3
   let p9:=nn (fun hu=>k44 p7 p8 hu)
   let p10:=fun hu=>k230 hu p9
   let p11:=nn (fun hu=>k41 p6 hu p10)
   let p12:=fun hu=>k290 p11 hu
   let p13:=fun hu=>k155 hu p5
   let p14:=nn (fun hu=>k4 p13 a4 hu)
   let p15:=fun hu=>k315 p14 hu
   let p16:=nn (fun hu=>k59 hu p12 p15)
   let p17:=fun hu=>k139 p16 hu
   let p18:=fun hu=>k337 hu a5
   let p19:=fun hu=>k129 p9 hu
   let p20:=fun hu=>k189 hu a5
   let p21:=fun hu=>k411 hu p19 a1 p20
   let p22:=fun hu=>k241 p11 hu
   let p23:=nn (fun hu=>k84 p21 p22 hu)
   let p24:=fun hu=>k199 hu p23
   k75 p17 p18 p24
  have k604:c 31 ≠ 1 → c 31 ≠ 0 → c 17 ≠ 2 → c 43 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k63 a1 a0 hu)
   let p1:=fun hu=>k602 hu a0 a2 a3
   let p2:=fun hu=>k575 hu
   k516 p0 p1 a4 p2
  have k605:c 39 = 0 → c 38 ≠ 2 → c 41 ≠ 0 → c 4 ≠ 1 → c 31 ≠ 0 → c 2 ≠ 1 → c 37 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k145 hu a0
   let p1:=fun hu=>k415 hu a1 a3 a4 p0
   let p2:=nn (fun hu=>k84 a2 p1 hu)
   let p3:=fun hu=>k199 hu p2
   let p4:=nn (fun hu=>k75 hu a6 p3)
   let p5:=fun hu=>k139 hu p4
   let p6:=fun hu=>k242 hu p2
   let p7:=nn (fun hu=>k41 p0 hu p6)
   let p8:=fun hu=>k290 p7 hu
   let p9:=fun hu=>k155 hu a0
   let p10:=nn (fun hu=>k4 p9 a5 hu)
   let p11:=fun hu=>k315 p10 hu
   k59 p5 p8 p11
  have k606:c 14 = 1 → c 46 = 1 → c 13 ≠ 1 → c 48 ≠ 2 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k574 hu
   let p2:=fun hu=>k247 hu a0
   let p3:=fun hu=>k544 p2 hu
   let p4:=nn (fun hu=>k85 a4 p3 hu)
   let p5:=fun hu=>k116 hu p4
   let p6:=nn (fun hu=>k51 hu p1 p5)
   let p7:=fun hu=>k111 p6 hu
   let p8:=fun hu=>k134 a0 hu
   let p9:=nn (fun hu=>k89 p7 p8 hu)
   let p10:=fun hu=>k207 hu p9
   let p11:=nn (fun hu=>k48 hu p0 p10)
   let p12:=fun hu=>k125 hu p11
   let p13:=fun hu=>k271 hu p11
   let p14:=fun hu=>k172 hu p4
   let p15:=fun hu=>k475 hu p14 a4 p1
   let p16:=fun hu=>k168 hu a1
   let p17:=fun hu=>k539 hu p15 p14 p16
   let p18:=nn (fun hu=>k99 p17 hu a3)
   let p19:=fun hu=>k334 hu p18
   let p20:=nn (fun hu=>k46 hu p19 p14)
   let p21:=fun hu=>k214 p20 hu
   let p22:=fun hu=>k163 hu p4
   let p23:=fun hu=>k354 hu a0
   let p24:=fun hu=>k603 hu p13 p21 p22 p23 a1 a2
   let p25:=fun hu=>k304 hu p9
   let p26:=nn (fun hu=>k604 hu p24 p25 p7 a2)
   let p27:=fun hu=>k223 hu p26
   let p28:=nn (fun hu=>k8 p12 p27 hu)
   let p29:=fun hu=>k110 p28 hu
   let p30:=fun hu=>k189 hu a1
   let p31:=fun hu=>k593 p11 hu p27 p30
   let p32:=fun hu=>k337 hu a1
   let p33:=fun hu=>k605 hu p29 p31 p27 p24 p23 p32
   let p34:=nn (fun hu=>k78 p33 hu p22)
   let p35:=fun hu=>k95 hu a1
   let p36:=fun hu=>k159 hu p34
   let p37:=nn (fun hu=>k69 p21 p36 hu)
   let p38:=fun hu=>k239 hu p37
   let p39:=nn (fun hu=>k497 p28 p34 p24 p27 p35 hu p38)
   let p40:=fun hu=>k19 p39 hu
   let p41:=fun hu=>k278 hu a1
   let p42:=fun hu=>k360 p39 hu
   let p43:=fun hu=>k413 hu p40 p41 p42
   let p44:=fun hu=>k339 hu p39
   k529 p34 p28 p43 p35 a4 p1 p44 p26
  have k607:c 39 = 1 → c 2 ≠ 1 → c 31 = 1 → c 14 ≠ 1 → c 8 ≠ 1 → c 46 ≠ 0 → c 26 ≠ 1 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k223 hu a2
   let p1:=fun hu=>k162 a0 hu
   let p2:=nn (fun hu=>k85 a7 p1 hu)
   let p3:=fun hu=>k236 hu p2
   let p4:=fun hu=>k433 p3 hu
   let p5:=nn (fun hu=>k486 p2 hu p4)
   let p6:=fun hu=>k248 p5 hu
   let p7:=nn (fun hu=>k30 hu a3 p6)
   let p8:=fun hu=>k353 hu p7
   let p9:=nn (fun hu=>k4 p8 a1 hu)
   let p10:=fun hu=>k341 p9 hu
   let p11:=fun hu=>k262 p7 hu
   let p12:=fun hu=>k413 hu p10 a4 p11
   let p13:=fun hu=>k574 hu
   let p14:=fun hu=>k529 a0 hu p12 a5 a7 p13 p8 a2
   let p15:=nn (fun hu=>k8 hu p0 p14)
   let p16:=fun hu=>k122 p15 hu
   let p17:=fun hu=>k116 hu p2
   let p18:=nn (fun hu=>k51 hu p13 p17)
   let p19:=fun hu=>k111 p18 hu
   let p20:=fun hu=>k422 hu p14 p19
   let p21:=nn (fun hu=>k37 p16 p20 hu)
   let p22:=fun hu=>k180 p21 hu
   let p23:=nn (fun hu=>k53 hu a6 p22)
   let p24:=fun hu=>k477 hu p20 p11 p22
   let p25:=nn (fun hu=>k92 hu p24 p12)
   k136 p23 p25
  have k608:c 4 ≠ 2 → c 44 ≠ 2 → c 32 ≠ 0 → c 43 ≠ 0 → c 4 ≠ 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k8 hu a4 a0)
   let p1:=fun hu=>k122 p0 hu
   let p2:=fun hu=>k422 hu a0 a3
   let p3:=nn (fun hu=>k37 p1 p2 hu)
   let p4:=fun hu=>k180 p3 hu
   let p5:=nn (fun hu=>k53 hu a5 p4)
   let p6:=fun hu=>k477 hu p2 a2 p4
   let p7:=nn (fun hu=>k92 hu p6 a1)
   k136 p5 p7
  have k609:c 39 = 0 → c 2 ≠ 1 → c 31 = 1 → c 14 ≠ 1 → c 37 ≠ 1 → c 8 ≠ 1 → c 28 ≠ 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k155 hu a0
   let p1:=nn (fun hu=>k4 p0 a1 hu)
   let p2:=fun hu=>k341 p1 hu
   let p3:=fun hu=>k355 p1 hu
   let p4:=nn (fun hu=>k30 hu a3 p3)
   let p5:=fun hu=>k262 p4 hu
   let p6:=fun hu=>k413 hu p2 a5 p5
   let p7:=fun hu=>k133 p4 hu
   let p8:=fun hu=>k223 hu a2
   let p9:=nn (fun hu=>k608 hu p6 p5 p7 p8 a7)
   let p10:=fun hu=>k110 p9 hu
   let p11:=fun hu=>k64 hu a2
   let p12:=nn (fun hu=>k605 a0 p10 hu p8 p11 a1 a4)
   let p13:=fun hu=>k364 hu
   let p14:=fun hu=>k126 p9 hu
   let p15:=nn (fun hu=>k48 hu p13 p14)
   let p16:=fun hu=>k271 hu p15
   k411 p12 p10 p16 a6
  have k610:c 2 ≠ 1 → c 31 = 1 → c 14 ≠ 1 → c 46 = 1 → c 26 ≠ 1 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k337 hu a3
   let p1:=fun hu=>k278 hu a3
   let p2:=fun hu=>k189 hu a3
   let p3:=fun hu=>k609 hu a0 a1 a2 p0 p1 p2 a4
   let p4:=fun hu=>k95 hu a3
   let p5:=fun hu=>k607 hu a0 a1 a2 p1 p4 a4 a5
   let p6:=nn (fun hu=>k78 p3 p5 hu)
   let p7:=fun hu=>k163 p6 hu
   let p8:=nn (fun hu=>k85 a5 hu p7)
   let p9:=fun hu=>k157 hu p6
   let p10:=nn (fun hu=>k4 hu a0 p9)
   let p11:=fun hu=>k353 p10 hu
   let p12:=nn (fun hu=>k594 p8 p11 hu a3)
   let p13:=fun hu=>k185 p12 hu
   let p14:=nn (fun hu=>k30 p11 a2 hu)
   k585 a1 p13 p14
  have k611:c 17 = 0 → c 39 = 2 → c 32 ≠ 0 → c 31 ≠ 2 → c 14 ≠ 1 → c 37 ≠ 1 → c 8 ≠ 1 → c 11 ≠ 1 → c 28 ≠ 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k122 hu a0
   let p1:=nn (fun hu=>k537 a1 a4 hu a5 a7 a8 p0 a3 a2)
   let p2:=fun hu=>k213 p1 hu
   let p3:=nn (fun hu=>k21 hu a6 p2)
   let p4:=fun hu=>k362 p1 hu
   let p5:=nn (fun hu=>k533 a0 p4 hu a9)
   k268 p3 p5
  have k612:c 7 = 2 → c 17 ≠ 0 → c 39 = 2 → c 43 ≠ 0 → c 32 ≠ 0 → c 31 = 1 → c 46 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=nn (fun hu=>k67 a4 hu p0)
   let p2:=fun hu=>k186 hu p1
   let p3:=fun hu=>k19 hu a0
   let p4:=fun hu=>k189 hu a6
   let p5:=fun hu=>k95 hu a6
   let p6:=fun hu=>k534 a1 p3 a5 a2 hu p4 p5
   let p7:=nn (fun hu=>k89 a3 p6 hu)
   let p8:=fun hu=>k304 hu p7
   k37 a1 p2 p8
  have k613:c 39 = 2 → c 32 ≠ 0 → c 31 = 1 → c 14 ≠ 1 → c 46 = 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k66 a2 hu
   let p1:=fun hu=>k337 hu a4
   let p2:=fun hu=>k278 hu a4
   let p3:=fun hu=>k226 hu a4
   let p4:=fun hu=>k189 hu a4
   let p5:=fun hu=>k611 hu a0 a1 p0 a3 p1 p2 p3 p4 a5
   let p6:=fun hu=>k585 a2 a1 hu
   let p7:=nn (fun hu=>k30 hu a3 p6)
   let p8:=fun hu=>k133 p7 hu
   let p9:=fun hu=>k612 hu p5 a0 p8 a1 a2 a4
   let p10:=nn (fun hu=>k537 a0 a3 p9 p1 p3 p4 hu p0 a1)
   let p11:=fun hu=>k413 hu p9 p2 a1
   let p12:=fun hu=>k223 hu a2
   let p13:=nn (fun hu=>k608 hu p11 a1 p8 p12 a5)
   k10 p10 p13
  have k614:c 7 ≠ 2 → c 43 ≠ 0 → c 32 ≠ 0 → c 7 ≠ 1 → c 2 ≠ 2 → c 31 = 1 → c 46 = 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k17 hu a3 a0)
   let p1:=fun hu=>k211 p0 hu
   let p2:=fun hu=>k316 p0 hu
   let p3:=fun hu=>k380 hu a4 a3 p2
   let p4:=fun hu=>k278 hu a6
   let p5:=fun hu=>k413 hu a0 p4 a2
   let p6:=fun hu=>k223 hu a5
   let p7:=nn (fun hu=>k608 hu p5 a2 a1 p6 a7)
   let p8:=fun hu=>k110 p7 hu
   let p9:=nn (fun hu=>k531 a6 p1 a3 p3 hu p8 a5)
   let p10:=fun hu=>k364 hu
   let p11:=fun hu=>k126 p7 hu
   let p12:=nn (fun hu=>k48 hu p10 p11)
   k271 p9 p12
  have k615:c 17 ≠ 0 → c 17 ≠ 1 → c 7 ≠ 0 → c 18 ≠ 0 → c 39 ≠ 1 → c 2 ≠ 2 → c 4 ≠ 1 → c 46 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k37 a0 a1 hu)
   let p1:=fun hu=>k304 p0 hu
   k406 a6 a3 a2 a0 a5 p1 a7 a4
  have k616:c 32 ≠ 0 → c 7 ≠ 1 → c 39 ≠ 1 → c 2 ≠ 2 → c 31 = 1 → c 14 ≠ 1 → c 46 = 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k585 a4 a0 hu
   let p1:=nn (fun hu=>k30 hu a5 p0)
   let p2:=fun hu=>k133 p1 hu
   let p3:=nn (fun hu=>k614 hu p2 a0 a1 a3 a4 a6 a7)
   let p4:=fun hu=>k362 p3 hu
   let p5:=fun hu=>k278 hu a6
   let p6:=fun hu=>k213 p3 hu
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k268 p7 hu
   let p9:=fun hu=>k533 hu p4 p8 a7
   let p10:=nn (fun hu=>k67 a0 hu p4)
   let p11:=fun hu=>k186 hu p10
   let p12:=fun hu=>k19 hu p3
   let p13:=fun hu=>k613 hu a0 a4 a5 a6 a7
   let p14:=nn (fun hu=>k78 hu a2 p13)
   let p15:=fun hu=>k145 hu p14
   let p16:=fun hu=>k223 hu a4
   let p17:=fun hu=>k95 hu a6
   k615 p9 p11 p12 p15 a2 a3 p16 p17
  have k617:c 32 = 0 → c 14 ≠ 1 → c 46 = 1 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 hu a0
   let p1:=fun hu=>k185 hu a0
   let p2:=fun hu=>k594 hu p0 p1 a2
   let p3:=nn (fun hu=>k85 a3 p2 hu)
   let p4:=nn (fun hu=>k30 p0 a1 hu)
   let p5:=fun hu=>k248 hu p4
   let p6:=fun hu=>k236 hu p3
   let p7:=fun hu=>k433 p6 hu
   k486 p3 p5 p7
  have k618:c 31 = 1 → c 14 ≠ 1 → c 46 = 1 → c 26 ≠ 1 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k617 hu a1 a2 a4
   let p1:=nn (fun hu=>k610 hu a0 a1 a2 a3 a4)
   let p2:=fun hu=>k340 p1 hu
   let p3:=fun hu=>k156 p1 hu
   let p4:=fun hu=>k6 p1 hu
   k616 p0 p2 p3 p4 a0 a1 a2 a3
  have k619:c 7 = 2 → c 18 ≠ 0 → c 17 ≠ 0 → c 29 ≠ 1 → c 39 ≠ 1 → c 2 ≠ 2 → c 31 ≠ 1 → c 32 ≠ 0 → c 46 = 1 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k362 a0 hu
   let p1:=nn (fun hu=>k67 a7 hu p0)
   let p2:=fun hu=>k275 p1 hu
   let p3:=fun hu=>k186 hu p1
   let p4:=fun hu=>k19 hu a0
   let p5:=fun hu=>k95 hu a8
   let p6:=nn (fun hu=>k615 a2 p3 p4 a1 a4 a5 hu p5)
   let p7:=fun hu=>k109 p6 hu
   let p8:=fun hu=>k558 hu a1 a3 p2 a7 p7 a6 a8 a4 a5
   let p9:=nn (fun hu=>k37 a2 p3 hu)
   let p10:=fun hu=>k304 p9 hu
   k600 p8 a9 a2 a6 p10
  have k620:c 17 ≠ 1 → c 44 ≠ 2 → c 17 ≠ 0 → c 26 ≠ 1 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k37 a2 a0 hu)
   let p1:=fun hu=>k180 p0 hu
   let p2:=nn (fun hu=>k53 hu a3 p1)
   let p3:=fun hu=>k477 hu a0 a4 p1
   let p4:=nn (fun hu=>k92 hu p3 a1)
   k136 p2 p4
  have k621:c 7 ≠ 2 → c 17 ≠ 0 → c 29 ≠ 1 → c 7 ≠ 1 → c 14 ≠ 1 → c 26 ≠ 1 → c 32 ≠ 0 → c 39 ≠ 1 → c 46 = 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k278 hu a8
   let p1:=fun hu=>k413 hu a0 p0 a6
   let p2:=nn (fun hu=>k620 hu p1 a1 a5 a6)
   let p3:=nn (fun hu=>k17 hu a3 a0)
   let p4:=fun hu=>k316 p3 hu
   let p5:=fun hu=>k226 hu a8
   let p6:=nn (fun hu=>k24 p4 p5 hu)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k59 hu a2 p7)
   let p9:=nn (fun hu=>k546 p2 a4 p8 hu p5)
   let p10:=fun hu=>k139 p8 hu
   let p11:=fun hu=>k337 hu a8
   let p12:=nn (fun hu=>k75 p10 p11 hu)
   let p13:=fun hu=>k199 p12 hu
   let p14:=fun hu=>k331 hu a8
   let p15:=fun hu=>k189 hu a8
   let p16:=fun hu=>k168 hu a8
   let p17:=fun hu=>k574 hu
   let p18:=fun hu=>k538 p9 a9 p13 p14 p15 p16 p17 hu
   let p19:=fun hu=>k10 hu p9
   let p20:=fun hu=>k224 p9 hu
   let p21:=fun hu=>k537 hu a4 a0 p11 p5 p15 p19 p20 a6
   k78 p18 a7 p21
  have k622:c 17 ≠ 0 → c 29 ≠ 1 → c 14 ≠ 1 → c 26 ≠ 1 → c 32 ≠ 0 → c 39 ≠ 1 → c 2 ≠ 2 → c 46 = 1 → c 31 ≠ 1 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k536 hu a6 a2 a4
   let p1:=nn (fun hu=>k621 hu a0 a1 p0 a2 a3 a4 a5 a7 a8)
   let p2:=nn (fun hu=>k619 p1 hu a0 a1 a5 a6 a8 a4 a7 a3)
   let p3:=fun hu=>k362 p1 hu
   let p4:=nn (fun hu=>k67 a4 hu p3)
   let p5:=fun hu=>k275 p4 hu
   let p6:=fun hu=>k186 hu p4
   let p7:=nn (fun hu=>k620 p6 hu a0 a3 a4)
   let p8:=fun hu=>k138 hu p7
   let p9:=fun hu=>k95 hu a7
   let p10:=nn (fun hu=>k37 a0 p6 hu)
   let p11:=fun hu=>k304 p10 hu
   let p12:=fun hu=>k557 p2 a1 p0 p5 a0 p8 a8 a7 p9 hu p11
   let p13:=fun hu=>k145 p2 hu
   let p14:=nn (fun hu=>k78 p13 a5 hu)
   let p15:=fun hu=>k163 p14 hu
   k85 a9 p12 p15
  have k623:c 46 = 2 → c 33 ≠ 0 → c 29 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 1 → c 35 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k389 hu a2 a0 a4 a3
   let p1:=nn (fun hu=>k69 a1 hu p0)
   let p2:=fun hu=>k591 a0 p1 hu
   let p3:=fun hu=>k327 hu a0
   let p4:=nn (fun hu=>k72 a5 hu p3)
   let p5:=fun hu=>k284 p4 hu
   let p6:=fun hu=>k575 hu
   k102 p2 p5 p6
  have k624:c 17 = 0 → c 44 ≠ 0 → c 8 ≠ 2 → c 39 = 2 → c 26 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k178 a0 hu
   let p1:=nn (fun hu=>k53 p0 a4 hu)
   let p2:=fun hu=>k138 p1 hu
   let p3:=nn (fun hu=>k92 a1 hu p2)
   let p4:=fun hu=>k269 hu p3
   let p5:=nn (fun hu=>k21 hu p4 a2)
   let p6:=fun hu=>k211 hu p5
   let p7:=nn (fun hu=>k533 a0 hu a1 a4)
   let p8:=fun hu=>k362 hu p7
   let p9:=nn (fun hu=>k17 p6 hu p8)
   let p10:=fun hu=>k157 hu a3
   let p11:=fun hu=>k185 a0 hu
   let p12:=nn (fun hu=>k536 p9 p10 hu p11)
   let p13:=fun hu=>k247 hu p12
   let p14:=fun hu=>k544 p13 hu
   let p15:=fun hu=>k163 a3 hu
   let p16:=nn (fun hu=>k85 hu p14 p15)
   let p17:=fun hu=>k114 hu p16
   let p18:=fun hu=>k574 hu
   let p19:=fun hu=>k38 a0 hu
   let p20:=nn (fun hu=>k384 p12 p19 p11 hu)
   let p21:=fun hu=>k113 hu p20
   k51 p17 p18 p21
  have k625:c 17 = 2 → c 17 ≠ 0 → c 46 = 2 → c 2 ≠ 2 → c 39 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k223 hu a5
   let p1:=fun hu=>k124 hu a0
   let p2:=nn (fun hu=>k8 hu p0 p1)
   let p3:=fun hu=>k108 p2 hu
   let p4:=fun hu=>k304 a0 hu
   let p5:=fun hu=>k402 hu p0 a1 p4
   let p6:=fun hu=>k364 hu
   let p7:=nn (fun hu=>k48 p5 p6 hu)
   let p8:=fun hu=>k272 hu p7
   let p9:=nn (fun hu=>k404 a2 p3 p8 hu a3 a4)
   let p10:=fun hu=>k195 hu a5
   let p11:=nn (fun hu=>k570 p9 hu p3 p10)
   let p12:=fun hu=>k365 hu
   let p13:=fun hu=>k174 hu a2
   let p14:=nn (fun hu=>k34 hu p12 p13)
   let p15:=fun hu=>k300 hu p14
   let p16:=nn (fun hu=>k12 p15 hu p8)
   let p17:=fun hu=>k165 p16 hu
   k395 p11 p8 p3 p17
  have k626:c 21 = 2 → c 46 = 2 → c 2 ≠ 2 → c 39 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k223 hu a4
   let p1:=fun hu=>k126 hu a0
   let p2:=nn (fun hu=>k8 hu p0 p1)
   let p3:=fun hu=>k108 p2 hu
   let p4:=fun hu=>k272 hu a0
   let p5:=nn (fun hu=>k404 a1 p3 p4 hu a2 a3)
   let p6:=fun hu=>k195 hu a4
   let p7:=nn (fun hu=>k570 p5 hu p3 p6)
   let p8:=fun hu=>k365 hu
   let p9:=fun hu=>k174 hu a1
   let p10:=nn (fun hu=>k34 hu p8 p9)
   let p11:=fun hu=>k300 hu p10
   let p12:=nn (fun hu=>k12 p11 hu p4)
   let p13:=fun hu=>k165 p12 hu
   k395 p7 p4 p3 p13
  have k627:c 46 = 2 → c 39 = 2 → c 39 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k147 hu a1
   let p1:=fun hu=>k227 hu a0
   let p2:=fun hu=>k574 hu
   let p3:=fun hu=>k364 hu
   let p4:=fun hu=>k157 hu a1
   let p5:=fun hu=>k626 hu a0 p4 a2 a3
   let p6:=nn (fun hu=>k48 hu p3 p5)
   let p7:=fun hu=>k223 hu a3
   let p8:=fun hu=>k143 hu a3
   let p9:=fun hu=>k163 a1 hu
   let p10:=nn (fun hu=>k580 a0 hu p8 p9)
   let p11:=fun hu=>k231 p10 hu
   let p12:=fun hu=>k279 hu a0
   let p13:=fun hu=>k351 hu a3
   let p14:=fun hu=>k624 hu p11 p12 a1 p13
   let p15:=nn (fun hu=>k402 p6 p7 p14 hu)
   let p16:=fun hu=>k113 hu p15
   let p17:=nn (fun hu=>k51 hu p2 p16)
   let p18:=fun hu=>k114 p17 hu
   let p19:=nn (fun hu=>k85 p18 hu p9)
   let p20:=nn (fun hu=>k544 hu p19)
   let p21:=fun hu=>k247 p20 hu
   let p22:=fun hu=>k135 hu p15
   let p23:=nn (fun hu=>k30 hu p21 p22)
   let p24:=fun hu=>k353 hu p23
   let p25:=fun hu=>k417 hu p0 p1 p24 a2
   let p26:=fun hu=>k262 p23 hu
   let p27:=fun hu=>k625 hu p14 a0 p4 a2 a3
   let p28:=nn (fun hu=>k37 p14 hu p27)
   let p29:=fun hu=>k186 p28 hu
   let p30:=nn (fun hu=>k67 p26 p29 hu)
   let p31:=fun hu=>k362 hu p30
   let p32:=nn (fun hu=>k17 hu p25 p31)
   let p33:=fun hu=>k211 p32 hu
   let p34:=nn (fun hu=>k418 p28 p25 p12 p26 hu)
   let p35:=fun hu=>k138 p34 hu
   let p36:=nn (fun hu=>k92 p11 hu p35)
   let p37:=fun hu=>k269 hu p36
   k21 p33 p37 p12
  have k628:c 43 = 2 → c 14 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k574 hu
   let p1:=fun hu=>k113 hu a0
   let p2:=nn (fun hu=>k51 hu p0 p1)
   let p3:=fun hu=>k114 p2 hu
   let p4:=fun hu=>k135 hu a0
   let p5:=nn (fun hu=>k30 a1 hu p4)
   let p6:=fun hu=>k247 hu p5
   let p7:=fun hu=>k544 p6 hu
   k85 p3 p7 a2
  have k629:c 21 = 0 → c 39 = 2 → c 2 ≠ 2 → c 46 = 0 → c 39 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k271 hu a0
   let p1:=fun hu=>k173 hu a3
   let p2:=fun hu=>k365 hu
   let p3:=nn (fun hu=>k34 p1 p2 hu)
   let p4:=fun hu=>k301 hu p3
   let p5:=fun hu=>k125 hu a0
   let p6:=nn (fun hu=>k8 p5 a5 hu)
   let p7:=fun hu=>k110 p6 hu
   let p8:=fun hu=>k511 hu p5 p4
   let p9:=fun hu=>k513 hu p8 a3
   let p10:=fun hu=>k160 hu a1
   let p11:=nn (fun hu=>k12 p0 hu p4)
   let p12:=fun hu=>k165 p11 hu
   let p13:=nn (fun hu=>k542 p0 p4 p7 p9 hu a4 p10 p12)
   let p14:=fun hu=>k336 hu a3
   let p15:=nn (fun hu=>k510 p13 p9 hu p14)
   let p16:=fun hu=>k314 hu p15
   let p17:=nn (fun hu=>k4 hu p16 a2)
   let p18:=fun hu=>k353 p17 hu
   let p19:=fun hu=>k163 a1 hu
   let p20:=fun hu=>k628 hu p18 p19
   let p21:=nn (fun hu=>k402 a0 a5 hu p20)
   let p22:=fun hu=>k206 a0 hu
   let p23:=nn (fun hu=>k89 p22 hu p20)
   let p24:=fun hu=>k303 hu p23
   let p25:=fun hu=>k80 hu a1
   let p26:=fun hu=>k575 hu
   let p27:=nn (fun hu=>k518 hu p24 p18 p20 p25 a3 p26)
   k178 p21 p27
  have k630:c 17 ≠ 1 → c 43 ≠ 2 → c 39 ≠ 0 → c 46 = 0 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k64 hu a4
   let p1:=fun hu=>k525 hu a0 a1 a4 a2 a3 p0
   let p2:=fun hu=>k527 a3 a2 hu a1 a4
   let p3:=fun hu=>k575 hu
   k518 p1 a0 p2 a1 a2 a3 p3
  have k631:c 2 = 0 → c 48 ≠ 2 → c 7 ≠ 2 → c 38 ≠ 0 → c 14 ≠ 0 → c 43 ≠ 2 → c 16 ≠ 2 → c 37 ≠ 0 → c 11 ≠ 0 → c 39 ≠ 0 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k313 a0 hu
   let p1:=fun hu=>k339 a0 hu
   let p2:=nn (fun hu=>k17 p1 hu a2)
   let p3:=fun hu=>k317 p2 hu
   let p4:=nn (fun hu=>k24 a8 p3 hu)
   let p5:=fun hu=>k282 p4 hu
   let p6:=nn (fun hu=>k59 p0 hu p5)
   let p7:=fun hu=>k140 p6 hu
   let p8:=fun hu=>k5 a0 hu
   let p9:=nn (fun hu=>k521 p8 hu p5 p3 p1 a1 a4 a3 a5 a10 a6)
   let p10:=fun hu=>k199 hu p9
   k75 a7 p7 p10
  have k632:c 26 = 0 → c 38 ≠ 0 → c 14 ≠ 0 → c 43 ≠ 2 → c 16 ≠ 2 → c 37 ≠ 0 → c 22 ≠ 0 → c 35 ≠ 0 → c 8 ≠ 0 → c 11 ≠ 0 → c 2 ≠ 2 → c 39 ≠ 0 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
   let p0:=fun hu=>k310 a0 hu
   let p1:=fun hu=>k575 hu
   let p2:=nn (fun hu=>k102 p0 hu p1)
   let p3:=fun hu=>k287 hu p2
   let p4:=nn (fun hu=>k49 a6 p3 hu)
   let p5:=fun hu=>k324 p4 hu
   let p6:=nn (fun hu=>k584 a0 a7 hu)
   let p7:=fun hu=>k269 hu p6
   let p8:=nn (fun hu=>k21 a8 p7 hu)
   let p9:=fun hu=>k213 hu p8
   let p10:=fun hu=>k631 hu p5 p9 a1 a2 a3 a4 a5 a9 a11 a12
   let p11:=nn (fun hu=>k4 p10 hu a10)
   let p12:=fun hu=>k340 p11 hu
   let p13:=nn (fun hu=>k17 hu p12 p9)
   let p14:=fun hu=>k360 p13 hu
   let p15:=fun hu=>k354 p11 hu
   let p16:=nn (fun hu=>k30 a2 p15 hu)
   k585 a12 p14 p16
  have k633:c 2 = 1 → c 44 ≠ 2 → c 14 ≠ 0 → c 8 ≠ 0 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k354 a0 hu
   let p1:=nn (fun hu=>k30 a2 p0 hu)
   let p2:=nn (fun hu=>k585 a4 hu p1)
   let p3:=fun hu=>k274 p2 hu
   let p4:=nn (fun hu=>k92 p3 hu a1)
   let p5:=fun hu=>k269 hu p4
   let p6:=fun hu=>k360 hu p2
   let p7:=fun hu=>k340 a0 hu
   let p8:=nn (fun hu=>k17 p6 p7 hu)
   let p9:=fun hu=>k213 p8 hu
   k21 a3 p5 p9
  have k634:c 8 = 1 → c 44 ≠ 2 → c 7 ≠ 0 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k269 a0 hu
   let p1:=nn (fun hu=>k92 hu p0 a1)
   let p2:=fun hu=>k274 hu p1
   let p3:=fun hu=>k212 hu a0
   let p4:=nn (fun hu=>k17 a2 p3 hu)
   let p5:=fun hu=>k362 p4 hu
   k67 p2 a3 p5
  have k635:c 48 = 2 → c 39 ≠ 0 → c 46 = 0 → c 14 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k392 a2 hu p0)
   let p2:=fun hu=>k208 p1 hu
   let p3:=fun hu=>k575 hu
   k508 a0 a3 a4 p2 a1 a2 p3
  have k636:c 2 = 0 → c 39 ≠ 0 → c 46 = 0 → c 14 ≠ 0 → c 43 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k277 hu a2
   let p1:=fun hu=>k223 hu a5
   let p2:=nn (fun hu=>k630 hu a4 a1 a2 a5)
   let p3:=fun hu=>k38 hu p2
   let p4:=fun hu=>k402 hu p1 p3 a4
   let p5:=fun hu=>k364 hu
   let p6:=nn (fun hu=>k48 p4 p5 hu)
   let p7:=fun hu=>k126 hu p6
   let p8:=nn (fun hu=>k8 hu p1 p7)
   let p9:=fun hu=>k108 p8 hu
   let p10:=fun hu=>k220 hu a2
   let p11:=fun hu=>k367 hu
   let p12:=nn (fun hu=>k23 p10 p11 hu)
   let p13:=fun hu=>k306 p12 hu
   let p14:=fun hu=>k336 hu a2
   let p15:=fun hu=>k330 hu a2
   let p16:=fun hu=>k325 hu a2
   let p17:=fun hu=>k225 hu a2
   let p18:=fun hu=>k5 a0 hu
   let p19:=fun hu=>k632 hu p9 a3 a4 p13 p14 p15 p16 p0 p17 p18 a1 a5
   let p20:=fun hu=>k351 hu a5
   let p21:=nn (fun hu=>k53 p19 p20 hu)
   let p22:=fun hu=>k138 p21 hu
   let p23:=fun hu=>k339 a0 hu
   let p24:=fun hu=>k186 p2 hu
   let p25:=fun hu=>k634 hu p22 p23 p24
   let p26:=fun hu=>k635 hu a1 a2 a3 a4
   let p27:=nn (fun hu=>k631 a0 p26 hu p9 a3 a4 p13 p14 p17 a1 a5)
   let p28:=fun hu=>k213 p27 hu
   k21 p0 p25 p28
  have k637:c 46 = 0 → c 31 = 1 → c 14 ≠ 0 → c 2 = 1 → c 8 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k325 hu a0
   let p1:=fun hu=>k277 hu a0
   let p2:=nn (fun hu=>k633 a3 hu a2 p1 a1)
   let p3:=fun hu=>k93 hu p2
   let p4:=fun hu=>k584 hu p0 p3
   let p5:=fun hu=>k351 hu a1
   let p6:=fun hu=>k138 hu p2
   k53 p4 p5 p6
  have k638:c 31 = 1 → c 14 ≠ 0 → c 43 ≠ 2 → c 2 = 1 → c 2 ≠ 2 → c 8 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k223 hu a0
   let p1:=fun hu=>k354 a3 hu
   let p2:=nn (fun hu=>k30 a1 p1 hu)
   let p3:=nn (fun hu=>k585 a0 hu p2)
   let p4:=fun hu=>k185 hu p3
   let p5:=fun hu=>k637 hu a0 a1 a3 a5
   let p6:=fun hu=>k156 a3 hu
   let p7:=nn (fun hu=>k406 p0 hu a6 p4 a4 a2 p5 p6)
   let p8:=fun hu=>k228 p7 hu
   let p9:=fun hu=>k195 hu a0
   let p10:=nn (fun hu=>k44 p8 p9 hu)
   let p11:=fun hu=>k42 p7 hu
   let p12:=fun hu=>k402 hu p0 p4 a2
   let p13:=fun hu=>k364 hu
   let p14:=nn (fun hu=>k48 p12 p13 hu)
   let p15:=fun hu=>k272 hu p14
   let p16:=fun hu=>k126 hu p14
   let p17:=nn (fun hu=>k8 hu p0 p16)
   let p18:=fun hu=>k108 p17 hu
   let p19:=fun hu=>k626 p14 hu a4 p6 a0
   let p20:=nn (fun hu=>k94 p5 hu p19)
   let p21:=fun hu=>k189 hu p20
   let p22:=fun hu=>k395 hu p15 p18 p21
   k520 p10 p11 p22 p18
  have k639:c 4 = 0 → c 32 = 0 → c 46 ≠ 0 → c 31 ≠ 1 → c 42 ≠ 2 → c 43 ≠ 2 → c 39 ≠ 1 → c 2 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k222 a0 hu
   let p1:=nn (fun hu=>k63 p0 a3 hu)
   let p2:=fun hu=>k144 hu p1
   let p3:=fun hu=>k9 a0 hu
   let p4:=fun hu=>k122 a0 hu
   let p5:=nn (fun hu=>k406 p3 hu a8 p4 a7 a5 a2 a6)
   let p6:=nn (fun hu=>k403 p5 p4 a5 a2 hu a6 p2)
   let p7:=fun hu=>k70 p6 hu
   let p8:=fun hu=>k214 hu p6
   let p9:=fun hu=>k574 hu
   let p10:=fun hu=>k455 hu a4 p8 p9
   let p11:=fun hu=>k488 hu p10 p8 a2
   let p12:=nn (fun hu=>k599 p2 p7 hu p11 p8)
   let p13:=fun hu=>k260 p12 hu
   let p14:=fun hu=>k575 hu
   let p15:=nn (fun hu=>k102 hu p13 p14)
   let p16:=fun hu=>k435 hu p7 p8 p2
   let p17:=nn (fun hu=>k99 hu p16 p11)
   let p18:=fun hu=>k105 hu p17
   let p19:=fun hu=>k437 hu p18 p10
   let p20:=nn (fun hu=>k94 a2 hu p19)
   let p21:=fun hu=>k326 hu p20
   k548 p15 a3 p21 a5 a1
  have k640:c 46 = 1 → c 41 ≠ 2 → c 32 = 0 → c 38 ≠ 0 → c 46 ≠ 0 → c 31 ≠ 1 → c 42 ≠ 2 → c 43 ≠ 2 → c 14 ≠ 1 → c 29 ≠ 1 → c 2 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k337 hu a0
   let p1:=fun hu=>k226 hu a0
   let p2:=fun hu=>k405 hu p1 a11 a10
   let p3:=nn (fun hu=>k59 p2 a9 hu)
   let p4:=fun hu=>k141 p3 hu
   let p5:=nn (fun hu=>k75 hu p0 p4)
   let p6:=fun hu=>k197 p5 hu
   let p7:=nn (fun hu=>k84 p6 hu a1)
   let p8:=nn (fun hu=>k387 p7 hu a9 p4)
   let p9:=nn (fun hu=>k570 p8 a1 a3 hu)
   let p10:=fun hu=>k326 hu a0
   let p11:=fun hu=>k548 hu a5 p10 a7 a2
   let p12:=fun hu=>k575 hu
   let p13:=nn (fun hu=>k102 p11 hu p12)
   let p14:=fun hu=>k311 hu p13
   let p15:=fun hu=>k185 hu a2
   let p16:=nn (fun hu=>k600 hu p14 p15 a5 a7)
   let p17:=fun hu=>k350 p16 hu
   let p18:=nn (fun hu=>k63 p17 a5 hu)
   let p19:=fun hu=>k144 hu p18
   let p20:=fun hu=>k260 hu p13
   let p21:=nn (fun hu=>k617 a2 a8 a0 hu)
   let p22:=fun hu=>k170 hu p21
   let p23:=fun hu=>k574 hu
   let p24:=fun hu=>k455 hu a6 p22 p23
   let p25:=fun hu=>k488 hu p24 p22 a4
   let p26:=nn (fun hu=>k599 p19 hu p20 p25 p22)
   k176 p9 p26
  have k641:c 21 = 2 → c 32 = 0 → c 38 ≠ 0 → c 46 ≠ 0 → c 31 ≠ 1 → c 42 ≠ 2 → c 43 ≠ 2 → c 14 ≠ 1 → c 29 ≠ 1 → c 39 ≠ 1 → c 2 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k639 hu a1 a3 a4 a5 a6 a9 a10 a11
   let p1:=fun hu=>k126 hu a0
   let p2:=nn (fun hu=>k8 p0 hu p1)
   let p3:=fun hu=>k109 p2 hu
   let p4:=nn (fun hu=>k76 a2 p3 hu)
   let p5:=fun hu=>k348 p4 hu
   let p6:=fun hu=>k640 hu p5 a1 a2 a3 a4 a5 a6 a7 a8 a10 a11
   let p7:=nn (fun hu=>k94 a3 p6 hu)
   let p8:=fun hu=>k185 hu a1
   let p9:=fun hu=>k123 p2 hu
   let p10:=nn (fun hu=>k37 p8 p9 hu)
   let p11:=fun hu=>k180 p10 hu
   let p12:=fun hu=>k262 hu a1
   let p13:=nn (fun hu=>k30 p12 a7 hu)
   let p14:=fun hu=>k554 p7 p11 a4 a3 hu p13
   let p15:=nn (fun hu=>k85 hu p14 a5)
   let p16:=fun hu=>k170 hu p15
   let p17:=fun hu=>k574 hu
   let p18:=fun hu=>k455 hu a5 p16 p17
   let p19:=fun hu=>k488 hu p18 p16 a3
   let p20:=nn (fun hu=>k532 p7 a5 p19 hu p17)
   let p21:=fun hu=>k552 hu p7 a4 p11 p17 a5
   let p22:=nn (fun hu=>k553 hu p21 p7 a4 a9 a10)
   let p23:=fun hu=>k70 p22 hu
   let p24:=fun hu=>k435 hu p23 p16 p21
   let p25:=nn (fun hu=>k99 hu p24 p19)
   k322 p20 p25
  have k642:c 32 = 0 → c 38 ≠ 0 → c 46 ≠ 0 → c 31 ≠ 1 → c 42 ≠ 2 → c 43 ≠ 2 → c 14 ≠ 1 → c 29 ≠ 1 → c 39 ≠ 1 → c 2 ≠ 2 → c 7 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
   let p0:=fun hu=>k364 hu
   let p1:=fun hu=>k641 hu a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
   let p2:=nn (fun hu=>k48 hu p0 p1)
   let p3:=fun hu=>k185 hu a0
   let p4:=nn (fun hu=>k402 p2 hu p3 a5)
   let p5:=fun hu=>k109 p4 hu
   let p6:=nn (fun hu=>k76 a1 p5 hu)
   let p7:=fun hu=>k348 p6 hu
   let p8:=fun hu=>k640 hu p7 a0 a1 a2 a3 a4 a5 a6 a7 a9 a10
   let p9:=nn (fun hu=>k94 a2 p8 hu)
   let p10:=fun hu=>k123 p4 hu
   let p11:=nn (fun hu=>k37 p3 p10 hu)
   let p12:=fun hu=>k180 p11 hu
   let p13:=fun hu=>k262 hu a0
   let p14:=nn (fun hu=>k30 p13 a6 hu)
   let p15:=fun hu=>k554 p9 p12 a3 a2 hu p14
   let p16:=nn (fun hu=>k85 hu p15 a4)
   let p17:=fun hu=>k170 hu p16
   let p18:=fun hu=>k574 hu
   let p19:=fun hu=>k455 hu a4 p17 p18
   let p20:=fun hu=>k488 hu p19 p17 a2
   let p21:=nn (fun hu=>k532 p9 a4 p20 hu p18)
   let p22:=fun hu=>k552 hu p9 a3 p12 p18 a4
   let p23:=nn (fun hu=>k553 hu p22 p9 a3 a8 a9)
   let p24:=fun hu=>k70 p23 hu
   let p25:=fun hu=>k435 hu p24 p17 p22
   let p26:=nn (fun hu=>k99 hu p25 p20)
   k322 p21 p26
  have k643:c 13 ≠ 2 → c 46 = 2 → c 42 ≠ 2 → c 29 ≠ 1 → c 39 ≠ 1 → c 46 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k390 a3 a1 a6 hu a4 a0)
   let p1:=fun hu=>k214 hu p0
   let p2:=fun hu=>k574 hu
   let p3:=fun hu=>k455 hu a2 p1 p2
   let p4:=fun hu=>k488 hu p3 p1 a5
   let p5:=nn (fun hu=>k532 a1 a2 p4 hu p2)
   let p6:=fun hu=>k70 p0 hu
   let p7:=fun hu=>k435 hu p6 p1 a0
   let p8:=nn (fun hu=>k99 hu p7 p4)
   k322 p5 p8
  have k644:c 46 = 2 → c 44 ≠ 1 → c 42 ≠ 2 → c 29 ≠ 1 → c 39 ≠ 1 → c 46 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k643 hu a0 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k29 hu p0
   let p2:=nn (fun hu=>k580 a0 hu p1 a2)
   let p3:=fun hu=>k231 p2 hu
   let p4:=fun hu=>k574 hu
   let p5:=nn (fun hu=>k552 p0 a0 a6 hu p4 a2)
   let p6:=fun hu=>k138 p5 hu
   k92 p3 a1 p6
  have k645:c 32 ≠ 0 → c 42 ≠ 2 → c 43 ≠ 2 → c 29 ≠ 1 → c 39 ≠ 1 → c 46 ≠ 0 → c 31 ≠ 1 → c 7 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k362 a7 hu
   let p1:=nn (fun hu=>k67 a0 hu p0)
   let p2:=fun hu=>k275 p1 hu
   let p3:=fun hu=>k644 hu p2 a1 a3 a4 a5 a6
   let p4:=nn (fun hu=>k94 a5 hu p3)
   let p5:=fun hu=>k278 hu p4
   let p6:=fun hu=>k213 a7 hu
   let p7:=nn (fun hu=>k21 hu p5 p6)
   let p8:=fun hu=>k268 p7 hu
   let p9:=fun hu=>k326 hu p4
   let p10:=fun hu=>k575 hu
   let p11:=fun hu=>k565 p8 hu p2 p9 p10 p0
   let p12:=fun hu=>k341 hu a7
   let p13:=nn (fun hu=>k92 p8 p2 hu)
   let p14:=fun hu=>k233 hu p13
   let p15:=nn (fun hu=>k72 hu p9 p14)
   let p16:=fun hu=>k283 p15 hu
   let p17:=nn (fun hu=>k102 p16 hu p10)
   let p18:=fun hu=>k311 hu p17
   let p19:=nn (fun hu=>k619 a7 hu p11 a3 a4 p12 a6 a0 p4 p18)
   let p20:=nn (fun hu=>k600 hu p18 p11 a6 a2)
   let p21:=fun hu=>k350 p20 hu
   let p22:=nn (fun hu=>k63 p21 a6 hu)
   let p23:=fun hu=>k144 hu p22
   let p24:=nn (fun hu=>k403 p19 p11 a2 a5 hu a4 p23)
   let p25:=fun hu=>k260 hu p17
   let p26:=fun hu=>k263 hu p1
   let p27:=nn (fun hu=>k622 p11 a3 p26 p18 a0 a4 p12 p4 a6 hu)
   let p28:=fun hu=>k170 hu p27
   let p29:=fun hu=>k574 hu
   let p30:=fun hu=>k455 hu a1 p28 p29
   let p31:=fun hu=>k488 hu p30 p28 a5
   let p32:=nn (fun hu=>k599 p23 hu p25 p31 p28)
   k70 p24 p32
  have k646:c 10 ≠ 0 → c 10 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k23 a0 hu a1)
   k367 p0
  have k647:c 15 ≠ 0 → c 15 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k34 a0 hu a1)
   k365 p0
  have k648:c 21 ≠ 0 → c 21 ≠ 2 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k48 a0 hu a1)
   k364 p0
  have k649:c 24 ≠ 2 → c 24 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k51 a1 hu a0)
   let p1:=fun hu=>k329 hu p0
   k573 p1
  have k650:c 50 ≠ 1 → c 50 ≠ 0 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k102 a1 a0 hu)
   let p1:=nn (fun hu=>k504 p0 hu)
   k574 p1
  have k651:c 16 = 2 → c 20 ≠ 0 → c 42 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k455 a0 a2 a1 hu)
   k574 p0
  have k652:c 16 = 0 → c 42 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k475 a0 a2 a1 hu)
   k574 p0
  have k653:c 33 = 1 → c 4 ≠ 1 → c 46 ≠ 0 → c 42 = 0 → c 13 ≠ 2 → c 17 ≠ 0 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k491 a3 a0 a2 a6 a1 a5 a4 hu)
   k574 p0
  have k654:c 13 = 1 → c 46 = 0 → c 17 ≠ 1 → c 43 ≠ 2 → c 14 ≠ 0 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k509 a0 a2 a4 a3 a5 a1 hu)
   k575 p0
  have k655:c 26 ≠ 0 → c 31 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k516 a1 a0 a2 hu)
   k575 p0
  have k656:c 26 ≠ 0 → c 17 ≠ 1 → c 43 ≠ 2 → c 46 = 0 → c 14 ≠ 0 → c 39 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k518 a0 a1 a4 a2 a5 a3 hu)
   k575 p0
  have k657:c 39 = 1 → c 2 ≠ 0 → c 4 = 2 → c 46 ≠ 0 → c 42 ≠ 0 → c 44 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k529 a0 a2 a5 a3 a4 hu a1 a6)
   k574 p0
  have k658:c 22 ≠ 0 → c 48 ≠ 2 → c 42 ≠ 2 → c 46 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k532 a3 a2 a1 a0 hu)
   k574 p0
  have k659:c 4 = 2 → c 41 ≠ 2 → c 39 = 0 → c 22 ≠ 1 → c 28 ≠ 1 → c 40 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k538 a0 a6 a1 a3 a4 a5 hu a2)
   k574 p0
  have k660:c 20 ≠ 2 → c 48 = 0 → c 42 ≠ 0 → c 40 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k540 a0 a1 a2 hu a3)
   k574 p0
  have k661:c 41 ≠ 2 → c 4 ≠ 2 → c 28 ≠ 1 → c 18 ≠ 0 → c 31 ≠ 1 → c 38 ≠ 2 → c 26 ≠ 0 → c 39 ≠ 1 → c 33 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k543 a5 a1 a4 a0 a3 a6 a7 a8 hu a2)
   k575 p0
  have k662:c 13 = 2 → c 26 ≠ 2 → c 46 = 2 → c 31 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k552 a0 a2 a3 a1 hu a4)
   k574 p0
  have k663:c 44 ≠ 0 → c 17 = 0 → c 44 ≠ 1 → c 35 ≠ 1 → c 32 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k565 a0 a1 a2 a3 hu a4)
   k575 p0
  have k664:c 32 = 0 → c 7 ≠ 0 → c 13 ≠ 1 → c 13 ≠ 2 → c 42 ≠ 2 → c 46 = 1 → c 2 = 1 → c 46 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k185 hu a0
   let p1:=fun hu=>k262 hu a0
   let p2:=fun hu=>k628 hu p1 a4
   let p3:=nn (fun hu=>k26 hu a2 a3)
   let p4:=fun hu=>k237 p3 hu
   let p5:=fun hu=>k156 a6 hu
   let p6:=fun hu=>k403 hu p0 p2 a7 p4 p5 a3
   let p7:=fun hu=>k226 hu a5
   let p8:=fun hu=>k6 a6 hu
   let p9:=fun hu=>k405 hu p7 a1 p8
   let p10:=fun hu=>k314 a6 hu
   let p11:=nn (fun hu=>k59 p9 p10 hu)
   let p12:=fun hu=>k291 hu p11
   let p13:=nn (fun hu=>k41 p6 hu p12)
   let p14:=fun hu=>k354 a6 hu
   let p15:=nn (fun hu=>k642 a0 hu a7 a8 a4 p2 p14 p10 p5 p8 a1)
   let p16:=fun hu=>k127 hu p15
   let p17:=fun hu=>k142 p3 hu
   let p18:=nn (fun hu=>k63 p17 a8 hu)
   let p19:=fun hu=>k196 hu p18
   let p20:=nn (fun hu=>k44 p16 hu p19)
   k229 p13 p20
  have k665:c 8 ≠ 2 → c 13 ≠ 1 → c 13 ≠ 2 → c 42 ≠ 2 → c 46 = 1 → c 2 = 1 → c 46 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k26 hu a1 a2)
   let p1:=fun hu=>k142 p0 hu
   let p2:=nn (fun hu=>k63 p1 a7 hu)
   let p3:=nn (fun hu=>k655 hu p2 a1)
   let p4:=fun hu=>k178 hu p3
   let p5:=fun hu=>k340 a5 hu
   let p6:=fun hu=>k278 hu a4
   let p7:=nn (fun hu=>k21 hu p6 a0)
   let p8:=fun hu=>k211 hu p7
   let p9:=fun hu=>k664 hu p8 a1 a2 a3 a4 a5 a6 a7
   let p10:=fun hu=>k352 hu p2
   let p11:=fun hu=>k418 hu p5 a0 p9 p10
   let p12:=nn (fun hu=>k37 p4 p11 hu)
   let p13:=fun hu=>k314 a5 hu
   let p14:=fun hu=>k156 a5 hu
   let p15:=nn (fun hu=>k17 p8 p5 hu)
   let p16:=nn (fun hu=>k645 p9 a3 hu p13 p14 a6 a7 p15)
   k304 p12 p16
  have k666:c 7 ≠ 2 → c 26 ≠ 1 → c 46 = 1 → c 7 ≠ 1 → c 14 ≠ 1 → c 31 ≠ 1 → c 17 ≠ 0 → c 39 ≠ 1 → c 29 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=nn (fun hu=>k17 hu a3 a0)
   let p1:=fun hu=>k360 p0 hu
   k621 a0 a6 a8 a3 a4 a1 p1 a7 a2 a5
  have k667:c 13 ≠ 1 → c 13 ≠ 2 → c 42 ≠ 2 → c 46 = 1 → c 2 = 1 → c 46 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k665 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k213 hu p0
   let p2:=nn (fun hu=>k26 hu a0 a1)
   let p3:=fun hu=>k259 p2 hu
   let p4:=nn (fun hu=>k650 hu p3)
   let p5:=fun hu=>k311 hu p4
   let p6:=fun hu=>k340 a4 hu
   let p7:=fun hu=>k354 a4 hu
   let p8:=fun hu=>k156 a4 hu
   let p9:=fun hu=>k314 a4 hu
   let p10:=nn (fun hu=>k666 p1 p5 a3 p6 p7 a6 hu p8 p9)
   let p11:=fun hu=>k142 p2 hu
   let p12:=nn (fun hu=>k63 p11 a6 hu)
   let p13:=nn (fun hu=>k655 hu p12 a0)
   k178 p10 p13
  have k668:c 39 ≠ 0 → c 33 ≠ 1 → c 13 ≠ 2 → c 4 ≠ 2 → c 26 ≠ 0 → c 41 ≠ 2 → c 18 ≠ 0 → c 37 ≠ 0 → c 11 ≠ 0 → c 28 ≠ 1 → c 2 = 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
   let p0:=fun hu=>k6 a10 hu
   let p1:=fun hu=>k340 a10 hu
   let p2:=nn (fun hu=>k382 p0 p1 a5 hu a7 a8 a1 a0 a2)
   let p3:=fun hu=>k202 p2 hu
   let p4:=fun hu=>k156 a10 hu
   let p5:=nn (fun hu=>k78 a0 p4 hu)
   let p6:=fun hu=>k160 hu p5
   let p7:=fun hu=>k541 hu p3 a3 a5 a6 p4 p6 a9
   let p8:=fun hu=>k272 p2 hu
   k648 p7 p8
  have k669:c 13 ≠ 2 → c 42 ≠ 2 → c 48 ≠ 2 → c 4 ≠ 2 → c 26 ≠ 0 → c 11 ≠ 0 → c 46 = 1 → c 2 = 1 → c 46 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k667 hu a0 a1 a6 a7 a8 a9)
   let p1:=fun hu=>k344 p0 hu
   let p2:=nn (fun hu=>k99 hu p1 a2)
   let p3:=fun hu=>k238 p0 hu
   let p4:=fun hu=>k314 a7 hu
   let p5:=fun hu=>k226 hu a6
   let p6:=nn (fun hu=>k24 a5 p5 hu)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k59 hu p4 p7)
   let p9:=fun hu=>k139 p8 hu
   let p10:=fun hu=>k337 hu a6
   let p11:=nn (fun hu=>k75 p9 p10 hu)
   let p12:=fun hu=>k199 p11 hu
   let p13:=fun hu=>k289 hu p8
   let p14:=fun hu=>k189 hu a6
   let p15:=nn (fun hu=>k668 hu p3 a0 a3 a4 p12 p13 p9 a5 p14 a7 a9)
   let p16:=fun hu=>k161 p15 hu
   let p17:=fun hu=>k168 hu a6
   let p18:=nn (fun hu=>k660 hu p2 p16 p17)
   let p19:=fun hu=>k158 hu p15
   let p20:=nn (fun hu=>k69 p19 p3 hu)
   k216 p18 p20
  have k670:c 42 ≠ 2 → c 17 ≠ 0 → c 7 ≠ 2 → c 46 = 1 → c 2 = 1 → c 46 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k156 a4 hu
   let p1:=fun hu=>k354 a4 hu
   let p2:=fun hu=>k337 hu a3
   let p3:=fun hu=>k226 hu a3
   let p4:=fun hu=>k189 hu a3
   let p5:=fun hu=>k340 a4 hu
   let p6:=fun hu=>k314 a4 hu
   let p7:=nn (fun hu=>k666 a2 hu a3 p5 p1 a6 a1 p0 p6)
   let p8:=fun hu=>k311 p7 hu
   let p9:=nn (fun hu=>k650 p8 hu)
   let p10:=fun hu=>k286 hu p9
   let p11:=fun hu=>k331 hu a3
   let p12:=nn (fun hu=>k49 p10 p11 hu)
   let p13:=fun hu=>k324 p12 hu
   let p14:=fun hu=>k179 hu p7
   let p15:=nn (fun hu=>k37 a1 p14 hu)
   let p16:=fun hu=>k124 hu p15
   let p17:=fun hu=>k54 hu p7
   let p18:=nn (fun hu=>k17 hu p5 a2)
   let p19:=fun hu=>k316 p18 hu
   let p20:=nn (fun hu=>k669 hu a0 p13 p16 p17 p19 a3 a4 a5 a6)
   let p21:=fun hu=>k144 p20 hu
   let p22:=nn (fun hu=>k63 hu a6 p21)
   let p23:=fun hu=>k222 hu p22
   let p24:=fun hu=>k360 p18 hu
   let p25:=fun hu=>k537 hu p1 a2 p2 p3 p4 p23 p21 p24
   let p26:=nn (fun hu=>k78 hu p0 p25)
   let p27:=nn (fun hu=>k24 p19 p3 hu)
   let p28:=fun hu=>k282 p27 hu
   let p29:=nn (fun hu=>k59 hu p6 p28)
   let p30:=fun hu=>k289 hu p29
   let p31:=fun hu=>k139 p29 hu
   let p32:=nn (fun hu=>k75 p31 p2 hu)
   let p33:=fun hu=>k199 p32 hu
   let p34:=fun hu=>k137 p7 hu
   let p35:=fun hu=>k566 p30 p33 a2 p17 p23 p34 p24 a6 a3 hu p1
   let p36:=nn (fun hu=>k85 hu p35 a0)
   k161 p26 p36
  have k671:c 17 ≠ 0 → c 7 ≠ 2 → c 46 = 1 → c 2 = 1 → c 46 ≠ 0 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k340 a3 hu
   let p1:=fun hu=>k354 a3 hu
   let p2:=fun hu=>k156 a3 hu
   let p3:=fun hu=>k314 a3 hu
   let p4:=nn (fun hu=>k666 a1 hu a2 p0 p1 a5 a0 p2 p3)
   let p5:=fun hu=>k54 hu p4
   let p6:=nn (fun hu=>k670 hu a0 a1 a2 a3 a4 a5)
   let p7:=fun hu=>k172 hu p6
   let p8:=fun hu=>k87 hu p6
   let p9:=fun hu=>k168 hu a2
   let p10:=fun hu=>k660 p7 hu p8 p9
   let p11:=fun hu=>k311 p4 hu
   let p12:=nn (fun hu=>k650 p11 hu)
   let p13:=fun hu=>k286 hu p12
   let p14:=fun hu=>k331 hu a2
   let p15:=nn (fun hu=>k49 p13 p14 hu)
   let p16:=fun hu=>k324 p15 hu
   let p17:=nn (fun hu=>k99 p10 hu p16)
   let p18:=fun hu=>k344 hu p17
   let p19:=fun hu=>k655 p5 hu p18
   let p20:=nn (fun hu=>k63 hu a5 p19)
   let p21:=fun hu=>k194 hu p20
   let p22:=fun hu=>k163 hu p6
   let p23:=nn (fun hu=>k78 hu p2 p22)
   let p24:=fun hu=>k158 hu p23
   let p25:=fun hu=>k259 hu p12
   let p26:=nn (fun hu=>k26 p25 p18 hu)
   let p27:=fun hu=>k239 p26 hu
   let p28:=nn (fun hu=>k69 p24 hu p27)
   let p29:=fun hu=>k176 hu p28
   let p30:=nn (fun hu=>k17 hu p0 a1)
   let p31:=fun hu=>k316 p30 hu
   let p32:=fun hu=>k226 hu a2
   let p33:=nn (fun hu=>k24 p31 p32 hu)
   let p34:=fun hu=>k282 p33 hu
   let p35:=nn (fun hu=>k59 hu p3 p34)
   let p36:=fun hu=>k139 p35 hu
   let p37:=fun hu=>k337 hu a2
   let p38:=nn (fun hu=>k75 p36 p37 hu)
   let p39:=fun hu=>k199 p38 hu
   let p40:=fun hu=>k179 hu p4
   let p41:=nn (fun hu=>k37 a0 p40 hu)
   let p42:=fun hu=>k124 hu p41
   let p43:=fun hu=>k189 hu a2
   let p44:=fun hu=>k145 hu p23
   let p45:=nn (fun hu=>k661 p39 p42 p43 p44 a5 hu p5 p2 p27)
   let p46:=fun hu=>k129 hu p45
   k44 p21 p29 p46
  have k672:c 4 ≠ 2 → c 41 ≠ 2 → c 18 ≠ 0 → c 13 = 2 → c 28 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k144 a3 hu
   let p1:=nn (fun hu=>k63 hu a6 p0)
   let p2:=fun hu=>k194 hu p1
   let p3:=fun hu=>k350 hu p1
   let p4:=fun hu=>k239 a3 hu
   let p5:=nn (fun hu=>k661 a1 a0 a4 a2 a6 hu p3 a5 p4)
   let p6:=fun hu=>k129 hu p5
   let p7:=nn (fun hu=>k44 p2 hu p6)
   let p8:=fun hu=>k176 p7 hu
   let p9:=nn (fun hu=>k69 hu p8 p4)
   let p10:=fun hu=>k77 hu p5
   let p11:=fun hu=>k381 hu p2 p10 a1
   let p12:=nn (fun hu=>k41 a2 p11 hu)
   let p13:=fun hu=>k147 p12 hu
   let p14:=nn (fun hu=>k78 hu a5 p13)
   k158 p9 p14
  have k673:c 41 ≠ 2 → c 18 ≠ 0 → c 13 = 2 → c 46 = 1 → c 39 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k189 hu a3
   let p1:=nn (fun hu=>k672 hu a0 a1 a2 p0 a4 a5)
   let p2:=fun hu=>k331 hu a3
   let p3:=fun hu=>k168 hu a3
   let p4:=fun hu=>k659 p1 a0 hu p2 p0 p3 a5
   let p5:=nn (fun hu=>k78 p4 a4 hu)
   let p6:=fun hu=>k147 hu p5
   let p7:=nn (fun hu=>k41 a1 hu p6)
   let p8:=fun hu=>k110 p1 hu
   let p9:=fun hu=>k126 p1 hu
   let p10:=nn (fun hu=>k648 hu p9)
   let p11:=fun hu=>k271 hu p10
   let p12:=fun hu=>k411 hu p8 p11 p0
   let p13:=nn (fun hu=>k84 p12 hu a0)
   k241 p7 p13
  have k674:c 7 = 2 → c 42 ≠ 0 → c 46 = 1 → c 2 = 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k278 hu a2
   let p1:=fun hu=>k213 a0 hu
   let p2:=nn (fun hu=>k21 hu p0 p1)
   let p3:=fun hu=>k268 p2 hu
   let p4:=fun hu=>k354 a3 hu
   let p5:=fun hu=>k617 hu p4 a2 a1
   let p6:=fun hu=>k362 a0 hu
   let p7:=nn (fun hu=>k67 p5 hu p6)
   let p8:=fun hu=>k275 p7 hu
   let p9:=fun hu=>k326 hu a2
   let p10:=fun hu=>k663 p3 hu p8 p9 p6
   let p11:=fun hu=>k314 a3 hu
   let p12:=fun hu=>k156 a3 hu
   let p13:=fun hu=>k6 a3 hu
   let p14:=nn (fun hu=>k622 p10 p11 p4 hu p5 p12 p13 a2 a4 a1)
   let p15:=fun hu=>k311 p14 hu
   let p16:=nn (fun hu=>k92 p3 p8 hu)
   let p17:=fun hu=>k233 hu p16
   let p18:=nn (fun hu=>k72 hu p9 p17)
   let p19:=fun hu=>k283 p18 hu
   k650 p15 p19
  have k675:c 42 ≠ 0 → c 13 = 2 → c 46 = 1 → c 2 = 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k314 a3 hu
   let p1:=fun hu=>k340 a3 hu
   let p2:=fun hu=>k674 hu a0 a2 a3 a4
   let p3:=nn (fun hu=>k17 hu p1 p2)
   let p4:=fun hu=>k316 p3 hu
   let p5:=fun hu=>k226 hu a2
   let p6:=nn (fun hu=>k24 p4 p5 hu)
   let p7:=fun hu=>k282 p6 hu
   let p8:=nn (fun hu=>k59 hu p0 p7)
   let p9:=fun hu=>k139 p8 hu
   let p10:=fun hu=>k337 hu a2
   let p11:=fun hu=>k156 a3 hu
   let p12:=fun hu=>k354 a3 hu
   let p13:=fun hu=>k189 hu a2
   let p14:=fun hu=>k144 a1 hu
   let p15:=nn (fun hu=>k63 hu a4 p14)
   let p16:=fun hu=>k222 hu p15
   let p17:=fun hu=>k617 hu p12 a2 a0
   let p18:=fun hu=>k537 hu p12 p2 p10 p5 p13 p16 p14 p17
   let p19:=nn (fun hu=>k78 hu p11 p18)
   let p20:=fun hu=>k145 hu p19
   let p21:=nn (fun hu=>k673 hu p20 a1 a2 p11 a4)
   let p22:=fun hu=>k199 hu p21
   k75 p9 p10 p22
  have k676:c 7 ≠ 2 → c 42 = 0 → c 46 = 1 → c 2 = 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k95 hu a2
   let p1:=nn (fun hu=>k671 hu a0 a2 a3 p0 a4)
   let p2:=fun hu=>k178 p1 hu
   let p3:=fun hu=>k161 hu a1
   let p4:=fun hu=>k156 a3 hu
   let p5:=nn (fun hu=>k78 p3 p4 hu)
   let p6:=fun hu=>k354 a3 hu
   let p7:=fun hu=>k337 hu a2
   let p8:=fun hu=>k226 hu a2
   let p9:=fun hu=>k189 hu a2
   let p10:=fun hu=>k122 hu p1
   let p11:=fun hu=>k185 p1 hu
   let p12:=nn (fun hu=>k537 p5 p6 a0 p7 p8 p9 p10 hu p11)
   let p13:=nn (fun hu=>k655 p2 p12 hu)
   let p14:=fun hu=>k29 p13 hu
   let p15:=fun hu=>k87 a1 hu
   let p16:=fun hu=>k170 hu a1
   let p17:=fun hu=>k651 hu p16 p15
   let p18:=fun hu=>k488 hu p17 p16 p0
   let p19:=fun hu=>k224 hu p12
   let p20:=fun hu=>k340 a3 hu
   let p21:=nn (fun hu=>k17 hu p20 a0)
   let p22:=fun hu=>k316 p21 hu
   k669 p14 p15 p18 p19 p2 p22 a2 a3 p0 a4
  have k677:c 42 = 0 → c 46 = 1 → c 2 = 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k326 hu a1
   let p1:=fun hu=>k114 hu a0
   let p2:=nn (fun hu=>k649 hu p1)
   let p3:=fun hu=>k113 p2 hu
   let p4:=fun hu=>k87 a0 hu
   let p5:=fun hu=>k314 a2 hu
   let p6:=fun hu=>k156 a2 hu
   let p7:=fun hu=>k95 hu a1
   let p8:=nn (fun hu=>k676 hu a0 a1 a2 a3)
   let p9:=nn (fun hu=>k645 hu p4 p3 p5 p6 p7 a3 p8)
   let p10:=fun hu=>k548 hu a3 p0 p3 p9
   let p11:=nn (fun hu=>k650 hu p10)
   let p12:=fun hu=>k311 hu p11
   let p13:=fun hu=>k185 hu p9
   let p14:=nn (fun hu=>k600 hu p12 p13 a3 p3)
   let p15:=fun hu=>k350 p14 hu
   let p16:=fun hu=>k260 hu p11
   let p17:=nn (fun hu=>k667 p16 hu p4 a1 a2 p7 a3)
   let p18:=fun hu=>k144 p17 hu
   k63 p15 a3 p18
  have k678:c 31 ≠ 2 → c 46 = 1 → c 2 = 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k156 a2 hu
   let p1:=fun hu=>k354 a2 hu
   let p2:=fun hu=>k677 hu a1 a2 a3
   let p3:=fun hu=>k674 hu p2 a1 a2 a3
   let p4:=fun hu=>k337 hu a1
   let p5:=fun hu=>k226 hu a1
   let p6:=fun hu=>k189 hu a1
   let p7:=nn (fun hu=>k63 hu a3 a0)
   let p8:=fun hu=>k222 hu p7
   let p9:=fun hu=>k617 hu p1 a1 p2
   let p10:=fun hu=>k537 hu p1 p3 p4 p5 p6 p8 a0 p9
   let p11:=nn (fun hu=>k78 hu p0 p10)
   let p12:=fun hu=>k158 hu p11
   let p13:=fun hu=>k142 hu p7
   let p14:=fun hu=>k675 p2 hu a1 a2 a3
   let p15:=nn (fun hu=>k26 p13 hu p14)
   let p16:=fun hu=>k238 p15 hu
   let p17:=nn (fun hu=>k69 p12 p16 hu)
   let p18:=fun hu=>k216 hu p17
   let p19:=fun hu=>k168 hu a1
   let p20:=fun hu=>k660 p18 hu p2 p19
   let p21:=fun hu=>k344 p15 hu
   let p22:=fun hu=>k260 p15 hu
   let p23:=nn (fun hu=>k650 p22 hu)
   let p24:=fun hu=>k286 hu p23
   let p25:=fun hu=>k331 hu a1
   let p26:=nn (fun hu=>k49 p24 p25 hu)
   let p27:=fun hu=>k324 p26 hu
   k99 p20 p21 p27
  have k679:c 46 = 1 → c 2 = 1 → c 31 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k678 hu a0 a1 a2)
   let p1:=fun hu=>k65 hu p0
   let p2:=fun hu=>k677 hu a0 a1 a2
   let p3:=fun hu=>k674 hu p2 a0 a1 a2
   let p4:=fun hu=>k95 hu a0
   let p5:=nn (fun hu=>k671 hu p3 a0 a1 p4 a2)
   let p6:=fun hu=>k39 p5 hu
   let p7:=fun hu=>k302 p5 hu
   let p8:=nn (fun hu=>k604 a2 p1 p6 p7 hu)
   let p9:=fun hu=>k260 p8 hu
   let p10:=nn (fun hu=>k650 p9 hu)
   let p11:=fun hu=>k286 hu p10
   let p12:=fun hu=>k331 hu a0
   let p13:=nn (fun hu=>k49 p11 p12 hu)
   let p14:=fun hu=>k314 a1 hu
   let p15:=fun hu=>k340 a1 hu
   let p16:=nn (fun hu=>k17 hu p15 p3)
   let p17:=fun hu=>k316 p16 hu
   let p18:=fun hu=>k226 hu a0
   let p19:=nn (fun hu=>k24 p17 p18 hu)
   let p20:=fun hu=>k282 p19 hu
   let p21:=nn (fun hu=>k59 hu p14 p20)
   let p22:=fun hu=>k289 hu p21
   let p23:=fun hu=>k178 p5 hu
   let p24:=fun hu=>k563 p1 p22 p23 a2 a0 hu
   let p25:=nn (fun hu=>k85 p2 p24 hu)
   let p26:=fun hu=>k172 hu p25
   let p27:=fun hu=>k168 hu a0
   let p28:=fun hu=>k660 p26 hu p2 p27
   let p29:=fun hu=>k344 p8 hu
   let p30:=nn (fun hu=>k99 p28 p29 hu)
   k324 p13 p30
  have k680:c 48 = 2 → c 46 = 0 → c 42 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k107 hu a0
   let p1:=nn (fun hu=>k392 a1 hu p0)
   let p2:=fun hu=>k335 hu a0
   k652 p1 a2 p2
  have k681:c 20 ≠ 2 → c 48 = 0 → c 46 = 0 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k652 hu a3 a0
   let p1:=nn (fun hu=>k660 a0 a1 a3 hu)
   let p2:=fun hu=>k83 p1 hu
   k392 a2 p0 p2
  have k682:c 46 = 0 → c 13 = 1 → c 13 ≠ 2 → c 11 ≠ 0 → c 42 ≠ 0 → c 2 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k6 a5 hu
   let p1:=fun hu=>k340 a5 hu
   let p2:=fun hu=>k173 hu a0
   let p3:=nn (fun hu=>k647 p2 hu)
   let p4:=fun hu=>k301 hu p3
   let p5:=fun hu=>k188 hu a0
   let p6:=fun hu=>k238 a1 hu
   let p7:=fun hu=>k344 a1 hu
   let p8:=fun hu=>k680 hu a0 a4
   let p9:=nn (fun hu=>k99 hu p7 p8)
   let p10:=nn (fun hu=>k681 hu p9 a0 a4)
   let p11:=fun hu=>k216 p10 hu
   let p12:=nn (fun hu=>k69 hu p6 p11)
   let p13:=fun hu=>k158 p12 hu
   let p14:=fun hu=>k375 hu p4 p5 p6 p13 a2
   let p15:=fun hu=>k336 hu a0
   k382 p0 p1 p14 p4 p15 a3 p6 p13 a2
  have k683:c 46 = 2 → c 46 ≠ 0 → c 13 ≠ 2 → c 29 ≠ 1 → c 39 ≠ 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k390 a3 a0 a5 hu a4 a2)
   let p1:=fun hu=>k158 p0 hu
   let p2:=nn (fun hu=>k643 a2 a0 hu a3 a4 a1 a5)
   let p3:=fun hu=>k163 hu p2
   k78 p1 a4 p3
  have k684:c 46 ≠ 0 → c 13 ≠ 2 → c 2 = 1 → c 31 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k679 hu a2 a3
   let p1:=fun hu=>k314 a2 hu
   let p2:=fun hu=>k156 a2 hu
   let p3:=fun hu=>k683 hu a0 a1 p1 p2 a3
   k94 a0 p0 p3
  have k685:c 4 ≠ 0 → c 18 ≠ 0 → c 41 ≠ 2 → c 31 = 1 → c 5 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k511 hu a0 a4
   let p1:=fun hu=>k223 hu a3
   let p2:=nn (fun hu=>k8 a0 p1 hu)
   let p3:=fun hu=>k110 p2 hu
   let p4:=nn (fun hu=>k76 hu p0 p3)
   let p5:=fun hu=>k64 hu a3
   let p6:=fun hu=>k415 hu p3 p1 p5 a1
   let p7:=nn (fun hu=>k84 hu p6 a2)
   k346 p4 p7
  have k686:c 44 = 2 → c 35 ≠ 0 → c 26 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k93 hu a0
   let p1:=fun hu=>k584 hu a1 p0
   let p2:=fun hu=>k138 hu a0
   k53 p1 a2 p2
  have k687:c 14 = 0 → c 44 ≠ 2 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 a0 hu
   let p1:=fun hu=>k133 a0 hu
   let p2:=fun hu=>k223 hu a3
   let p3:=fun hu=>k351 hu a3
   k608 a2 a1 p0 p1 p2 p3
  have k688:c 46 = 0 → c 2 ≠ 0 → c 39 ≠ 2 → c 33 ≠ 0 → c 4 = 0 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k325 hu a0
   let p1:=fun hu=>k351 hu a5
   let p2:=fun hu=>k686 hu p0 p1
   let p3:=fun hu=>k10 a4 hu
   let p4:=fun hu=>k687 hu p2 p3 a5
   let p5:=fun hu=>k277 hu a0
   let p6:=fun hu=>k633 hu p2 p4 p5 a5
   let p7:=nn (fun hu=>k4 a1 p6 hu)
   let p8:=fun hu=>k355 p7 hu
   let p9:=nn (fun hu=>k30 p4 hu p8)
   let p10:=fun hu=>k247 hu p9
   let p11:=fun hu=>k544 p10 hu
   let p12:=fun hu=>k134 p9 hu
   let p13:=fun hu=>k125 a4 hu
   let p14:=nn (fun hu=>k648 p13 hu)
   let p15:=fun hu=>k207 p14 hu
   let p16:=nn (fun hu=>k89 hu p12 p15)
   let p17:=fun hu=>k111 hu p16
   let p18:=nn (fun hu=>k649 hu p17)
   let p19:=fun hu=>k116 p18 hu
   let p20:=nn (fun hu=>k85 hu p11 p19)
   let p21:=fun hu=>k161 hu p20
   let p22:=nn (fun hu=>k78 p21 hu a2)
   let p23:=fun hu=>k159 hu p22
   let p24:=fun hu=>k143 hu a5
   let p25:=fun hu=>k635 hu p21 a0 p4 p15
   let p26:=fun hu=>k170 hu p20
   let p27:=nn (fun hu=>k599 hu p23 p24 p25 p26)
   let p28:=nn (fun hu=>k69 a3 p23 hu)
   k239 p27 p28
  have k689:c 46 ≠ 0 → c 2 ≠ 1 → c 46 ≠ 2 → c 16 ≠ 2 → c 42 ≠ 2 → c 14 ≠ 0 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k195 hu a7
   let p1:=fun hu=>k223 hu a7
   let p2:=nn (fun hu=>k8 hu p1 a6)
   let p3:=fun hu=>k125 p2 hu
   let p4:=nn (fun hu=>k648 p3 hu)
   let p5:=fun hu=>k272 hu p4
   let p6:=fun hu=>k108 p2 hu
   let p7:=nn (fun hu=>k94 a0 hu a2)
   let p8:=fun hu=>k189 hu p7
   let p9:=fun hu=>k395 hu p5 p6 p8
   let p10:=fun hu=>k570 hu p9 p6 p0
   let p11:=fun hu=>k64 hu a7
   let p12:=fun hu=>k122 p2 hu
   let p13:=fun hu=>k594 hu a5 p12 p7
   let p14:=nn (fun hu=>k85 hu p13 a4)
   let p15:=fun hu=>k161 hu p14
   let p16:=fun hu=>k595 hu p10 p9 p6 p11 a6 a1 p15 p7
   let p17:=nn (fun hu=>k44 hu p0 p16)
   let p18:=fun hu=>k601 p14 hu p7
   let p19:=nn (fun hu=>k30 a5 p18 hu)
   let p20:=fun hu=>k355 hu p19
   let p21:=fun hu=>k628 hu a5 a4
   let p22:=nn (fun hu=>k489 p20 p10 p21 hu a0 a1 p1 p12)
   let p23:=fun hu=>k146 hu p22
   let p24:=nn (fun hu=>k4 hu a1 p20)
   let p25:=fun hu=>k313 p24 hu
   let p26:=fun hu=>k170 hu p14
   let p27:=fun hu=>k488 hu a3 p26 a0
   let p28:=fun hu=>k143 hu a7
   k519 p17 a4 p23 p25 p20 p27 p28
  have k690:c 39 ≠ 0 → c 46 = 0 → c 2 ≠ 1 → c 14 ≠ 0 → c 4 = 0 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k125 a4 hu
   let p1:=nn (fun hu=>k648 p0 hu)
   let p2:=fun hu=>k207 p1 hu
   let p3:=fun hu=>k636 hu a0 a1 a3 p2 a5
   let p4:=nn (fun hu=>k4 p3 a2 hu)
   let p5:=fun hu=>k157 p4 hu
   let p6:=nn (fun hu=>k78 a0 hu p5)
   let p7:=fun hu=>k146 hu p6
   let p8:=nn (fun hu=>k688 a1 p3 p5 hu a4 a5)
   let p9:=fun hu=>k175 hu p8
   let p10:=fun hu=>k195 hu a5
   let p11:=nn (fun hu=>k44 p9 p10 hu)
   let p12:=fun hu=>k230 hu p11
   let p13:=nn (fun hu=>k41 hu p7 p12)
   let p14:=fun hu=>k289 p13 hu
   let p15:=fun hu=>k315 p4 hu
   let p16:=nn (fun hu=>k59 p14 hu p15)
   let p17:=fun hu=>k336 hu a1
   let p18:=fun hu=>k108 a4 hu
   let p19:=nn (fun hu=>k520 p11 p7 hu p18)
   let p20:=fun hu=>k199 hu p19
   let p21:=nn (fun hu=>k75 p17 hu p20)
   k140 p16 p21
  have k691:c 46 = 0 → c 2 ≠ 1 → c 31 = 1 → c 14 ≠ 0 → c 4 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k690 hu a0 a1 a3 a4 a2)
   let p1:=fun hu=>k155 hu p0
   let p2:=fun hu=>k80 p0 hu
   let p3:=fun hu=>k158 hu p0
   k688 a0 p1 p2 p3 a4 a2
  have k692:c 2 ≠ 1 → c 46 ≠ 2 → c 16 ≠ 2 → c 42 ≠ 2 → c 14 ≠ 0 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k689 hu a0 a1 a2 a3 a4 a5 a6)
   let p1:=fun hu=>k691 p0 a0 a6 a4 hu
   let p2:=fun hu=>k223 hu a6
   k8 p1 p2 a5
  have k693:c 2 = 1 → c 14 ≠ 0 → c 44 ≠ 2 → c 43 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k6 a0 hu
   let p1:=nn (fun hu=>k633 a0 a2 a1 hu a4)
   let p2:=fun hu=>k22 p1 hu
   let p3:=fun hu=>k211 hu p1
   k638 a4 a1 a3 a0 p0 p2 p3
  have k694:c 46 ≠ 2 → c 42 ≠ 2 → c 44 ≠ 2 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k687 hu a2 a3 a4
   let p1:=fun hu=>k628 hu p0 a1
   let p2:=fun hu=>k693 hu p0 a2 p1 a4
   let p3:=nn (fun hu=>k692 p2 a0 hu a1 p0 a3 a4)
   let p4:=fun hu=>k154 p3 hu
   let p5:=nn (fun hu=>k649 p4 hu)
   let p6:=fun hu=>k223 hu a4
   let p7:=nn (fun hu=>k8 hu p6 a3)
   let p8:=fun hu=>k122 p7 hu
   let p9:=fun hu=>k691 hu p2 a4 p0 p7
   let p10:=nn (fun hu=>k94 p9 hu a0)
   let p11:=fun hu=>k594 hu p0 p8 p10
   let p12:=nn (fun hu=>k85 hu p11 a1)
   k114 p5 p12
  have k695:c 16 = 2 → c 42 ≠ 2 → c 44 ≠ 2 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k687 hu a2 a3 a4
   let p1:=fun hu=>k154 a0 hu
   let p2:=nn (fun hu=>k649 p1 hu)
   let p3:=fun hu=>k111 p2 hu
   let p4:=fun hu=>k628 hu p0 a1
   let p5:=nn (fun hu=>k89 p3 hu p4)
   let p6:=fun hu=>k134 hu p5
   let p7:=fun hu=>k223 hu a4
   let p8:=nn (fun hu=>k8 hu p7 a3)
   let p9:=fun hu=>k122 p8 hu
   let p10:=fun hu=>k422 hu a3 p3
   let p11:=nn (fun hu=>k37 p9 p10 hu)
   let p12:=nn (fun hu=>k694 hu a1 a2 a3 a4)
   let p13:=fun hu=>k97 hu p12
   let p14:=fun hu=>k351 hu a4
   let p15:=nn (fun hu=>k608 a3 a2 hu p3 p7 p14)
   let p16:=fun hu=>k114 p2 hu
   let p17:=nn (fun hu=>k85 p16 hu a1)
   let p18:=fun hu=>k551 a4 p11 p13 p15 p17 hu
   k30 p0 p6 p18
  have k696:c 42 = 1 → c 39 ≠ 2 → c 37 ≠ 1 → c 28 ≠ 1 → c 8 ≠ 1 → c 2 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k162 hu a0
   let p1:=nn (fun hu=>k78 hu p0 a1)
   let p2:=nn (fun hu=>k544 hu a0)
   let p3:=fun hu=>k247 p2 hu
   let p4:=fun hu=>k351 hu a6
   k609 p1 a5 a6 p3 a2 a4 a3 p4
  have k697:c 42 ≠ 2 → c 44 ≠ 2 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k223 hu a3
   let p1:=nn (fun hu=>k8 hu p0 a2)
   let p2:=fun hu=>k125 p1 hu
   let p3:=nn (fun hu=>k648 p2 hu)
   let p4:=fun hu=>k272 hu p3
   let p5:=fun hu=>k108 p1 hu
   let p6:=nn (fun hu=>k694 hu a0 a1 a2 a3)
   let p7:=fun hu=>k174 hu p6
   let p8:=nn (fun hu=>k647 hu p7)
   let p9:=fun hu=>k300 hu p8
   let p10:=nn (fun hu=>k12 p9 hu p4)
   let p11:=fun hu=>k165 p10 hu
   let p12:=fun hu=>k395 hu p4 p5 p11
   let p13:=fun hu=>k190 hu p6
   let p14:=nn (fun hu=>k58 hu p11 p13)
   let p15:=fun hu=>k292 p14 hu
   let p16:=nn (fun hu=>k84 p15 hu p12)
   let p17:=fun hu=>k195 hu a3
   let p18:=fun hu=>k570 hu p12 p5 p17
   let p19:=fun hu=>k338 hu p6
   let p20:=nn (fun hu=>k387 p16 p18 hu p19)
   let p21:=fun hu=>k61 p20 hu
   let p22:=fun hu=>k281 hu p20
   let p23:=fun hu=>k143 hu a3
   let p24:=nn (fun hu=>k580 p6 hu p23 a0)
   let p25:=fun hu=>k231 p24 hu
   let p26:=nn (fun hu=>k92 p25 hu a1)
   let p27:=fun hu=>k269 hu p26
   let p28:=fun hu=>k279 hu p6
   let p29:=nn (fun hu=>k21 hu p27 p28)
   let p30:=fun hu=>k211 hu p29
   let p31:=fun hu=>k695 hu a0 a1 a2 a3
   let p32:=fun hu=>k241 hu p16
   let p33:=nn (fun hu=>k41 p18 p32 hu)
   let p34:=fun hu=>k147 p33 hu
   let p35:=fun hu=>k198 hu p16
   let p36:=fun hu=>k687 hu a1 a2 a3
   let p37:=fun hu=>k628 hu p36 a0
   let p38:=fun hu=>k693 hu p36 a1 p37 a3
   let p39:=fun hu=>k696 hu p34 p35 p11 p27 p38 a3
   let p40:=nn (fun hu=>k85 hu p39 a0)
   let p41:=fun hu=>k170 hu p40
   let p42:=fun hu=>k96 hu p6
   let p43:=fun hu=>k488 hu p31 p41 p42
   let p44:=fun hu=>k161 hu p40
   k522 p12 p21 p22 p30 p43 p36 p5 p37 a3 p44 p31
  have k698:c 44 ≠ 2 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k687 hu a0 a1 a2
   let p1:=nn (fun hu=>k697 hu a0 a1 a2)
   let p2:=fun hu=>k236 hu p1
   let p3:=fun hu=>k433 p2 hu
   let p4:=nn (fun hu=>k486 p1 hu p3)
   let p5:=fun hu=>k248 p4 hu
   let p6:=nn (fun hu=>k30 p0 hu p5)
   let p7:=fun hu=>k116 hu p1
   let p8:=nn (fun hu=>k649 p7 hu)
   let p9:=fun hu=>k111 p8 hu
   let p10:=fun hu=>k223 hu a2
   let p11:=nn (fun hu=>k8 hu p10 a1)
   let p12:=fun hu=>k125 p11 hu
   let p13:=nn (fun hu=>k648 p12 hu)
   let p14:=fun hu=>k207 p13 hu
   let p15:=nn (fun hu=>k89 p9 hu p14)
   k134 p6 p15
  have k699:c 42 = 2 → c 14 ≠ 0 → c 43 ≠ 2 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k236 hu a0
   let p1:=fun hu=>k433 p0 hu
   let p2:=nn (fun hu=>k486 a0 hu p1)
   let p3:=fun hu=>k248 p2 hu
   let p4:=nn (fun hu=>k30 a1 hu p3)
   let p5:=fun hu=>k116 hu a0
   let p6:=nn (fun hu=>k649 p5 hu)
   let p7:=fun hu=>k111 p6 hu
   let p8:=nn (fun hu=>k89 p7 hu a2)
   k134 p4 p8
  have k700:c 14 = 1 → c 42 ≠ 2 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k195 hu a3
   let p1:=fun hu=>k223 hu a3
   let p2:=nn (fun hu=>k8 hu p1 a2)
   let p3:=fun hu=>k108 p2 hu
   let p4:=fun hu=>k354 hu a0
   let p5:=fun hu=>k247 hu a0
   let p6:=fun hu=>k544 p5 hu
   let p7:=nn (fun hu=>k85 hu p6 a1)
   let p8:=fun hu=>k170 hu p7
   let p9:=fun hu=>k651 hu p8 a1
   let p10:=fun hu=>k31 hu a0
   let p11:=nn (fun hu=>k692 p4 hu p9 a1 p10 a2 a3)
   let p12:=fun hu=>k174 hu p11
   let p13:=nn (fun hu=>k647 hu p12)
   let p14:=fun hu=>k300 hu p13
   let p15:=fun hu=>k125 p2 hu
   let p16:=nn (fun hu=>k648 p15 hu)
   let p17:=fun hu=>k272 hu p16
   let p18:=nn (fun hu=>k12 p14 hu p17)
   let p19:=fun hu=>k201 p18 hu
   let p20:=nn (fun hu=>k76 p3 p19 hu)
   let p21:=fun hu=>k129 hu p20
   let p22:=nn (fun hu=>k44 hu p0 p21)
   let p23:=fun hu=>k165 p18 hu
   let p24:=fun hu=>k395 hu p17 p3 p23
   let p25:=fun hu=>k570 hu p24 p3 p0
   let p26:=fun hu=>k691 hu p4 a3 p10 p2
   let p27:=nn (fun hu=>k596 hu p25 p1 a0 p7 p26)
   let p28:=fun hu=>k159 hu p27
   let p29:=nn (fun hu=>k437 p11 hu p9)
   let p30:=fun hu=>k249 hu p29
   let p31:=nn (fun hu=>k35 p30 hu p9)
   let p32:=fun hu=>k209 p31 hu
   let p33:=nn (fun hu=>k46 p8 p32 hu)
   let p34:=fun hu=>k216 p33 hu
   let p35:=nn (fun hu=>k69 hu p28 p34)
   k175 p22 p35
  have k701:c 16 ≠ 2 → c 14 ≠ 0 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k223 hu a3
   let p1:=nn (fun hu=>k8 hu p0 a2)
   let p2:=fun hu=>k125 p1 hu
   let p3:=nn (fun hu=>k648 p2 hu)
   let p4:=fun hu=>k207 p3 hu
   let p5:=fun hu=>k699 hu a1 p4
   let p6:=fun hu=>k700 hu p5 a2 a3
   let p7:=nn (fun hu=>k30 a1 p6 hu)
   let p8:=fun hu=>k355 hu p7
   let p9:=nn (fun hu=>k698 hu a2 a3)
   let p10:=fun hu=>k270 hu p9
   let p11:=nn (fun hu=>k585 a3 hu p7)
   let p12:=fun hu=>k360 hu p11
   let p13:=fun hu=>k638 a3 a1 p4 hu p8 p10 p12
   let p14:=nn (fun hu=>k692 p13 hu a0 p5 a1 a2 a3)
   let p15:=nn (fun hu=>k626 p3 p14 p8 hu a3)
   let p16:=fun hu=>k146 hu p15
   let p17:=nn (fun hu=>k4 hu p13 p8)
   let p18:=fun hu=>k313 p17 hu
   let p19:=fun hu=>k162 p15 hu
   let p20:=nn (fun hu=>k85 hu p19 p5)
   let p21:=fun hu=>k170 hu p20
   let p22:=fun hu=>k351 hu a3
   let p23:=nn (fun hu=>k686 p9 hu p22)
   let p24:=fun hu=>k325 p23 hu
   let p25:=fun hu=>k488 hu a0 p21 p24
   let p26:=fun hu=>k143 hu a3
   let p27:=fun hu=>k519 hu p5 p16 p18 p8 p25 p26
   let p28:=fun hu=>k195 hu a3
   let p29:=fun hu=>k272 hu p3
   let p30:=fun hu=>k108 p1 hu
   let p31:=fun hu=>k174 hu p14
   let p32:=nn (fun hu=>k647 hu p31)
   let p33:=fun hu=>k300 hu p32
   let p34:=nn (fun hu=>k12 p33 hu p29)
   let p35:=fun hu=>k165 p34 hu
   let p36:=fun hu=>k395 hu p29 p30 p35
   let p37:=fun hu=>k520 hu p16 p36 p30
   k44 p27 p28 p37
  have k702:c 14 ≠ 0 → c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k701 hu a0 a1 a2)
   let p1:=fun hu=>k36 hu p0
   let p2:=fun hu=>k251 p0 hu
   let p3:=fun hu=>k392 hu p1 p2
   let p4:=fun hu=>k154 p0 hu
   let p5:=nn (fun hu=>k649 p4 hu)
   let p6:=fun hu=>k114 p5 hu
   let p7:=fun hu=>k223 hu a2
   let p8:=nn (fun hu=>k8 hu p7 a1)
   let p9:=fun hu=>k125 p8 hu
   let p10:=nn (fun hu=>k648 p9 hu)
   let p11:=fun hu=>k207 p10 hu
   let p12:=fun hu=>k699 hu a0 p11
   let p13:=nn (fun hu=>k85 p6 hu p12)
   let p14:=fun hu=>k700 hu p12 a1 a2
   let p15:=nn (fun hu=>k30 a0 p14 hu)
   let p16:=fun hu=>k122 p8 hu
   let p17:=fun hu=>k571 p13 p15 p16 hu
   let p18:=fun hu=>k111 p5 hu
   let p19:=fun hu=>k422 hu a1 p18
   let p20:=nn (fun hu=>k37 p16 p19 hu)
   let p21:=fun hu=>k355 hu p15
   let p22:=fun hu=>k162 hu p13
   let p23:=fun hu=>k625 p20 p16 hu p21 p22 a2
   k94 p3 p17 p23
  have k703:c 4 ≠ 2 → c 31 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k702 hu a0 a1)
   let p1:=fun hu=>k353 hu p0
   let p2:=fun hu=>k133 p0 hu
   let p3:=fun hu=>k422 hu a0 p2
   let p4:=fun hu=>k223 hu a1
   let p5:=nn (fun hu=>k8 hu p4 a0)
   let p6:=fun hu=>k125 p5 hu
   let p7:=nn (fun hu=>k648 p6 hu)
   let p8:=fun hu=>k272 hu p7
   let p9:=fun hu=>k108 p5 hu
   let p10:=nn (fun hu=>k698 hu a0 a1)
   let p11:=fun hu=>k351 hu a1
   let p12:=nn (fun hu=>k686 p10 hu p11)
   let p13:=fun hu=>k325 p12 hu
   let p14:=fun hu=>k31 p0 hu
   let p15:=fun hu=>k246 hu p0
   let p16:=fun hu=>k526 hu p15
   let p17:=fun hu=>k618 a1 p14 hu p11 p16
   let p18:=nn (fun hu=>k94 p13 p17 hu)
   let p19:=fun hu=>k174 hu p18
   let p20:=nn (fun hu=>k647 hu p19)
   let p21:=fun hu=>k300 hu p20
   let p22:=nn (fun hu=>k12 p21 hu p8)
   let p23:=fun hu=>k165 p22 hu
   let p24:=fun hu=>k395 hu p8 p9 p23
   let p25:=fun hu=>k195 hu a1
   let p26:=fun hu=>k570 hu p24 p9 p25
   let p27:=fun hu=>k122 p5 hu
   let p28:=fun hu=>k338 hu p18
   let p29:=fun hu=>k270 hu p10
   let p30:=fun hu=>k227 hu p18
   let p31:=fun hu=>k190 hu p18
   let p32:=fun hu=>k262 p0 hu
   let p33:=fun hu=>k138 hu p10
   let p34:=nn (fun hu=>k470 p3 p24 p26 p27 p4 hu p21 p28 p29 p30 p31 p32 p33)
   let p35:=fun hu=>k341 hu p34
   let p36:=nn (fun hu=>k4 p1 hu p35)
   let p37:=nn (fun hu=>k404 p18 p9 p8 p26 p35 hu)
   k156 p36 p37
  have k704:c 46 ≠ 0 → c 19 = 2 → c 32 = 2 → c 14 = 0 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k230 hu a1
   let p1:=fun hu=>k68 hu a2
   let p2:=fun hu=>k353 hu a3
   let p3:=fun hu=>k276 a2 hu
   let p4:=fun hu=>k133 a3 hu
   let p5:=fun hu=>k223 hu a4
   let p6:=fun hu=>k351 hu a4
   let p7:=nn (fun hu=>k608 hu p3 p1 p4 p5 p6)
   let p8:=fun hu=>k246 hu a3
   let p9:=fun hu=>k526 hu p8
   let p10:=fun hu=>k657 hu p2 p7 a0 p9 p3 a4
   let p11:=fun hu=>k31 a3 hu
   let p12:=fun hu=>k618 a4 p11 hu p6 p9
   let p13:=nn (fun hu=>k94 a0 p12 hu)
   let p14:=fun hu=>k627 p13 hu p10 a4
   let p15:=nn (fun hu=>k78 hu p10 p14)
   let p16:=fun hu=>k592 a1 p0 p1 hu p15 a0
   let p17:=nn (fun hu=>k650 hu p16)
   let p18:=fun hu=>k284 hu p17
   let p19:=fun hu=>k327 hu p13
   let p20:=nn (fun hu=>k72 hu p18 p19)
   let p21:=fun hu=>k227 hu p13
   let p22:=fun hu=>k417 hu p0 p21 p2 p10
   let p23:=fun hu=>k362 hu a2
   let p24:=nn (fun hu=>k17 hu p22 p23)
   let p25:=fun hu=>k211 p24 hu
   let p26:=fun hu=>k279 hu p13
   let p27:=nn (fun hu=>k21 p25 hu p26)
   let p28:=fun hu=>k269 p27 hu
   let p29:=nn (fun hu=>k92 hu p28 p3)
   k231 p20 p29
  have k705:c 5 = 1 → c 28 ≠ 1 → c 17 ≠ 0 → c 14 = 0 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k703 hu a4)
   let p1:=fun hu=>k10 hu p0
   let p2:=fun hu=>k201 a0 hu
   let p3:=fun hu=>k110 p0 hu
   let p4:=nn (fun hu=>k76 hu p2 p3)
   let p5:=fun hu=>k223 hu a4
   let p6:=fun hu=>k64 hu a4
   let p7:=nn (fun hu=>k414 p4 hu p5 p6)
   let p8:=fun hu=>k262 a3 hu
   let p9:=fun hu=>k124 p0 hu
   let p10:=nn (fun hu=>k37 a2 hu p9)
   let p11:=fun hu=>k186 p10 hu
   let p12:=nn (fun hu=>k67 p8 p11 hu)
   let p13:=nn (fun hu=>k704 hu p7 p12 a3 a4)
   let p14:=fun hu=>k513 hu p2 p13
   let p15:=fun hu=>k15 a0 hu
   let p16:=nn (fun hu=>k685 p1 hu p14 a4 p15)
   let p17:=fun hu=>k145 p16 hu
   let p18:=fun hu=>k31 a3 hu
   let p19:=fun hu=>k362 hu p12
   let p20:=fun hu=>k13 hu a0
   let p21:=fun hu=>k411 hu p3 p20 a1
   let p22:=nn (fun hu=>k84 p21 hu p14)
   let p23:=fun hu=>k198 hu p22
   let p24:=fun hu=>k336 hu p13
   let p25:=nn (fun hu=>k510 p16 p14 hu p24)
   let p26:=fun hu=>k281 hu p25
   let p27:=fun hu=>k66 a4 hu
   let p28:=fun hu=>k537 hu p18 p19 p23 p26 a1 p1 p27 p8
   let p29:=nn (fun hu=>k78 p17 hu p28)
   let p30:=fun hu=>k159 hu p29
   let p31:=fun hu=>k177 p7 hu
   let p32:=nn (fun hu=>k69 hu p30 p31)
   let p33:=fun hu=>k214 hu p32
   let p34:=fun hu=>k126 p0 hu
   let p35:=nn (fun hu=>k648 hu p34)
   let p36:=nn (fun hu=>k402 p35 p5 a2 hu)
   let p37:=fun hu=>k113 hu p36
   let p38:=nn (fun hu=>k649 p37 hu)
   let p39:=fun hu=>k152 hu p38
   let p40:=nn (fun hu=>k392 p13 p39 hu)
   let p41:=fun hu=>k251 hu p40
   let p42:=nn (fun hu=>k35 p39 hu p41)
   let p43:=fun hu=>k209 p42 hu
   let p44:=fun hu=>k246 hu a3
   let p45:=fun hu=>k526 hu p44
   let p46:=fun hu=>k162 p29 hu
   let p47:=nn (fun hu=>k85 p45 p46 hu)
   let p48:=fun hu=>k172 hu p47
   k46 p33 p43 p48
  have k706:c 28 ≠ 1 → c 17 ≠ 0 → c 14 = 0 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k703 hu a3)
   let p1:=fun hu=>k110 p0 hu
   let p2:=fun hu=>k126 p0 hu
   let p3:=nn (fun hu=>k648 hu p2)
   let p4:=fun hu=>k271 hu p3
   let p5:=fun hu=>k411 hu p1 p4 a0
   let p6:=fun hu=>k223 hu a3
   let p7:=fun hu=>k64 hu a3
   let p8:=fun hu=>k195 hu a3
   let p9:=fun hu=>k705 hu a0 a1 a2 a3
   let p10:=nn (fun hu=>k12 p4 p9 hu)
   let p11:=fun hu=>k301 p10 hu
   let p12:=nn (fun hu=>k647 hu p11)
   let p13:=fun hu=>k173 p12 hu
   let p14:=fun hu=>k262 a2 hu
   let p15:=fun hu=>k124 p0 hu
   let p16:=nn (fun hu=>k37 a1 hu p15)
   let p17:=fun hu=>k186 p16 hu
   let p18:=nn (fun hu=>k67 p14 p17 hu)
   let p19:=fun hu=>k704 p13 hu p18 a2 a3
   let p20:=nn (fun hu=>k44 hu p8 p19)
   let p21:=fun hu=>k228 hu p20
   let p22:=fun hu=>k415 hu p1 p6 p7 p21
   let p23:=nn (fun hu=>k84 p5 p22 hu)
   let p24:=fun hu=>k242 hu p23
   let p25:=fun hu=>k31 a2 hu
   let p26:=fun hu=>k351 hu a3
   let p27:=fun hu=>k246 hu a2
   let p28:=fun hu=>k526 hu p27
   let p29:=fun hu=>k618 a3 p25 hu p26 p28
   let p30:=nn (fun hu=>k94 p13 p29 hu)
   let p31:=fun hu=>k227 hu p30
   let p32:=fun hu=>k353 hu a2
   let p33:=fun hu=>k276 p18 hu
   let p34:=fun hu=>k657 hu p32 p0 p13 p28 p33 a3
   let p35:=fun hu=>k417 hu p24 p31 p32 p34
   let p36:=fun hu=>k362 hu p18
   let p37:=nn (fun hu=>k17 hu p35 p36)
   let p38:=fun hu=>k211 p37 hu
   let p39:=fun hu=>k279 hu p30
   let p40:=nn (fun hu=>k21 p38 hu p39)
   let p41:=fun hu=>k269 p40 hu
   let p42:=nn (fun hu=>k92 hu p41 p33)
   let p43:=fun hu=>k231 hu p42
   let p44:=fun hu=>k327 hu p30
   let p45:=nn (fun hu=>k72 p43 hu p44)
   let p46:=fun hu=>k284 p45 hu
   let p47:=nn (fun hu=>k650 p46 hu)
   let p48:=fun hu=>k259 hu p47
   let p49:=fun hu=>k143 hu a3
   let p50:=nn (fun hu=>k26 p48 p49 hu)
   let p51:=fun hu=>k175 p20 hu
   let p52:=fun hu=>k591 p30 hu p47
   let p53:=nn (fun hu=>k69 p51 p52 hu)
   k239 p50 p53
  have k707:c 50 = 0 → c 33 ≠ 0 → c 46 = 2 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k259 hu a0
   let p1:=nn (fun hu=>k26 p0 a3 hu)
   let p2:=fun hu=>k591 a2 hu a0
   let p3:=nn (fun hu=>k69 a1 p2 hu)
   k239 p1 p3
  have k708:c 17 ≠ 0 → c 14 = 0 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k195 hu a2
   let p1:=nn (fun hu=>k703 hu a2)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k648 hu p2)
   let p4:=fun hu=>k271 hu p3
   let p5:=nn (fun hu=>k706 hu a0 a1 a2)
   let p6:=fun hu=>k165 hu p5
   let p7:=nn (fun hu=>k12 p4 p6 hu)
   let p8:=fun hu=>k301 p7 hu
   let p9:=nn (fun hu=>k647 hu p8)
   let p10:=fun hu=>k173 p9 hu
   let p11:=fun hu=>k262 a1 hu
   let p12:=fun hu=>k124 p1 hu
   let p13:=nn (fun hu=>k37 a0 hu p12)
   let p14:=fun hu=>k186 p13 hu
   let p15:=nn (fun hu=>k67 p11 p14 hu)
   let p16:=fun hu=>k704 p10 hu p15 a1 a2
   let p17:=nn (fun hu=>k44 hu p0 p16)
   let p18:=fun hu=>k175 p17 hu
   let p19:=fun hu=>k31 a1 hu
   let p20:=fun hu=>k351 hu a2
   let p21:=fun hu=>k246 hu a1
   let p22:=fun hu=>k526 hu p21
   let p23:=fun hu=>k618 a2 p19 hu p20 p22
   let p24:=nn (fun hu=>k94 p10 p23 hu)
   let p25:=fun hu=>k143 hu a2
   let p26:=fun hu=>k707 hu p18 p24 p25
   let p27:=nn (fun hu=>k650 hu p26)
   let p28:=fun hu=>k284 hu p27
   let p29:=fun hu=>k327 hu p24
   let p30:=nn (fun hu=>k72 hu p28 p29)
   let p31:=fun hu=>k231 p30 hu
   let p32:=fun hu=>k276 p15 hu
   let p33:=nn (fun hu=>k92 p31 hu p32)
   let p34:=fun hu=>k269 hu p33
   let p35:=fun hu=>k279 hu p24
   let p36:=nn (fun hu=>k21 hu p34 p35)
   let p37:=fun hu=>k211 hu p36
   let p38:=fun hu=>k362 hu p15
   let p39:=nn (fun hu=>k17 p37 hu p38)
   let p40:=fun hu=>k317 p39 hu
   let p41:=fun hu=>k227 hu p24
   let p42:=fun hu=>k353 hu a1
   let p43:=fun hu=>k657 hu p42 p1 p10 p22 p32 a2
   let p44:=nn (fun hu=>k417 p39 hu p41 p42 p43)
   let p45:=fun hu=>k291 p44 hu
   let p46:=fun hu=>k110 p1 hu
   let p47:=fun hu=>k500 hu p40 p45 p4 p46 p10
   let p48:=fun hu=>k293 p5 hu
   let p49:=fun hu=>k242 p44 hu
   k84 p47 p48 p49
  have k709:c 46 ≠ 0 → c 14 = 0 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k353 hu a1
   let p1:=nn (fun hu=>k703 hu a2)
   let p2:=fun hu=>k246 hu a1
   let p3:=fun hu=>k526 hu p2
   let p4:=nn (fun hu=>k708 hu a1 a2)
   let p5:=fun hu=>k178 p4 hu
   let p6:=fun hu=>k351 hu a2
   let p7:=nn (fun hu=>k53 p5 p6 hu)
   let p8:=fun hu=>k138 p7 hu
   let p9:=fun hu=>k657 hu p0 p1 a0 p3 p8 a2
   let p10:=fun hu=>k31 a1 hu
   let p11:=fun hu=>k618 a2 p10 hu p6 p3
   let p12:=nn (fun hu=>k94 a0 p11 hu)
   let p13:=fun hu=>k627 p12 hu p9 a2
   let p14:=nn (fun hu=>k78 hu p9 p13)
   let p15:=fun hu=>k158 hu p14
   let p16:=fun hu=>k143 hu a2
   let p17:=fun hu=>k707 hu p15 p12 p16
   let p18:=nn (fun hu=>k650 hu p17)
   let p19:=fun hu=>k284 hu p18
   let p20:=fun hu=>k327 hu p12
   let p21:=nn (fun hu=>k72 hu p19 p20)
   let p22:=fun hu=>k231 p21 hu
   let p23:=nn (fun hu=>k92 p22 hu p8)
   let p24:=fun hu=>k269 hu p23
   let p25:=fun hu=>k279 hu p12
   let p26:=nn (fun hu=>k21 hu p24 p25)
   let p27:=fun hu=>k211 hu p26
   let p28:=nn (fun hu=>k533 p4 hu p22 p6)
   let p29:=fun hu=>k362 hu p28
   let p30:=nn (fun hu=>k17 p27 hu p29)
   let p31:=fun hu=>k317 p30 hu
   let p32:=fun hu=>k227 hu p12
   let p33:=nn (fun hu=>k417 p30 hu p32 p0 p9)
   let p34:=fun hu=>k291 p33 hu
   let p35:=fun hu=>k126 p1 hu
   let p36:=nn (fun hu=>k648 hu p35)
   let p37:=fun hu=>k271 hu p36
   let p38:=fun hu=>k110 p1 hu
   let p39:=fun hu=>k500 hu p31 p34 p37 p38 a0
   let p40:=fun hu=>k223 hu a2
   let p41:=fun hu=>k64 hu a2
   let p42:=fun hu=>k145 hu p14
   let p43:=fun hu=>k415 hu p38 p40 p41 p42
   let p44:=fun hu=>k242 p33 hu
   k84 p39 p43 p44
  have k710:c 14 = 0 → c 31 = 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k703 hu a1)
   let p1:=fun hu=>k10 hu p0
   let p2:=nn (fun hu=>k709 hu a0 a1)
   let p3:=fun hu=>k173 hu p2
   let p4:=nn (fun hu=>k647 p3 hu)
   let p5:=fun hu=>k301 hu p4
   let p6:=fun hu=>k511 hu p1 p5
   let p7:=fun hu=>k513 hu p6 p2
   let p8:=nn (fun hu=>k685 p1 hu p7 a1 p5)
   let p9:=fun hu=>k145 p8 hu
   let p10:=fun hu=>k353 hu a0
   let p11:=fun hu=>k336 hu p2
   let p12:=nn (fun hu=>k510 p8 p7 hu p11)
   let p13:=fun hu=>k314 hu p12
   let p14:=nn (fun hu=>k4 p10 p13 hu)
   let p15:=fun hu=>k157 p14 hu
   let p16:=nn (fun hu=>k78 p9 hu p15)
   let p17:=fun hu=>k159 hu p16
   let p18:=fun hu=>k110 p0 hu
   let p19:=nn (fun hu=>k76 hu p6 p18)
   let p20:=fun hu=>k223 hu a1
   let p21:=fun hu=>k64 hu a1
   let p22:=nn (fun hu=>k414 p19 hu p20 p21)
   let p23:=fun hu=>k177 p22 hu
   let p24:=nn (fun hu=>k69 hu p17 p23)
   let p25:=fun hu=>k214 hu p24
   let p26:=nn (fun hu=>k527 p2 p9 a0 hu a1)
   let p27:=fun hu=>k113 hu p26
   let p28:=nn (fun hu=>k649 p27 hu)
   let p29:=fun hu=>k152 hu p28
   let p30:=fun hu=>k220 hu p2
   let p31:=nn (fun hu=>k646 p30 hu)
   let p32:=fun hu=>k306 p31 hu
   let p33:=nn (fun hu=>k35 p29 hu p32)
   let p34:=fun hu=>k209 p33 hu
   let p35:=fun hu=>k246 hu a0
   let p36:=fun hu=>k526 hu p35
   let p37:=fun hu=>k162 p16 hu
   let p38:=nn (fun hu=>k85 p36 p37 hu)
   let p39:=fun hu=>k172 hu p38
   k46 p25 p34 p39
  have k711:c 20 ≠ 2 → c 42 ≠ 0 → c 48 ≠ 2 → c 20 ≠ 0 → c 46 = 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k681 a0 hu a4 a1
   let p1:=nn (fun hu=>k46 a3 hu a0)
   let p2:=fun hu=>k334 p1 hu
   k99 p0 p2 a2
  have k712:c 43 ≠ 2 → c 46 = 0 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k703 hu a2)
   let p1:=fun hu=>k126 p0 hu
   let p2:=nn (fun hu=>k648 hu p1)
   let p3:=fun hu=>k223 hu a2
   let p4:=nn (fun hu=>k402 p2 p3 hu a0)
   let p5:=fun hu=>k10 hu p0
   let p6:=fun hu=>k173 hu a1
   let p7:=nn (fun hu=>k647 p6 hu)
   let p8:=fun hu=>k301 hu p7
   let p9:=fun hu=>k511 hu p5 p8
   let p10:=fun hu=>k513 hu p9 a1
   let p11:=nn (fun hu=>k685 p5 hu p10 a2 p8)
   let p12:=fun hu=>k145 p11 hu
   let p13:=nn (fun hu=>k630 hu a0 p12 a1 a2)
   k38 p4 p13
  have k713:c 33 = 0 → c 46 = 0 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k712 hu a1 a2)
   let p1:=fun hu=>k710 hu a2
   let p2:=nn (fun hu=>k628 p0 p1 hu)
   let p3:=fun hu=>k172 hu p2
   let p4:=fun hu=>k87 hu p2
   let p5:=fun hu=>k64 hu a2
   let p6:=fun hu=>k195 hu a2
   let p7:=nn (fun hu=>k374 a0 p5 p6 hu)
   let p8:=fun hu=>k345 p7 hu
   let p9:=fun hu=>k214 hu a0
   k711 p3 p4 p8 p9 a1
  have k714:c 46 = 0 → c 31 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k713 hu a0 a1
   let p1:=nn (fun hu=>k703 hu a1)
   let p2:=fun hu=>k10 hu p1
   let p3:=fun hu=>k173 hu a0
   let p4:=nn (fun hu=>k647 p3 hu)
   let p5:=fun hu=>k301 hu p4
   let p6:=fun hu=>k511 hu p2 p5
   let p7:=fun hu=>k513 hu p6 a0
   let p8:=nn (fun hu=>k685 p2 hu p7 a1 p5)
   let p9:=fun hu=>k145 p8 hu
   let p10:=nn (fun hu=>k712 hu a0 a1)
   let p11:=fun hu=>k710 hu a1
   let p12:=nn (fun hu=>k628 p10 p11 hu)
   let p13:=fun hu=>k163 hu p12
   let p14:=nn (fun hu=>k78 p9 hu p13)
   let p15:=fun hu=>k159 hu p14
   let p16:=fun hu=>k110 p1 hu
   let p17:=nn (fun hu=>k76 hu p6 p16)
   let p18:=fun hu=>k223 hu a1
   let p19:=fun hu=>k64 hu a1
   let p20:=nn (fun hu=>k414 p17 hu p18 p19)
   let p21:=fun hu=>k177 p20 hu
   k69 p0 p15 p21
  have k715:c 39 = 1 → c 42 = 2 → c 33 ≠ 0 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k703 hu a3)
   let p1:=fun hu=>k64 hu a3
   let p2:=fun hu=>k223 hu a3
   let p3:=fun hu=>k714 hu a3
   let p4:=fun hu=>k159 hu a0
   let p5:=nn (fun hu=>k69 a2 p4 hu)
   let p6:=fun hu=>k239 hu p5
   let p7:=nn (fun hu=>k497 p0 a0 p1 p2 p3 hu p6)
   let p8:=fun hu=>k360 p7 hu
   let p9:=fun hu=>k710 hu a3
   let p10:=fun hu=>k236 hu a1
   let p11:=fun hu=>k433 p10 hu
   let p12:=nn (fun hu=>k486 a1 hu p11)
   let p13:=fun hu=>k248 p12 hu
   let p14:=nn (fun hu=>k30 p9 hu p13)
   let p15:=fun hu=>k263 p14 hu
   let p16:=nn (fun hu=>k67 p8 p15 hu)
   let p17:=fun hu=>k339 hu p7
   let p18:=fun hu=>k87 hu a1
   let p19:=nn (fun hu=>k657 a0 p17 p0 p3 p18 hu a3)
   k276 p16 p19
  have k716:c 46 = 2 → c 8 ≠ 0 → c 44 ≠ 2 → c 35 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k327 hu a0
   let p1:=nn (fun hu=>k72 hu a3 p0)
   let p2:=fun hu=>k231 p1 hu
   let p3:=fun hu=>k279 hu a0
   let p4:=nn (fun hu=>k21 a1 hu p3)
   let p5:=fun hu=>k269 p4 hu
   k92 p2 p5 a2
  have k717:c 46 = 1 → c 39 = 0 → c 2 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k703 hu a3)
   let p1:=fun hu=>k110 p0 hu
   let p2:=fun hu=>k223 hu a3
   let p3:=fun hu=>k64 hu a3
   let p4:=fun hu=>k337 hu a0
   let p5:=nn (fun hu=>k605 a1 p1 hu p2 p3 a2 p4)
   let p6:=fun hu=>k126 p0 hu
   let p7:=nn (fun hu=>k648 hu p6)
   let p8:=fun hu=>k271 hu p7
   let p9:=fun hu=>k189 hu a0
   k411 p5 p1 p8 p9
  have k718:c 7 = 1 → c 11 ≠ 2 → c 29 ≠ 2 → c 41 ≠ 1 → c 2 ≠ 0 → c 39 ≠ 1 → c 31 = 1 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k417 a0 hu a1 a4 a5)
   let p1:=fun hu=>k242 p0 hu
   let p2:=nn (fun hu=>k84 hu a3 p1)
   let p3:=fun hu=>k317 a0 hu
   let p4:=nn (fun hu=>k703 hu a6)
   let p5:=fun hu=>k10 hu p4
   let p6:=fun hu=>k43 hu p0
   let p7:=nn (fun hu=>k685 p5 p6 p1 a6 hu)
   let p8:=fun hu=>k14 hu p7
   let p9:=fun hu=>k110 p4 hu
   let p10:=fun hu=>k714 hu a6
   k500 p2 p3 a2 p8 p9 p10
  have k719:c 42 = 2 → c 33 ≠ 0 → c 31 = 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k714 hu a2
   let p1:=fun hu=>k715 hu a0 a1 a2
   let p2:=fun hu=>k163 hu a0
   let p3:=nn (fun hu=>k78 hu p1 p2)
   let p4:=fun hu=>k710 hu a2
   let p5:=fun hu=>k236 hu a0
   let p6:=fun hu=>k433 p5 hu
   let p7:=nn (fun hu=>k486 a0 hu p6)
   let p8:=fun hu=>k248 p7 hu
   let p9:=nn (fun hu=>k30 p4 hu p8)
   let p10:=fun hu=>k354 hu p9
   let p11:=fun hu=>k717 hu p3 p10 a2
   let p12:=nn (fun hu=>k94 p0 p11 hu)
   let p13:=fun hu=>k227 hu p12
   let p14:=fun hu=>k155 hu p3
   let p15:=nn (fun hu=>k4 p14 p10 hu)
   let p16:=fun hu=>k315 p15 hu
   let p17:=nn (fun hu=>k703 hu a2)
   let p18:=fun hu=>k110 p17 hu
   let p19:=fun hu=>k223 hu a2
   let p20:=fun hu=>k64 hu a2
   let p21:=fun hu=>k145 hu p3
   let p22:=fun hu=>k415 hu p18 p19 p20 p21
   let p23:=fun hu=>k718 hu p13 p16 p22 p14 p1 a2
   let p24:=fun hu=>k341 p15 hu
   let p25:=nn (fun hu=>k17 hu p23 p24)
   let p26:=fun hu=>k211 p25 hu
   let p27:=fun hu=>k360 p25 hu
   let p28:=fun hu=>k263 p9 hu
   let p29:=nn (fun hu=>k67 p27 p28 hu)
   let p30:=fun hu=>k276 p29 hu
   let p31:=fun hu=>k143 hu a2
   let p32:=fun hu=>k707 hu a1 p12 p31
   let p33:=nn (fun hu=>k650 hu p32)
   let p34:=fun hu=>k284 hu p33
   k716 p12 p26 p30 p34
  have k720:c 43 ≠ 2 → c 31 = 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k710 hu a1
   let p1:=nn (fun hu=>k703 hu a1)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k648 hu p2)
   let p4:=fun hu=>k206 p3 hu
   let p5:=nn (fun hu=>k89 p4 hu a0)
   let p6:=fun hu=>k134 hu p5
   let p7:=fun hu=>k223 hu a1
   let p8:=nn (fun hu=>k402 p3 p7 hu a0)
   let p9:=fun hu=>k185 p8 hu
   let p10:=fun hu=>k585 a1 p9 hu
   k30 p0 p6 p10
  have k721:c 31 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k720 hu a0)
   let p1:=fun hu=>k710 hu a0
   let p2:=nn (fun hu=>k628 p0 p1 hu)
   let p3:=nn (fun hu=>k719 p2 hu a0)
   let p4:=fun hu=>k214 hu p3
   let p5:=fun hu=>k172 hu p2
   let p6:=nn (fun hu=>k46 p4 hu p5)
   let p7:=fun hu=>k334 p6 hu
   let p8:=fun hu=>k64 hu a0
   let p9:=fun hu=>k195 hu a0
   let p10:=nn (fun hu=>k374 p3 p8 p9 hu)
   let p11:=fun hu=>k345 p10 hu
   let p12:=nn (fun hu=>k99 hu p7 p11)
   let p13:=fun hu=>k322 hu p12
   let p14:=fun hu=>k714 hu a0
   let p15:=fun hu=>k135 hu p0
   let p16:=nn (fun hu=>k30 p1 hu p15)
   let p17:=fun hu=>k143 hu a0
   let p18:=fun hu=>k87 hu p2
   let p19:=fun hu=>k606 p16 hu p17 p11 p18
   let p20:=nn (fun hu=>k94 p14 p19 hu)
   let p21:=fun hu=>k332 hu p20
   let p22:=nn (fun hu=>k49 p13 hu p21)
   let p23:=fun hu=>k287 p22 hu
   let p24:=nn (fun hu=>k650 p23 hu)
   let p25:=fun hu=>k283 hu p24
   let p26:=fun hu=>k327 hu p20
   let p27:=nn (fun hu=>k72 p25 hu p26)
   let p28:=fun hu=>k232 p27 hu
   let p29:=fun hu=>k351 hu a0
   let p30:=fun hu=>k686 hu p25 p29
   let p31:=nn (fun hu=>k92 hu p28 p30)
   let p32:=fun hu=>k268 hu p31
   let p33:=fun hu=>k158 p3 hu
   let p34:=fun hu=>k163 hu p2
   let p35:=nn (fun hu=>k78 p33 hu p34)
   let p36:=nn (fun hu=>k703 hu a0)
   let p37:=nn (fun hu=>k657 p35 hu p36 p14 p18 p30 a0)
   let p38:=fun hu=>k339 p37 hu
   let p39:=fun hu=>k263 p16 hu
   let p40:=fun hu=>k634 hu p30 p38 p39
   let p41:=fun hu=>k279 hu p20
   k21 p32 p40 p41
  have k722:c 50 = 1 → c 33 ≠ 1 → c 22 ≠ 2 → c 13 ≠ 0 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k260 hu a0
   let p1:=nn (fun hu=>k26 a3 p0 hu)
   let p2:=fun hu=>k239 p1 hu
   let p3:=nn (fun hu=>k69 hu a1 p2)
   let p4:=fun hu=>k214 hu p3
   let p5:=fun hu=>k287 hu a0
   let p6:=nn (fun hu=>k49 hu p5 a2)
   let p7:=fun hu=>k322 p6 hu
   let p8:=fun hu=>k345 p1 hu
   let p9:=nn (fun hu=>k99 p7 hu p8)
   let p10:=fun hu=>k334 hu p9
   k46 p4 p10 a4
  have k723:c 39 = 1 → c 46 = 2 → c 44 ≠ 2 → c 13 ≠ 0 → c 2 ≠ 1 → c 32 ≠ 1 → c 20 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k159 hu a0
   let p1:=fun hu=>k332 hu a1
   let p2:=fun hu=>k722 hu p0 p1 a3 a6
   let p3:=nn (fun hu=>k650 p2 hu)
   let p4:=fun hu=>k283 hu p3
   let p5:=fun hu=>k327 hu a1
   let p6:=nn (fun hu=>k72 p4 hu p5)
   let p7:=fun hu=>k232 p6 hu
   let p8:=nn (fun hu=>k92 hu p7 a2)
   let p9:=fun hu=>k268 hu p8
   let p10:=fun hu=>k279 hu a1
   let p11:=nn (fun hu=>k21 p9 hu p10)
   let p12:=nn (fun hu=>k634 p11 a2 hu a5)
   let p13:=fun hu=>k316 p12 hu
   let p14:=fun hu=>k227 hu a1
   let p15:=nn (fun hu=>k24 p13 hu p14)
   let p16:=fun hu=>k281 p15 hu
   let p17:=fun hu=>k339 hu p12
   let p18:=nn (fun hu=>k4 p17 a4 hu)
   let p19:=fun hu=>k315 p18 hu
   let p20:=nn (fun hu=>k59 hu p16 p19)
   let p21:=fun hu=>k289 hu p20
   let p22:=fun hu=>k146 hu a0
   let p23:=fun hu=>k338 hu a1
   let p24:=fun hu=>k387 hu p21 p16 p23
   let p25:=fun hu=>k721 hu
   let p26:=fun hu=>k453 hu p24 a1 p25
   k41 p21 p22 p26
  have k724:c 35 ≠ 0 → c 33 ≠ 0 → c 39 ≠ 1 → c 46 = 2 → c 44 ≠ 2 → c 32 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k327 hu a3
   let p1:=nn (fun hu=>k72 a0 hu p0)
   let p2:=fun hu=>k232 p1 hu
   let p3:=nn (fun hu=>k92 hu p2 a4)
   let p4:=fun hu=>k268 hu p3
   let p5:=fun hu=>k279 hu a3
   let p6:=nn (fun hu=>k21 p4 hu p5)
   let p7:=fun hu=>k721 hu
   let p8:=nn (fun hu=>k623 a3 a1 hu a2 p7 a0)
   let p9:=fun hu=>k281 hu p8
   let p10:=fun hu=>k227 hu a3
   let p11:=nn (fun hu=>k24 hu p9 p10)
   let p12:=fun hu=>k316 hu p11
   k634 p6 a4 p12 a5
  have k725:c 46 = 2 → c 32 = 2 → c 19 ≠ 0 → c 13 ≠ 0 → c 2 ≠ 1 → c 32 ≠ 1 → c 42 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k276 a1 hu
   let p1:=fun hu=>k172 hu a6
   let p2:=fun hu=>k723 hu a0 p0 a3 a4 a5 p1
   let p3:=fun hu=>k163 hu a6
   let p4:=nn (fun hu=>k78 hu p2 p3)
   let p5:=fun hu=>k158 hu p4
   let p6:=nn (fun hu=>k724 hu p5 p2 a0 p0 a5)
   let p7:=fun hu=>k73 p6 hu
   let p8:=nn (fun hu=>k716 a0 hu p0 p7)
   let p9:=fun hu=>k211 hu p8
   let p10:=fun hu=>k362 hu a1
   let p11:=nn (fun hu=>k17 p9 hu p10)
   let p12:=fun hu=>k283 p6 hu
   let p13:=nn (fun hu=>k650 hu p12)
   let p14:=fun hu=>k332 hu a0
   let p15:=nn (fun hu=>k722 p13 hu p14 a3 p1)
   let p16:=fun hu=>k176 hu p15
   let p17:=nn (fun hu=>k44 a2 p16 hu)
   let p18:=fun hu=>k230 hu p17
   let p19:=fun hu=>k227 hu a0
   let p20:=fun hu=>k155 hu p4
   k417 p11 p18 p19 p20 p2
  have k726:c 39 = 0 → c 46 = 1 → c 4 = 2 → c 2 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k717 a1 a0 a3 hu
   let p1:=fun hu=>k224 a2 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k194 hu p2
   let p4:=fun hu=>k145 hu a0
   let p5:=fun hu=>k331 hu a1
   let p6:=fun hu=>k189 hu a1
   let p7:=fun hu=>k168 hu a1
   let p8:=nn (fun hu=>k659 a2 hu a0 p5 p6 p7 p0)
   let p9:=fun hu=>k242 hu p8
   let p10:=nn (fun hu=>k41 p4 hu p9)
   let p11:=fun hu=>k229 p10 hu
   let p12:=fun hu=>k158 hu a0
   let p13:=fun hu=>k126 a2 hu
   let p14:=nn (fun hu=>k648 hu p13)
   let p15:=fun hu=>k271 hu p14
   let p16:=fun hu=>k80 a0 hu
   let p17:=nn (fun hu=>k603 p2 p15 p12 p16 a3 a1 hu)
   let p18:=fun hu=>k238 p17 hu
   let p19:=nn (fun hu=>k69 p12 p18 hu)
   let p20:=fun hu=>k177 hu p19
   k44 p3 p11 p20
  have k727:c 48 ≠ 2 → c 48 ≠ 0 → c 46 = 1 → c 14 = 1 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k99 a1 hu a0)
   let p1:=fun hu=>k344 hu p0
   k606 a3 a2 p1 a0 a4
  have k728:c 46 = 1 → c 4 = 2 → c 14 = 1 → c 42 = 2 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k354 hu a2
   let p1:=fun hu=>k726 hu a0 a1 p0
   let p2:=fun hu=>k163 hu a3
   let p3:=nn (fun hu=>k78 p1 hu p2)
   let p4:=fun hu=>k159 hu p3
   let p5:=fun hu=>k172 hu a3
   let p6:=fun hu=>k87 hu a3
   let p7:=fun hu=>k168 hu a0
   let p8:=fun hu=>k660 p5 hu p6 p7
   let p9:=nn (fun hu=>k727 hu p8 a0 a2 p6)
   let p10:=fun hu=>k324 hu p9
   let p11:=fun hu=>k721 hu
   let p12:=fun hu=>k224 a1 hu
   let p13:=nn (fun hu=>k63 hu p11 p12)
   let p14:=fun hu=>k142 hu p13
   let p15:=fun hu=>k722 hu p4 p10 p14 p5
   let p16:=fun hu=>k331 hu a0
   let p17:=nn (fun hu=>k49 hu p16 p10)
   let p18:=fun hu=>k286 p17 hu
   k650 p15 p18
  have k729:c 46 = 0 → c 4 = 2 → c 5 ≠ 0 → c 4 ≠ 0 → c 42 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k173 hu a0
   let p1:=nn (fun hu=>k647 p0 hu)
   let p2:=fun hu=>k301 hu p1
   let p3:=fun hu=>k511 hu a3 p2
   let p4:=fun hu=>k513 hu p3 a0
   let p5:=fun hu=>k172 hu a4
   let p6:=fun hu=>k87 hu a4
   let p7:=fun hu=>k681 p5 hu a0 p6
   let p8:=fun hu=>k680 hu a0 p6
   let p9:=nn (fun hu=>k99 p7 hu p8)
   let p10:=fun hu=>k323 hu p9
   let p11:=nn (fun hu=>k12 a2 hu p2)
   let p12:=fun hu=>k165 p11 hu
   let p13:=fun hu=>k106 hu p9
   let p14:=fun hu=>k714 a0 hu
   let p15:=fun hu=>k659 a1 p4 hu p10 p12 p13 p14
   let p16:=nn (fun hu=>k711 p5 p6 p8 hu a0)
   let p17:=fun hu=>k214 p16 hu
   let p18:=fun hu=>k224 a1 hu
   let p19:=nn (fun hu=>k63 hu p14 p18)
   let p20:=fun hu=>k142 hu p19
   let p21:=fun hu=>k47 p16 hu
   let p22:=fun hu=>k587 hu p20 p21 p6 a0
   let p23:=nn (fun hu=>k69 p17 hu p22)
   let p24:=fun hu=>k159 p23 hu
   let p25:=fun hu=>k163 hu a4
   k78 p15 p24 p25
  have k730:c 14 = 1 → c 42 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k263 a0 hu
   let p1:=fun hu=>k31 hu a0
   let p2:=nn (fun hu=>k699 a1 p1 hu)
   let p3:=fun hu=>k207 hu p2
   let p4:=nn (fun hu=>k648 hu p3)
   let p5:=fun hu=>k125 hu p4
   let p6:=nn (fun hu=>k8 p5 a2 hu)
   let p7:=fun hu=>k271 hu p4
   let p8:=fun hu=>k729 hu p6 p7 p5 a1
   let p9:=fun hu=>k728 hu p6 a0 a1
   let p10:=nn (fun hu=>k94 p8 p9 hu)
   let p11:=fun hu=>k721 hu
   let p12:=fun hu=>k224 p6 hu
   let p13:=nn (fun hu=>k63 hu p11 p12)
   let p14:=fun hu=>k194 hu p13
   let p15:=fun hu=>k142 hu p13
   let p16:=fun hu=>k354 hu a0
   let p17:=fun hu=>k725 p10 hu p14 p15 p16 p0 a1
   let p18:=nn (fun hu=>k67 hu p0 p17)
   let p19:=fun hu=>k360 hu p18
   let p20:=fun hu=>k185 hu p18
   let p21:=fun hu=>k304 hu p2
   let p22:=nn (fun hu=>k37 p20 hu p21)
   let p23:=fun hu=>k90 hu p2
   let p24:=nn (fun hu=>k452 p22 p23 p11 hu)
   let p25:=fun hu=>k138 p24 hu
   let p26:=fun hu=>k172 hu a1
   let p27:=fun hu=>k723 hu p10 p25 p15 p16 p0 p26
   let p28:=fun hu=>k163 hu a1
   let p29:=nn (fun hu=>k78 hu p27 p28)
   let p30:=fun hu=>k155 hu p29
   let p31:=nn (fun hu=>k4 p30 p16 hu)
   let p32:=fun hu=>k341 p31 hu
   let p33:=nn (fun hu=>k17 p19 hu p32)
   let p34:=fun hu=>k227 hu p10
   let p35:=nn (fun hu=>k417 p33 hu p34 p30 p27)
   let p36:=fun hu=>k158 hu p29
   let p37:=nn (fun hu=>k724 hu p36 p27 p10 p25 p0)
   let p38:=fun hu=>k283 p37 hu
   let p39:=nn (fun hu=>k650 hu p38)
   let p40:=fun hu=>k332 hu p10
   let p41:=nn (fun hu=>k722 p39 hu p40 p15 p26)
   let p42:=fun hu=>k176 hu p41
   let p43:=nn (fun hu=>k44 p14 p42 hu)
   k230 p35 p43
  have k731:c 33 = 1 → c 19 ≠ 0 → c 26 ≠ 0 → c 39 ≠ 1 → c 46 = 2 → c 14 = 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k591 a4 a0 hu
   let p1:=nn (fun hu=>k650 hu p0)
   let p2:=fun hu=>k311 hu p1
   let p3:=nn (fun hu=>k53 a2 p2 hu)
   let p4:=fun hu=>k138 p3 hu
   let p5:=fun hu=>k284 hu p1
   let p6:=nn (fun hu=>k716 a4 hu p4 p5)
   let p7:=fun hu=>k211 hu p6
   let p8:=fun hu=>k176 hu a0
   let p9:=nn (fun hu=>k44 a1 p8 hu)
   let p10:=fun hu=>k230 hu p9
   let p11:=fun hu=>k227 hu a4
   let p12:=fun hu=>k353 hu a5
   let p13:=fun hu=>k417 hu p10 p11 p12 a3
   let p14:=nn (fun hu=>k17 p7 p13 hu)
   let p15:=fun hu=>k262 a5 hu
   let p16:=fun hu=>k327 hu a4
   let p17:=nn (fun hu=>k72 hu p5 p16)
   let p18:=fun hu=>k231 p17 hu
   let p19:=nn (fun hu=>k92 p18 hu p4)
   let p20:=fun hu=>k275 hu p19
   let p21:=nn (fun hu=>k67 p15 p20 hu)
   k362 p14 p21
  have k732:c 4 = 2 → c 39 ≠ 1 → c 46 = 2 → c 14 = 0 → c 42 = 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k710 a3 hu
   let p1:=fun hu=>k224 a0 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=fun hu=>k194 hu p2
   let p4:=fun hu=>k350 hu p2
   let p5:=fun hu=>k731 hu p3 p4 a1 a2 a3
   let p6:=fun hu=>k332 hu a2
   let p7:=fun hu=>k142 hu p2
   let p8:=fun hu=>k172 hu a4
   let p9:=fun hu=>k722 hu p5 p6 p7 p8
   let p10:=nn (fun hu=>k650 p9 hu)
   let p11:=fun hu=>k283 hu p10
   let p12:=fun hu=>k163 hu a4
   let p13:=nn (fun hu=>k78 hu a1 p12)
   let p14:=fun hu=>k158 hu p13
   let p15:=nn (fun hu=>k69 p14 p5 hu)
   let p16:=nn (fun hu=>k389 p15 hu a2 p0 a1)
   let p17:=fun hu=>k239 hu p15
   let p18:=nn (fun hu=>k391 p16 p0 hu p14 a1 p17)
   let p19:=fun hu=>k341 p18 hu
   let p20:=fun hu=>k281 hu p16
   let p21:=fun hu=>k227 hu a2
   let p22:=nn (fun hu=>k24 hu p20 p21)
   let p23:=fun hu=>k316 hu p22
   let p24:=nn (fun hu=>k17 p23 hu p19)
   let p25:=fun hu=>k212 p24 hu
   let p26:=fun hu=>k262 a3 hu
   let p27:=fun hu=>k413 hu p19 p25 p26
   let p28:=fun hu=>k361 p24 hu
   k724 p11 p14 a1 a2 p27 p28
  have k733:c 39 ≠ 1 → c 46 = 2 → c 42 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k730 hu a2 a3
   let p1:=fun hu=>k236 hu a2
   let p2:=fun hu=>k433 p1 hu
   let p3:=nn (fun hu=>k486 a2 hu p2)
   let p4:=fun hu=>k248 p3 hu
   let p5:=nn (fun hu=>k30 hu p0 p4)
   let p6:=fun hu=>k732 hu a0 a1 p5 a2
   let p7:=fun hu=>k116 hu a2
   let p8:=nn (fun hu=>k649 p7 hu)
   let p9:=fun hu=>k111 p8 hu
   let p10:=fun hu=>k422 hu p6 p9
   let p11:=nn (fun hu=>k8 hu a3 p6)
   let p12:=fun hu=>k125 p11 hu
   let p13:=nn (fun hu=>k648 p12 hu)
   let p14:=fun hu=>k272 hu p13
   let p15:=fun hu=>k108 p11 hu
   let p16:=fun hu=>k174 hu a1
   let p17:=nn (fun hu=>k647 hu p16)
   let p18:=fun hu=>k300 hu p17
   let p19:=nn (fun hu=>k12 p18 hu p14)
   let p20:=fun hu=>k165 p19 hu
   let p21:=fun hu=>k395 hu p14 p15 p20
   let p22:=fun hu=>k163 hu a2
   let p23:=nn (fun hu=>k78 hu a0 p22)
   let p24:=fun hu=>k145 hu p23
   let p25:=fun hu=>k122 p11 hu
   let p26:=fun hu=>k721 hu
   let p27:=fun hu=>k158 hu p23
   let p28:=fun hu=>k222 p11 hu
   let p29:=nn (fun hu=>k63 p28 p26 hu)
   let p30:=fun hu=>k144 hu p29
   let p31:=nn (fun hu=>k390 hu a1 p26 p27 a0 p30)
   let p32:=nn (fun hu=>k391 p31 p26 hu p27 a0 p30)
   let p33:=fun hu=>k341 p32 hu
   let p34:=fun hu=>k338 hu a1
   let p35:=fun hu=>k279 hu a1
   let p36:=fun hu=>k227 hu a1
   let p37:=fun hu=>k190 hu a1
   let p38:=fun hu=>k262 p5 hu
   let p39:=nn (fun hu=>k37 p25 p10 hu)
   let p40:=fun hu=>k180 p39 hu
   k470 p10 p21 p24 p25 a3 p33 p18 p34 p35 p36 p37 p38 p40
  have k734:c 17 = 2 → c 7 ≠ 2 → c 29 ≠ 2 → c 5 ≠ 0 → c 37 ≠ 2 → c 8 ≠ 2 → c 11 ≠ 2 → c 28 ≠ 2 → c 32 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k40 hu a0
   let p1:=fun hu=>k180 a0 hu
   let p2:=nn (fun hu=>k465 hu a5 a1 p0 a8 p1)
   let p3:=fun hu=>k316 p2 hu
   let p4:=nn (fun hu=>k24 p3 hu a6)
   let p5:=fun hu=>k281 p4 hu
   let p6:=nn (fun hu=>k59 hu p5 a2)
   let p7:=fun hu=>k39 hu a0
   let p8:=fun hu=>k304 a0 hu
   let p9:=fun hu=>k402 hu a9 p7 p8
   let p10:=nn (fun hu=>k648 p9 hu)
   let p11:=fun hu=>k272 hu p10
   let p12:=fun hu=>k124 hu a0
   let p13:=nn (fun hu=>k8 hu a9 p12)
   let p14:=fun hu=>k108 p13 hu
   let p15:=nn (fun hu=>k12 a3 hu p11)
   let p16:=fun hu=>k165 p15 hu
   let p17:=fun hu=>k395 hu p11 p14 p16
   let p18:=nn (fun hu=>k470 p0 p17 hu p7 a9 a1 a3 a4 a5 a6 a7 a8 p1)
   let p19:=nn (fun hu=>k510 p18 p17 p5 hu)
   k139 p6 p19
  have k735:c 4 ≠ 2 → c 17 ≠ 2 → c 43 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k8 hu a3 a0)
   let p1:=fun hu=>k122 p0 hu
   let p2:=fun hu=>k422 hu a0 a2
   k37 p1 p2 a1
  have k736:c 32 ≠ 1 → c 19 ≠ 0 → c 13 ≠ 0 → c 2 ≠ 1 → c 46 = 2 → c 32 ≠ 0 → c 42 = 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k67 a5 a0 hu)
   k725 a4 p0 a1 a2 a3 a0 a6
  have k737:c 46 = 2 → c 42 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k721 hu
   let p1:=fun hu=>k730 hu a1 a2
   let p2:=fun hu=>k236 hu a1
   let p3:=fun hu=>k433 p2 hu
   let p4:=nn (fun hu=>k486 a1 hu p3)
   let p5:=fun hu=>k248 p4 hu
   let p6:=nn (fun hu=>k30 hu p1 p5)
   let p7:=fun hu=>k353 hu p6
   let p8:=nn (fun hu=>k733 hu a0 a1 a2)
   let p9:=fun hu=>k156 hu p8
   let p10:=nn (fun hu=>k4 p7 p9 hu)
   let p11:=fun hu=>k341 p10 hu
   let p12:=fun hu=>k315 p10 hu
   let p13:=fun hu=>k174 hu a0
   let p14:=nn (fun hu=>k647 hu p13)
   let p15:=fun hu=>k300 hu p14
   let p16:=fun hu=>k338 hu a0
   let p17:=fun hu=>k279 hu a0
   let p18:=fun hu=>k227 hu a0
   let p19:=fun hu=>k190 hu a0
   let p20:=fun hu=>k262 p6 hu
   let p21:=fun hu=>k734 hu p11 p12 p15 p16 p17 p18 p19 p20 a2
   let p22:=fun hu=>k116 hu a1
   let p23:=nn (fun hu=>k649 p22 hu)
   let p24:=fun hu=>k111 p23 hu
   let p25:=nn (fun hu=>k735 hu p21 p24 a2)
   let p26:=fun hu=>k224 p25 hu
   let p27:=nn (fun hu=>k63 hu p0 p26)
   let p28:=fun hu=>k194 hu p27
   let p29:=fun hu=>k142 hu p27
   let p30:=nn (fun hu=>k736 hu p28 p29 p9 a0 p20 a1)
   let p31:=fun hu=>k361 hu p30
   let p32:=nn (fun hu=>k17 hu p31 p11)
   let p33:=fun hu=>k316 p32 hu
   let p34:=nn (fun hu=>k24 p33 hu p18)
   let p35:=fun hu=>k281 p34 hu
   let p36:=nn (fun hu=>k59 hu p35 p12)
   let p37:=fun hu=>k289 hu p36
   let p38:=fun hu=>k146 hu p8
   let p39:=fun hu=>k387 hu p37 p35 p16
   let p40:=fun hu=>k453 hu p39 a0 p0
   k41 p37 p38 p40
  have k738:c 13 = 1 → c 48 ≠ 0 → c 22 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k260 a0 hu
   let p1:=nn (fun hu=>k650 p0 hu)
   let p2:=fun hu=>k286 hu p1
   let p3:=fun hu=>k344 a0 hu
   let p4:=nn (fun hu=>k99 a1 p3 hu)
   let p5:=fun hu=>k324 hu p4
   k49 p2 a2 p5
  have k739:c 31 = 0 → c 2 ≠ 1 → c 42 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k8 p0 a3 hu)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k648 hu p2)
   let p4:=fun hu=>k271 hu p3
   let p5:=fun hu=>k163 hu a2
   let p6:=fun hu=>k729 hu p1 p4 p0 a2
   let p7:=fun hu=>k737 hu a2 a3
   let p8:=nn (fun hu=>k94 p6 hu p7)
   let p9:=fun hu=>k87 hu a2
   let p10:=fun hu=>k172 hu a2
   let p11:=fun hu=>k652 hu p9 p10
   let p12:=fun hu=>k168 hu p8
   let p13:=fun hu=>k539 hu p11 p10 p12
   let p14:=fun hu=>k331 hu p8
   let p15:=fun hu=>k738 hu p13 p14
   let p16:=nn (fun hu=>k603 a0 p4 hu p5 a1 p8 p15)
   let p17:=fun hu=>k214 hu p16
   let p18:=fun hu=>k142 hu a0
   let p19:=nn (fun hu=>k26 p18 p15 hu)
   let p20:=fun hu=>k345 p19 hu
   let p21:=nn (fun hu=>k99 p13 hu p20)
   let p22:=fun hu=>k334 hu p21
   k46 p17 p22 p10
  have k740:c 46 = 1 → c 2 ≠ 1 → c 42 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k739 hu a1 a2 a3
   let p1:=fun hu=>k721 hu
   let p2:=nn (fun hu=>k63 p0 p1 hu)
   let p3:=fun hu=>k224 hu p2
   let p4:=fun hu=>k730 hu a2 a3
   let p5:=fun hu=>k87 hu a2
   let p6:=fun hu=>k617 hu p4 a0 p5
   let p7:=fun hu=>k116 hu a2
   let p8:=nn (fun hu=>k649 p7 hu)
   let p9:=fun hu=>k111 p8 hu
   let p10:=fun hu=>k172 hu a2
   let p11:=fun hu=>k168 hu a0
   let p12:=fun hu=>k660 p10 hu p5 p11
   let p13:=fun hu=>k331 hu a0
   let p14:=fun hu=>k738 hu p12 p13
   let p15:=nn (fun hu=>k655 hu p2 p14)
   let p16:=fun hu=>k54 p15 hu
   let p17:=nn (fun hu=>k608 p3 hu p6 p9 a3 p16)
   let p18:=fun hu=>k236 hu a2
   let p19:=fun hu=>k433 p18 hu
   let p20:=nn (fun hu=>k486 a2 hu p19)
   let p21:=fun hu=>k248 p20 hu
   let p22:=nn (fun hu=>k30 hu p4 p21)
   let p23:=fun hu=>k353 hu p22
   let p24:=nn (fun hu=>k4 p23 a1 hu)
   let p25:=fun hu=>k341 p24 hu
   let p26:=fun hu=>k278 hu a0
   k413 p17 p25 p26 p6
  have k741:c 2 ≠ 1 → c 42 = 2 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k740 hu a0 a1 a2
   let p1:=fun hu=>k737 hu a1 a2
   let p2:=nn (fun hu=>k94 hu p0 p1)
   let p3:=fun hu=>k325 hu p2
   let p4:=fun hu=>k739 hu a0 a1 a2
   let p5:=fun hu=>k721 hu
   let p6:=nn (fun hu=>k63 p4 p5 hu)
   let p7:=fun hu=>k224 hu p6
   let p8:=fun hu=>k116 hu a1
   let p9:=nn (fun hu=>k649 p8 hu)
   let p10:=fun hu=>k111 p9 hu
   let p11:=fun hu=>k422 hu p7 p10
   let p12:=fun hu=>k730 hu a1 a2
   let p13:=fun hu=>k236 hu a1
   let p14:=fun hu=>k433 p13 hu
   let p15:=nn (fun hu=>k486 a1 hu p14)
   let p16:=fun hu=>k248 p15 hu
   let p17:=nn (fun hu=>k30 hu p12 p16)
   let p18:=fun hu=>k262 p17 hu
   let p19:=fun hu=>k352 hu p6
   let p20:=fun hu=>k477 hu p11 p18 p19
   let p21:=fun hu=>k584 hu p3 p20
   let p22:=fun hu=>k172 hu a1
   let p23:=fun hu=>k87 hu a1
   let p24:=fun hu=>k681 p22 hu p2 p23
   let p25:=fun hu=>k680 hu p2 p23
   let p26:=nn (fun hu=>k99 p24 hu p25)
   let p27:=fun hu=>k344 hu p26
   k655 p21 p6 p27
  have k742:c 31 = 2 → c 13 ≠ 1 → c 35 ≠ 0 → c 32 ≠ 0 → c 43 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k224 hu a0
   let p1:=fun hu=>k422 hu p0 a4
   let p2:=fun hu=>k352 hu a0
   let p3:=fun hu=>k477 hu p1 a3 p2
   let p4:=fun hu=>k584 hu a2 p3
   k655 p4 a0 a1
  have k743:c 42 = 2 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k741 hu a0 a1)
   let p1:=fun hu=>k721 hu
   let p2:=fun hu=>k679 hu p0 p1
   let p3:=fun hu=>k737 hu a0 a1
   let p4:=nn (fun hu=>k94 hu p2 p3)
   let p5:=fun hu=>k172 hu a0
   let p6:=fun hu=>k87 hu a0
   let p7:=fun hu=>k681 p5 hu p4 p6
   let p8:=fun hu=>k680 hu p4 p6
   let p9:=nn (fun hu=>k99 p7 hu p8)
   let p10:=fun hu=>k344 hu p9
   let p11:=fun hu=>k325 hu p4
   let p12:=fun hu=>k730 hu a0 a1
   let p13:=fun hu=>k236 hu a0
   let p14:=fun hu=>k433 p13 hu
   let p15:=nn (fun hu=>k486 a0 hu p14)
   let p16:=fun hu=>k248 p15 hu
   let p17:=nn (fun hu=>k30 hu p12 p16)
   let p18:=fun hu=>k262 p17 hu
   let p19:=fun hu=>k116 hu a0
   let p20:=nn (fun hu=>k649 p19 hu)
   let p21:=fun hu=>k111 p20 hu
   let p22:=fun hu=>k742 hu p10 p11 p18 p21
   let p23:=nn (fun hu=>k63 hu p1 p22)
   let p24:=fun hu=>k222 hu p23
   let p25:=nn (fun hu=>k8 p24 a1 hu)
   let p26:=nn (fun hu=>k729 p4 p25 hu p24 a0)
   let p27:=fun hu=>k173 hu p4
   let p28:=nn (fun hu=>k647 p27 hu)
   let p29:=fun hu=>k301 hu p28
   let p30:=fun hu=>k511 hu p24 p29
   let p31:=fun hu=>k110 p25 hu
   let p32:=nn (fun hu=>k76 hu p30 p31)
   k200 p26 p32
  have k744:c 39 ≠ 1 → c 39 ≠ 0 → c 46 = 0 → c 21 = 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k78 a1 a0 hu)
   let p1:=fun hu=>k157 hu p0
   k629 a3 p0 p1 a2 a0 a4
  have k745:c 42 = 0 → c 14 ≠ 2 → c 32 ≠ 0 → c 26 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k526 a0 hu)
   let p1:=fun hu=>k246 p0 hu
   let p2:=nn (fun hu=>k30 p1 hu a1)
   let p3:=fun hu=>k721 hu
   let p4:=fun hu=>k114 hu a0
   let p5:=nn (fun hu=>k649 hu p4)
   let p6:=fun hu=>k113 p5 hu
   let p7:=fun hu=>k507 hu p3 a3 p6
   k384 p2 p7 a2 p6
  have k746:c 46 = 0 → c 32 ≠ 0 → c 33 ≠ 2 → c 26 ≠ 0 → c 4 ≠ 0 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k8 a4 a5 hu)
   let p1:=fun hu=>k126 p0 hu
   let p2:=nn (fun hu=>k648 hu p1)
   let p3:=fun hu=>k271 hu p2
   let p4:=fun hu=>k173 hu a0
   let p5:=nn (fun hu=>k647 p4 hu)
   let p6:=fun hu=>k301 hu p5
   let p7:=fun hu=>k110 p0 hu
   let p8:=fun hu=>k511 hu a4 p6
   let p9:=fun hu=>k513 hu p8 a0
   let p10:=fun hu=>k588 a0 a1 hu
   let p11:=fun hu=>k745 hu p10 a1 a3
   let p12:=fun hu=>k743 hu a5
   let p13:=nn (fun hu=>k85 p11 hu p12)
   let p14:=fun hu=>k162 hu p13
   let p15:=nn (fun hu=>k744 p14 hu a0 p2 a5)
   let p16:=fun hu=>k145 hu p15
   let p17:=nn (fun hu=>k12 p3 hu p6)
   let p18:=fun hu=>k165 p17 hu
   k542 p3 p6 p7 p9 p16 p14 a2 p18
  have k747:c 39 = 0 → c 41 ≠ 2 → c 14 = 0 → c 39 ≠ 1 → c 46 ≠ 0 → c 13 = 2 → c 26 ≠ 0 → c 19 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k145 hu a0
   let p1:=fun hu=>k710 a2 hu
   let p2:=fun hu=>k673 a1 p0 a5 hu a3 p1
   let p3:=fun hu=>k158 hu a0
   let p4:=fun hu=>k239 a5 hu
   let p5:=nn (fun hu=>k69 p3 hu p4)
   let p6:=fun hu=>k731 p5 a7 a6 a3 hu a2
   k94 a4 p2 p6
  have k748:c 2 ≠ 2 → c 2 ≠ 0 → c 42 = 1 → c 46 ≠ 0 → c 32 ≠ 0 → c 13 = 2 → c 13 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k4 a1 hu a0)
   let p1:=fun hu=>k721 hu
   let p2:=fun hu=>k679 hu p0 p1
   let p3:=nn (fun hu=>k94 a3 p2 hu)
   let p4:=fun hu=>k314 p0 hu
   let p5:=fun hu=>k156 p0 hu
   let p6:=nn (fun hu=>k644 p3 hu a7 p4 p5 a3 p1)
   let p7:=fun hu=>k93 p6 hu
   let p8:=nn (fun hu=>k580 p3 hu a6 a7)
   let p9:=fun hu=>k73 p8 hu
   let p10:=nn (fun hu=>k716 p3 hu p7 p9)
   let p11:=fun hu=>k211 hu p10
   let p12:=fun hu=>k340 p0 hu
   let p13:=fun hu=>k275 hu p6
   let p14:=nn (fun hu=>k67 a4 p13 hu)
   let p15:=fun hu=>k362 hu p14
   k17 p11 p12 p15
  have k749:c 14 = 0 → c 42 = 1 → c 46 ≠ 0 → c 32 ≠ 0 → c 4 = 2 → c 13 = 2 → c 26 ≠ 0 → c 19 ≠ 0 → c 13 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=fun hu=>k162 hu a1
   let p1:=fun hu=>k353 hu a0
   let p2:=nn (fun hu=>k748 hu p1 a1 a2 a3 a5 a8 a9)
   let p3:=fun hu=>k157 p2 hu
   let p4:=nn (fun hu=>k78 hu p0 p3)
   let p5:=fun hu=>k158 hu p4
   let p6:=fun hu=>k239 a5 hu
   let p7:=nn (fun hu=>k69 p5 hu p6)
   let p8:=fun hu=>k710 a0 hu
   let p9:=fun hu=>k144 a5 hu
   let p10:=nn (fun hu=>k63 hu p8 p9)
   let p11:=fun hu=>k126 a4 hu
   let p12:=nn (fun hu=>k648 hu p11)
   let p13:=fun hu=>k271 hu p12
   let p14:=fun hu=>k6 hu p2
   let p15:=fun hu=>k603 p10 p13 p5 p3 p14 hu a8
   let p16:=nn (fun hu=>k94 a2 p15 hu)
   k731 p7 a7 a6 p0 p16 a0
  have k750:c 42 = 1 → c 32 ≠ 0 → c 31 = 0 → c 13 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k222 hu a2
   let p1:=nn (fun hu=>k8 p0 a4 hu)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k648 hu p2)
   let p4:=fun hu=>k142 hu a2
   let p5:=nn (fun hu=>k26 p4 a3 hu)
   let p6:=fun hu=>k239 p5 hu
   let p7:=fun hu=>k350 hu a2
   let p8:=fun hu=>k746 hu a1 p6 p7 p0 a4
   let p9:=fun hu=>k194 hu a2
   let p10:=fun hu=>k88 a0 hu
   let p11:=fun hu=>k749 hu a0 p8 a1 p1 p5 p7 p9 a3 p10
   let p12:=nn (fun hu=>k544 hu a0)
   let p13:=fun hu=>k247 p12 hu
   let p14:=nn (fun hu=>k30 p11 p13 hu)
   let p15:=fun hu=>k135 p14 hu
   let p16:=nn (fun hu=>k402 p3 a4 hu p15)
   let p17:=fun hu=>k264 p14 hu
   let p18:=fun hu=>k64 a2 hu
   let p19:=fun hu=>k569 p18 hu a0 p14
   let p20:=nn (fun hu=>k94 p8 p19 hu)
   let p21:=nn (fun hu=>k580 p20 hu a3 p10)
   let p22:=fun hu=>k231 p21 hu
   let p23:=nn (fun hu=>k554 p20 hu p18 p8 a0 p14)
   let p24:=fun hu=>k56 hu p23
   k533 p16 p17 p22 p24
  have k751:c 46 = 2 → c 17 = 0 → c 32 ≠ 2 → c 13 = 2 → c 13 ≠ 1 → c 42 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=nn (fun hu=>k580 a0 hu a4 a5)
   let p1:=fun hu=>k231 p0 hu
   let p2:=fun hu=>k185 a1 hu
   let p3:=nn (fun hu=>k67 p2 hu a2)
   let p4:=fun hu=>k275 p3 hu
   let p5:=fun hu=>k73 p0 hu
   k663 p1 a1 p4 p5 a2
  have k752:c 32 ≠ 0 → c 31 = 0 → c 13 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k142 hu a1
   let p1:=nn (fun hu=>k26 p0 a2 hu)
   let p2:=fun hu=>k239 p1 hu
   let p3:=fun hu=>k350 hu a1
   let p4:=fun hu=>k222 hu a1
   let p5:=fun hu=>k746 hu a0 p2 p3 p4 a3
   let p6:=nn (fun hu=>k8 p4 a3 hu)
   let p7:=fun hu=>k126 p6 hu
   let p8:=nn (fun hu=>k648 hu p7)
   let p9:=fun hu=>k750 hu a0 a1 a2 a3
   let p10:=fun hu=>k743 hu a3
   let p11:=nn (fun hu=>k85 hu p9 p10)
   let p12:=fun hu=>k114 hu p11
   let p13:=nn (fun hu=>k649 hu p12)
   let p14:=fun hu=>k113 p13 hu
   let p15:=nn (fun hu=>k402 p8 a3 hu p14)
   let p16:=nn (fun hu=>k745 p11 hu a0 p3)
   let p17:=fun hu=>k264 p16 hu
   let p18:=fun hu=>k751 hu p15 p17 p1 a2 p10
   let p19:=nn (fun hu=>k94 p5 hu p18)
   let p20:=fun hu=>k64 a1 hu
   let p21:=fun hu=>k679 p19 hu p20
   let p22:=fun hu=>k355 hu p16
   let p23:=nn (fun hu=>k4 hu p21 p22)
   let p24:=fun hu=>k339 p23 hu
   let p25:=fun hu=>k33 hu p16
   let p26:=fun hu=>k536 hu p22 p25 a0
   let p27:=nn (fun hu=>k17 p24 p26 hu)
   let p28:=fun hu=>k32 hu p16
   let p29:=fun hu=>k506 hu a0 p20 p3 p28 p14
   let p30:=fun hu=>k326 hu p19
   let p31:=nn (fun hu=>k663 hu p15 p29 p30 p17)
   let p32:=fun hu=>k268 hu p31
   let p33:=fun hu=>k278 hu p19
   let p34:=nn (fun hu=>k21 p32 p33 hu)
   k213 p27 p34
  have k753:c 31 = 0 → c 13 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k222 hu a0
   let p1:=nn (fun hu=>k8 p0 a2 hu)
   let p2:=fun hu=>k126 p1 hu
   let p3:=nn (fun hu=>k648 hu p2)
   let p4:=nn (fun hu=>k752 hu a0 a1 a2)
   let p5:=fun hu=>k185 hu p4
   let p6:=fun hu=>k262 hu p4
   let p7:=fun hu=>k743 hu a2
   let p8:=fun hu=>k628 hu p6 p7
   k402 p3 a2 p5 p8
  have k754:c 42 = 0 → c 46 ≠ 0 → c 13 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k753 hu a2 a3
   let p1:=fun hu=>k721 hu
   let p2:=nn (fun hu=>k63 p0 p1 hu)
   let p3:=fun hu=>k144 hu p2
   let p4:=fun hu=>k170 hu a0
   let p5:=fun hu=>k87 a0 hu
   let p6:=fun hu=>k651 hu p4 p5
   let p7:=fun hu=>k488 hu p6 p4 a1
   let p8:=nn (fun hu=>k599 p3 hu a2 p7 p4)
   let p9:=fun hu=>k224 hu p2
   let p10:=nn (fun hu=>k8 hu a3 p9)
   let p11:=fun hu=>k122 p10 hu
   let p12:=fun hu=>k684 a1 p3 hu p1
   k653 p8 a3 a1 a0 p3 p11 p12
  have k755:c 46 ≠ 0 → c 32 = 0 → c 13 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k262 hu a1
   let p1:=fun hu=>k754 hu a0 a2 a3
   let p2:=fun hu=>k743 hu a3
   let p3:=nn (fun hu=>k85 p1 hu p2)
   let p4:=nn (fun hu=>k544 hu p3)
   let p5:=fun hu=>k247 p4 hu
   let p6:=fun hu=>k185 hu a1
   let p7:=fun hu=>k594 p3 p0 p6 hu
   let p8:=nn (fun hu=>k94 a0 p7 hu)
   let p9:=fun hu=>k753 hu a2 a3
   let p10:=fun hu=>k721 hu
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k352 hu p11
   let p13:=fun hu=>k554 p8 p12 p10 a0 p3 hu
   k30 p0 p5 p13
  have k756:c 42 = 1 → c 29 ≠ 2 → c 11 ≠ 1 → c 7 ≠ 0 → c 14 ≠ 0 → c 33 ≠ 0 → c 13 ≠ 2 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=nn (fun hu=>k544 hu a0)
   let p1:=fun hu=>k247 p0 hu
   let p2:=nn (fun hu=>k30 a4 p1 hu)
   let p3:=fun hu=>k355 hu p2
   let p4:=fun hu=>k405 hu a2 a3 p3
   let p5:=fun hu=>k88 a0 hu
   let p6:=fun hu=>k628 hu a4 p5
   let p7:=fun hu=>k720 p6 hu
   let p8:=fun hu=>k162 hu a0
   let p9:=fun hu=>k391 hu p7 p3 a5 p8 a6
   k59 p4 p9 a1
  have k757:c 32 = 0 → c 13 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k360 hu a0
   let p1:=nn (fun hu=>k755 hu a0 a1 a2)
   let p2:=fun hu=>k277 hu p1
   let p3:=fun hu=>k753 hu a1 a2
   let p4:=fun hu=>k721 hu
   let p5:=nn (fun hu=>k63 p3 p4 hu)
   let p6:=nn (fun hu=>k655 hu p5 a1)
   let p7:=fun hu=>k325 hu p1
   let p8:=nn (fun hu=>k584 p6 p7 hu)
   let p9:=fun hu=>k269 hu p8
   let p10:=nn (fun hu=>k21 p2 p9 hu)
   let p11:=fun hu=>k213 hu p10
   let p12:=nn (fun hu=>k17 p0 hu p11)
   let p13:=fun hu=>k317 p12 hu
   let p14:=fun hu=>k225 hu p1
   let p15:=nn (fun hu=>k24 p14 p13 hu)
   let p16:=fun hu=>k282 p15 hu
   let p17:=fun hu=>k262 hu a0
   let p18:=fun hu=>k144 hu p5
   let p19:=nn (fun hu=>k26 hu a1 p18)
   let p20:=fun hu=>k237 p19 hu
   let p21:=fun hu=>k756 hu p16 p13 p0 p17 p20 p18
   let p22:=fun hu=>k743 hu a2
   let p23:=nn (fun hu=>k85 hu p21 p22)
   let p24:=fun hu=>k161 hu p23
   let p25:=fun hu=>k343 p19 hu
   let p26:=fun hu=>k330 hu p1
   let p27:=fun hu=>k259 p19 hu
   let p28:=nn (fun hu=>k650 hu p27)
   let p29:=fun hu=>k287 hu p28
   let p30:=nn (fun hu=>k49 p26 p29 hu)
   let p31:=fun hu=>k324 p30 hu
   let p32:=nn (fun hu=>k99 p25 hu p31)
   let p33:=fun hu=>k170 hu p23
   let p34:=nn (fun hu=>k435 p32 hu p33 p18)
   let p35:=fun hu=>k159 p34 hu
   let p36:=nn (fun hu=>k78 p24 p35 hu)
   let p37:=fun hu=>k157 hu p36
   let p38:=fun hu=>k405 hu p13 p0 p37
   let p39:=fun hu=>k391 hu p4 p37 p20 p35 p18
   k59 p38 p39 p16
  have k758:c 42 = 0 → c 13 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k754 a0 hu a1 a2)
   let p1:=fun hu=>k225 hu p0
   let p2:=nn (fun hu=>k526 a0 hu)
   let p3:=fun hu=>k246 p2 hu
   let p4:=fun hu=>k757 hu a1 a2
   let p5:=fun hu=>k588 p0 p4 hu
   let p6:=nn (fun hu=>k30 p3 hu p5)
   let p7:=fun hu=>k354 hu p6
   let p8:=fun hu=>k161 hu a0
   let p9:=fun hu=>k753 hu a1 a2
   let p10:=fun hu=>k721 hu
   let p11:=nn (fun hu=>k63 p9 p10 hu)
   let p12:=fun hu=>k144 hu p11
   let p13:=fun hu=>k114 hu a0
   let p14:=nn (fun hu=>k649 hu p13)
   let p15:=fun hu=>k113 p14 hu
   let p16:=fun hu=>k635 hu p8 p0 p3 p15
   let p17:=fun hu=>k170 hu a0
   let p18:=nn (fun hu=>k599 p12 hu a1 p16 p17)
   let p19:=fun hu=>k159 p18 hu
   let p20:=nn (fun hu=>k78 p8 p19 hu)
   let p21:=fun hu=>k157 hu p20
   let p22:=nn (fun hu=>k4 hu p7 p21)
   let p23:=fun hu=>k339 p22 hu
   let p24:=fun hu=>k263 p6 hu
   let p25:=nn (fun hu=>k67 p4 p24 hu)
   let p26:=fun hu=>k362 hu p25
   let p27:=nn (fun hu=>k17 p23 hu p26)
   let p28:=fun hu=>k317 p27 hu
   let p29:=fun hu=>k313 p22 hu
   let p30:=nn (fun hu=>k26 hu a1 p12)
   let p31:=fun hu=>k237 p30 hu
   let p32:=fun hu=>k391 hu p10 p21 p31 p19 p12
   let p33:=nn (fun hu=>k59 p29 p32 hu)
   let p34:=fun hu=>k282 hu p33
   k24 p1 p28 p34
  have k759:c 14 ≠ 0 → c 42 = 1 → c 32 ≠ 0 → c 17 ≠ 0 → c 26 ≠ 2 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k544 hu a1)
   let p1:=fun hu=>k247 p0 hu
   let p2:=nn (fun hu=>k30 a0 p1 hu)
   let p3:=fun hu=>k588 hu a2 p2
   let p4:=fun hu=>k594 a1 a0 a3 hu
   let p5:=nn (fun hu=>k94 p3 p4 hu)
   let p6:=fun hu=>k88 a1 hu
   let p7:=fun hu=>k628 hu a0 p6
   let p8:=fun hu=>k720 p7 hu
   k554 p5 a4 p8 p3 a1 p2
  have k760:c 13 ≠ 1 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=fun hu=>k753 hu a0 a1
   let p1:=fun hu=>k721 hu
   let p2:=nn (fun hu=>k63 p0 p1 hu)
   let p3:=fun hu=>k224 hu p2
   let p4:=fun hu=>k757 hu a0 a1
   let p5:=fun hu=>k758 hu a0 a1
   let p6:=fun hu=>k743 hu a1
   let p7:=nn (fun hu=>k85 p5 hu p6)
   let p8:=nn (fun hu=>k8 hu a1 p3)
   let p9:=fun hu=>k122 p8 hu
   let p10:=fun hu=>k352 hu p2
   let p11:=nn (fun hu=>k759 hu p7 p4 p9 p10)
   let p12:=fun hu=>k133 p11 hu
   let p13:=nn (fun hu=>k655 hu p2 a0)
   let p14:=fun hu=>k54 p13 hu
   let p15:=nn (fun hu=>k608 p3 hu p4 p12 a1 p14)
   let p16:=fun hu=>k270 hu p15
   let p17:=fun hu=>k353 hu p11
   let p18:=fun hu=>k422 hu p3 p12
   let p19:=fun hu=>k477 hu p18 p4 p10
   let p20:=nn (fun hu=>k584 p13 hu p19)
   let p21:=fun hu=>k325 p20 hu
   let p22:=fun hu=>k144 hu p2
   let p23:=fun hu=>k684 p21 p22 hu p1
   let p24:=nn (fun hu=>k4 p17 p23 hu)
   let p25:=fun hu=>k341 p24 hu
   let p26:=nn (fun hu=>k465 hu p16 p25 p18 p4 p10)
   let p27:=fun hu=>k316 p26 hu
   let p28:=nn (fun hu=>k413 p15 p25 hu p4)
   let p29:=fun hu=>k278 p28 hu
   let p30:=nn (fun hu=>k94 p21 p29 hu)
   let p31:=fun hu=>k227 hu p30
   let p32:=nn (fun hu=>k24 p27 hu p31)
   let p33:=nn (fun hu=>k26 hu a0 p22)
   let p34:=fun hu=>k237 p33 hu
   let p35:=fun hu=>k162 hu p7
   let p36:=nn (fun hu=>k390 hu p30 p1 p34 p35 p22)
   k281 p32 p36
  have k761:c 46 ≠ 0 → c 2 ≠ 0 → c 32 ≠ 0 → c 42 = 1 → c 13 = 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k260 a4 hu
   let p1:=nn (fun hu=>k650 p0 hu)
   let p2:=fun hu=>k283 hu p1
   let p3:=fun hu=>k162 hu a3
   let p4:=fun hu=>k29 a4 hu
   let p5:=fun hu=>k143 a4 hu
   let p6:=fun hu=>k684 a0 p4 hu p5
   let p7:=nn (fun hu=>k4 a1 p6 hu)
   let p8:=fun hu=>k157 p7 hu
   let p9:=nn (fun hu=>k78 hu p3 p8)
   let p10:=fun hu=>k158 hu p9
   let p11:=fun hu=>k171 hu a3
   let p12:=fun hu=>k238 a4 hu
   let p13:=nn (fun hu=>k69 p10 p12 hu)
   let p14:=fun hu=>k216 hu p13
   let p15:=nn (fun hu=>k46 hu p11 p14)
   let p16:=fun hu=>k333 p15 hu
   let p17:=nn (fun hu=>k738 a4 p16 hu)
   let p18:=fun hu=>k331 p17 hu
   let p19:=nn (fun hu=>k94 a0 p18 hu)
   let p20:=fun hu=>k341 p7 hu
   let p21:=nn (fun hu=>k389 p13 hu p19 p5 p3)
   let p22:=fun hu=>k281 hu p21
   let p23:=fun hu=>k227 hu p19
   let p24:=nn (fun hu=>k24 hu p22 p23)
   let p25:=fun hu=>k316 hu p24
   let p26:=nn (fun hu=>k17 p25 hu p20)
   let p27:=fun hu=>k212 p26 hu
   let p28:=fun hu=>k413 hu p20 p27 a2
   let p29:=fun hu=>k361 p26 hu
   k724 p2 p10 p3 p19 p28 p29
  have k762:c 2 ≠ 0 → c 32 ≠ 0 → c 42 = 1 → c 13 = 1 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k238 a3 hu
   let p1:=fun hu=>k27 hu a3
   let p2:=fun hu=>k171 hu a2
   let p3:=fun hu=>k86 hu a2
   let p4:=nn (fun hu=>k761 hu a0 a1 a2 a3)
   let p5:=fun hu=>k587 hu p1 p2 p3 p4
   let p6:=nn (fun hu=>k69 hu p0 p5)
   let p7:=fun hu=>k158 p6 hu
   let p8:=fun hu=>k162 hu a2
   let p9:=fun hu=>k29 a3 hu
   let p10:=fun hu=>k225 hu p4
   let p11:=fun hu=>k682 p4 a3 p9 p10 p3 hu
   let p12:=nn (fun hu=>k4 a0 p11 hu)
   let p13:=fun hu=>k157 p12 hu
   k78 p7 p8 p13
  have k763:c 32 ≠ 0 → c 42 = 1 → c 4 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k760 hu a2)
   let p1:=fun hu=>k238 p0 hu
   let p2:=nn (fun hu=>k762 hu a0 a1 p0)
   let p3:=fun hu=>k155 p2 hu
   let p4:=fun hu=>k162 hu a1
   let p5:=nn (fun hu=>k78 p3 p4 hu)
   let p6:=fun hu=>k160 hu p5
   let p7:=nn (fun hu=>k69 hu p1 p6)
   let p8:=fun hu=>k214 hu p7
   let p9:=fun hu=>k171 hu a1
   let p10:=nn (fun hu=>k46 p8 p9 hu)
   let p11:=fun hu=>k260 p0 hu
   let p12:=nn (fun hu=>k650 p11 hu)
   let p13:=fun hu=>k286 hu p12
   let p14:=fun hu=>k88 a1 hu
   let p15:=fun hu=>k353 p2 hu
   let p16:=nn (fun hu=>k544 hu a1)
   let p17:=fun hu=>k247 p16 hu
   let p18:=nn (fun hu=>k30 p15 p17 hu)
   let p19:=fun hu=>k588 hu a0 p18
   let p20:=fun hu=>k721 hu
   let p21:=fun hu=>k569 p20 hu a1 p18
   let p22:=nn (fun hu=>k94 p19 p21 hu)
   let p23:=nn (fun hu=>k658 p13 hu p14 p22)
   k335 p10 p23
  have k764:c 42 = 1 → c 4 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k760 hu a1)
   let p1:=nn (fun hu=>k763 hu a0 a1)
   let p2:=fun hu=>k185 hu p1
   let p3:=fun hu=>k721 hu
   let p4:=fun hu=>k260 p0 hu
   let p5:=nn (fun hu=>k650 p4 hu)
   let p6:=fun hu=>k310 hu p5
   let p7:=fun hu=>k262 hu p1
   let p8:=fun hu=>k88 a0 hu
   let p9:=fun hu=>k628 hu p7 p8
   let p10:=fun hu=>k507 hu p3 p6 p9
   let p11:=nn (fun hu=>k37 p2 p10 hu)
   let p12:=fun hu=>k124 hu p11
   let p13:=nn (fun hu=>k8 hu a1 p12)
   let p14:=fun hu=>k162 hu a0
   let p15:=nn (fun hu=>k544 hu a0)
   let p16:=fun hu=>k247 p15 hu
   let p17:=nn (fun hu=>k30 p7 p16 hu)
   let p18:=fun hu=>k355 hu p17
   let p19:=fun hu=>k360 hu p1
   let p20:=nn (fun hu=>k639 p13 p1 hu p3 p8 p9 p14 p18 p19)
   let p21:=nn (fun hu=>k654 p0 p20 p10 p9 p7 hu)
   let p22:=fun hu=>k155 hu p21
   let p23:=fun hu=>k29 p0 hu
   let p24:=fun hu=>k225 hu p20
   let p25:=fun hu=>k86 hu a0
   let p26:=fun hu=>k682 p20 p0 p23 p24 p25 hu
   k4 p22 p26 p18
  have k765:c 4 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k760 hu a0)
   let p1:=fun hu=>k721 hu
   let p2:=fun hu=>k260 p0 hu
   let p3:=nn (fun hu=>k650 p2 hu)
   let p4:=fun hu=>k310 hu p3
   let p5:=fun hu=>k764 hu a0
   let p6:=fun hu=>k743 hu a0
   let p7:=nn (fun hu=>k85 hu p5 p6)
   let p8:=fun hu=>k114 hu p7
   let p9:=nn (fun hu=>k649 hu p8)
   let p10:=fun hu=>k113 p9 hu
   let p11:=fun hu=>k507 hu p1 p4 p10
   let p12:=nn (fun hu=>k526 p7 hu)
   let p13:=fun hu=>k246 p12 hu
   let p14:=fun hu=>k161 hu p7
   let p15:=fun hu=>k654 p0 hu p11 p10 p13 p14
   let p16:=fun hu=>k29 p0 hu
   let p17:=fun hu=>k684 p15 p16 hu p1
   let p18:=fun hu=>k286 hu p3
   let p19:=fun hu=>k170 hu p7
   let p20:=fun hu=>k651 hu p19 p6
   let p21:=fun hu=>k488 hu p20 p19 p15
   let p22:=fun hu=>k658 p18 p21 p6 hu
   let p23:=nn (fun hu=>k94 p15 hu p22)
   let p24:=fun hu=>k326 hu p23
   let p25:=fun hu=>k548 p3 p1 p24 p10 hu
   let p26:=nn (fun hu=>k745 p7 hu p25 p4)
   let p27:=fun hu=>k355 hu p26
   let p28:=nn (fun hu=>k4 hu p17 p27)
   let p29:=fun hu=>k339 p28 hu
   let p30:=fun hu=>k598 p3 p1 p10 hu p24
   let p31:=fun hu=>k536 hu p27 p30 p25
   let p32:=nn (fun hu=>k17 p29 p31 hu)
   let p33:=fun hu=>k506 hu p25 p1 p4 p13 p10
   let p34:=fun hu=>k283 hu p3
   let p35:=nn (fun hu=>k72 p34 p24 hu)
   let p36:=fun hu=>k233 p35 hu
   let p37:=nn (fun hu=>k92 hu p33 p36)
   let p38:=fun hu=>k268 hu p37
   let p39:=fun hu=>k278 hu p23
   let p40:=nn (fun hu=>k21 p38 p39 hu)
   k213 p32 p40
  have k766:c 4 = 2 → False :=fun a0=>
   let p0:=fun hu=>k11 hu a0
   k765 p0
  have k767:c 38 = 1 → False :=fun a0=>
   let p0:=fun hu=>k109 hu a0
   k765 p0
  have k768:c 17 = 1 → False :=fun a0=>
   let p0:=fun hu=>k123 hu a0
   k765 p0
  have k769:c 2 = 0 → c 39 ≠ 1 → c 46 ≠ 0 → c 13 = 1 → c 14 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k260 a3 hu
   let p1:=nn (fun hu=>k650 p0 hu)
   let p2:=fun hu=>k286 hu p1
   let p3:=fun hu=>k238 a3 hu
   let p4:=fun hu=>k155 a0 hu
   let p5:=nn (fun hu=>k78 p4 a1 hu)
   let p6:=fun hu=>k160 hu p5
   let p7:=nn (fun hu=>k69 hu p3 p6)
   let p8:=fun hu=>k214 hu p7
   let p9:=fun hu=>k163 p5 hu
   let p10:=fun hu=>k651 hu p8 p9
   let p11:=fun hu=>k488 hu p10 p8 a2
   let p12:=fun hu=>k658 p2 p11 p9 hu
   let p13:=nn (fun hu=>k94 a2 hu p12)
   let p14:=fun hu=>k278 hu p13
   let p15:=fun hu=>k339 a0 hu
   let p16:=fun hu=>k5 a0 hu
   let p17:=fun hu=>k768 hu
   let p18:=fun hu=>k628 hu a4 p9
   let p19:=fun hu=>k384 hu p17 a5 p18
   let p20:=fun hu=>k536 hu p16 p19 a5
   let p21:=nn (fun hu=>k17 p15 p20 hu)
   let p22:=fun hu=>k213 p21 hu
   let p23:=nn (fun hu=>k21 hu p14 p22)
   let p24:=fun hu=>k268 p23 hu
   let p25:=fun hu=>k143 a3 hu
   let p26:=fun hu=>k310 hu p1
   let p27:=fun hu=>k506 hu a5 p25 p26 a4 p18
   let p28:=fun hu=>k283 hu p1
   let p29:=fun hu=>k326 hu p13
   let p30:=nn (fun hu=>k72 p28 p29 hu)
   let p31:=fun hu=>k233 p30 hu
   k92 p24 p27 p31
  have k770:c 39 ≠ 1 → c 46 ≠ 0 → c 13 = 1 → c 14 ≠ 0 → c 32 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k769 hu a0 a1 a2 a3 a4
   let p1:=fun hu=>k29 a2 hu
   let p2:=fun hu=>k143 a2 hu
   let p3:=fun hu=>k684 a1 p1 hu p2
   let p4:=nn (fun hu=>k4 p0 p3 hu)
   let p5:=fun hu=>k355 p4 hu
   let p6:=fun hu=>k260 a2 hu
   let p7:=nn (fun hu=>k650 p6 hu)
   let p8:=fun hu=>k310 hu p7
   let p9:=fun hu=>k745 hu p5 a4 p8
   let p10:=nn (fun hu=>k85 p9 a5 hu)
   let p11:=fun hu=>k172 hu p10
   let p12:=fun hu=>k652 hu p9 p11
   let p13:=fun hu=>k283 hu p7
   let p14:=fun hu=>k157 p4 hu
   let p15:=nn (fun hu=>k78 hu a0 p14)
   let p16:=fun hu=>k158 hu p15
   let p17:=nn (fun hu=>k30 a3 hu p5)
   let p18:=fun hu=>k263 p17 hu
   let p19:=nn (fun hu=>k67 a4 p18 hu)
   let p20:=fun hu=>k276 p19 hu
   let p21:=fun hu=>k724 p13 p16 a0 hu p20 p18
   let p22:=nn (fun hu=>k94 a1 hu p21)
   let p23:=fun hu=>k168 hu p22
   let p24:=fun hu=>k539 hu p12 p11 p23
   let p25:=fun hu=>k331 hu p22
   k738 a2 p24 p25
  have k771:c 14 ≠ 2 → c 46 ≠ 0 → c 13 = 1 → c 14 ≠ 0 → c 32 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k260 a2 hu
   let p1:=nn (fun hu=>k650 p0 hu)
   let p2:=fun hu=>k310 hu p1
   let p3:=fun hu=>k745 hu a0 a4 p2
   let p4:=nn (fun hu=>k30 a3 hu a0)
   let p5:=fun hu=>k768 hu
   let p6:=nn (fun hu=>k384 p4 p5 a4 hu)
   let p7:=nn (fun hu=>k628 p6 a3 hu)
   let p8:=fun hu=>k172 hu p7
   let p9:=fun hu=>k652 hu p3 p8
   let p10:=nn (fun hu=>k770 hu a1 a2 a3 a4 a5)
   let p11:=fun hu=>k263 p4 hu
   let p12:=nn (fun hu=>k67 a4 p11 hu)
   let p13:=fun hu=>k276 p12 hu
   let p14:=fun hu=>k27 hu a2
   let p15:=fun hu=>k354 hu p4
   let p16:=fun hu=>k723 p10 hu p13 p14 p15 p11 p8
   let p17:=nn (fun hu=>k94 a1 hu p16)
   let p18:=fun hu=>k168 hu p17
   let p19:=fun hu=>k539 hu p9 p8 p18
   let p20:=fun hu=>k331 hu p17
   k738 a2 p19 p20
  have k772:c 46 ≠ 0 → c 13 = 1 → c 14 ≠ 0 → c 32 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=fun hu=>k260 a1 hu
   let p1:=nn (fun hu=>k650 p0 hu)
   let p2:=fun hu=>k286 hu p1
   let p3:=nn (fun hu=>k771 hu a0 a1 a2 a3 a4)
   let p4:=fun hu=>k248 hu p3
   let p5:=fun hu=>k549 hu p4
   let p6:=nn (fun hu=>k85 hu a4 p5)
   let p7:=fun hu=>k170 hu p6
   let p8:=fun hu=>k651 hu p7 p5
   let p9:=fun hu=>k488 hu p8 p7 a0
   let p10:=fun hu=>k658 p2 p9 p5 hu
   let p11:=nn (fun hu=>k94 a0 hu p10)
   let p12:=fun hu=>k278 hu p11
   let p13:=fun hu=>k29 a1 hu
   let p14:=fun hu=>k143 a1 hu
   let p15:=fun hu=>k684 a0 p13 hu p14
   let p16:=fun hu=>k355 hu p3
   let p17:=nn (fun hu=>k4 hu p15 p16)
   let p18:=fun hu=>k339 p17 hu
   let p19:=fun hu=>k33 hu p3
   let p20:=fun hu=>k536 hu p16 p19 a3
   let p21:=nn (fun hu=>k17 p18 p20 hu)
   let p22:=fun hu=>k213 p21 hu
   let p23:=nn (fun hu=>k21 hu p12 p22)
   let p24:=fun hu=>k268 p23 hu
   let p25:=fun hu=>k310 hu p1
   let p26:=fun hu=>k135 p3 hu
   let p27:=fun hu=>k506 hu a3 p14 p25 a2 p26
   let p28:=fun hu=>k283 hu p1
   let p29:=fun hu=>k326 hu p11
   let p30:=nn (fun hu=>k72 p28 p29 hu)
   let p31:=fun hu=>k233 p30 hu
   k92 p24 p27 p31
  have k773:c 13 = 1 → c 14 ≠ 0 → c 32 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k772 hu a0 a1 a2 a3)
   let p1:=fun hu=>k588 p0 a2 hu
   let p2:=fun hu=>k260 a0 hu
   let p3:=nn (fun hu=>k650 p2 hu)
   let p4:=fun hu=>k310 hu p3
   let p5:=fun hu=>k745 hu p1 a2 p4
   let p6:=nn (fun hu=>k85 p5 a3 hu)
   let p7:=fun hu=>k172 hu p6
   let p8:=fun hu=>k681 p7 hu p0 p5
   let p9:=fun hu=>k344 a0 hu
   let p10:=fun hu=>k680 hu p0 p5
   k99 p8 p9 p10
  have k774:c 46 = 0 → c 13 ≠ 1 → c 14 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k766 hu
   let p1:=fun hu=>k767 hu
   let p2:=fun hu=>k513 hu p1 a0
   let p3:=fun hu=>k714 a0 hu
   let p4:=fun hu=>k588 a0 a3 hu
   let p5:=nn (fun hu=>k30 a2 hu p4)
   let p6:=fun hu=>k263 p5 hu
   let p7:=nn (fun hu=>k67 a3 p6 hu)
   let p8:=fun hu=>k187 hu p7
   let p9:=fun hu=>k768 hu
   let p10:=nn (fun hu=>k384 p5 p9 a3 hu)
   let p11:=fun hu=>k90 hu p10
   let p12:=nn (fun hu=>k604 p3 hu p8 p11 a1)
   let p13:=fun hu=>k142 hu p12
   let p14:=nn (fun hu=>k26 p13 a1 hu)
   let p15:=fun hu=>k207 hu p10
   let p16:=nn (fun hu=>k648 hu p15)
   let p17:=fun hu=>k271 hu p16
   let p18:=fun hu=>k173 hu a0
   let p19:=nn (fun hu=>k647 p18 hu)
   let p20:=fun hu=>k301 hu p19
   let p21:=nn (fun hu=>k12 p17 hu p20)
   let p22:=fun hu=>k165 p21 hu
   let p23:=nn (fun hu=>k628 p10 a2 hu)
   let p24:=fun hu=>k172 hu p23
   let p25:=fun hu=>k87 hu p23
   let p26:=fun hu=>k680 hu a0 p25
   let p27:=nn (fun hu=>k711 p24 p25 p26 hu a0)
   let p28:=fun hu=>k214 p27 hu
   let p29:=fun hu=>k47 p27 hu
   let p30:=fun hu=>k587 hu p13 p29 p25 a0
   let p31:=nn (fun hu=>k69 p28 hu p30)
   let p32:=fun hu=>k159 p31 hu
   let p33:=nn (fun hu=>k672 p0 p2 hu p14 p22 p32 p3)
   let p34:=fun hu=>k163 hu p23
   let p35:=nn (fun hu=>k78 hu p32 p34)
   k145 p33 p35
  have k775:c 42 = 2 → c 13 ≠ 1 → c 14 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k699 a0 a2 hu)
   let p1:=fun hu=>k135 hu p0
   let p2:=nn (fun hu=>k30 a2 hu p1)
   let p3:=fun hu=>k774 hu a1 a2 a3
   let p4:=fun hu=>k263 p2 hu
   let p5:=fun hu=>k721 hu
   let p6:=fun hu=>k304 hu p0
   let p7:=fun hu=>k90 hu p0
   let p8:=nn (fun hu=>k604 p5 hu p6 p7 a1)
   let p9:=fun hu=>k194 hu p8
   let p10:=fun hu=>k142 hu p8
   let p11:=fun hu=>k354 hu p2
   let p12:=fun hu=>k736 p4 p9 p10 p11 hu a3 a0
   let p13:=nn (fun hu=>k94 p3 hu p12)
   let p14:=nn (fun hu=>k26 p10 a1 hu)
   let p15:=fun hu=>k345 p14 hu
   let p16:=fun hu=>k87 hu a0
   k606 p2 p13 a1 p15 p16
  have k776:c 17 = 0 → c 13 = 2 → c 44 ≠ 1 → c 7 ≠ 1 → c 2 ≠ 2 → c 32 ≠ 2 → c 42 ≠ 2 → c 46 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k751 hu a0 a5 a1 a8 a6
   let p1:=nn (fun hu=>k94 a7 hu p0)
   let p2:=fun hu=>k721 hu
   let p3:=fun hu=>k679 p1 hu p2
   let p4:=nn (fun hu=>k4 hu p3 a4)
   let p5:=fun hu=>k339 p4 hu
   let p6:=nn (fun hu=>k17 p5 a3 hu)
   let p7:=fun hu=>k326 hu p1
   let p8:=nn (fun hu=>k663 hu a0 a2 p7 a5)
   let p9:=fun hu=>k268 hu p8
   let p10:=fun hu=>k278 hu p1
   let p11:=nn (fun hu=>k21 p9 p10 hu)
   k213 p6 p11
  have k777:c 13 = 2 → c 44 ≠ 1 → c 7 ≠ 1 → c 2 ≠ 2 → c 32 ≠ 2 → c 43 ≠ 2 → c 42 ≠ 2 → c 46 ≠ 0 → c 13 ≠ 1 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
   let p0:=fun hu=>k776 hu a0 a1 a2 a3 a4 a6 a7 a8
   let p1:=fun hu=>k768 hu
   let p2:=nn (fun hu=>k37 p0 p1 hu)
   let p3:=fun hu=>k180 p2 hu
   let p4:=fun hu=>k720 a5 hu
   let p5:=fun hu=>k662 a0 p3 hu p4 a6
   let p6:=nn (fun hu=>k94 a7 hu p5)
   let p7:=fun hu=>k278 hu p6
   let p8:=fun hu=>k679 p6 hu p4
   let p9:=nn (fun hu=>k4 hu p8 a3)
   let p10:=fun hu=>k339 p9 hu
   let p11:=nn (fun hu=>k17 p10 a2 hu)
   let p12:=fun hu=>k213 p11 hu
   let p13:=nn (fun hu=>k21 hu p7 p12)
   let p14:=fun hu=>k144 a0 hu
   let p15:=nn (fun hu=>k63 hu p4 p14)
   let p16:=fun hu=>k350 hu p15
   let p17:=nn (fun hu=>k600 p16 hu p0 p4 a5)
   let p18:=fun hu=>k311 p17 hu
   let p19:=nn (fun hu=>k650 p18 hu)
   let p20:=fun hu=>k283 hu p19
   let p21:=fun hu=>k326 hu p6
   let p22:=nn (fun hu=>k72 p20 p21 hu)
   let p23:=fun hu=>k233 p22 hu
   let p24:=nn (fun hu=>k92 hu a1 p23)
   k268 p13 p24
  have k778:c 14 ≠ 0 → c 32 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k773 hu a0 a1 a2
   let p1:=fun hu=>k774 hu p0 a0 a1
   let p2:=fun hu=>k768 hu
   let p3:=fun hu=>k775 hu p0 a0 a1
   let p4:=fun hu=>k628 hu a0 p3
   let p5:=fun hu=>k384 hu p2 a1 p4
   let p6:=nn (fun hu=>k30 a0 p5 hu)
   let p7:=fun hu=>k264 p6 hu
   let p8:=nn (fun hu=>k67 a1 hu p7)
   let p9:=fun hu=>k275 p8 hu
   let p10:=fun hu=>k355 hu p6
   let p11:=fun hu=>k536 hu p10 p5 a1
   let p12:=fun hu=>k777 hu p9 p11 p10 p7 p4 p3 p1 p0
   let p13:=fun hu=>k721 hu
   let p14:=fun hu=>k684 p1 p12 hu p13
   let p15:=nn (fun hu=>k4 hu p14 p10)
   let p16:=fun hu=>k339 p15 hu
   let p17:=nn (fun hu=>k26 hu p0 p12)
   let p18:=fun hu=>k237 p17 hu
   let p19:=nn (fun hu=>k85 hu a2 p3)
   let p20:=fun hu=>k170 hu p19
   let p21:=fun hu=>k651 hu p20 p3
   let p22:=fun hu=>k488 hu p21 p20 p1
   let p23:=nn (fun hu=>k599 p12 hu p0 p22 p20)
   let p24:=fun hu=>k159 p23 hu
   let p25:=fun hu=>k391 hu p13 p10 p18 p24 p12
   let p26:=fun hu=>k645 a1 p3 p4 p25 p24 p1 p13 hu
   k17 p16 p11 p26
  have k779:c 13 ≠ 2 → c 46 ≠ 0 → c 13 ≠ 1 → c 2 ≠ 0 → c 43 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k768 hu
   let p1:=fun hu=>k721 hu
   let p2:=nn (fun hu=>k26 hu a2 a0)
   let p3:=fun hu=>k142 p2 hu
   let p4:=nn (fun hu=>k604 p1 p3 hu a4 a2)
   let p5:=fun hu=>k39 hu p4
   let p6:=fun hu=>k259 p2 hu
   let p7:=nn (fun hu=>k650 hu p6)
   let p8:=fun hu=>k311 hu p7
   let p9:=nn (fun hu=>k620 p0 hu p5 p8 a5)
   let p10:=fun hu=>k270 hu p9
   let p11:=fun hu=>k684 a1 a0 hu p1
   let p12:=nn (fun hu=>k4 a3 p11 hu)
   let p13:=fun hu=>k341 p12 hu
   let p14:=nn (fun hu=>k63 p3 p1 hu)
   let p15:=fun hu=>k352 hu p14
   let p16:=nn (fun hu=>k465 hu p10 p13 p0 a5 p15)
   let p17:=fun hu=>k316 p16 hu
   let p18:=nn (fun hu=>k413 p9 p13 hu a5)
   let p19:=fun hu=>k278 p18 hu
   let p20:=nn (fun hu=>k94 a1 p19 hu)
   let p21:=fun hu=>k227 hu p20
   let p22:=nn (fun hu=>k24 p17 hu p21)
   let p23:=fun hu=>k281 p22 hu
   let p24:=fun hu=>k315 p12 hu
   let p25:=nn (fun hu=>k59 hu p23 p24)
   let p26:=fun hu=>k289 hu p25
   let p27:=fun hu=>k237 p2 hu
   let p28:=nn (fun hu=>k390 p23 p20 p1 p27 hu a0)
   let p29:=fun hu=>k146 hu p28
   let p30:=fun hu=>k338 hu p20
   let p31:=fun hu=>k387 hu p26 p23 p30
   let p32:=fun hu=>k453 hu p31 p20 p1
   k41 p26 p29 p32
  have k780:c 39 = 1 → c 11 ≠ 0 → c 29 ≠ 2 → c 48 ≠ 2 → c 33 ≠ 2 → c 46 ≠ 0 → c 20 ≠ 2 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=fun hu=>k159 hu a0
   let p1:=nn (fun hu=>k69 hu p0 a4)
   let p2:=fun hu=>k214 hu p1
   let p3:=nn (fun hu=>k46 p2 hu a6)
   let p4:=fun hu=>k334 p3 hu
   let p5:=nn (fun hu=>k99 hu p4 a3)
   let p6:=fun hu=>k652 hu a7 a6
   let p7:=nn (fun hu=>k539 p5 p6 a6 hu)
   let p8:=fun hu=>k168 p7 hu
   let p9:=nn (fun hu=>k94 a5 p8 hu)
   let p10:=fun hu=>k227 hu p9
   let p11:=nn (fun hu=>k24 a1 hu p10)
   let p12:=fun hu=>k281 p11 hu
   let p13:=nn (fun hu=>k59 hu p12 a2)
   let p14:=fun hu=>k289 hu p13
   let p15:=fun hu=>k146 hu a0
   let p16:=fun hu=>k338 hu p9
   let p17:=fun hu=>k387 hu p14 p12 p16
   let p18:=fun hu=>k721 hu
   let p19:=fun hu=>k453 hu p17 p9 p18
   k41 p14 p15 p19
  have k781:c 39 ≠ 1 → c 2 ≠ 1 → c 13 = 2 → c 46 ≠ 0 → c 13 ≠ 1 → c 39 ≠ 2 → c 14 = 0 → False :=fun a0 a1 a2 a3 a4 a5 a6=>
   let p0:=fun hu=>k710 a6 hu
   let p1:=fun hu=>k144 a2 hu
   let p2:=nn (fun hu=>k63 hu p0 p1)
   let p3:=nn (fun hu=>k78 hu a0 a5)
   let p4:=fun hu=>k158 hu p3
   let p5:=fun hu=>k239 a2 hu
   let p6:=nn (fun hu=>k69 p4 hu p5)
   let p7:=fun hu=>k194 hu p2
   let p8:=fun hu=>k350 hu p2
   let p9:=fun hu=>k731 p6 p7 p8 a0 hu a6
   let p10:=nn (fun hu=>k94 a3 hu p9)
   let p11:=nn (fun hu=>k603 p2 hu p4 a5 a1 p10 a4)
   let p12:=fun hu=>k189 hu p10
   let p13:=nn (fun hu=>k747 p3 hu a6 a0 a3 a2 p8 p7)
   let p14:=fun hu=>k294 hu p13
   let p15:=nn (fun hu=>k58 hu p12 p14)
   k164 p11 p15
  have k782:c 2 ≠ 1 → c 46 ≠ 0 → c 13 ≠ 1 → c 42 = 2 → c 14 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5=>
   let p0:=fun hu=>k353 hu a4
   let p1:=fun hu=>k133 a4 hu
   let p2:=nn (fun hu=>k779 hu a1 a2 p0 p1 a5)
   let p3:=fun hu=>k163 hu a3
   let p4:=nn (fun hu=>k781 hu a0 p2 a1 a2 p3 a4)
   let p5:=fun hu=>k159 hu p4
   let p6:=fun hu=>k239 p2 hu
   let p7:=nn (fun hu=>k69 hu p5 p6)
   let p8:=fun hu=>k214 hu p7
   let p9:=fun hu=>k172 hu a3
   let p10:=nn (fun hu=>k46 p8 hu p9)
   let p11:=fun hu=>k334 p10 hu
   let p12:=fun hu=>k345 p2 hu
   let p13:=nn (fun hu=>k99 hu p11 p12)
   let p14:=fun hu=>k87 hu a3
   let p15:=fun hu=>k652 hu p14 p9
   let p16:=nn (fun hu=>k4 p0 a0 hu)
   let p17:=fun hu=>k341 p16 hu
   let p18:=fun hu=>k315 p16 hu
   let p19:=nn (fun hu=>k780 p4 hu p18 p12 p6 a1 p9 p14)
   let p20:=fun hu=>k316 hu p19
   let p21:=nn (fun hu=>k17 p20 hu p17)
   let p22:=fun hu=>k212 p21 hu
   let p23:=fun hu=>k413 hu p17 p22 a5
   let p24:=fun hu=>k28 hu p2
   let p25:=fun hu=>k361 p21 hu
   let p26:=fun hu=>k723 p4 hu p23 p24 a0 p25 p9
   let p27:=nn (fun hu=>k94 a1 hu p26)
   let p28:=fun hu=>k168 hu p27
   k539 p13 p15 p9 p28
  have k783:c 46 ≠ 0 → c 13 ≠ 1 → c 42 = 2 → c 14 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4=>
   let p0:=nn (fun hu=>k782 hu a0 a1 a2 a3 a4)
   let p1:=fun hu=>k156 p0 hu
   let p2:=fun hu=>k163 hu a2
   let p3:=nn (fun hu=>k78 hu p1 p2)
   let p4:=fun hu=>k158 hu p3
   let p5:=fun hu=>k710 a3 hu
   let p6:=fun hu=>k353 hu a3
   let p7:=fun hu=>k133 a3 hu
   let p8:=nn (fun hu=>k779 hu a0 a1 p6 p7 a4)
   let p9:=fun hu=>k144 p8 hu
   let p10:=nn (fun hu=>k63 hu p5 p9)
   let p11:=fun hu=>k194 hu p10
   let p12:=fun hu=>k350 hu p10
   let p13:=fun hu=>k679 hu p0 p5
   let p14:=nn (fun hu=>k94 a0 p13 hu)
   let p15:=fun hu=>k731 hu p11 p12 p1 p14 a3
   let p16:=fun hu=>k239 p8 hu
   k69 p4 p15 p16
  have k784:c 13 ≠ 1 → c 42 = 2 → c 14 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k172 hu a1
   let p1:=fun hu=>k87 hu a1
   let p2:=nn (fun hu=>k783 hu a0 a1 a2 a3)
   let p3:=fun hu=>k680 hu p2 p1
   let p4:=nn (fun hu=>k711 p0 p1 p3 hu p2)
   let p5:=fun hu=>k214 p4 hu
   let p6:=fun hu=>k710 a2 hu
   let p7:=fun hu=>k325 hu p2
   let p8:=fun hu=>k133 a2 hu
   let p9:=fun hu=>k742 hu a0 p7 a3 p8
   let p10:=nn (fun hu=>k63 hu p6 p9)
   let p11:=fun hu=>k142 hu p10
   let p12:=fun hu=>k47 p4 hu
   let p13:=fun hu=>k587 hu p11 p12 p1 p2
   let p14:=nn (fun hu=>k69 p5 hu p13)
   let p15:=fun hu=>k159 p14 hu
   let p16:=fun hu=>k163 hu a1
   let p17:=nn (fun hu=>k78 hu p15 p16)
   let p18:=fun hu=>k145 hu p17
   let p19:=fun hu=>k194 hu p10
   let p20:=fun hu=>k767 hu
   let p21:=fun hu=>k513 hu p20 p2
   let p22:=fun hu=>k381 hu p19 p20 p21
   let p23:=fun hu=>k176 hu p14
   let p24:=nn (fun hu=>k44 p19 p23 hu)
   let p25:=fun hu=>k230 hu p24
   k41 p18 p22 p25
  have k785:c 46 = 0 → c 48 ≠ 1 → c 20 ≠ 2 → c 42 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k681 a2 hu a0 a3
   let p1:=fun hu=>k680 hu a0 a3
   k99 p0 a1 p1
  have k786:c 39 ≠ 1 → c 46 = 2 → c 7 ≠ 2 → c 46 ≠ 0 → c 35 ≠ 0 → c 13 ≠ 2 → c 39 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k78 hu a0 a6)
   let p1:=fun hu=>k158 hu p0
   let p2:=fun hu=>k721 hu
   let p3:=nn (fun hu=>k390 hu a1 p2 p1 a0 a5)
   let p4:=fun hu=>k281 hu p3
   let p5:=fun hu=>k227 hu a1
   let p6:=nn (fun hu=>k24 hu p4 p5)
   let p7:=fun hu=>k316 hu p6
   let p8:=fun hu=>k279 hu a1
   let p9:=fun hu=>k768 hu
   let p10:=nn (fun hu=>k465 p7 p8 a2 p9 a7 hu)
   let p11:=fun hu=>k138 p10 hu
   let p12:=nn (fun hu=>k17 p7 hu a2)
   let p13:=fun hu=>k361 p12 hu
   k724 a4 p1 a0 a1 p11 p13
  have k787:c 7 ≠ 0 → c 39 = 1 → c 46 = 2 → c 7 ≠ 2 → c 2 ≠ 1 → c 13 ≠ 0 → c 20 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7=>
   let p0:=nn (fun hu=>k17 a0 hu a3)
   let p1:=fun hu=>k212 p0 hu
   let p2:=fun hu=>k413 hu a3 p1 a7
   let p3:=fun hu=>k361 p0 hu
   k723 a1 a2 p2 a5 a4 p3 a6
  have k788:c 46 = 2 → c 7 ≠ 2 → c 29 ≠ 2 → c 46 ≠ 0 → c 35 ≠ 0 → c 13 ≠ 2 → c 13 ≠ 0 → c 20 ≠ 2 → c 39 ≠ 2 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
   let p0:=nn (fun hu=>k786 hu a0 a1 a3 a4 a5 a8 a9)
   let p1:=nn (fun hu=>k26 a6 hu a5)
   let p2:=fun hu=>k143 p1 hu
   let p3:=fun hu=>k684 a3 a5 hu p2
   let p4:=nn (fun hu=>k787 hu p0 a0 a1 p3 a6 a7 a9)
   let p5:=fun hu=>k316 p4 hu
   let p6:=fun hu=>k227 hu a0
   let p7:=nn (fun hu=>k24 p5 hu p6)
   let p8:=fun hu=>k281 p7 hu
   let p9:=nn (fun hu=>k59 hu p8 a2)
   let p10:=fun hu=>k289 hu p9
   let p11:=fun hu=>k146 hu p0
   let p12:=fun hu=>k338 hu a0
   let p13:=fun hu=>k387 hu p10 p8 p12
   let p14:=fun hu=>k453 hu p13 a0 p2
   k41 p10 p11 p14
  have k789:c 32 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k778 hu a0 a1)
   let p1:=fun hu=>k246 hu p0
   let p2:=fun hu=>k526 hu p1
   let p3:=nn (fun hu=>k85 p2 a1 hu)
   let p4:=nn (fun hu=>k784 hu p3 p0 a0)
   let p5:=fun hu=>k172 hu p3
   let p6:=fun hu=>k652 hu p2 p5
   let p7:=fun hu=>k344 p4 hu
   let p8:=fun hu=>k785 hu p7 p5 p2
   let p9:=fun hu=>k353 hu p0
   let p10:=fun hu=>k29 p4 hu
   let p11:=fun hu=>k721 hu
   let p12:=fun hu=>k684 p8 p10 hu p11
   let p13:=nn (fun hu=>k4 p9 p12 hu)
   let p14:=fun hu=>k341 p13 hu
   let p15:=fun hu=>k315 p13 hu
   let p16:=fun hu=>k260 p4 hu
   let p17:=nn (fun hu=>k650 p16 hu)
   let p18:=fun hu=>k283 hu p17
   let p19:=fun hu=>k27 hu p4
   let p20:=fun hu=>k163 hu p3
   let p21:=fun hu=>k788 hu p14 p15 p8 p18 p10 p19 p5 p20 a0
   let p22:=nn (fun hu=>k94 p8 hu p21)
   let p23:=fun hu=>k168 hu p22
   let p24:=fun hu=>k539 hu p6 p5 p23
   let p25:=fun hu=>k331 hu p22
   k738 p4 p24 p25
  have k790:c 50 = 0 → c 48 ≠ 2 → c 46 ≠ 0 → c 32 = 0 → False :=fun a0 a1 a2 a3=>
   let p0:=fun hu=>k721 hu
   let p1:=fun hu=>k185 hu a3
   let p2:=fun hu=>k768 hu
   let p3:=nn (fun hu=>k37 p1 p2 hu)
   let p4:=fun hu=>k304 p3 hu
   let p5:=nn (fun hu=>k548 a0 p0 hu p4 a3)
   let p6:=fun hu=>k326 p5 hu
   let p7:=fun hu=>k286 hu a0
   let p8:=fun hu=>k262 hu a3
   let p9:=fun hu=>k699 hu p8 p4
   let p10:=fun hu=>k658 p7 a1 p9 hu
   k94 a2 p6 p10
  have k791:c 46 ≠ 0 → c 42 ≠ 1 → False :=fun a0 a1=>
   let p0:=nn (fun hu=>k789 hu a1)
   let p1:=fun hu=>k185 hu p0
   let p2:=fun hu=>k768 hu
   let p3:=nn (fun hu=>k37 p1 p2 hu)
   let p4:=fun hu=>k304 p3 hu
   let p5:=fun hu=>k262 hu p0
   let p6:=fun hu=>k699 hu p5 p4
   let p7:=nn (fun hu=>k85 hu a1 p6)
   let p8:=fun hu=>k170 hu p7
   let p9:=fun hu=>k651 hu p8 p6
   let p10:=fun hu=>k488 hu p9 p8 a0
   let p11:=fun hu=>k790 hu p10 a0 p0
   let p12:=nn (fun hu=>k650 hu p11)
   let p13:=fun hu=>k311 hu p12
   let p14:=fun hu=>k721 hu
   let p15:=nn (fun hu=>k600 hu p13 p1 p14 p4)
   let p16:=fun hu=>k350 p15 hu
   let p17:=nn (fun hu=>k63 p16 p14 hu)
   let p18:=fun hu=>k144 hu p17
   let p19:=fun hu=>k260 hu p12
   let p20:=nn (fun hu=>k599 p18 hu p19 p10 p8)
   let p21:=fun hu=>k176 hu p20
   let p22:=fun hu=>k196 hu p17
   let p23:=nn (fun hu=>k44 hu p21 p22)
   let p24:=fun hu=>k127 p23 hu
   let p25:=fun hu=>k161 hu p7
   let p26:=fun hu=>k159 p20 hu
   let p27:=nn (fun hu=>k78 p25 p26 hu)
   let p28:=fun hu=>k157 hu p27
   let p29:=fun hu=>k70 hu p20
   let p30:=fun hu=>k391 hu p14 p28 p29 p26 p18
   let p31:=fun hu=>k360 hu p0
   let p32:=nn (fun hu=>k642 p0 p24 a0 p14 p6 p4 hu p30 p26 p28 p31)
   let p33:=fun hu=>k134 p32 hu
   let p34:=fun hu=>k684 a0 p18 hu p14
   let p35:=nn (fun hu=>k4 hu p34 p28)
   let p36:=fun hu=>k313 p35 hu
   let p37:=fun hu=>k147 hu p27
   let p38:=fun hu=>k553 p29 p18 hu p14 p26 p28
   let p39:=nn (fun hu=>k94 a0 hu p38)
   k408 p4 p16 p21 p33 p31 p1 p36 p37 p28 p39 a0 p29 p26 p18
  have k792:c 42 ≠ 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k791 hu a0)
   let p1:=fun hu=>k225 hu p0
   let p2:=nn (fun hu=>k789 hu a0)
   let p3:=fun hu=>k360 hu p2
   let p4:=fun hu=>k277 hu p0
   let p5:=fun hu=>k768 hu
   let p6:=fun hu=>k185 hu p2
   let p7:=nn (fun hu=>k37 p6 p5 hu)
   let p8:=fun hu=>k304 p7 hu
   let p9:=fun hu=>k262 hu p2
   let p10:=fun hu=>k699 hu p9 p8
   let p11:=nn (fun hu=>k85 hu a0 p10)
   let p12:=fun hu=>k161 hu p11
   let p13:=nn (fun hu=>k656 hu p5 p8 p0 p9 p12)
   let p14:=fun hu=>k325 hu p0
   let p15:=nn (fun hu=>k584 p13 p14 hu)
   let p16:=fun hu=>k269 hu p15
   let p17:=nn (fun hu=>k21 p4 p16 hu)
   let p18:=fun hu=>k213 hu p17
   let p19:=nn (fun hu=>k17 p3 hu p18)
   let p20:=fun hu=>k317 p19 hu
   let p21:=nn (fun hu=>k24 p1 p20 hu)
   let p22:=fun hu=>k350 p13 hu
   let p23:=fun hu=>k721 hu
   let p24:=nn (fun hu=>k63 p22 p23 hu)
   let p25:=fun hu=>k144 hu p24
   let p26:=fun hu=>k654 hu p0 p5 p8 p9 p12
   let p27:=fun hu=>k635 hu p12 p0 p9 p8
   let p28:=fun hu=>k170 hu p11
   let p29:=nn (fun hu=>k599 p25 hu p26 p27 p28)
   let p30:=fun hu=>k159 p29 hu
   let p31:=nn (fun hu=>k78 p12 p30 hu)
   let p32:=fun hu=>k157 hu p31
   let p33:=fun hu=>k405 hu p20 p3 p32
   let p34:=fun hu=>k70 hu p29
   let p35:=fun hu=>k391 hu p23 p32 p34 p30 p25
   let p36:=nn (fun hu=>k59 p33 p35 hu)
   k282 p21 p36
  have k793:c 42 = 0 → False :=fun a0=>
   let p0:=fun hu=>k86 a0 hu
   k792 p0
  have k794:c 42 = 2 → False :=fun a0=>
   let p0:=fun hu=>k88 hu a0
   k792 p0
  have k795:c 39 = 1 → False :=fun a0=>
   let p0:=fun hu=>k162 a0 hu
   k792 p0
  have k796:c 20 = 1 → False :=fun a0=>
   let p0:=fun hu=>k171 a0 hu
   k792 p0
  have k797:c 14 = 1 → False :=fun a0=>
   let p0:=fun hu=>k247 hu a0
   let p1:=fun hu=>k544 p0 hu
   k792 p1
  have k798:c 50 = 1 → c 32 = 0 → c 46 = 0 → False :=fun a0 a1 a2=>
   let p0:=nn (fun hu=>k792 hu)
   let p1:=fun hu=>k225 hu a2
   let p2:=fun hu=>k360 hu a1
   let p3:=fun hu=>k277 hu a2
   let p4:=fun hu=>k274 a1 hu
   let p5:=fun hu=>k325 hu a2
   let p6:=fun hu=>k311 hu a0
   let p7:=fun hu=>k686 hu p5 p6
   let p8:=nn (fun hu=>k92 p4 hu p7)
   let p9:=fun hu=>k269 hu p8
   let p10:=nn (fun hu=>k21 p3 p9 hu)
   let p11:=fun hu=>k213 hu p10
   let p12:=nn (fun hu=>k17 p2 hu p11)
   let p13:=fun hu=>k317 p12 hu
   let p14:=nn (fun hu=>k24 p1 p13 hu)
   let p15:=fun hu=>k282 p14 hu
   let p16:=fun hu=>k262 hu a1
   let p17:=fun hu=>k260 hu a0
   let p18:=fun hu=>k714 a2 hu
   let p19:=fun hu=>k797 hu
   let p20:=nn (fun hu=>k30 p16 p19 hu)
   let p21:=fun hu=>k135 p20 hu
   let p22:=nn (fun hu=>k505 a1 p18 p7 hu p21)
   let p23:=fun hu=>k350 p22 hu
   let p24:=nn (fun hu=>k63 p23 p18 hu)
   let p25:=fun hu=>k144 hu p24
   let p26:=nn (fun hu=>k26 hu p17 p25)
   let p27:=fun hu=>k237 p26 hu
   k756 p0 p15 p13 p2 p16 p27 p25
  have k799:c 32 = 0 → c 46 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k798 hu a0 a1
   let p1:=nn (fun hu=>k650 p0 hu)
   let p2:=fun hu=>k310 hu p1
   let p3:=fun hu=>k768 hu
   let p4:=fun hu=>k262 hu a0
   let p5:=fun hu=>k797 hu
   let p6:=nn (fun hu=>k30 p4 p5 hu)
   let p7:=fun hu=>k135 p6 hu
   let p8:=nn (fun hu=>k656 p2 p3 p7 a1 p4 hu)
   let p9:=fun hu=>k145 hu p8
   let p10:=fun hu=>k714 a1 hu
   let p11:=fun hu=>k158 hu p8
   let p12:=fun hu=>k259 hu p1
   let p13:=fun hu=>k796 hu
   let p14:=fun hu=>k793 hu
   let p15:=fun hu=>k587 hu p12 p13 p14 a1
   let p16:=nn (fun hu=>k69 p11 hu p15)
   let p17:=fun hu=>k238 hu p16
   let p18:=fun hu=>k655 p2 hu p17
   let p19:=nn (fun hu=>k63 hu p10 p18)
   let p20:=fun hu=>k194 hu p19
   let p21:=fun hu=>k767 hu
   let p22:=fun hu=>k513 hu p21 a1
   let p23:=fun hu=>k381 hu p20 p21 p22
   let p24:=nn (fun hu=>k41 p9 p23 hu)
   let p25:=fun hu=>k176 hu p16
   let p26:=nn (fun hu=>k44 p20 p25 hu)
   k230 p24 p26
  have k800:c 19 = 2 → c 46 = 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k767 hu
   let p1:=fun hu=>k129 a0 hu
   let p2:=nn (fun hu=>k76 hu p0 p1)
   let p3:=fun hu=>k200 hu p2
   let p4:=fun hu=>k173 hu a1
   let p5:=nn (fun hu=>k647 p4 hu)
   let p6:=fun hu=>k301 hu p5
   let p7:=fun hu=>k513 hu p0 a1
   let p8:=fun hu=>k795 hu
   let p9:=fun hu=>k177 a0 hu
   let p10:=nn (fun hu=>k12 p3 hu p6)
   let p11:=fun hu=>k165 p10 hu
   let p12:=nn (fun hu=>k542 p3 p6 p1 p7 hu p8 p9 p11)
   let p13:=fun hu=>k336 hu a1
   let p14:=nn (fun hu=>k510 p12 p7 hu p13)
   let p15:=fun hu=>k145 p12 hu
   let p16:=nn (fun hu=>k78 p15 p8 hu)
   let p17:=fun hu=>k157 hu p16
   let p18:=fun hu=>k225 hu a1
   let p19:=nn (fun hu=>k380 p14 p17 hu p18)
   let p20:=fun hu=>k797 hu
   let p21:=fun hu=>k799 hu a1
   k536 p19 p17 p20 p21
  have k801:c 46 = 0 → False :=fun a0=>
   let p0:=fun hu=>k767 hu
   let p1:=fun hu=>k513 hu p0 a0
   let p2:=fun hu=>k714 a0 hu
   let p3:=fun hu=>k797 hu
   let p4:=fun hu=>k799 hu a0
   let p5:=fun hu=>k588 a0 p4 hu
   let p6:=nn (fun hu=>k30 hu p3 p5)
   let p7:=fun hu=>k353 hu p6
   let p8:=nn (fun hu=>k792 hu)
   let p9:=fun hu=>k762 p7 p4 p8 hu
   let p10:=fun hu=>k325 hu a0
   let p11:=fun hu=>k133 p6 hu
   let p12:=fun hu=>k742 hu p9 p10 p4 p11
   let p13:=nn (fun hu=>k63 hu p2 p12)
   let p14:=fun hu=>k194 hu p13
   let p15:=fun hu=>k800 hu a0
   let p16:=nn (fun hu=>k44 p14 hu p15)
   let p17:=fun hu=>k176 p16 hu
   let p18:=fun hu=>k142 hu p13
   let p19:=fun hu=>k796 hu
   let p20:=fun hu=>k793 hu
   let p21:=fun hu=>k587 hu p18 p19 p20 a0
   let p22:=nn (fun hu=>k69 hu p17 p21)
   let p23:=fun hu=>k158 p22 hu
   let p24:=fun hu=>k795 hu
   let p25:=nn (fun hu=>k78 p23 p24 hu)
   let p26:=fun hu=>k157 hu p25
   let p27:=nn (fun hu=>k512 p1 hu p26 p13 p23 a0)
   k536 p27 p26 p3 p4
  have k802:c 2 ≠ 0 → c 2 ≠ 2 → c 13 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1 a2 a3=>
   let p0:=nn (fun hu=>k789 a3 hu)
   let p1:=fun hu=>k801 hu
   let p2:=nn (fun hu=>k4 a0 hu a1)
   let p3:=fun hu=>k721 hu
   let p4:=nn (fun hu=>k684 p1 hu p2 p3)
   let p5:=fun hu=>k794 hu
   let p6:=nn (fun hu=>k748 a1 a0 p0 p1 a3 p4 hu p5)
   k762 a0 a3 p0 p6
  have k803:c 2 ≠ 2 → c 31 = 0 → c 32 ≠ 0 → False :=fun a0 a1 a2=>
   let p0:=fun hu=>k142 hu a1
   let p1:=nn (fun hu=>k802 hu a0 p0 a2)
   let p2:=fun hu=>k795 hu
   let p3:=fun hu=>k801 hu
   let p4:=fun hu=>k353 p1 hu
   let p5:=fun hu=>k769 p1 p2 p3 hu p4 a2
   let p6:=nn (fun hu=>k26 p0 p5 hu)
   let p7:=fun hu=>k64 a1 hu
   let p8:=fun hu=>k350 hu a1
   let p9:=fun hu=>k794 hu
   let p10:=fun hu=>k628 hu p4 p9
   let p11:=fun hu=>k506 hu a2 p7 p8 p4 p10
   let p12:=fun hu=>k797 hu
   let p13:=fun hu=>k536 hu a0 p12 a2
   let p14:=nn (fun hu=>k30 p4 p12 hu)
   let p15:=fun hu=>k264 p14 hu
   k777 p6 p11 p13 a0 p15 p10 p9 p3 p5
  have k804:c 31 = 0 → c 32 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k795 hu
   let p1:=nn (fun hu=>k803 hu a0 a1)
   let p2:=fun hu=>k6 hu p1
   let p3:=fun hu=>k142 hu a0
   let p4:=fun hu=>k5 hu p1
   let p5:=nn (fun hu=>k789 a1 hu)
   let p6:=fun hu=>k762 p4 a1 p5 hu
   let p7:=nn (fun hu=>k26 p3 p6 hu)
   let p8:=fun hu=>k801 hu
   let p9:=fun hu=>k157 p1 hu
   let p10:=fun hu=>k797 hu
   let p11:=fun hu=>k355 p1 hu
   let p12:=nn (fun hu=>k30 hu p10 p11)
   k781 p0 p2 p7 p8 p6 p9 p12
  have k805:c 2 ≠ 0 → c 32 ≠ 0 → False :=fun a0 a1=>
   let p0:=fun hu=>k804 hu a1
   let p1:=fun hu=>k721 hu
   let p2:=nn (fun hu=>k63 p0 p1 hu)
   let p3:=fun hu=>k144 hu p2
   let p4:=fun hu=>k801 hu
   let p5:=nn (fun hu=>k789 a1 hu)
   let p6:=fun hu=>k762 a0 a1 p5 hu
   let p7:=nn (fun hu=>k779 p3 p4 p6 a0 hu a1)
   let p8:=fun hu=>k133 hu p7
   let p9:=fun hu=>k302 hu p7
   let p10:=fun hu=>k352 hu p2
   k759 p8 p5 a1 p9 p10
  have k806:c 32 ≠ 0 → False :=fun a0=>
   let p0:=fun hu=>k721 hu
   let p1:=fun hu=>k804 hu a0
   let p2:=nn (fun hu=>k805 hu a0)
   let p3:=fun hu=>k353 p2 hu
   let p4:=nn (fun hu=>k789 a0 hu)
   let p5:=nn (fun hu=>k63 p1 p0 hu)
   let p6:=fun hu=>k352 hu p5
   let p7:=nn (fun hu=>k759 p3 p4 a0 hu p6)
   let p8:=fun hu=>k39 p7 hu
   let p9:=fun hu=>k302 p7 hu
   let p10:=fun hu=>k795 hu
   let p11:=fun hu=>k801 hu
   let p12:=fun hu=>k769 p2 p10 p11 hu p3 a0
   k604 p0 p1 p8 p9 p12
  have k807:c 17 = 0 → False :=fun a0=>
   let p0:=fun hu=>k185 a0 hu
   k806 p0
  have k808:c 14 = 0 → False :=fun a0=>
   let p0:=fun hu=>k353 hu a0
   let p1:=fun hu=>k262 a0 hu
   k805 p0 p1
  have k809:c 46 = 1 → False :=fun a0=>
   let p0:=nn (fun hu=>k806 hu)
   let p1:=fun hu=>k807 hu
   let p2:=fun hu=>k768 hu
   let p3:=nn (fun hu=>k37 p1 p2 hu)
   let p4:=fun hu=>k180 p3 hu
   let p5:=fun hu=>k721 hu
   let p6:=fun hu=>k326 hu a0
   let p7:=fun hu=>k95 hu a0
   let p8:=nn (fun hu=>k791 p7 hu)
   let p9:=fun hu=>k808 hu
   let p10:=fun hu=>k797 hu
   let p11:=nn (fun hu=>k30 p9 p10 hu)
   k556 p0 p1 p4 p5 p6 p7 p8 p11
  have k810:c 17 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k807 hu
   let p1:=fun hu=>k768 hu
   k37 p0 p1 a0
  have k811:c 14 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k808 hu
   let p1:=fun hu=>k797 hu
   k30 p0 p1 a0
  have k812:c 46 ≠ 2 → False :=fun a0=>
   let p0:=fun hu=>k801 hu
   let p1:=fun hu=>k809 hu
   k94 p0 p1 a0
  have k813:c 26 = 2 → False :=fun a0=>
   let p0:=fun hu=>k180 hu a0
   k810 p0
  have k814:False :=
   let p0:=nn (fun hu=>k812 hu)
   let p1:=fun hu=>k813 hu
   let p2:=fun hu=>k721 hu
   let p3:=fun hu=>k801 hu
   let p4:=nn (fun hu=>k792 hu)
   let p5:=nn (fun hu=>k811 hu)
   k554 p0 p1 p2 p3 p4 p5
  exact k814
